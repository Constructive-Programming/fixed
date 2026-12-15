/* Fixed runtime for the Phase 4.0 backend slice (docs/plans/phase-4.0-backend-slice.md §4.7).
 *
 * Linked by `clang` with the LLVM IR the compiler emits; the compiler itself emits only LLVM IR.
 * `Backend.ship` compiles this file to bitcode and links it into the program's module before
 * optimisation, so the fast paths below (fx_dup, fx_drop, the reuses, fx_alloc, fx_alloc_at, the
 * frame allocations) are inlined where the program calls them; the slow paths stay out of line
 * (free_cell, block_new, frame_next, fx_die).
 * Provides allocation, reference counting, strings, the console, scalar formatting and the
 * counters behind the baseline. Calling convention: every function consumes the boxed values
 * passed to it.
 *
 * Heap object layout (spec/memory_management.md Rule PR3.1): a 16-byte header, then the payload,
 * one 64-bit slot per field in declaration order. The header is the count, a 16-bit tag, the
 * 16-bit size of the cell's block (the free lists below) and the reference map; emitted code reads
 * the tag as an i16 8 bytes before the payload, and emits static cells and bare frame cells with
 * the same 16-bit tag.
 * The header's reference map `refs` has bit i set
 * when payload slot i holds a counted reference, so one generic routine can drop any object
 * whatever type instance built it. Only slots 0 to 31 can hold references; the compiler rejects a
 * cell with a reference beyond them. A negative count marks a static cell (string constants) or a
 * frame cell, which is never counted or freed.
 */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <inttypes.h>
#include <math.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Peak memory for the counters: the resident set on a POSIX host, and on WebAssembly the size of
   the linear memory, the only memory figure a WASI runtime exposes (it is a high-water mark too:
   memory never shrinks). `__wasm__` is defined by clang for every WebAssembly target. */
#if defined(__wasm__)
static int64_t peak_kb(void) { return (int64_t)__builtin_wasm_memory_size(0) * 64; }
#else
#include <sys/resource.h>
static int64_t peak_kb(void) {
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    return (int64_t)ru.ru_maxrss;
}
#endif

typedef struct fx_header {
    int64_t rc;
    uint16_t tag;
    uint16_t words; /* a heap cell's block in 8-byte words if it is from a free list, else 0 */
    uint32_t refs;
} fx_header;

typedef struct fx_string {
    fx_header h;
    int64_t len;
    char bytes[];
} fx_string;

/* The counters behind the baselines and the tests' leak checks (docs/plans/phase-4.0-backend-slice.md
   §4.7, docs/baselines/runtime-2026-11-23-runtime.md §1), compiled in only
   with FX_STATS (`fixed ship --stats`, test builds): STAT(e) evaluates `e` only then. Without them a
   run with FIXED_RT_STATS set reports time and memory and says the counters are missing. */
#ifdef FX_STATS
#define STAT(e) (e)
static uint64_t n_alloc, n_free, n_dup, n_drop, n_wop; /* n_wop: dup and drop calls through a value witness (emitted code makes none for an immediate) */
/* Reuse sites: taken without a test (exclusive), and `rc == 1` tests passed (reused) or failed (dropped). */
static uint64_t n_reuse_excl, n_test_pass, n_test_fail;
static uint64_t n_frame_alloc, n_frame_free, n_frame_bytes; /* frame cell bytes, check words excluded */
#else
#define STAT(e) ((void)0)
#endif
static struct timespec t_start;

static __attribute__((noreturn, cold)) void fx_die(const char *msg, int code) {
    fflush(stdout);
    fprintf(stderr, "fixed: %s\n", msg);
    exit(code);
}

/* Checked builds put a check word in front of every frame cell (the data stack below): minus the
   size of a live cell with a count word, FRAME_BARE minus the size of a live cell without one, and
   FRAME_DEAD minus the size of a released cell, or of the dead run it starts. Sizes include the
   check word and are below 2^40, so the three ranges do not meet. */
#define FRAME_DEAD (-((int64_t)1 << 40))
#define FRAME_BARE (-((int64_t)1 << 50))

#ifdef FX_CHECK_FRAME
static bool on_frame_stack(const void *p);
#endif

/* ---- heap cells: a free list per size ----

   A heap cell is a block of `words` 8-byte words, header included. A block of up to LIST_WORDS
   words comes from the free list of its size: a freed block goes on the list of its size and the
   next allocation of that size takes it; an empty list is served by bumping through a chunk of
   CHUNK_BYTES from `malloc`. A larger block (a long string) comes from `malloc` and goes back to
   `free`; its header says `words` 0. Every kind of cell (constructors, closures, strings) takes
   the same path by its size. Memory on the lists is returned to the system only at exit, so a
   program that frees many cells of one size and then allocates another keeps both.

   The reference map does not give the size (it marks reference slots only; a scalar slot, or a
   slot past 31, leaves no bit), so the header stores it: the 32-bit tag word is a 16-bit tag and
   the 16-bit size, at no cost but tags below 2^16.

   A listed block is linked through its first payload slot (every block has one: MIN_WORDS), not
   through its count word, which a checked build poisons. `pending` (free_cell) links cells through
   the count word, between their count reaching zero and free_cell taking them; free_cell lists a
   block only after reading its children, so no cell is on both.

   FX_CHECK_FREE (test builds): a listed block's count is FREED, which no live count (>= 1), the
   immortal sentinel (-1), a `pending` link (a pointer or 0) or the frame poison (0xA5 bytes) can
   be; a count operation or reuse that reaches it stops the program, and allocation checks that a
   block it takes still holds it. A block taken again is live, so a reference that outlives it is
   caught only until then, and a write into a listed block's link or payload is not caught;
   FX_MALLOC builds for AddressSanitizer catch the rest.

   FX_MALLOC: every cell from `malloc` and back to `free`, so that AddressSanitizer sees each one.

   ponytail: one set of lists for the one thread. Parallel lanes (spec/memory_management.md §17)
   need a set per lane, and a rule for a cell that one lane frees and another allocated. */

#ifdef FX_MALLOC
#define LIST_WORDS 0
#else
#define LIST_WORDS 16
#endif
#define MIN_WORDS 3
#define CHUNK_BYTES ((size_t)256 << 10)
#define FREED (-((int64_t)1 << 60))

static fx_header *free_list[LIST_WORDS + 1];
static char *heap_top, *heap_limit;
static void *heap_chunks; /* each chunk's first word holds the chunk before it: reachable for leak checkers */

/* Stop on a count operation that reaches a frame cell whose scope was reset, or one without a
   count word, or a freed heap cell (checked builds). Any other frame cell holds a negative count,
   which the caller leaves alone. */
static inline void check_live(const fx_header *h) {
#ifdef FX_CHECK_FRAME
    if (on_frame_stack(h)) {
        int64_t check = ((const int64_t *)h)[-1];
        if (check <= FRAME_BARE) fx_die("internal error: a count operation on a frame cell without a count word", 103);
        if (check <= FRAME_DEAD) fx_die("internal error: a frame cell used after its scope ended", 103);
        return;
    }
#endif
#ifdef FX_CHECK_FREE
    if (h->rc == FREED) fx_die("internal error: a count operation on a freed cell", 103);
#endif
    (void)h;
}

/* ---- holes (spec/memory_management.md §7.1) ----

   A derived member that allocates a cell before some of its fields are known (a list built in
   order, a tree's node before its children) leaves each such reference field a hole, which fx_fill
   writes once, later. A hole holds FX_HOLE: NULL, which a drop skips, so a builder that aborts
   part-way drops what it built and frees no hole. FX_CHECK_FREE (test builds) uses a static
   sentinel instead, whose negative count no drop touches, and stops on a dup or reuse of it (a read
   of a hole before its fill) and on a fill of a field that is no longer a hole. */
#ifdef FX_CHECK_FREE
static fx_header hole_cell = {-1, 0, 0, 0};
#define FX_HOLE (&hole_cell)
#else
#define FX_HOLE NULL
#endif

void *fx_hole(void) { return FX_HOLE; }

/* A pointer in slot form (spec/compilation_model.md Rule CM3.3): its address zero-extended to the
   slot's 64 bits, so that a slot's upper half is zero on a 32-bit target, as emitted code stores it. */
static inline int64_t slot_of(const void *p) { return (int64_t)(uintptr_t)p; }

void fx_fill(int64_t *hole, void *v) {
#ifdef FX_CHECK_FREE
    if (*hole != slot_of(FX_HOLE)) fx_die("internal error: a hole filled twice", 103);
#endif
    *hole = slot_of(v);
}

/* Stop on a read of a hole not yet filled (checked builds). */
static inline void check_filled(const fx_header *h) {
#ifdef FX_CHECK_FREE
    if (h == FX_HOLE) fx_die("internal error: a hole read before it is filled", 103);
#endif
    (void)h;
}

/* Bump through a new chunk from now on. */
static void heap_chunk_new(void) {
    char *c = malloc(CHUNK_BYTES);
    if (!c) fx_die("out of memory", 102);
    *(void **)c = heap_chunks;
    heap_chunks = c;
    heap_top = c + 8;
    heap_limit = c + CHUNK_BYTES;
}

/* A new block of `words` words: from the current chunk or a new one, or from `malloc` beyond LIST_WORDS. */
static __attribute__((noinline)) fx_header *block_new(size_t words) {
    if (words > LIST_WORDS) {
        fx_header *h = malloc(8 * words);
        if (!h) fx_die("out of memory", 102);
        h->words = 0;
        return h;
    }
    if ((size_t)(heap_limit - heap_top) < 8 * words) heap_chunk_new();
    fx_header *h = (fx_header *)heap_top;
    heap_top += 8 * words;
    h->words = (uint16_t)words;
    return h;
}

/* Give back the block of the dead cell `h`: onto the list of its size, or to `free`. */
static void block_free(fx_header *h) {
    size_t words = h->words;
    if (!words) {
        free(h);
        return;
    }
#ifdef FX_CHECK_FREE
    if (words > LIST_WORDS) fx_die("internal error: freed a cell that no allocation made", 103);
    h->rc = FREED;
#endif
    memcpy((char *)(h + 1), &free_list[words], sizeof(void *));
    free_list[words] = h;
}

void *fx_alloc(uint32_t tag, uint32_t refs, int64_t payload) {
    size_t words = (sizeof(fx_header) + (size_t)payload + 7) / 8;
    if (words < MIN_WORDS) words = MIN_WORDS;
    fx_header *h = words <= LIST_WORDS ? free_list[words] : NULL;
    if (h) {
#ifdef FX_CHECK_FREE
        if (h->rc != FREED) fx_die("internal error: a freed cell was counted or written", 103);
#endif
        memcpy(&free_list[words], (char *)(h + 1), sizeof(void *)); /* untyped: the slot held a field of another type */
    } else {
        h = block_new(words);
    }
    h->rc = 1;
    h->tag = (uint16_t)tag;
    h->refs = refs;
    STAT(n_alloc++);
    return h;
}

void fx_drop(fx_header *h);
void fx_dup(fx_header *h);

/* The reference in payload slot `i`: every slot is 8 bytes wide, whatever the target's pointer
   size (Rule CM3.3), so the walk cannot index the payload as an array of pointers; the slot's 64
   bits are read and truncated to a pointer. FX_CHECK_FREE (test builds) stops on a slot whose bits
   are not a zero-extended pointer, which only a 32-bit target can hold: a reference stored with its
   upper half left unset. */
static inline fx_header *slot_at(fx_header *h, uint32_t i) {
    int64_t v = ((const int64_t *)(h + 1))[i];
#ifdef FX_CHECK_FREE
    if ((uint64_t)v > UINTPTR_MAX) fx_die("internal error: a reference slot whose upper half is not zero", 103);
#endif
    return (fx_header *)(uintptr_t)v;
}

/* Drop every counted reference in `h`'s payload, as its reference map lists them. */
static void drop_children(fx_header *h) {
    for (uint32_t refs = h->refs; refs; refs &= refs - 1) fx_drop(slot_at(h, __builtin_ctz(refs)));
}

/* Reuse (spec/memory_management.md §11), drop guided: the token is taken where the cell would
   have been dropped. The cell's children are dropped (lowering duplicated the ones it read, so
   those return to the count they had), and the empty cell (refs 0) is the token: a constructor
   fills it, or, if none does, it is dropped like any value. */
static fx_header *reclaim(fx_header *h) {
    drop_children(h);
    h->refs = 0;
    return h;
}

/* Fields moved out of a cell taken apart (spec/memory_management.md Rule PR6.1.a): `moved` marks
   the payload slots whose references the code read without duplicating them. */
static void drop_children_but(fx_header *h, uint32_t moved) {
    for (uint32_t refs = h->refs & ~moved; refs; refs &= refs - 1) fx_drop(slot_at(h, __builtin_ctz(refs)));
}

/* The cell is shared after all (or static, or a frame cell): the moved references are duplicated,
   as the code would have done, and the cell keeps its own. The code read every slot `moved` names
   as a reference and would have duplicated it whatever the cell's map says, so the map is not
   read: where the call is inlined, its constant mask leaves one `fx_dup` per moved field. */
static inline void dup_moved(fx_header *h, uint32_t moved) {
    for (uint32_t refs = moved; refs; refs &= refs - 1) fx_dup(slot_at(h, __builtin_ctz(refs)));
}

/* One reference to `h` gone, where its count is not 1: never the last one, so no test for zero
   and no free (a static or frame cell's negative count is left alone, as `release` leaves it). */
static inline void release_shared(fx_header *h) {
    if (h->rc > 1) {
        STAT(n_drop++);
        h->rc--;
    }
}

static fx_header *reclaim_but(fx_header *h, uint32_t moved) {
    drop_children_but(h, moved);
    h->refs = 0;
    return h;
}

/* Out of line, like `free_cell`: inlined into `fx_drop_moved` it kept that call out of the loops
   that walk a shared list (docs/baselines/runtime-2026-12-15-round7.md). */
static __attribute__((noinline)) void free_moved(fx_header *h, uint32_t moved) {
    drop_children_but(h, moved);
    block_free(h);
    STAT(n_free++);
}

/* The end of a cell taken apart: freed with its other children where it is uniquely held (a free,
   not a count operation); else the moved references are duplicated and the cell released. */
void fx_drop_moved(fx_header *h, uint32_t moved) {
    check_filled(h);
    check_live(h);
    if (h->rc == 1) {
        free_moved(h, moved);
        return;
    }
    dup_moved(h, moved);
    release_shared(h);
}

/* Exclusively owned: no test. FX_CHECK_EXCL (test builds) verifies the claim. */
void *fx_reuse_excl(fx_header *h) {
    check_filled(h);
    check_live(h);
#ifdef FX_CHECK_EXCL
    if (h->rc != 1) fx_die("internal error: reused a cell that is not exclusively owned", 103);
#endif
    STAT(n_reuse_excl++);
    return reclaim(h);
}

/* `fx_reuse_excl` of a cell whose `moved` references the code took over. */
void *fx_reuse_excl_moved(fx_header *h, uint32_t moved) {
    check_filled(h);
    check_live(h);
#ifdef FX_CHECK_EXCL
    if (h->rc != 1) fx_die("internal error: reused a cell that is not exclusively owned", 103);
#endif
    STAT(n_reuse_excl++);
    return reclaim_but(h, moved);
}

/* `fx_reuse` of a cell whose `moved` references the code took over: where the test fails, they are
   duplicated before the cell is released. */
void *fx_reuse_moved(fx_header *h, uint32_t moved) {
    check_filled(h);
    check_live(h);
    if (h->rc == 1) {
        STAT(n_test_pass++);
        return reclaim_but(h, moved);
    }
    STAT(n_test_fail++);
    dup_moved(h, moved);
    release_shared(h);
    return NULL;
}

/* Shared: Koka's path. Reuse when the count says no one else holds it; else release our share. */
void *fx_reuse(fx_header *h) {
    check_filled(h);
    check_live(h);
    if (h->rc == 1) {
        STAT(n_test_pass++);
        return reclaim(h);
    }
    STAT(n_test_fail++);
    fx_drop(h);
    return NULL;
}

/* A cell for a constructor: the reuse token if there is one, else a fresh allocation. */
void *fx_alloc_at(void *token, uint32_t tag, uint32_t refs, int64_t payload) {
    if (!token) return fx_alloc(tag, refs, payload);
    fx_header *h = token;
    h->rc = 1;
    h->tag = (uint16_t)tag; /* the block keeps its size */
    h->refs = refs;
    return h;
}

void fx_dup(fx_header *h) {
    if (!h) return; /* the zero result of an aborted call */
    check_filled(h);
    check_live(h);
    if (h->rc > 0) {
        STAT(n_dup++); /* a static or frame cell's count does not change: no count operation */
        h->rc++;
    }
}

/* `clone` of a cell (spec/memory_management.md Rule MM5.5.a): the cell itself, consumed and
   returned. The compiler counts the call as a use that keeps its argument, so it never places the
   receiver on the data stack and the receiver is a heap or static cell, which the result shares.
   FX_CHECK_FRAME (test builds) stops on a frame cell. */
void *fx_clone(void *p) {
#ifdef FX_CHECK_FRAME
    if (on_frame_stack(p)) fx_die("internal error: clone of a frame cell", 103);
#endif
    return p;
}

/* Count one reference to `h` (not NULL) gone: whether it was the last. A static or frame cell's
   negative count is left alone, so it is never the last. */
static inline bool release(fx_header *h) {
    check_live(h);
    if (h->rc < 0) return false; /* static or frame: no count operation */
    STAT(n_drop++);
    return --h->rc == 0;
}

/* Cells whose count reached zero, waiting for free_cell, linked through their dead count words.
   Empty whenever free_cell returns, and free_cell never re-enters, so it can be static (saves a
   register across `block_free`). */
static fx_header *pending;

/* Release the children of the dead cell `h` but the one in its highest marked slot, which it
   returns (NULL if it has none): each other child whose count reaches zero waits on `pending`. */
static inline fx_header *release_children_but_last(fx_header *h) {
    uint32_t refs = h->refs;
    if (!refs) return NULL;
    uint32_t hi = 31 - (uint32_t)__builtin_clz(refs);
    fx_header *last = slot_at(h, hi);
    for (refs &= ~(1u << hi); refs; refs &= refs - 1) {
        fx_header *c = slot_at(h, __builtin_ctz(refs));
        if (!c || !release(c)) continue;
        c->rc = (int64_t)(intptr_t)pending;
        pending = c;
    }
    return last;
}

/* Free a cell whose count reached zero, and its children, in constant native stack (Rule PR7.3).
   Continues on the highest marked slot, so a list is freed in a loop; other dead children wait on
   `pending`. Out of line: inlined into fx_drop it cost 6-8%
   (docs/baselines/runtime-2026-11-20-phase-4.1.md). */
static __attribute__((noinline)) void free_cell(fx_header *h) {
    for (;;) {
        fx_header *last = release_children_but_last(h);
        block_free(h);
        STAT(n_free++);
        if (last && release(last)) {
            h = last;
            continue;
        }
        if (!pending) return;
        h = pending;
        pending = (fx_header *)(intptr_t)h->rc;
    }
}

void fx_drop(fx_header *h) {
    if (h && release(h)) free_cell(h);
}

/* ---- arithmetic effects at `main` (spec/effects.md Rule E3.6.j) ----

   A failed check of an integer operation calls `fx_panic_arith` with its kind (0 `Overflow`, 1
   `DivideByZero`) and its position, a string constant `file:line:column`; a table entry, which has
   no position of its own, passes the one its caller gave it as a hidden argument (Rule CM4.6). Where
   code that `main` reaches installs a handler, the check calls `fx_abort_arith` instead, which
   aborts like `fx_abort`; an abort that reaches the end of `main` ends the program the same way. */

__attribute__((noreturn, cold)) void fx_panic_arith(int32_t kind, fx_string *at) {
    fflush(stdout);
    fprintf(stderr, "fixed: panic: %s at %s\n", kind ? "integer division by zero" : "arithmetic overflow", at->bytes);
    exit(101);
}

/* ---- the data stack (spec/memory_management.md Rules MM6.1, MM6.2) ----

   The `Frame` cells of a function activation are bumped above the mark it takes on entry and are
   freed together when it resets the stack to that mark on exit. A list of chunks, the first 4 KiB
   and each new one twice the last; a mark is the top pointer, whose chunk a reset finds by walking
   back. Chunks above the top are kept for reuse. ponytail: chunks are not aligned to their size (Rule MM6.1) because
   nothing masks a pointer to find its chunk yet; align them when a region descriptor is needed.

   A frame cell from `fx_frame_alloc` has the header of every cell, its count word holding Rule
   PR3.1's immortal sentinel, as a static cell's does, so `fx_dup`, `fx_drop`, `fx_reuse` and the
   drop of a parent leave it alone, and code that does not know a value's class cannot free or count
   it. Only `fx_reuse_excl` must never see one: the compiler takes no reuse token from a frame
   value, and FX_CHECK_EXCL stops on one. A cell from `fx_frame_alloc_bare` has the descriptor and
   no count word (Rule MM3.1): 8 bytes, then the payload. The compiler asks for one only where
   every use of the cell is code compiled for that layout, which counts nothing.

   FX_CHECK_FRAME (test builds): every frame cell has a check word in front of it (FRAME_DEAD
   above), which the program never sees. A reset does not rewind; it counts the cells it releases
   and poisons them (check word below FRAME_DEAD, the cell 0xA5), so a frame cell reached after its
   scope ended reads poison. A count operation on a released cell, or on any cell without a count
   word, stops the program. The first check word of each poisoned run holds the run's length, so a
   later reset over it steps across it at once: a loop that resets to one mark at every step walks
   each cell once. */

typedef struct fx_chunk {
    struct fx_chunk *prev, *next;
    char *limit, *used; /* end of the chunk; where allocation stopped when it moved to the next */
    char data[];
} fx_chunk;

char *fx_frame_top;
static char *frame_limit;
static fx_chunk *frame_chunk;

/* A new chunk of at least `n` bytes, linked in after the current one: twice the current one's size,
   or 4 KiB for the first, doubled until `n` fits. */
static fx_chunk *chunk_new(size_t n) {
    size_t size = frame_chunk ? 2 * (size_t)(frame_chunk->limit - frame_chunk->data) : 4096;
    while (size < n) size *= 2;
    fx_chunk *c = malloc(sizeof *c + size);
    if (!c) fx_die("out of memory", 102);
    c->prev = frame_chunk;
    c->next = NULL;
    c->limit = c->data + size;
    if (frame_chunk) frame_chunk->next = c;
    return c;
}

/* Continue in the next chunk, one that holds at least `n` bytes: the one kept after the current
   chunk if it is large enough, else a new one in place of those kept. Out of line: the slow path of
   frame_bump. */
static __attribute__((noinline, cold)) void frame_next(size_t n) {
    fx_chunk *c = frame_chunk ? frame_chunk->next : NULL;
    if (!c || (size_t)(c->limit - c->data) < n) {
        while (c) {
            fx_chunk *up = c->next;
            free(c);
            c = up;
        }
        c = chunk_new(n);
    }
    if (frame_chunk) frame_chunk->used = fx_frame_top;
    frame_chunk = c;
    fx_frame_top = c->data;
    frame_limit = c->limit;
}

#ifdef FX_CHECK_FRAME
#define CHECK_WORD 8
#else
#define CHECK_WORD 0
#endif

/* A cell of `n` bytes, rounded up to 8, on the data stack, after the check word of a checked build,
   which holds `check` minus the size taken. */
static char *frame_bump(size_t n, int64_t check) {
    n = (n + 7) & ~(size_t)7;
    size_t taken = CHECK_WORD + n;
    if ((size_t)(frame_limit - fx_frame_top) < taken) frame_next(taken);
    char *p = fx_frame_top + CHECK_WORD;
#ifdef FX_CHECK_FRAME
    *(int64_t *)fx_frame_top = check - (int64_t)taken;
#else
    (void)check;
#endif
    fx_frame_top += taken;
    STAT(n_frame_alloc++);
    STAT(n_frame_bytes += n);
    return p;
}

void *fx_frame_alloc(uint32_t tag, uint32_t refs, int64_t payload) {
    fx_header *h = (fx_header *)frame_bump(sizeof(fx_header) + (size_t)payload, 0);
    h->rc = -1;
    h->tag = (uint16_t)tag;
    h->words = 0; /* not a block: frame cells are never freed */
    h->refs = refs;
    return h;
}

/* A frame cell without a count word: its descriptor (`tag`, size 0, `refs`), then the payload. */
void *fx_frame_alloc_bare(uint32_t tag, uint32_t refs, int64_t payload) {
    uint16_t *d = (uint16_t *)frame_bump(8 + (size_t)payload, FRAME_BARE);
    d[0] = (uint16_t)tag;
    d[1] = 0;
    *(uint32_t *)(d + 2) = refs;
    return d;
}

static bool in_chunk(const fx_chunk *c, const char *p) {
    return (uintptr_t)p >= (uintptr_t)c->data && (uintptr_t)p <= (uintptr_t)c->limit;
}

#ifdef FX_CHECK_FRAME
/* A checked build never rewinds, so every chunk holding a cell is the current one or before it. */
static bool on_frame_stack(const void *p) {
    for (const fx_chunk *c = frame_chunk; c; c = c->prev)
        if (in_chunk(c, p)) return true;
    return false;
}

/* Poison the live cells from `from` to `end`, and make the whole range one dead run. */
static void frame_poison(char *from, char *end) {
    for (char *p = from; p < end;) {
        int64_t *check = (int64_t *)p;
        if (*check >= 0) fx_die("internal error: a cell on the data stack without a check word", 103);
        bool dead = *check <= FRAME_DEAD && *check > FRAME_BARE;
        int64_t base = dead ? FRAME_DEAD : *check <= FRAME_BARE ? FRAME_BARE : 0;
        int64_t size = base - *check;
        if (!dead) {
            STAT(n_frame_free++);
            memset(check + 1, 0xA5, (size_t)size - CHECK_WORD);
            *check = FRAME_DEAD - size;
        }
        p += size;
    }
    if (from < end) *(int64_t *)from = FRAME_DEAD - (end - from);
}

/* The end of what is allocated in chunk `c`: the top in the current chunk. */
static char *chunk_end(const fx_chunk *c) { return c == frame_chunk ? fx_frame_top : c->used; }
#endif

void fx_frame_reset(char *mark) {
#ifdef FX_CHECK_FRAME
    fx_chunk *c = frame_chunk;
    while (c && !in_chunk(c, mark)) c = c->prev;
    bool above_top = c == frame_chunk && mark > fx_frame_top;
    if (!c || above_top) fx_die("internal error: a mark not on the data stack", 103);
    frame_poison(mark, chunk_end(c));
    for (c = c->next; c; c = c->next) frame_poison(c->data, chunk_end(c));
#else
    while (!in_chunk(frame_chunk, mark)) frame_chunk = frame_chunk->prev;
    fx_frame_top = mark;
    frame_limit = frame_chunk->limit;
#endif
}

/* ---- value witnesses (spec/compilation_model.md Rule CM4.1, spec/memory_management.md Rule MM7.3) ----

   A value witness record describes how to handle a 64-bit slot of a type the code cannot see.
   Fields are only ever appended, so emitted code reads each by its position, never by a byte
   offset: `kind` (1 when the slot holds a counted reference, so that it is the slot's
   reference-map bit), then the code pointers `dup`, `drop` and `copy`, which are pointer-width,
   and `width` (the rest width of Rule CM3.6: 1, 2, 4 or 8 bytes). Emitted code names the record as
   the type `{i64, ptr, ptr, ptr, i64}`, which the target lays out as C lays out this struct, so
   the record has the same shape on every target. `reuse_test`, `evacuate` and `size` have no
   consumer before region lowering and are not here yet. Every reference is on the heap, so the
   family is fixed (Rule CM4.1): `imm1`, `imm2`, `imm4` and `imm8` for an immediate of that width,
   and `ref` for a heap reference. Code never builds a witness: it picks one (`fx_w_fit`). */

typedef struct fx_witness {
    int64_t kind;
    void (*dup)(int64_t);
    void (*drop)(int64_t);
    int64_t (*copy)(int64_t);
    int64_t width;
} fx_witness;

/* An immediate's `dup` and `drop`: emitted code tests `kind` first and does not call it; were it
   called, the counter would show it. */
static void imm_keep(int64_t v) {
    (void)v;
    STAT(n_wop++);
}
static int64_t imm_copy(int64_t v) { return v; }
static void ref_dup(int64_t v) {
    STAT(n_wop++);
    fx_dup((fx_header *)(intptr_t)v);
}
static void ref_drop(int64_t v) {
    STAT(n_wop++);
    fx_drop((fx_header *)(intptr_t)v);
}

/* A cell's header gives neither its size nor its field types, so one witness for every reference
   type cannot copy one. Copying needs a witness per type, whose `copy` is that type's copy
   function; nothing asks for a copy of a value of parameter type yet
   (docs/plans/phase-4.1-baseline-specialiser.md, 4.1.M5). */
static int64_t ref_copy(int64_t v) {
    (void)v;
    fx_die("internal error: no copy of a reference of unknown type", 103);
    return 0;
}

const fx_witness fx_w_imm1 = {0, imm_keep, imm_keep, imm_copy, 1};
const fx_witness fx_w_imm2 = {0, imm_keep, imm_keep, imm_copy, 2};
const fx_witness fx_w_imm4 = {0, imm_keep, imm_keep, imm_copy, 4};
const fx_witness fx_w_imm8 = {0, imm_keep, imm_keep, imm_copy, 8};
const fx_witness fx_w_ref = {1, ref_dup, ref_drop, ref_copy, 8};

/* ---- width witnesses and accessors (spec/compilation_model.md Rules CM3.5, CM3.7) ----

   Baseline code that holds an instance of a parameterised type whose layout its arguments decide
   (`Maybe of A`) computes the instance's witness from the witnesses of its fields' types, and
   reads and builds it through these. All are small and pure, and inlined where the runtime is
   linked as bitcode. Sizes and offsets are in bytes. A field read (`fx_open_get`) is emitted inline
   by the compiler, which knows where a cell's payload starts. */

/* The bytes a value of `w`'s type takes inside an immediate: its width, or 9 for a reference, which
   no immediate holds, so that any sum that includes one exceeds 8. */
int64_t fx_w_size(const fx_witness *w) { return w->kind ? 9 : w->width; }

int64_t fx_max(int64_t a, int64_t b) { return a > b ? a : b; }

/* The witness of an instance of `size` bytes (tag included, Rule CM3.5): the immediate of the
   least width that holds it, or `ref` above 8 bytes. A type with no field has size 0 and width 1. */
const fx_witness *fx_w_fit(int64_t size) {
    return size <= 1 ? &fx_w_imm1 : size <= 2 ? &fx_w_imm2 : size <= 4 ? &fx_w_imm4 : size <= 8 ? &fx_w_imm8 : &fx_w_ref;
}

static uint64_t width_mask(int64_t width) { return width >= 8 ? ~(uint64_t)0 : ((uint64_t)1 << (8 * width)) - 1; }

/* The reuse token of the slot `v` of a value whose layout its witness `w` decides
   (spec/compilation_model.md Rule CM3.7): taken only where `w` says the slot holds a cell; an
   immediate has no cell, so its token is null and the constructor allocates (an immediate needs
   no drop either). */

void *fx_reuse_open(int64_t v, const fx_witness *w) { return w->kind ? fx_reuse((fx_header *)(intptr_t)v) : NULL; }

void *fx_reuse_excl_open(int64_t v, const fx_witness *w) {
    return w->kind ? fx_reuse_excl((fx_header *)(intptr_t)v) : NULL;
}

/* `bits` with the slot `v` stored at byte `at`, narrowed to `width` bytes (Rule CM3.6). */
int64_t fx_imm_put(int64_t bits, int64_t v, int64_t at, int64_t width) {
    return (int64_t)((uint64_t)bits | (((uint64_t)v & width_mask(width)) << (8 * at)));
}

/* ---- capability tables built at run time (spec/compilation_model.md Rule CM4.2) ---- */

/* The table of a capability at a type whose arguments are known only at run time (a type that
   grows under polymorphic recursion, `Pair of (T, T)` in a function generic in `T`): the `entries`
   code pointer pairs of the static `layout`, then the `n` witnesses and tables of its arguments,
   which the entries read. Rule CM4.2 builds such a record on the stack of the frame that forms it;
   here it is interned on the heap instead, because a closure that captures it may outlive that
   frame, and a record on the stack of a self call that is a loop would grow the stack. Equal
   contents give the same table, so each type a run reaches has one table, kept until exit: as many
   as the static tables an enumeration at compile time would need, which cannot be done for a type
   that grows. The compiler keeps `n` at most 64 (`Tables.maxCaptures`). ponytail: an open-
   addressing table with linear probing that doubles at half full, never freed; free tables with
   the frames that form them if a run reaches too many types. */
typedef struct fx_table_key {
    const void *layout;
    int64_t entries, n;
    void **table;
} fx_table_key;

static fx_table_key *tables;
static size_t tables_cap, tables_len;

static size_t table_hash(const void *layout, int64_t n, void *const *args) {
    size_t h = (size_t)(uintptr_t)layout * 0x9E3779B97F4A7C15u;
    for (int64_t i = 0; i < n; i++) h = (h ^ (size_t)(uintptr_t)args[i]) * 0x100000001B3u;
    return h;
}

/* The witnesses and tables a record holds, after its entries. */
static void *const *table_args(const fx_table_key *k) { return k->table + 2 * k->entries; }

static bool table_is(const fx_table_key *k, const void *layout, int64_t n, void *const *args) {
    return k->layout == layout && k->n == n && memcmp(table_args(k), args, (size_t)n * sizeof(void *)) == 0;
}

/* The slot of the record of `layout` and `args` in `tables`: the one that holds it, else the empty
   one where it goes. */
static size_t table_slot(const void *layout, int64_t n, void *const *args) {
    size_t i = table_hash(layout, n, args) & (tables_cap - 1);
    while (tables[i].layout && !table_is(&tables[i], layout, n, args)) i = (i + 1) & (tables_cap - 1);
    return i;
}

/* Double `tables` (64 slots the first time) and place each record again. */
static void tables_grow(void) {
    fx_table_key *old = tables;
    size_t old_cap = tables_cap;
    tables_cap = old_cap ? 2 * old_cap : 64;
    tables = calloc(tables_cap, sizeof *tables);
    if (!tables) fx_die("out of memory", 102);
    for (size_t i = 0; i < old_cap; i++)
        if (old[i].layout) tables[table_slot(old[i].layout, old[i].n, table_args(&old[i]))] = old[i];
    free(old);
}

void *fx_table(const void *layout, int64_t entries, int64_t n, ...) {
    void *args[64];
    if (n > 64) fx_die("internal error: a table built at run time with more than 64 arguments", 103);
    va_list ap;
    va_start(ap, n);
    for (int64_t i = 0; i < n; i++) args[i] = va_arg(ap, void *);
    va_end(ap);
    if (2 * (tables_len + 1) > tables_cap) tables_grow();
    size_t i = table_slot(layout, n, args);
    if (tables[i].layout) return tables[i].table;
    void **t = malloc((size_t)(2 * entries + n) * sizeof(void *));
    if (!t) fx_die("out of memory", 102);
    memcpy(t, layout, (size_t)(2 * entries) * sizeof(void *));
    memcpy(t + 2 * entries, args, (size_t)n * sizeof(void *));
    tables[i] = (fx_table_key){layout, entries, n, t};
    tables_len++;
    return t;
}

/* ---- checked abort for abortive effect operations (slice §4.6) ---- */

static bool aborting;
static int64_t abort_effect;
static void *abort_payload;

void fx_abort(int64_t effect, void *payload) {
    aborting = true;
    abort_effect = effect;
    abort_payload = payload;
}

bool fx_aborting(void) { return aborting; }

static int32_t abort_kind;
static fx_string *abort_at;

void fx_abort_arith(int64_t effect, int32_t kind, fx_string *at) {
    fx_abort(effect, NULL);
    abort_kind = kind;
    abort_at = at; /* the position now: unwinding may run other checks */
}

/* True, and the abort cleared, if the program is aborting with `effect`. */
bool fx_abort_catch(int64_t effect) {
    if (!aborting || abort_effect != effect) return false;
    aborting = false;
    return true;
}

/* The caught payload; ownership passes to the handler clause. */
void *fx_abort_payload(void) {
    void *p = abort_payload;
    abort_payload = NULL;
    return p;
}

/* ---- strings ---- */

static fx_string *str_new(int64_t len) {
    fx_string *s = fx_alloc(0, 0, sizeof(int64_t) + (size_t)len + 1);
    s->len = len;
    s->bytes[len] = 0;
    return s;
}

static fx_string *str_of(const char *c, int64_t len) {
    fx_string *s = str_new(len);
    memcpy(s->bytes, c, (size_t)len);
    return s;
}

fx_string *fx_str_concat(fx_string *a, fx_string *b) {
    fx_string *s = str_new(a->len + b->len);
    memcpy(s->bytes, a->bytes, (size_t)a->len);
    memcpy(s->bytes + a->len, b->bytes, (size_t)b->len);
    fx_drop(&a->h);
    fx_drop(&b->h);
    return s;
}

bool fx_str_eq(fx_string *a, fx_string *b) {
    bool eq = a->len == b->len && memcmp(a->bytes, b->bytes, (size_t)a->len) == 0;
    fx_drop(&a->h);
    fx_drop(&b->h);
    return eq;
}

/* The order of two strings: negative, zero or positive as `a` is before, equal to or after `b`,
 * comparing bytes as unsigned values and a prefix before the longer string. */
int32_t fx_str_cmp(fx_string *a, fx_string *b) {
    int64_t n = a->len < b->len ? a->len : b->len;
    int c = n > 0 ? memcmp(a->bytes, b->bytes, (size_t)n) : 0;
    int32_t order = c != 0 ? (c < 0 ? -1 : 1) : (a->len < b->len ? -1 : a->len > b->len ? 1 : 0);
    fx_drop(&a->h);
    fx_drop(&b->h);
    return order;
}

/* ---- console (Rule E5.4 runtime effects) ---- */

void fx_print_line(fx_string *s) {
    fwrite(s->bytes, 1, (size_t)s->len, stdout);
    fputc('\n', stdout);
    fx_drop(&s->h);
}

static bool is_line_end(char c) { return c == '\n' || c == '\r'; }

fx_string *fx_read_line(void) {
    char *line = NULL;
    size_t cap = 0;
    ssize_t n = getline(&line, &cap, stdin);
    if (n < 0) n = 0;
    while (n > 0 && is_line_end(line[n - 1])) n--;
    fx_string *s = str_of(line ? line : "", n);
    free(line);
    return s;
}

/* ---- parsing (Parseable, spec/stdlib.md Rule S4.9.b) and trim ---- */

/* How the last fx_parse_int, fx_parse_f64 or fx_parse_f32 ended, read by fx_parse_ok and
   fx_parse_out_of_range right after it (spec/stdlib.md Rule S4.9.e). */
static enum { PARSE_OK, PARSE_INVALID, PARSE_OUT_OF_RANGE } parse_status;

/* The end of the decimal digits at `p`, at least one, or NULL. */
static const char *digits(const char *p, const char *end) {
    const char *q = p;
    while (q < end && (unsigned char)(*q - '0') <= 9) q++;
    return q > p ? q : NULL;
}

/* The value of the decimal digits `d[0..n)`: PARSE_INVALID unless they are one digit or more,
   PARSE_OUT_OF_RANGE above `limit`. */
static int decimal(const char *d, int64_t n, uint64_t limit, uint64_t *out) {
    if (digits(d, d + n) != d + n) return PARSE_INVALID;
    uint64_t v = 0;
    for (int64_t i = 0; i < n; i++) {
        unsigned digit = (unsigned char)d[i] - '0';
        if (v > (limit - digit) / 10) return PARSE_OUT_OF_RANGE;
        v = v * 10 + digit;
    }
    *out = v;
    return PARSE_OK;
}

/* An integer of `bits` bits, `sign`ed or not, from its decimal text (spec/stdlib.md Rule S4.9.b):
   digits only, the whole string, leading zeros accepted, one leading `-` for a signed type, and a
   value in the type's range. The value as 64 bits, or 0 where it fails. */
int64_t fx_parse_int(fx_string *s, int32_t bits, int32_t sign) {
    bool neg = sign && s->len > 0 && s->bytes[0] == '-';
    uint64_t top = bits == 64 ? UINT64_MAX : (UINT64_C(1) << bits) - 1;
    uint64_t limit = sign ? (top >> 1) + neg : top;
    uint64_t v = 0;
    parse_status = decimal(s->bytes + neg, s->len - neg, limit, &v);
    fx_drop(&s->h);
    if (parse_status != PARSE_OK) return 0;
    return neg ? (int64_t)(0 - v) : (int64_t)v;
}

/* Whether `p`, which may be NULL, is before `end` at one of the bytes `cs`. */
static bool next_is(const char *p, const char *end, const char *cs) {
    if (p == NULL || p == end) return false;
    return memchr(cs, *p, strlen(cs)) != NULL;
}

/* The same, after an optional `-`. */
static const char *signed_digits(const char *p, const char *end) { return digits(p + next_is(p, end, "-"), end); }

/* Whether `s` is `-?digits[.digits][(e|E)-?digits]`, the whole string (spec/stdlib.md Rule S4.9.c). */
static bool float_text(fx_string *s) {
    const char *end = s->bytes + s->len;
    const char *p = signed_digits(s->bytes, end);
    if (next_is(p, end, ".")) p = digits(p + 1, end);
    if (next_is(p, end, "eE")) p = signed_digits(p + 1, end);
    return p == end;
}

/* `f64.parse` and `f32.parse`: the text checked against the grammar first, so `strtod` and `strtof`
   see only digits, `-`, `.` and `e` (no hexadecimal, `inf`, `nan` or white space) and stop at the
   string's terminating 0. The runtime never calls `setlocale`, so the C locale holds and `.` is the
   decimal point. Both round correctly to nearest, `strtof` straight to `float`, so an `f32` is
   rounded once. A value beyond the largest finite one comes back infinite and fails; a smaller one
   than the least normal rounds to the nearest subnormal or to zero, as IEEE 754 underflow does. */
double fx_parse_f64(fx_string *s) {
    bool valid = float_text(s);
    double v = valid ? strtod(s->bytes, NULL) : 0;
    parse_status = !valid ? PARSE_INVALID : isinf(v) ? PARSE_OUT_OF_RANGE : PARSE_OK;
    fx_drop(&s->h);
    return parse_status == PARSE_OK ? v : 0;
}

float fx_parse_f32(fx_string *s) {
    bool valid = float_text(s);
    float v = valid ? strtof(s->bytes, NULL) : 0;
    parse_status = !valid ? PARSE_INVALID : isinf(v) ? PARSE_OUT_OF_RANGE : PARSE_OK;
    fx_drop(&s->h);
    return parse_status == PARSE_OK ? v : 0;
}

static bool ascii_space(char c) { return c != 0 && strchr(" \t\n\v\f\r", c) != NULL; }

/* The UTF-8 of the code points with the Unicode property White_Space beyond ASCII: U+0085, U+00A0,
   U+1680, U+2000..U+200A, U+2028, U+2029, U+202F, U+205F, U+3000. */
static const char *const wide_spaces[] = {
    "\xC2\x85",     "\xC2\xA0",     "\xE1\x9A\x80", "\xE2\x80\x80", "\xE2\x80\x81", "\xE2\x80\x82", "\xE2\x80\x83",
    "\xE2\x80\x84", "\xE2\x80\x85", "\xE2\x80\x86", "\xE2\x80\x87", "\xE2\x80\x88", "\xE2\x80\x89", "\xE2\x80\x8A",
    "\xE2\x80\xA8", "\xE2\x80\xA9", "\xE2\x80\xAF", "\xE2\x81\x9F", "\xE3\x80\x80"};

/* The length of the white space code point that `p[0..n)` starts with, or ends with if `back`, or
   0. The encodings are matched byte for byte, none is a prefix or a suffix of another, and none
   matches where a byte is not valid UTF-8, so such a byte is no white space and trimming stops. */
static int64_t edge_space(const char *p, int64_t n, bool back) {
    if (n > 0 && ascii_space(back ? p[n - 1] : *p)) return 1;
    for (size_t i = 0; i < sizeof wide_spaces / sizeof *wide_spaces; i++) {
        int64_t w = (int64_t)strlen(wide_spaces[i]);
        if (w <= n && memcmp(back ? p + n - w : p, wide_spaces[i], (size_t)w) == 0) return w;
    }
    return 0;
}

/* `s[lo..hi)`: `s` itself where that is all of it, so text with nothing to trim is not copied. */
static fx_string *str_slice(fx_string *s, int64_t lo, int64_t hi) {
    if (lo == 0 && hi == s->len) return s;
    fx_string *t = str_of(s->bytes + lo, hi - lo);
    fx_drop(&s->h);
    return t;
}

/* `s` without its leading and trailing Unicode white space (spec/stdlib.md Rule S3.7.b). */
fx_string *fx_str_trim(fx_string *s) {
    int64_t lo = 0, hi = s->len, k;
    while ((k = edge_space(s->bytes + lo, hi - lo, false)) > 0) lo += k;
    while ((k = edge_space(s->bytes + lo, hi - lo, true)) > 0) hi -= k;
    return str_slice(s, lo, hi);
}

/* `s` without its leading and trailing ASCII white space (space, tab, line feed, vertical tab, form
   feed, carriage return), a byte scan; the result is valid UTF-8 as `s` is. */
fx_string *fx_str_trim_ascii(fx_string *s) {
    int64_t lo = 0, hi = s->len;
    while (lo < hi && ascii_space(s->bytes[lo])) lo++;
    while (hi > lo && ascii_space(s->bytes[hi - 1])) hi--;
    return str_slice(s, lo, hi);
}

bool fx_parse_ok(void) { return parse_status == PARSE_OK; }

bool fx_parse_out_of_range(void) { return parse_status == PARSE_OUT_OF_RANGE; }

/* ---- decimals (cap Decimal on data BigDecimal, spec/stdlib.md §4.15) ----

   A decimal is ±(its digits read as an integer) × 10^exp, its digits ASCII, without a leading or a
   trailing zero; no digits is zero, which has no sign. The backend moves a BigDecimal through the
   register `dec`: out of one with fx_dec_load_int, fx_dec_load_split, or fx_dec_load_large and
   fx_dec_push, then fx_dec_show; into one with fx_dec_parse, then fx_dec_kind and the readers.
   The other members read the canonical text that fx_dec_show writes. */
typedef struct {
    bool neg;
    char *d;
    int64_t n, cap, exp;
} fx_decimal;

static fx_decimal dec, dec_other;

/* The magnitude of the register's value where fx_dec_kind found it an integer (kind 0) or of its
   coefficient (kind 1). */
static uint64_t dec_magnitude;

static void dec_reserve(fx_decimal *x, int64_t n) {
    if (n <= x->cap) return;
    x->cap = n < 32 ? 32 : 2 * n;
    x->d = realloc(x->d, (size_t)x->cap);
    if (!x->d) fx_die("out of memory", 102);
}

/* The end of ECMA-404's integer part at `q` (`0`, or a digit 1-9 and digits), or NULL. */
static const char *integer_part(const char *q, const char *end) {
    if (next_is(q, end, "0")) return q + 1;
    return next_is(q, end, "123456789") ? digits(q, end) : NULL;
}

/* The end of the exponent at `q` (`e` or `E`, `+` or `-`, digits), `q` where there is none, or
   NULL; its magnitude in `m`, saturated, never expanded, and its sign in `neg`. */
static const char *exponent_part(const char *q, const char *end, uint64_t *m, bool *neg) {
    if (!next_is(q, end, "eE")) return q;
    q++;
    *neg = next_is(q, end, "-");
    q += next_is(q, end, "+-");
    const char *e = digits(q, end);
    for (const char *c = q; e != NULL && c < e; c++) *m = *m > (UINT64_MAX - 9) / 10 ? UINT64_MAX : *m * 10 + (uint64_t)(*c - '0');
    return e;
}

/* `x` holds the digits of `[p, q)`, without leading zeros. */
static void append_digits(fx_decimal *x, const char *p, const char *q) {
    for (; p < q; p++) {
        if (x->n == 0 && *p == '0') continue;
        x->d[x->n++] = *p;
    }
}

/* `x`'s digits without trailing zeros, each one taken off raising `*exp`. */
static void drop_trailing(fx_decimal *x, int64_t *exp) {
    while (x->n > 0 && x->d[x->n - 1] == '0') {
        x->n--;
        (*exp)++;
    }
}

/* `x`'s exponent: `base` plus or minus (`neg`) the written exponent `m`; PARSE_OUT_OF_RANGE, the
   exponent at its limit, where that leaves int64. */
static int scale(fx_decimal *x, int64_t base, uint64_t m, bool neg) {
    bool over = neg ? __builtin_sub_overflow(base, m, &x->exp) : __builtin_add_overflow(base, m, &x->exp);
    if (over) x->exp = neg ? INT64_MIN : INT64_MAX;
    return over ? PARSE_OUT_OF_RANGE : PARSE_OK;
}

/* Read the ECMA-404 number `p[0..len)` into `x`, normalised: PARSE_INVALID outside the grammar
   (`-`?, the integer part, `.` and digits?, the exponent?), PARSE_OUT_OF_RANGE where the exponent
   of the last digit leaves int64. The exponent's digits are never expanded, so `1e999999999999`
   allocates nothing by its exponent. Zero is zero whatever its exponent. */
static int dec_read(const char *p, int64_t len, fx_decimal *x) {
    const char *end = p + len;
    bool neg = next_is(p, end, "-"), eneg = false;
    const char *ip = p + neg, *iend = integer_part(ip, end);
    const char *fp = iend, *fend = iend;
    if (next_is(iend, end, ".")) fend = digits(fp = iend + 1, end);
    uint64_t m = 0;
    const char *q = fend == NULL ? NULL : exponent_part(fend, end, &m, &eneg);
    if (q != end) return PARSE_INVALID;
    int64_t base = -(fend - fp);
    dec_reserve(x, (iend - ip) + (fend - fp));
    x->n = 0;
    append_digits(x, ip, iend);
    append_digits(x, fp, fend);
    drop_trailing(x, &base);
    x->neg = neg && x->n > 0;
    x->exp = 0;
    if (x->n == 0) return PARSE_OK;
    return scale(x, base, m, eneg);
}

/* `*v` times ten plus `digit`, where that is at most `limit`. */
static bool push_digit(uint64_t *v, uint64_t digit, uint64_t limit) {
    if (digit > limit) return false;
    if (*v > (limit - digit) / 10) return false;
    *v = *v * 10 + digit;
    return true;
}

/* The magnitude of `x`'s value where it is an integer of at most `limit`. */
static bool dec_integer(const fx_decimal *x, uint64_t limit, uint64_t *out) {
    if (x->n > 0 && x->exp < 0) return false;
    uint64_t v = 0;
    bool fits = true;
    for (int64_t i = 0; fits && i < x->n; i++) fits = push_digit(&v, (uint64_t)(x->d[i] - '0'), limit);
    for (int64_t k = 0; fits && v > 0 && k < x->exp; k++) fits = push_digit(&v, 0, limit);
    *out = v;
    return fits;
}

/* `x` without leading zeros, and without trailing ones while its exponent can grow: a Large that a
   program builds itself may break the invariant. */
static void dec_trim(fx_decimal *x) {
    int64_t lead = 0;
    while (lead < x->n && x->d[lead] == '0') lead++;
    memmove(x->d, x->d + lead, (size_t)(x->n - lead));
    x->n -= lead;
    int64_t zeros = 0;
    while (zeros < x->n && x->d[x->n - 1 - zeros] == '0') zeros++;
    if (x->exp > 0 && zeros > INT64_MAX - x->exp) zeros = INT64_MAX - x->exp;
    x->n -= zeros;
    x->exp += zeros;
    if (x->n == 0) x->neg = false, x->exp = 0;
}

/* The register holds sign `neg`, magnitude `mag` and exponent `exp`, normalised. */
static void dec_set(bool neg, uint64_t mag, int64_t exp) {
    char buf[24];
    int n = snprintf(buf, sizeof buf, "%" PRIu64, mag);
    dec_reserve(&dec, n);
    memcpy(dec.d, buf, (size_t)n);
    dec.n = n;
    dec.neg = neg;
    dec.exp = exp;
    dec_trim(&dec);
}

static uint64_t magnitude(int64_t v) { return v < 0 ? 0 - (uint64_t)v : (uint64_t)v; }

void fx_dec_load_int(int64_t v) { dec_set(v < 0, magnitude(v), 0); }

void fx_dec_load_split(int64_t c, int32_t e) { dec_set(c < 0, magnitude(c), e); }

void fx_dec_load_large(bool neg, int64_t e) {
    dec.neg = neg;
    dec.n = 0;
    dec.exp = e;
}

/* One digit of a Large, most significant first. A digit above 9, which only a program's own
   construction can make, is pushed as its decimal digits, so the text stays valid. */
void fx_dec_push(uint8_t digit) {
    char buf[4];
    int n = snprintf(buf, sizeof buf, "%u", (unsigned)digit);
    dec_reserve(&dec, dec.n + n);
    memcpy(dec.d + dec.n, buf, (size_t)n);
    dec.n += n;
}

/* `n` bytes of `src`, then `zeros` zeros, at `o`; returns the end. */
static char *put(char *o, const char *src, int64_t n, int64_t zeros) {
    memcpy(o, src, (size_t)n);
    memset(o + n, '0', (size_t)zeros);
    return o + n + zeros;
}

/* The register's first `k` digits without the trailing zeros that dec_trim keeps where the exponent
   is at its largest. */
static int64_t significant(int64_t k) {
    while (k > 1 && dec.d[k - 1] == '0') k--;
    return k;
}

/* The register's text in exponent form: the first digit, a point and the others if any, `e` and
   the exponent of the first digit, which may exceed int64 by up to the digits' count. A program's
   own Large beyond that limit shows its value, which `parse` reads as out of range. */
static fx_string *show_exponent(int64_t k, int64_t e) {
    char tail[32];
    int64_t first;
    if (__builtin_add_overflow(e, k - 1, &first)) snprintf(tail, sizeof tail, "e%" PRIu64, (uint64_t)e + (uint64_t)(k - 1));
    else snprintf(tail, sizeof tail, "e%" PRId64, first);
    int64_t shown = significant(k), tl = (int64_t)strlen(tail), point = shown > 1;
    fx_string *s = str_new(dec.neg + shown + point + tl);
    char *o = put(s->bytes + dec.neg, dec.d, 1, 0);
    o = put(o, ".", point, 0);
    o = put(o, dec.d + 1, shown - 1, 0);
    put(o, tail, tl, 0);
    return s;
}

/* The register's text in plain form with the point after `n` of its `k` digits, `n` <= 21: the
   digits and zeros where k <= n; with a point inside where 0 < n < k; `0.`, -n zeros and the
   digits where n <= 0. */
static fx_string *show_plain(int64_t k, int64_t n) {
    int64_t whole = n >= k ? k : n > 0 ? n : 0, lead = n > 0 ? 0 : 1 - n;
    int64_t len = dec.neg + k + (n > k ? n - k : 0) + (n < k) + lead;
    fx_string *s = str_new(len);
    char *o = put(s->bytes + dec.neg, dec.d, whole, n > k ? n - k : 0);
    o = put(o, "0", n <= 0, 0);
    o = put(o, ".", n < k, lead - 1 > 0 ? lead - 1 : 0);
    put(o, dec.d + whole, k - whole, 0);
    return s;
}

/* The canonical text of the register (spec/stdlib.md §4.15): with k digits and the point after the
   first n of them (n = k + exp), ECMAScript's choice of form, without a `+` in the exponent: plain
   where -6 < n <= 21, else the exponent form. */
fx_string *fx_dec_show(void) {
    dec_trim(&dec);
    if (dec.n == 0) return str_of("0", 1);
    int64_t k = dec.n, e = dec.exp;
    bool plain = e <= 21 - k && e > -k - 6;
    fx_string *s = plain ? show_plain(k, k + e) : show_exponent(k, e);
    if (dec.neg) s->bytes[0] = '-';
    return s;
}

/* Parse `s` into the register (Decimal.parse); fx_parse_ok tells whether it is a number. */
void fx_dec_parse(fx_string *s) {
    parse_status = dec_read(s->bytes, s->len, &dec);
    fx_drop(&s->h);
}

static bool in_int32(int64_t v) { return v >= INT32_MIN && v <= INT32_MAX; }

/* The variant of BigDecimal that holds the register's value: 0 SimpleInt, an integer in int64;
   1 Split, a coefficient in int64 and an exponent in int32; 2 Large. */
int32_t fx_dec_kind(void) {
    uint64_t limit = dec.neg ? (uint64_t)INT64_MAX + 1 : (uint64_t)INT64_MAX;
    if (dec_integer(&dec, limit, &dec_magnitude)) return 0;
    fx_decimal coefficient = dec;
    coefficient.exp = 0;
    if (!in_int32(dec.exp)) return 2;
    return dec_integer(&coefficient, limit, &dec_magnitude) ? 1 : 2;
}

int64_t fx_dec_value(void) { return dec.neg ? (int64_t)(0 - dec_magnitude) : (int64_t)dec_magnitude; }

int64_t fx_dec_exponent(void) { return dec.exp; }

bool fx_dec_negative(void) { return dec.neg; }

int64_t fx_dec_count(void) { return dec.n; }

uint8_t fx_dec_digit(int64_t i) { return (uint8_t)(dec.d[i] - '0'); }

static int sign_of(const fx_decimal *x) { return x->n == 0 ? 0 : x->neg ? -1 : 1; }

static int order_of(int64_t a, int64_t b) { return (a > b) - (a < b); }

/* The order of the magnitudes of two nonzero decimals: the place of the first digit (exp + n),
   then the digits from the first; of two with the same digits so far, the longer is larger. */
static int magnitude_order(const fx_decimal *x, const fx_decimal *y) {
    int64_t d;
    if (__builtin_sub_overflow(x->exp, y->exp, &d)) return order_of(x->exp, y->exp);
    if (d != y->n - x->n) return order_of(d, y->n - x->n);
    int c = memcmp(x->d, y->d, (size_t)(x->n < y->n ? x->n : y->n));
    return c != 0 ? order_of(c, 0) : order_of(x->n, y->n);
}

/* The order of the values of two canonical texts: negative, zero or positive. */
int32_t fx_dec_compare(fx_string *a, fx_string *b) {
    dec_read(a->bytes, a->len, &dec);
    dec_read(b->bytes, b->len, &dec_other);
    fx_drop(&a->h);
    fx_drop(&b->h);
    int sx = sign_of(&dec), sy = sign_of(&dec_other);
    if (sx != sy) return order_of(sx, sy);
    return sx * (sx == 0 ? 0 : magnitude_order(&dec, &dec_other));
}

/* Whether a canonical text is an integer. */
bool fx_dec_is_integer(fx_string *t) {
    dec_read(t->bytes, t->len, &dec);
    fx_drop(&t->h);
    return dec.n == 0 || dec.exp >= 0;
}

/* ---- scalar formatting ---- */

fx_string *fx_show_i64(int64_t v) {
    char buf[32];
    return str_of(buf, snprintf(buf, sizeof buf, "%" PRId64, v));
}

fx_string *fx_show_u64(uint64_t v) {
    char buf[32];
    return str_of(buf, snprintf(buf, sizeof buf, "%" PRIu64, v));
}

fx_string *fx_show_bool(bool v) { return v ? str_of("true", 4) : str_of("false", 5); }

/* The fewest significant digits, up to 17, with which `%e` reads back as `v`; `buf` is left holding
   that form. */
static int shortest_e(double v, char *buf, size_t size) {
    for (int prec = 1;; prec++) {
        snprintf(buf, size, "%.*e", prec - 1, v);
        if (prec == 17 || strtod(buf, NULL) == v) return prec;
    }
}

/* The shortest decimal that reads back as the same double. Plain notation with at least one
 * decimal (`10.0`, `9.58`, `0.3333333333333333`) for exponents -4..15, scientific otherwise
 * (`1e+300`). The format is the slice's (§7.7); spec/stdlib.md does not state it yet. */
fx_string *fx_show_f64(double v) {
    if (isnan(v)) return str_of("NaN", 3);
    if (isinf(v)) return v > 0 ? str_of("inf", 3) : str_of("-inf", 4);
    char buf[40];
    int prec = shortest_e(v, buf, sizeof buf);
    int exp10 = (int)strtol(strchr(buf, 'e') + 1, NULL, 10);
    if (exp10 < -4 || exp10 > 15) return str_of(buf, (int64_t)strlen(buf));
    int decimals = prec - 1 - exp10 < 1 ? 1 : prec - 1 - exp10;
    return str_of(buf, snprintf(buf, sizeof buf, "%.*f", decimals, v));
}

fx_string *fx_show_char(uint32_t c) {
    char b[4];
    int n;
    if (c < 0x80) {
        b[0] = (char)c;
        n = 1;
    } else if (c < 0x800) {
        b[0] = (char)(0xC0 | c >> 6);
        b[1] = (char)(0x80 | (c & 0x3F));
        n = 2;
    } else if (c < 0x10000) {
        b[0] = (char)(0xE0 | c >> 12);
        b[1] = (char)(0x80 | (c >> 6 & 0x3F));
        b[2] = (char)(0x80 | (c & 0x3F));
        n = 3;
    } else {
        b[0] = (char)(0xF0 | c >> 18);
        b[1] = (char)(0x80 | (c >> 12 & 0x3F));
        b[2] = (char)(0x80 | (c >> 6 & 0x3F));
        b[3] = (char)(0x80 | (c & 0x3F));
        n = 4;
    }
    return str_of(b, n);
}

/* ---- entry point and counters ---- */

extern int8_t fx_u_main(void);

int main(void) {
    clock_gettime(CLOCK_MONOTONIC, &t_start);
    frame_next(0);
#if defined(FX_STATS) && !defined(FX_CHECK_FRAME)
    char *bottom = fx_frame_top;
#endif
    fx_u_main();
    if (aborting) fx_panic_arith(abort_kind, abort_at);
    fflush(stdout);
#if defined(FX_STATS) && !defined(FX_CHECK_FRAME)
    /* Unchecked, a reset does not count cells: every one was released if the stack is back at its bottom. */
    if (frame_chunk->prev == NULL && fx_frame_top == bottom) n_frame_free = n_frame_alloc;
#endif
    if (getenv("FIXED_RT_STATS")) {
        struct timespec t_end;
        clock_gettime(CLOCK_MONOTONIC, &t_end);
        int64_t peak = peak_kb();
        int64_t wall_ns = (t_end.tv_sec - t_start.tv_sec) * 1000000000LL + (t_end.tv_nsec - t_start.tv_nsec);
#ifdef FX_STATS
        fprintf(stderr,
                "{\"allocs\":%" PRIu64 ",\"frees\":%" PRIu64 ",\"dups\":%" PRIu64 ",\"drops\":%" PRIu64
                ",\"reuse_excl\":%" PRIu64 ",\"reuse_test_pass\":%" PRIu64 ",\"reuse_test_fail\":%" PRIu64
                ",\"wops\":%" PRIu64 ",\"frame_allocs\":%" PRIu64 ",\"frame_frees\":%" PRIu64
                ",\"frame_bytes\":%" PRIu64 ",\"peak_rss_kb\":%" PRId64 ",\"wall_ns\":%" PRId64 "}\n",
                n_alloc, n_free, n_dup, n_drop, n_reuse_excl, n_test_pass, n_test_fail, n_wop, n_frame_alloc,
                n_frame_free, n_frame_bytes, peak, wall_ns);
#else
        fprintf(stderr,
                "fixed: this binary was built without counters (`fixed ship --stats` builds them in); time and memory only\n"
                "{\"counters\":false,\"peak_rss_kb\":%" PRId64 ",\"wall_ns\":%" PRId64 "}\n",
                peak, wall_ns);
#endif
    }
    return 0;
}
