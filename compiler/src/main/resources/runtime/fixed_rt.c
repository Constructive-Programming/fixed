/* Fixed runtime for the Phase 4.0 backend slice (docs/plans/phase-4.0-backend-slice.md §4.7).
 *
 * Linked by `clang` with the LLVM IR the compiler emits; the compiler itself emits only LLVM IR.
 * `Backend.ship` compiles this file to bitcode and links it into the program's module before
 * optimisation, so the fast paths below (fx_dup, fx_drop, the reuses, fx_alloc, fx_alloc_at, the
 * frame allocations) are inlined where the program calls them; the slow paths stay out of line
 * (free_cell, block_new, frame_next, fx_die).
 * Provides allocation, reference counting, strings, the console, scalar formatting and the
 * counters behind the baseline. Calling convention: a function borrows the boxed values passed to
 * it, but for those `RuntimeCalls.scala` says it owns ("strings" below).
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
#define _GNU_SOURCE /* sched_getaffinity */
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
#ifndef __wasm__
#include <pthread.h>
#include <sched.h>
#include <setjmp.h>
#include <signal.h>
#include <stdatomic.h>
#include <sys/mman.h>
#include <unistd.h>
#endif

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

/* State of one thread. A parallel lane (the end of this file) has its own free lists, data stacks, pending failure
   and counters, so none of the code below is atomic: a lane changes only the counts of cells it made
   (spec/memory_management.md Rules MM17.1, MM17.2). WebAssembly has one thread. */
#ifdef __wasm__
#define LANE
static inline void lane_leave(void) {}
#else
#define LANE _Thread_local
static LANE jmp_buf *lane_exit; /* in a lane: where a failure that ends the program goes instead */
static void forks_leave(void);
static inline void lane_leave(void) {
    if (!lane_exit) return;
    forks_leave();
    longjmp(*lane_exit, 1);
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
static LANE struct {
    uint64_t alloc, free, dup, drop, wop; /* wop: dup and drop calls through a value witness (emitted code makes none for an immediate) */
    /* Reuse sites: taken without a test (exclusive), and `rc == 1` tests passed (reused) or failed (dropped). */
    uint64_t reuse_excl, test_pass, test_fail;
    uint64_t frame_alloc, frame_free, frame_bytes; /* frame cell bytes, check words excluded */
} count;
#else
#define STAT(e) ((void)0)
#endif
static struct timespec t_start;

static __attribute__((noreturn, cold)) void fx_die(const char *msg, int code) {
    lane_leave();
    fflush(stdout);
    fprintf(stderr, "fixed: %s\n", msg);
    exit(code);
}

#ifndef __wasm__
/* ---- native stacks (spec/memory_management.md Rule MM6.5) ----

   The program and each of its lanes run on a stack that is mapped here: 16 MiB, or FIXED_RT_STACK MiB. That is address
   space; the system gives memory for a page when it is first used, but for Linux with `vm.overcommit_memory` 2, which
   counts all of it. A guard lies below each stack, wider than a page so
   that a large frame does not step over it. */
#define STACK_GUARD ((size_t)1 << 20)
#define MAX_LANES 256
static char *guards[MAX_LANES];
static _Atomic int guards_len;

/* A fault in a guard is a stack overflow. Any other is what it was: the handler is gone when the access is repeated. */
static void on_fault(int sig, siginfo_t *at, void *context) {
    static const char msg[] = "fixed: stack overflow (FIXED_RT_STACK=n gives the program n MiB)\n";
    static atomic_flag said = ATOMIC_FLAG_INIT;
    (void)sig, (void)context;
    for (int i = 0; i < guards_len; i++)
        if ((size_t)((char *)at->si_addr - guards[i]) < STACK_GUARD) {
            if (atomic_flag_test_and_set(&said))
                for (;;) pause(); /* another lane is ending the program */
            fflush(stdout);
            if (write(2, msg, sizeof msg - 1)) {}
            _exit(102);
        }
    signal(SIGSEGV, SIG_DFL);
    signal(SIGBUS, SIG_DFL);
}

/* The size of a stack: 0 where the program is to stay on the one the system gave it. */
static size_t stack_size(void) {
    const char *asked = getenv("FIXED_RT_STACK");
    long mib = asked ? atol(asked) : 16;
    return mib > 0 ? (size_t)mib << 20 : 0;
}

/* Run `body(x)` in a thread with a stack of `size` bytes, or of what the system can map. Whether there is one. */
static bool thread_start(pthread_t *t, void *(*body)(void *), void *x, size_t size) {
    char *low;
    while ((low = mmap(NULL, STACK_GUARD + size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0)) == MAP_FAILED)
        if ((size /= 2) < STACK_GUARD) return false;
    mprotect(low, STACK_GUARD, PROT_NONE);
    guards[guards_len] = low;
    guards_len++;
    pthread_attr_t attr;
    pthread_attr_init(&attr);
    pthread_attr_setstack(&attr, low + STACK_GUARD, size);
    bool ok = pthread_create(t, &attr, body, x) == 0;
    pthread_attr_destroy(&attr);
    if (ok) return true;
    guards_len--;
    munmap(low, STACK_GUARD + size);
    return false;
}

/* Every thread starts with this: the handler needs a stack of its own. */
static void thread_begin(void) {
    static LANE char room[1 << 14];
    sigaltstack(&(stack_t){.ss_sp = room, .ss_size = sizeof room}, NULL);
    struct sigaction act = {.sa_sigaction = on_fault, .sa_flags = SA_SIGINFO | SA_ONSTACK};
    sigaction(SIGSEGV, &act, NULL);
    sigaction(SIGBUS, &act, NULL);
}
#endif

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

   Each thread has its own lists and chunk: a lane frees only cells it made. */

#ifdef FX_MALLOC
#define LIST_WORDS 0
#else
#define LIST_WORDS 16
#endif
#define MIN_WORDS 3
#define CHUNK_BYTES ((size_t)256 << 10)
#define FREED (-((int64_t)1 << 60))

static LANE fx_header *free_list[LIST_WORDS + 1];
static LANE char *heap_top, *heap_limit;
static LANE void *heap_chunks; /* each chunk's first word holds the chunk before it: reachable for leak checkers */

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

static LANE bool aborting; /* below, with the rest of a pending failure */

/* Stop where a cell is made while a failure is pending (checked builds). A call that may abort is
   tested right after it, and a cleanup sets the failure aside first, so no code that builds runs
   then. The holes without a marker depend on it (spec/memory_management.md Rule MM7.1): a function
   proved unable to abort is unable to only where it is entered with none pending. */
static inline void check_not_aborting(void) {
#ifdef FX_CHECK_FREE
    if (aborting) fx_die("internal error: a cell made while a failure is pending", 103);
#endif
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
    check_not_aborting();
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
    STAT(count.alloc++);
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

/* Drop the counted references in `h`'s payload, as its reference map lists them, but the fields
   moved out of a cell taken apart (spec/memory_management.md Rule PR6.1.a): `moved` marks the
   payload slots whose references the code read without duplicating them. */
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
        STAT(count.drop++);
        h->rc--;
    }
}

/* Reuse (spec/memory_management.md §11), drop guided: the token is taken where the cell would
   have been dropped. The cell's children are dropped but the moved ones (lowering duplicated the
   others it read, so those return to the count they had), and the empty cell (refs 0) is the
   token: a constructor fills it, or, if none does, it is dropped like any value. */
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
    STAT(count.free++);
}

/* The end of a cell taken apart: freed with its other children where it is uniquely held (a free,
   not a count operation); released where it is shared, and the moved references duplicated. A static or
   frame cell needs neither: it refers only to static and frame cells (spec/memory_management.md Rule
   MM4.2, as built), which have nothing to count. A plain build does not even read those. */
void fx_drop_moved(fx_header *h, uint32_t moved) {
    check_filled(h);
    check_live(h);
    if (h->rc == 1) {
        free_moved(h, moved);
        return;
    }
    if (h->rc > 1) {
        release_shared(h);
        dup_moved(h, moved);
        return;
    }
#ifdef FX_CHECK_FREE
    for (uint32_t refs = moved; refs; refs &= refs - 1) {
        fx_header *c = slot_at(h, __builtin_ctz(refs));
        fx_dup(c); /* stops on a freed cell or an unfilled hole */
        if (c && c->rc > 0) fx_die("internal error: a static or frame cell refers to a counted cell", 103);
    }
#endif
}

/* Code the compiler proved unreachable (a `match`'s excluded arm, a type with no value): test builds stop
   with an internal error where the proof was wrong; a plain build is followed by LLVM `unreachable`. */
void fx_unreachable(void) {
#ifdef FX_CHECK_EXCL
    fx_die("internal error: code marked unreachable was entered", 103);
#endif
}

/* Exclusively owned: no test. FX_CHECK_EXCL (test builds) verifies the claim. */
void *fx_reuse_excl(fx_header *h) {
    check_filled(h);
    check_live(h);
#ifdef FX_CHECK_EXCL
    if (h->rc != 1) fx_die("internal error: reused a cell that is not exclusively owned", 103);
#endif
    STAT(count.reuse_excl++);
    return reclaim_but(h, 0);
}

/* `fx_reuse_excl` of a cell whose `moved` references the code took over. */
void *fx_reuse_excl_moved(fx_header *h, uint32_t moved) {
    check_filled(h);
    check_live(h);
#ifdef FX_CHECK_EXCL
    if (h->rc != 1) fx_die("internal error: reused a cell that is not exclusively owned", 103);
#endif
    STAT(count.reuse_excl++);
    return reclaim_but(h, moved);
}

/* `fx_reuse` of a cell whose `moved` references the code took over: where the test fails, they are
   duplicated before the cell is released. */
void *fx_reuse_moved(fx_header *h, uint32_t moved) {
    check_filled(h);
    check_live(h);
    if (h->rc == 1) {
        STAT(count.test_pass++);
        return reclaim_but(h, moved);
    }
    STAT(count.test_fail++);
    dup_moved(h, moved);
    release_shared(h);
    return NULL;
}

/* Shared: Koka's path. Reuse when the count says no one else holds it; else release our share. */
void *fx_reuse(fx_header *h) {
    check_filled(h);
    check_live(h);
    if (h->rc == 1) {
        STAT(count.test_pass++);
        return reclaim_but(h, 0);
    }
    STAT(count.test_fail++);
    fx_drop(h);
    return NULL;
}

/* A cell for a constructor: the reuse token if there is one, else a fresh allocation. */
void *fx_alloc_at(void *token, uint32_t tag, uint32_t refs, int64_t payload) {
    if (!token) return fx_alloc(tag, refs, payload);
    check_not_aborting();
    fx_header *h = token;
    h->rc = 1;
    h->tag = (uint16_t)tag; /* the block keeps its size */
    h->refs = refs;
    return h;
}

/* The same for a cell whose size only a run knows: that of the token may be too small. */
void *fx_alloc_fit(void *token, uint32_t tag, uint32_t refs, int64_t payload) {
    fx_header *h = token;
    if (h && 8 * (int64_t)h->words < (int64_t)sizeof(fx_header) + payload) {
        block_free(h);
        STAT(count.free++);
        h = NULL;
    }
    return fx_alloc_at(h, tag, refs, payload);
}

void fx_dup(fx_header *h) {
    if (!h) return; /* the zero result of an aborted call */
    check_filled(h);
    check_live(h);
    if (h->rc > 0) {
        STAT(count.dup++); /* a static or frame cell's count does not change: no count operation */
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
    STAT(count.drop++);
    return --h->rc == 0;
}

/* Cells whose count reached zero, waiting for free_cell, linked through their dead count words.
   Empty whenever free_cell returns, and free_cell never re-enters, so it can be static (saves a
   register across `block_free`). */
static LANE fx_header *pending;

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
        STAT(count.free++);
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
   `DivideByZero`, 2 `OutOfBounds` of Rule S4.16.b) and its position, a string constant `file:line:column`; a table entry, which has
   no position of its own, passes the one its caller gave it as a hidden argument (Rule CM4.6). Where
   code that `main` reaches installs a handler, the check calls `fx_abort_arith` instead, which
   aborts like `fx_abort`; an abort that reaches the end of `main` ends the program the same way. */

__attribute__((noreturn, cold)) void fx_panic_arith(int32_t kind, fx_string *at) {
    lane_leave();
    fflush(stdout);
    static const char *const what[] = {"arithmetic overflow", "integer division by zero", "index out of bounds"};
    fprintf(stderr, "fixed: panic: %s at %s\n", what[kind], at->bytes);
    exit(101);
}

__attribute__((noreturn, cold)) void fx_panic_decode(uint64_t offset) {
    lane_leave();
    fflush(stdout);
    fprintf(stderr, "fixed: panic: invalid UTF-8 at byte offset %" PRIu64 "\n", offset);
    exit(101);
}

/** A language panic (`unreachable`, an impossible constructor mapping): `message` is the text after
 *  `fixed: panic: `, a static string. */
__attribute__((noreturn, cold)) void fx_panic_message(fx_string *message) {
    lane_leave();
    fflush(stdout);
    fprintf(stderr, "fixed: panic: %.*s\n", (int)message->len, message->bytes);
    exit(101);
}

/* A formatted panic message (an interpolated `unreachable`): the sink prints the prefix and the
   pieces, then `fx_panic_end` finishes the line and exits with the same status as any panic. */
void fx_panic_begin(void) {
    lane_leave();
    fflush(stdout);
    fputs("fixed: panic: ", stderr);
}

__attribute__((noreturn, cold)) void fx_panic_end(void) {
    fputc('\n', stderr);
    fflush(stderr);
    exit(101);
}

/* ---- the data stacks (spec/memory_management.md Rules MM6.1, MM6.2) ----

   Two areas, `fx_frame_a` and `fx_frame_b`. The `Frame` cells of a function activation are bumped on
   one of them, above the mark it takes on entry, and are freed together when it resets that area to
   the mark, on exit or as soon as it no longer uses them. Where its result goes to one area, its own
   cells go to the other (`fx_frame_own`), so the reset never meets the result. An area is a list of
   chunks, the first 4 KiB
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

/* Where cells are bumped. Emitted code reads `top`, its first field, as the mark. */
typedef struct fx_area {
    char *top, *limit;
    fx_chunk *chunk;
} fx_area;

LANE fx_area fx_frame_a;
LANE fx_area fx_frame_b;

/* The area for the own cells of an activation whose result goes to `dest`, null for the heap. */
fx_area *fx_frame_own(fx_area *dest) { return dest == &fx_frame_a ? &fx_frame_b : &fx_frame_a; }

/* A new chunk of at least `n` bytes, linked in after `prev`: twice its size,
   or 4 KiB for the first, doubled until `n` fits. */
static fx_chunk *chunk_new(fx_chunk *prev, size_t n) {
    size_t size = prev ? 2 * (size_t)(prev->limit - prev->data) : 4096;
    while (size < n) size *= 2;
    fx_chunk *c = malloc(sizeof *c + size);
    if (!c) fx_die("out of memory", 102);
    c->prev = prev;
    c->next = NULL;
    c->limit = c->data + size;
    if (prev) prev->next = c;
    return c;
}

/* Free `c` and the chunks after it. */
static void chunks_free(fx_chunk *c) {
    while (c) {
        fx_chunk *up = c->next;
        free(c);
        c = up;
    }
}

/* Continue in the next chunk, one that holds at least `n` bytes: the one kept after the current
   chunk if it is large enough, else a new one in place of those kept. Out of line: the slow path of
   frame_bump. */
static __attribute__((noinline, cold)) void frame_next(fx_area *a, size_t n) {
    fx_chunk *c = a->chunk ? a->chunk->next : NULL;
    if (!c || (size_t)(c->limit - c->data) < n) {
        chunks_free(c);
        c = chunk_new(a->chunk, n);
    }
    if (a->chunk) a->chunk->used = a->top;
    a->chunk = c;
    a->top = c->data;
    a->limit = c->limit;
}

#ifdef FX_CHECK_FRAME
#define CHECK_WORD 8
#else
#define CHECK_WORD 0
#endif

/* A cell of `n` bytes, rounded up to 8, in the area `a`, after the check word of a checked build,
   which holds `check` minus the size taken. */
static char *frame_bump(fx_area *a, size_t n, int64_t check) {
    check_not_aborting();
    n = (n + 7) & ~(size_t)7;
    size_t taken = CHECK_WORD + n;
    if ((size_t)(a->limit - a->top) < taken) frame_next(a, taken);
    char *p = a->top + CHECK_WORD;
#ifdef FX_CHECK_FRAME
    *(int64_t *)a->top = check - (int64_t)taken;
#else
    (void)check;
#endif
    a->top += taken;
    STAT(count.frame_alloc++);
    STAT(count.frame_bytes += n);
    return p;
}

void *fx_frame_alloc(fx_area *a, uint32_t tag, uint32_t refs, int64_t payload) {
    fx_header *h = (fx_header *)frame_bump(a, sizeof(fx_header) + (size_t)payload, 0);
    h->rc = -1;
    h->tag = (uint16_t)tag;
    h->words = 0; /* not a block: frame cells are never freed */
    h->refs = refs;
    return h;
}

/* A cell of a result: in the area `dest`, or on the heap where it is null. */
void *fx_dest_alloc(fx_area *dest, uint32_t tag, uint32_t refs, int64_t payload) {
    return dest ? fx_frame_alloc(dest, tag, refs, payload) : fx_alloc(tag, refs, payload);
}

/* A frame cell without a count word: its descriptor (`tag`, size 0, `refs`), then the payload. */
void *fx_frame_alloc_bare(fx_area *a, uint32_t tag, uint32_t refs, int64_t payload) {
    uint16_t *d = (uint16_t *)frame_bump(a, 8 + (size_t)payload, FRAME_BARE);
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
    for (const fx_chunk *c = fx_frame_a.chunk; c; c = c->prev)
        if (in_chunk(c, p)) return true;
    for (const fx_chunk *c = fx_frame_b.chunk; c; c = c->prev)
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
            STAT(count.frame_free++);
            memset(check + 1, 0xA5, (size_t)size - CHECK_WORD);
            *check = FRAME_DEAD - size;
        }
        p += size;
    }
    if (from < end) *(int64_t *)from = FRAME_DEAD - (end - from);
}

/* The end of what is allocated in chunk `c` of `a`: the top in the current chunk. */
static char *chunk_end(const fx_area *a, const fx_chunk *c) { return c == a->chunk ? a->top : c->used; }
#endif

void fx_frame_reset(fx_area *a, char *mark) {
#ifdef FX_CHECK_FRAME
    fx_chunk *c = a->chunk;
    while (c && !in_chunk(c, mark)) c = c->prev;
    bool above_top = c == a->chunk && mark > a->top;
    if (!c || above_top) fx_die("internal error: a mark not on the data stack", 103);
    frame_poison(mark, chunk_end(a, c));
    for (c = c->next; c; c = c->next) frame_poison(c->data, chunk_end(a, c));
#else
    while (!in_chunk(a->chunk, mark)) a->chunk = a->chunk->prev;
    a->top = mark;
    a->limit = a->chunk->limit;
#endif
}

/* The area of a side that another thread runs (`fx_fork`): its result goes there, since two threads cannot both move the
   top of the area it is for. `area_link` then puts all chunks of `x` above those of `a`: no cell moves, and a mark of
   `a` still finds its chunk (formal/Fixed/Memory/Runtime/Splice.lean). Chunks kept above the top of `a` are freed: they
   would add up where a program forks in a loop. `area_free` gives an area up. */
static fx_chunk *area_first(const fx_area *a) {
    fx_chunk *c = a->chunk;
    while (c && c->prev) c = c->prev;
    return c;
}

static void area_link(fx_area *a, const fx_area *x) {
    if (!x->chunk) return;
    if (a->chunk) {
        fx_chunk *first = area_first(x);
        chunks_free(a->chunk->next);
        a->chunk->used = a->top;
        a->chunk->next = first;
        first->prev = a->chunk;
    }
    *a = *x;
}

static void area_free(const fx_area *a) {
    fx_chunk *first = area_first(a);
#ifdef FX_CHECK_FRAME
    for (fx_chunk *c = first; c; c = c->next) frame_poison(c->data, chunk_end(a, c));
#endif
    chunks_free(first);
}

/* ---- value witnesses and sizes (spec/compilation_model.md Rules CM3.9, CM4.1, spec/memory_management.md
   Rule MM7.3): fixed_rt_size.h, which the device runtime includes too ---- */

/* An immediate's `dup` and `drop`: emitted code tests `kind` first and does not call it; were it
   called, the counter would show it. */
void fx_imm_keep(int64_t v) {
    (void)v;
    STAT(count.wop++);
}
int64_t fx_imm_copy(int64_t v) { return v; }
void fx_ref_dup(int64_t v) {
    STAT(count.wop++);
    fx_dup((fx_header *)(intptr_t)v);
}
void fx_ref_drop(int64_t v) {
    STAT(count.wop++);
    fx_drop((fx_header *)(intptr_t)v);
}

/* A cell's header gives neither its size nor its field types, so one witness for every reference
   type cannot copy one. Copying needs a witness per type, whose `copy` is that type's copy
   function; nothing asks for a copy of a value of parameter type yet
   (docs/plans/phase-4.1-baseline-specialiser.md, 4.1.M5). */
int64_t fx_ref_copy(int64_t v) {
    (void)v;
    fx_die("internal error: no copy of a reference of unknown type", 103);
    return 0;
}

static void *room(int64_t bytes) {
    void *p = malloc((size_t)bytes);
    if (!p) fx_die("out of memory", 102);
    return p;
}

#define DEVICE LANE
#define GLOBAL
#include "fixed_rt_size.h"

/* `u64` to a float, to the nearest, and a float in range to `u64`, truncated (spec/stdlib.md Rule S4.9.j). x86-64
   without AVX-512 converts only signed integers in one instruction, and about five replace it for `u64`: a value below
   2^63, which nearly every one is, takes the signed one after a test. A larger one is halved, its lowest bit kept so
   that it rounds as the whole does, and doubled. */
#if defined(__x86_64__) && !defined(__AVX512F__)
#define FROM_U64(T, n)                                                                  \
    if (__builtin_expect((int64_t)(n) >= 0, 1)) return (T)(int64_t)(n);                 \
    T half = (T)(int64_t)((n) >> 1 | ((n) & 1));                                        \
    return half + half
#define TO_U64(x)                                                                       \
    if (__builtin_expect((x) < 0x1p63f, 1)) return (uint64_t)(int64_t)(x);              \
    return (uint64_t)(int64_t)((x) - 0x1p63f) ^ (uint64_t)1 << 63
#else
#define FROM_U64(T, n) return (T)(n)
#define TO_U64(x) return (uint64_t)(x)
#endif
double fx_u64_to_f64(uint64_t n) { FROM_U64(double, n); }
float fx_u64_to_f32(uint64_t n) { FROM_U64(float, n); }
uint64_t fx_f64_to_u64(double x) { TO_U64(x); }
uint64_t fx_f32_to_u64(float x) { TO_U64(x); }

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

/* ---- checked abort for abortive effect operations (slice §4.6) ----

   A failure is an effect, its payload and how to release the payload: `w`, the payload's value witness (`fx_w_ref`
   for a heap reference, the witness of a value of parameter type, an immediate witness or NULL for bits that are
   not a reference: an immediate, a `u64`, a `Decode` offset, an arithmetic failure's NULL). The runtime owns a
   payload until a handler clause takes it (`fx_abort_payload`) and releases one nobody takes, through `w`. */

typedef struct fx_failure fx_failure;
typedef struct {
    fx_failure *items;
    int64_t len, cap;
} fx_failures;
struct fx_failure {
    bool aborting, is_decode;
    bool owned; /* the payload has a release (`fx_abort_owned`): only that release, never a free, discharges it */
    int64_t effect;
    void *payload;
    const fx_witness *w;
    int32_t kind;
    fx_string *at;
    uint64_t offset;
    fx_failures suppressed; /* later failures attached to this one, in occurrence order (flat) */
};

static LANE int64_t abort_effect;
static LANE void *abort_payload;
static LANE const fx_witness *abort_w;
static LANE int32_t abort_kind;
static LANE fx_string *abort_at;
static LANE bool abort_is_decode;
static LANE bool abort_owned;
static LANE uint64_t abort_offset;
static LANE fx_failures abort_suppressed;

static void payload_release(void *p, const fx_witness *w) {
    if (w && w->kind) w->drop((int64_t)(intptr_t)p);
}

static void failures_push(fx_failures *l, fx_failure f) {
    if (l->len == l->cap) {
        l->cap = l->cap ? 2 * l->cap : 4;
        l->items = realloc(l->items, (size_t)l->cap * sizeof *l->items);
        if (!l->items) fx_die("out of memory", 102);
    }
    l->items[l->len++] = f;
}

/* A payload with a release that no clause took on to run (Rule Q7.6.b): freeing it would count a free as a
   release, and keeping it would leak it, so the program ends. */
static void owned_orphan(void) {
    fx_die("a suppressed failure's payload needs a release that its receiving clause cannot run", 105);
}

static void failures_release(fx_failures *l) {
    for (int64_t i = 0; i < l->len; i++) {
        if (l->items[i].owned) owned_orphan();
        payload_release(l->items[i].payload, l->items[i].w);
    }
    free(l->items);
    *l = (fx_failures){NULL, 0, 0};
}

/* The current failure, taken out: the runtime no longer holds it. */
static fx_failure failure_take(void) {
    fx_failure f = {.aborting = aborting,     .is_decode = abort_is_decode, .owned = abort_owned,
                    .effect = abort_effect,   .payload = abort_payload,     .w = abort_w,
                    .kind = abort_kind,       .at = abort_at,               .offset = abort_offset,
                    .suppressed = abort_suppressed};
    aborting = false;
    abort_owned = false;
    abort_payload = NULL;
    abort_w = NULL;
    abort_suppressed = (fx_failures){NULL, 0, 0};
    return f;
}

static void failure_put(fx_failure f) {
    aborting = f.aborting;
    abort_is_decode = f.is_decode;
    abort_owned = f.owned;
    abort_effect = f.effect;
    abort_payload = f.payload;
    abort_w = f.w;
    abort_kind = f.kind;
    abort_at = f.at;
    abort_offset = f.offset;
    abort_suppressed = f.suppressed;
}

void fx_abort(int64_t effect, void *payload, const fx_witness *w) {
    aborting = true;
    abort_is_decode = false;
    abort_owned = false;
    abort_effect = effect;
    abort_payload = payload;
    abort_w = w;
}

/* `fx_abort` with a payload whose type has a release (Rule Q7.6.b): suppressed, it must reach a clause that runs it. */
void fx_abort_owned(int64_t effect, void *payload, const fx_witness *w) {
    fx_abort(effect, payload, w);
    abort_owned = true;
}

bool fx_aborting(void) { return aborting; }

void fx_abort_arith(int64_t effect, int32_t kind, fx_string *at) {
    fx_abort(effect, NULL, NULL);
    abort_kind = kind;
    abort_at = at; /* the position now: unwinding may run other checks */
}

void fx_abort_decode(int64_t effect, uint64_t offset) {
    fx_abort(effect, (void *)(uintptr_t)offset, NULL);
    abort_is_decode = true;
    abort_offset = offset;
}

/* Cleanup under a pending abort (resource ownership, docs/plans/resource-ownership.md): `fx_abort_suspend` keeps
   the pending failure aside and clears it, so that one cleanup runs in full; `fx_abort_resume` brings it back. The
   first failure wins: a failure the cleanup let escape is attached to the pending one, after the failures already
   attached to it, followed by those attached to it in turn; with none pending it stays. `fx_abort_rejoin` does
   nothing; the code generator tests for an abort after it, as after a call. */
static LANE fx_failure *abort_kept;
static LANE int64_t abort_kept_len, abort_kept_cap;

void fx_abort_suspend(void) {
    if (abort_kept_len == abort_kept_cap) {
        abort_kept_cap = abort_kept_cap ? 2 * abort_kept_cap : 16;
        abort_kept = realloc(abort_kept, (size_t)abort_kept_cap * sizeof *abort_kept);
        if (!abort_kept) fx_die("out of memory", 102);
    }
    abort_kept[abort_kept_len++] = failure_take();
}

void fx_abort_resume(void) {
    fx_failure kept = abort_kept[--abort_kept_len];
    if (!kept.aborting) return;
    if (aborting) {
        fx_failure later = failure_take();
        fx_failures inner = later.suppressed;
        later.suppressed = (fx_failures){NULL, 0, 0};
        failures_push(&kept.suppressed, later);
        for (int64_t i = 0; i < inner.len; i++) failures_push(&kept.suppressed, inner.items[i]);
        free(inner.items);
    }
    failure_put(kept);
}

void fx_abort_rejoin(void) {}

/* The current handlers (`spec/effects.md` Rule E7.8): the evidence a function value reads for the operations its row
   names, whoever calls it. An entry holds one operation's clause closure; `next` is the entry looked at after it, and
   `rest` what was current when its call was entered, which is what the row variable beside the named effects stands
   for. A call that gives a function value other handlers than the current ones is between `fx_ev_enter` and
   `fx_ev_leave`. An abort skips the leave, and the `Catch` that ends it restores (`fx_ev_depth`). An index is one more
   than an entry's position: 0 is no handler. */
typedef struct {
    int64_t effect, op;
    fx_header *clause;
    int64_t next, rest;
} fx_evidence;
static LANE fx_evidence *evidence;
static LANE int64_t evidence_len, evidence_cap, evidence_now;

int64_t fx_ev_now(void) { return evidence_now; }

/* What `fx_ev_leave` restores: the current handlers and the number of entries. */
int64_t fx_ev_depth(void) { return evidence_len << 32 | evidence_now; }

int64_t fx_ev_enter(int64_t rest) {
    int64_t saved = fx_ev_depth();
    evidence_now = rest;
    return saved;
}

void fx_ev_put(int64_t effect, int64_t op, fx_header *clause, int64_t rest) {
    if (evidence_len == evidence_cap) {
        evidence_cap = evidence_cap ? 2 * evidence_cap : 16;
        evidence = realloc(evidence, (size_t)evidence_cap * sizeof *evidence);
        if (!evidence) fx_die("out of memory", 102);
    }
    evidence[evidence_len++] = (fx_evidence){effect, op, clause, evidence_now, rest};
    evidence_now = evidence_len;
}

void fx_ev_leave(int64_t saved) {
    while (evidence_len > saved >> 32) fx_drop(evidence[--evidence_len].clause);
    evidence_now = saved & 0xffffffff;
}

static fx_evidence *evidence_of(int64_t effect, int64_t op) {
    for (int64_t i = evidence_now; i; i = evidence[i - 1].next) {
        fx_evidence *e = &evidence[i - 1];
        bool tagged = (uint64_t)e->effect >> 32 && (uint64_t)effect >> 32;
        if (e->op == op && (tagged ? e->effect == effect : (e->effect & 0xffffffff) == (effect & 0xffffffff))) return e;
    }
    fx_die("internal error: a function value performs an effect that no handler around its call handles", 103);
}

fx_header *fx_ev_get(int64_t effect, int64_t op) {
    fx_header *clause = evidence_of(effect, op)->clause;
    fx_dup(clause);
    return clause;
}

/* The handlers `known` stands for, less those of the call that gave the one of this operation. */
int64_t fx_ev_rest(int64_t known, int64_t effect, int64_t op) {
    int64_t rest = evidence_of(effect, op)->rest;
    return rest < known ? rest : known;
}

/* A snapshot of the handlers installed after an `fx_ev_enter` (for yield-bubbling, Rule E7.8) is a list of
   standard heap cells, one per evidence entry: effect, op, clause (a counted reference), the next snapshot
   cell (a counted reference), and the entry's links packed into one word. The packed word holds rest, next
   and the saved current handlers, each in SNAP_LINK_BITS bits: 0 is 0 (no handler), the reserved value -1
   is a link to the handlers current before the call (it resolves to restore_now), and any positive value is
   an offset inside the snapshot (it resolves to new_base + offset). The snapshot also carries any outer
   entry, other than that pre-call handler, that its links reach, so a narrowed or escaped continuation
   restores the exact chain. Its cells have ref bits 2 and 3 (clause and next cell), and a header-only cell
   for an empty snapshot with a changed current handler has bit 63 set in its packed slot. The host's
   evidence array can be large, so a snapshot of over two million entries stops the program rather than
   silently wrapping. */
#define SNAP_LINK_BITS 21
#define SNAP_LINK_LIMIT (((int64_t)1 << SNAP_LINK_BITS) - 1) /* also -1 in SNAP_LINK_BITS bits */
#define SNAP_HEADER_BIT ((int64_t)((uint64_t)1 << 63))

static inline int64_t snap_unlink(int64_t enc, int64_t new_base, int64_t restore_now) {
    if (enc == 0) return 0;
    if (enc == SNAP_LINK_LIMIT) return restore_now;
    return new_base + enc;
}

static inline void snap_include(int64_t at, int64_t n, int64_t prev_now, int64_t *off, int64_t *queue,
                                int64_t *tail) {
    if (at <= 0 || at > n || at == prev_now || off[at]) return;
    off[at] = 1;
    queue[(*tail)++] = at;
}

static inline int64_t snap_map(int64_t at, int64_t prev_now, int64_t n, const int64_t *off) {
    if (at == 0) return 0;
    if (at == prev_now) return SNAP_LINK_LIMIT;
    if (at > 0 && at <= n && off[at]) return off[at];
    return SNAP_LINK_LIMIT;
}

fx_header *fx_ev_snapshot(int64_t saved_depth) {
    int64_t base = saved_depth >> 32;
    int64_t prev_now = saved_depth & 0xffffffff;
    if (evidence_len <= base && evidence_now == prev_now) return NULL;
    int64_t n = evidence_len;
    int64_t *scratch = malloc((size_t)(n + 1) * 2 * sizeof *scratch);
    if (!scratch) fx_die("out of memory", 102);
    int64_t *off = scratch;
    int64_t *queue = scratch + n + 1;
    memset(off, 0, (size_t)(n + 1) * sizeof *off);
    int64_t tail = 0;
    for (int64_t i = base + 1; i <= n; i++) snap_include(i, n, prev_now, off, queue, &tail);
    snap_include(evidence_now, n, prev_now, off, queue, &tail);
    for (int64_t head = 0; head < tail; head++) {
        fx_evidence *e = &evidence[queue[head] - 1];
        snap_include(e->next, n, prev_now, off, queue, &tail);
        snap_include(e->rest, n, prev_now, off, queue, &tail);
    }
    int64_t count = 0;
    for (int64_t i = 1; i <= n; i++)
        if (off[i]) off[i] = ++count;
    if (count >= SNAP_LINK_LIMIT) fx_die("handlers nested too deeply", 102);
    int64_t head = snap_map(evidence_now, prev_now, n, off);
    if (count == 0) {
        fx_header *cell = fx_alloc(0, (1u << 2) | (1u << 3), 5 * 8);
        int64_t *p = (int64_t *)(cell + 1);
        p[0] = 0;
        p[1] = 0;
        p[2] = 0;
        p[3] = 0;
        p[4] = SNAP_HEADER_BIT | head;
        free(scratch);
        return cell;
    }
    fx_header *list = NULL;
    for (int64_t i = n; i >= 1; i--) {
        if (!off[i]) continue;
        fx_evidence *e = &evidence[i - 1];
        int64_t rest = snap_map(e->rest, prev_now, n, off);
        int64_t next = snap_map(e->next, prev_now, n, off);
        fx_header *cell = fx_alloc(0, (1u << 2) | (1u << 3), 5 * 8);
        int64_t *p = (int64_t *)(cell + 1);
        p[0] = e->effect;
        p[1] = e->op;
        p[2] = slot_of(e->clause);
        p[3] = slot_of(list);
        p[4] = rest | (next << SNAP_LINK_BITS) | (head << (2 * SNAP_LINK_BITS));
        fx_dup(e->clause);
        list = cell;
    }
    free(scratch);
    return list;
}

int64_t fx_ev_restore(fx_header *snap) {
    int64_t saved = fx_ev_depth();
    if (!snap) return saved;
    int64_t new_base = evidence_len;
    int64_t restore_now = evidence_now;
    int64_t head = 0;
    bool first = true;
    for (fx_header *cell = snap; cell; cell = slot_at(cell, 3)) {
        const int64_t *p = (const int64_t *)(cell + 1);
        int64_t packed = p[4];
        if (packed < 0) {
            head = packed & SNAP_LINK_LIMIT;
            first = false;
            break;
        }
        int64_t rest = packed & SNAP_LINK_LIMIT;
        int64_t next = (packed >> SNAP_LINK_BITS) & SNAP_LINK_LIMIT;
        int64_t head_now = (packed >> (2 * SNAP_LINK_BITS)) & SNAP_LINK_LIMIT;
        if (first) {
            head = head_now;
            first = false;
        }
        if (evidence_len == evidence_cap) {
            evidence_cap = evidence_cap ? 2 * evidence_cap : 16;
            evidence = realloc(evidence, (size_t)evidence_cap * sizeof *evidence);
            if (!evidence) fx_die("out of memory", 102);
        }
        fx_header *clause = slot_at(cell, 2);
        fx_dup(clause);
        evidence[evidence_len++] = (fx_evidence){p[0], p[1], clause, snap_unlink(next, new_base, restore_now),
                                                 snap_unlink(rest, new_base, restore_now)};
    }
    evidence_now = snap_unlink(head, new_base, restore_now);
    return saved;
}

/* Yield-bubbling state for multi-shot continuations: one thread-local (or one work item's) yield at a time.
   A frame being unwound takes the continuation cell chain, wraps it in its own cell (allocating while
   `yielding` is true, which `fx_alloc` allows), and puts the new head back. The matching handler takes the
   clause once the chain is gone, which clears the yield. */
static LANE int64_t prompt_seq;
static LANE bool yielding;
static LANE int64_t yield_prompt;
static LANE fx_header *yield_k;
static LANE fx_header *yield_clause;

int64_t fx_prompt_next(void) { return ++prompt_seq; }

void fx_yield_start(int64_t prompt, fx_header *clause) {
#ifdef FX_CHECK_FREE
    if (aborting) fx_die("internal error: a yield was started while a failure is pending", 103);
    if (yielding) fx_die("internal error: a yield is already underway", 103);
    if (prompt == 0) fx_die("internal error: a yield prompt is zero", 103);
    if (!clause) fx_die("internal error: a yield clause is null", 103);
    if (yield_k || yield_clause) fx_die("internal error: a yield's previous state was not cleared", 103);
#endif
    yielding = true;
    yield_prompt = prompt;
    yield_clause = clause;
    yield_k = NULL;
}

bool fx_yielding(void) { return yielding; }

bool fx_unwinding(void) { return aborting || yielding; }

fx_header *fx_yield_take(void) {
#ifdef FX_CHECK_FREE
    if (!yielding) fx_die("internal error: a yield continuation was taken while not yielding", 103);
#endif
    fx_header *k = yield_k;
    yield_k = NULL;
    return k;
}

void fx_yield_put(fx_header *frame) {
#ifdef FX_CHECK_FREE
    if (!yielding) fx_die("internal error: a yield continuation was put while not yielding", 103);
    if (yield_k) fx_die("internal error: a yield continuation was put twice", 103);
    if (!frame) fx_die("internal error: a yield continuation frame is null", 103);
#endif
    yield_k = frame;
}

bool fx_yield_catch(int64_t prompt) { return yielding && yield_prompt == prompt; }

fx_header *fx_yield_clause(void) {
#ifdef FX_CHECK_FREE
    if (!yielding) fx_die("internal error: a yield clause was taken while not yielding", 103);
    if (yield_k) fx_die("internal error: a yield clause was taken while continuation cells remain", 103);
    if (!yield_clause) fx_die("internal error: a yield clause is null", 103);
#endif
    fx_header *clause = yield_clause;
    yield_clause = NULL;
    yield_prompt = 0;
    yielding = false;
    return clause;
}

/* The failures handler clauses caught and are running, innermost last. A `handle` reads the depth on entry
   (`fx_abort_caught_depth`); its catch, and its clause once done with the caught failure (`fx_abort_caught_end`),
   release every caught failure above that depth: those of clauses inside its subject an abort left. */
static LANE fx_failure *caught;
static LANE int64_t caught_len, caught_cap;

int64_t fx_abort_caught_depth(void) { return caught_len; }

void fx_abort_caught_end(int64_t depth) {
    while (caught_len > depth) {
        fx_failure *f = &caught[--caught_len];
        payload_release(f->payload, f->w);
        failures_release(&f->suppressed);
    }
}

/* Whether a catch of `effect` takes a failure of `failed`. An effect id holds the effect's symbol in its low 32 bits
   and its instance's tag in the high 32 (`spec/effects.md` Rule E4.2), 0 where the code generator did not know the
   instance. An untagged catch takes every instance of its effect; a tagged one its own instance only, and it ends the
   program on an untagged failure of its effect rather than guess which instance that failure is of. */
static bool effect_matches(int64_t failed, int64_t effect) {
    if (((uint64_t)effect >> 32) == 0) return (failed & 0xffffffff) == effect;
    if (failed == effect) return true;
    if (((uint64_t)failed >> 32) == 0 && failed == (effect & 0xffffffff))
        fx_die("a failure whose effect instance is not known reached a handler that tells instances apart", 104);
    return false;
}

/* True, and the failure moved to the caught failures, if the program is aborting with `effect`. */
bool fx_abort_catch(int64_t effect, int64_t depth) {
    fx_abort_caught_end(depth);
    if (!aborting || !effect_matches(abort_effect, effect)) return false;
    if (caught_len == caught_cap) {
        caught_cap = caught_cap ? 2 * caught_cap : 16;
        caught = realloc(caught, (size_t)caught_cap * sizeof *caught);
        if (!caught) fx_die("out of memory", 102);
    }
    caught[caught_len++] = failure_take();
    return true;
}

/* The caught payload; ownership passes to the handler clause. */
void *fx_abort_payload(void) {
    fx_failure *f = &caught[caught_len - 1];
    void *p = f->payload;
    f->payload = NULL;
    f->w = NULL;
    return p;
}

/* The failures attached to the one the innermost running clause caught, for `Fail.suppressed()`: their number,
   and the effect, payload (borrowed: the runtime keeps it until the clause ends; dup it through the witness to keep
   it) and payload witness of the `i`th, in occurrence order. None outside a clause. */
int64_t fx_abort_suppressed_count(void) { return caught_len ? caught[caught_len - 1].suppressed.len : 0; }

static fx_failure *suppressed_at(int64_t i) {
    if (i < 0 || i >= fx_abort_suppressed_count()) fx_die("internal error: no such suppressed failure", 103);
    return &caught[caught_len - 1].suppressed.items[i];
}

int64_t fx_abort_suppressed_effect(int64_t i) { return suppressed_at(i)->effect; }
void *fx_abort_suppressed_payload(int64_t i) { return suppressed_at(i)->payload; }
const fx_witness *fx_abort_suppressed_witness(int64_t i) { return suppressed_at(i)->w; }

/* `Fail.suppressed()` (docs/plans/resource-ownership.md): the `i`th suppressed failure of the innermost caught record
   as a cell of its own, an ordinary owned value the clause may keep past its end. Slot 0 holds the payload, shared
   through its witness (a reference-map bit where the witness is a reference: `ref`, or a slot's own), slot 1 the
   tagged effect id. Its cell is freed as any cell is, releasing the payload; the record keeps its own share until the
   clause end releases it. The compiler never reads the cell's slots: only these functions do. */
void *fx_suppressed_entry(int64_t i) {
    fx_failure *f = suppressed_at(i);
    bool ref = f->w && f->w->kind;
    fx_header *h = fx_alloc(0, ref ? 1u : 0u, 2 * sizeof(int64_t));
    int64_t *slots = (int64_t *)(h + 1);
    slots[0] = (int64_t)(intptr_t)f->payload;
    slots[1] = f->effect;
    if (ref) f->w->dup(slots[0]);
    return h;
}

/* The entry's effect id. */
int64_t fx_suppressed_effect(fx_header *e) { return ((int64_t *)(e + 1))[1]; }

/* Whether the entry is a failure of the instance `effect` (a tagged id, `e.payload()`): as a tagged catch decides
   (`effect_matches`), so an entry whose instance is not known ends the program (status 104) rather than answer
   `Nothing` for a failure that may be of that instance. */
bool fx_suppressed_is(fx_header *e, int64_t effect) {
    return effect_matches(((int64_t *)(e + 1))[1], effect);
}

/* The entry's payload, shared: a reference is counted once more. */
void *fx_suppressed_payload(fx_header *e) {
    int64_t p = ((int64_t *)(e + 1))[0];
    if (e->refs & 1u) fx_dup((fx_header *)(intptr_t)p);
    return (void *)(intptr_t)p;
}

/* Suppressed payloads a receiving clause owns (resource ownership, Rule Q7.6.b): on entry the clause moves every
   suppressed failure of its caught record onto this stack (`fx_abort_obligations`, which returns the stack's height
   below them), so that releasing the record frees none of them; on exit, normal or by an abort, its generated cleanup
   pops them, last occurrence first: `fx_obligation_is` tests the top entry's instance as a tagged catch does,
   `fx_obligation_take` pops it and hands its payload to the caller, which runs its release, and `fx_obligation_drop`
   pops one that has no release, freeing its payload through its witness. Clauses end in the order they began, so the
   stack is theirs in turn. */
static fx_failure *obligations;
static int64_t obligations_len, obligations_cap;

int64_t fx_abort_obligations(void) {
    int64_t base = obligations_len;
    if (!caught_len) return base;
    fx_failures *l = &caught[caught_len - 1].suppressed;
    for (int64_t i = 0; i < l->len; i++) {
        if (obligations_len == obligations_cap) {
            obligations_cap = obligations_cap ? 2 * obligations_cap : 16;
            obligations = realloc(obligations, (size_t)obligations_cap * sizeof *obligations);
            if (!obligations) fx_die("out of memory", 102);
        }
        obligations[obligations_len++] = l->items[i];
    }
    free(l->items);
    *l = (fx_failures){NULL, 0, 0};
    return base;
}

bool fx_obligation_more(int64_t base) { return obligations_len > base; }

bool fx_obligation_is(int64_t effect) {
    if (!obligations_len) fx_die("internal error: no suppressed payload to release", 103);
    return effect_matches(obligations[obligations_len - 1].effect, effect);
}

void *fx_obligation_take(void) {
    if (!obligations_len) fx_die("internal error: no suppressed payload to release", 103);
    return obligations[--obligations_len].payload;
}

void fx_obligation_drop(void) {
    if (!obligations_len) fx_die("internal error: no suppressed payload to release", 103);
    fx_failure *f = &obligations[--obligations_len];
    if (f->owned) owned_orphan();
    payload_release(f->payload, f->w);
}

/* A suppressed payload with a release that the clause receiving it cannot run (its instance is not one the clause's
   subject can raise): ending the program is the only outcome that neither leaks it nor counts a free as a release. */
void fx_obligation_orphan(void) {
    fx_die("a suppressed failure's payload needs a release that its receiving clause cannot run", 105);
}

/* ---- strings ----

   A function of the runtime borrows what it is given: it neither keeps nor frees it, and the caller frees it after its
   last use. One that takes an argument over has a reason: the result may be that argument (`fx_str_trim`,
   `fx_str_from_utf8`), or its memory is reused (`fx_array_own`). `RuntimeCalls.scala` lists which. */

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
    return s;
}

bool fx_str_eq(fx_string *a, fx_string *b) {
    return a->len == b->len && memcmp(a->bytes, b->bytes, (size_t)a->len) == 0;
}

/* The order of two strings: negative, zero or positive as `a` is before, equal to or after `b`,
 * comparing bytes as unsigned values and a prefix before the longer string. */
int32_t fx_str_cmp(fx_string *a, fx_string *b) {
    int64_t n = a->len < b->len ? a->len : b->len;
    int c = n > 0 ? memcmp(a->bytes, b->bytes, (size_t)n) : 0;
    return c != 0 ? (c < 0 ? -1 : 1) : (a->len < b->len ? -1 : a->len > b->len ? 1 : 0);
}

/* ---- console (Rule E5.4 runtime effects) ---- */

void fx_print_line(fx_string *s) {
    fwrite(s->bytes, 1, (size_t)s->len, stdout);
    fputc('\n', stdout);
}

/* `Console.writeByte`. */
void fx_write_byte(uint8_t b) { fputc(b, stdout); }

static bool is_line_end(char c) { return c == '\n' || c == '\r'; }

/* Validate UTF-8 per RFC 3629 (Unicode scalar values only: no overlongs, no surrogates U+D800..U+DFFF,
   no values > U+10FFFF, no truncated sequences, no stray continuations; embedded NUL U+0000 is valid).
   Returns -1 when valid, or the byte offset of the first invalid sequence. */
static int64_t utf8_first_invalid(const unsigned char *b, int64_t len) {
    int64_t i = 0;
    while (i < len) {
        unsigned char c = b[i];
        if (c <= 0x7F) {
            i += 1;
        } else if (c >= 0xC2 && c <= 0xDF) {
            if (i + 1 >= len || (b[i + 1] & 0xC0) != 0x80) return i;
            i += 2;
        } else if (c == 0xE0) {
            if (i + 2 >= len || b[i + 1] < 0xA0 || b[i + 1] > 0xBF || (b[i + 2] & 0xC0) != 0x80) return i;
            i += 3;
        } else if ((c >= 0xE1 && c <= 0xEC) || (c >= 0xEE && c <= 0xEF)) {
            if (i + 2 >= len || (b[i + 1] & 0xC0) != 0x80 || (b[i + 2] & 0xC0) != 0x80) return i;
            i += 3;
        } else if (c == 0xED) {
            if (i + 2 >= len || b[i + 1] < 0x80 || b[i + 1] > 0x9F || (b[i + 2] & 0xC0) != 0x80) return i;
            i += 3;
        } else if (c == 0xF0) {
            if (i + 3 >= len || b[i + 1] < 0x90 || b[i + 1] > 0xBF || (b[i + 2] & 0xC0) != 0x80 ||
                (b[i + 3] & 0xC0) != 0x80)
                return i;
            i += 4;
        } else if (c >= 0xF1 && c <= 0xF3) {
            if (i + 3 >= len || (b[i + 1] & 0xC0) != 0x80 || (b[i + 2] & 0xC0) != 0x80 ||
                (b[i + 3] & 0xC0) != 0x80)
                return i;
            i += 4;
        } else if (c == 0xF4) {
            if (i + 3 >= len || b[i + 1] < 0x80 || b[i + 1] > 0x8F || (b[i + 2] & 0xC0) != 0x80 ||
                (b[i + 3] & 0xC0) != 0x80)
                return i;
            i += 4;
        } else {
            return i;
        }
    }
    return -1;
}

fx_string *fx_read_bytes(void) {
    char *line = NULL;
    size_t cap = 0;
    ssize_t n = getline(&line, &cap, stdin);
    if (n < 0) n = 0;
    while (n > 0 && is_line_end(line[n - 1])) n--;
    fx_string *s = str_of(line ? line : "", n);
    free(line);
    return s;
}

/* `s`, a string cell with room for `cap` bytes, given room for `to`. Such a cell is a block of `malloc`'s (`block_new`):
   `cap` is past `LIST_WORDS`. */
static fx_string *str_room(fx_string *s, size_t to) {
    fx_string *t = realloc(s, sizeof(fx_string) + to + 1);
    if (!t) fx_die("out of memory", 102);
    return t;
}

/* `Console.readAll`: the rest of standard input, every byte as it is (binary data, docs/plans/phase-5.1-numeric-arrays.md
   §4.4), read into the cell it returns, which doubles as it fills and is cut to size at the end. */
fx_string *fx_read_all(void) {
    size_t cap = 4096, n = 0;
    fx_string *s = str_new((int64_t)cap);
    for (size_t got; (got = fread(s->bytes + n, 1, cap - n, stdin)) > 0;) {
        n += got;
        if (n == cap) s = str_room(s, cap *= 2);
    }
    s = str_room(s, n);
    s->len = (int64_t)n;
    s->bytes[n] = 0;
    return s;
}

fx_string *fx_str_from_utf8(int64_t decode_effect, fx_string *b) {
    int64_t bad = utf8_first_invalid((const unsigned char *)b->bytes, b->len);
    if (bad >= 0) {
        fx_drop(&b->h);
        fx_abort_decode(decode_effect, (uint64_t)bad);
        return NULL;
    }
    return b;
}

fx_string *fx_read_line(int64_t decode_effect) {
    return fx_str_from_utf8(decode_effect, fx_read_bytes());
}

/* ---- Bytes sequencing (Rule S3.7.a: flat buffer backing `Bytes satisfies Sequencing of u8`) ---- */

uint64_t fx_bytes_len(fx_string *b) { return (uint64_t)b->len; }

bool fx_bytes_is_empty(fx_string *b) { return b->len == 0; }

uint8_t fx_bytes_head(fx_string *b) { return b->len > 0 ? (uint8_t)b->bytes[0] : 0; }

fx_string *fx_bytes_tail(fx_string *b) {
    return b->len > 1 ? str_of(b->bytes + 1, b->len - 1) : str_new(0);
}

fx_string *fx_bytes_empty(void) { return str_new(0); }

fx_string *fx_bytes_cons(uint8_t h, fx_string *t) {
    fx_string *s = str_new(t->len + 1);
    s->bytes[0] = (char)h;
    if (t->len > 0) memcpy(s->bytes + 1, t->bytes, (size_t)t->len);
    return s;
}

/* ---- the packed array (Array of A, docs/plans/phase-5.1-numeric-arrays.md §4.2) ----

   A cell with no counted child: `len` elements, packed at their width (1, 2, 4 or 8 bytes, from the
   element type, or from its witness where the code does not know it) and little-endian from offset 24, followed by a zero byte. It is laid out as `fx_string` is, so an
   `Array of u8` is a byte string: `Bytes` (spec/stdlib.md Rule S3.7.a), `fx_bytes_*`, `fx_str_eq`, `fx_str_cmp` and
   `fx_str_from_utf8` take it as it is. Reads borrow the array; a write takes it
   from `fx_array_own`, which gives it back where its count is 1 and else copies it once, then puts the element. The
   count test is counted as a reuse's is. Neither a get nor a put tests its index: the code that calls it does. */

typedef fx_string fx_array;

/* A new array whose elements are not set: the caller writes each before any is read (`tabulate`'s loop, `own`). */
fx_array *fx_array_new(int64_t len, int64_t width) {
    if (width > 8) fx_die("an array of references is not supported yet", 103);
    if ((uint64_t)len > (uint64_t)(INT64_MAX - 64) / (uint64_t)width) fx_die("out of memory", 102);
    fx_array *a = fx_alloc(0, 0, 8 + len * width + 1);
    a->bytes[len * width] = 0;
    a->len = len;
    return a;
}

int64_t fx_array_len(fx_array *a) { return a->len; }

/* A copy of `a`, the caller's share of `a` released. Apart from `fx_array_own`, which is then small enough to be
   inlined at each write: the call took 14% of the cycles of `bench/imaging/components`. */
static __attribute__((noinline, cold)) fx_array *array_copy(fx_array *a, int64_t width) {
    STAT(count.test_fail++);
    fx_array *c = fx_array_new(a->len, width);
    memcpy(c->bytes, a->bytes, (size_t)(a->len * width));
    fx_drop(&a->h);
    return c;
}

/* `a` held alone, for a write: itself where its count is 1, else a copy, the caller's share of `a` released. */
fx_array *fx_array_own(fx_array *a, int64_t width) {
    if (__builtin_expect(a->h.rc != 1, 0)) return array_copy(a, width);
    STAT(count.test_pass++);
    return a;
}

/* The same for an array the compiler proved held alone: no test. FX_CHECK_EXCL (test builds) verifies the claim. */
fx_array *fx_array_alone(fx_array *a, int64_t width) {
    (void)width;
#ifdef FX_CHECK_EXCL
    if (a->h.rc != 1) fx_die("internal error: wrote to an array that is not exclusively owned", 103);
#endif
    STAT(count.reuse_excl++);
    return a;
}

/* The value that starts `at` bytes into the array's storage, little-endian (`LittleEndian`,
   docs/plans/phase-5.1-numeric-arrays.md §4.4), with no test: of a position proved in range (Rule S4.16.e). */
uint16_t fx_array_get_u16le(fx_array *a, int64_t at) {
    uint16_t v;
    memcpy(&v, a->bytes + at, sizeof v);
    return v;
}
float fx_array_get_f32le(fx_array *a, int64_t at) {
    float v;
    memcpy(&v, a->bytes + at, sizeof v);
    return v;
}

/* The same reads with a test against the storage's `len * width` bytes, or an `OutOfBounds` abort. */
static bool fx_array_out_bytes(fx_array *a, int64_t at, int64_t width, int64_t size, int64_t effect, fx_string *pos) {
    uint64_t total = (uint64_t)(a->len * width);
    if ((uint64_t)at <= total && total - (uint64_t)at >= (uint64_t)size) return false;
    fx_abort_arith(effect, 2, pos);
    return true;
}

uint16_t fx_array_u16le(fx_array *a, int64_t at, int64_t width, int64_t effect, fx_string *pos) {
    return fx_array_out_bytes(a, at, width, 2, effect, pos) ? 0 : fx_array_get_u16le(a, at);
}

float fx_array_f32le(fx_array *a, int64_t at, int64_t width, int64_t effect, fx_string *pos) {
    return fx_array_out_bytes(a, at, width, 4, effect, pos) ? 0 : fx_array_get_f32le(a, at);
}

/* Element access at each width, written out so that `RuntimeCalls` and the device runtime can list them. An element's
   address is counted in elements, not in bytes: LLVM then splits the index of a neighbourhood into its row and its
   column. `bytes` is aligned to 8. */

uint8_t fx_array_get_8(fx_array *a, int64_t i) {
    uint8_t v;
    memcpy(&v, (uint8_t *)(void *)a->bytes + i, sizeof v);
    return v;
}
void fx_array_put_8(fx_array *a, int64_t i, uint8_t v) { memcpy((uint8_t *)(void *)a->bytes + i, &v, sizeof v); }

uint16_t fx_array_get_16(fx_array *a, int64_t i) {
    uint16_t v;
    memcpy(&v, (uint16_t *)(void *)a->bytes + i, sizeof v);
    return v;
}
void fx_array_put_16(fx_array *a, int64_t i, uint16_t v) { memcpy((uint16_t *)(void *)a->bytes + i, &v, sizeof v); }

uint32_t fx_array_get_32(fx_array *a, int64_t i) {
    uint32_t v;
    memcpy(&v, (uint32_t *)(void *)a->bytes + i, sizeof v);
    return v;
}
void fx_array_put_32(fx_array *a, int64_t i, uint32_t v) { memcpy((uint32_t *)(void *)a->bytes + i, &v, sizeof v); }

uint64_t fx_array_get_64(fx_array *a, int64_t i) {
    uint64_t v;
    memcpy(&v, (uint64_t *)(void *)a->bytes + i, sizeof v);
    return v;
}
void fx_array_put_64(fx_array *a, int64_t i, uint64_t v) { memcpy((uint64_t *)(void *)a->bytes + i, &v, sizeof v); }

float fx_array_get_f32(fx_array *a, int64_t i) {
    float v;
    memcpy(&v, (float *)(void *)a->bytes + i, sizeof v);
    return v;
}
void fx_array_put_f32(fx_array *a, int64_t i, float v) { memcpy((float *)(void *)a->bytes + i, &v, sizeof v); }

double fx_array_get_f64(fx_array *a, int64_t i) {
    double v;
    memcpy(&v, (double *)(void *)a->bytes + i, sizeof v);
    return v;
}
void fx_array_put_f64(fx_array *a, int64_t i, double v) { memcpy((double *)(void *)a->bytes + i, &v, sizeof v); }

bool fx_array_get_bool(fx_array *a, int64_t i) { return fx_array_get_8(a, i) != 0; }
void fx_array_put_bool(fx_array *a, int64_t i, bool v) { fx_array_put_8(a, i, v); }

/* An element whose type the code does not know, in its slot, at the width its witness gives (`fx_w_size`): zero-extended,
   as a slot of unknown type is (spec/compilation_model.md Rule CM3.3). */

uint64_t fx_array_get_slot(fx_array *a, int64_t i, int64_t width) {
    uint64_t v = 0;
    memcpy(&v, a->bytes + i * width, (size_t)width);
    return v;
}
void fx_array_put_slot(fx_array *a, int64_t i, uint64_t v, int64_t width) {
    memcpy(a->bytes + i * width, &v, (size_t)width);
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
    return parse_status == PARSE_OK ? v : 0;
}

float fx_parse_f32(fx_string *s) {
    bool valid = float_text(s);
    float v = valid ? strtof(s->bytes, NULL) : 0;
    parse_status = !valid ? PARSE_INVALID : isinf(v) ? PARSE_OUT_OF_RANGE : PARSE_OK;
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

/* ---- decimals (cap Decimal on data BigDecimal, spec/stdlib.md §4.15): fixed_rt_decimal.h, which
   the device runtime shares, and its hooks over libc ---- */
#include "fixed_rt_decimal.h"

static void bd_reserve(bigdec *x, int64_t n) {
    if (n <= x->cap) return;
    x->cap = n < 32 ? 32 : 2 * n;
    x->d = realloc(x->d, (size_t)x->cap);
    if (!x->d) fx_die("out of memory", 102);
}

static void bd_set(bool neg, uint64_t mag, int64_t exp) {
    char buf[24];
    int n = snprintf(buf, sizeof buf, "%" PRIu64, mag);
    bd_reserve(&bd, n);
    memcpy(bd.d, buf, (size_t)n);
    bd.n = n;
    bd.neg = neg;
    bd.exp = exp;
    bd_trim(&bd);
}

/* One digit of a Large, most significant first. A digit above 9, which only a program's own
   construction can make, is pushed as its decimal digits, so the text stays valid. */
void fx_dec_push(uint8_t digit) {
    char buf[4];
    int n = snprintf(buf, sizeof buf, "%u", (unsigned)digit);
    bd_reserve(&bd, bd.n + n);
    memcpy(bd.d + bd.n, buf, (size_t)n);
    bd.n += n;
}

static void bd_drop_leading(bigdec *x) {
    int64_t lead = 0;
    while (lead < x->n && x->d[lead] == '0') lead++;
    memmove(x->d, x->d + lead, (size_t)(x->n - lead));
    x->n -= lead;
}

static int digits_cmp(const char *a, const char *b, int64_t n) { return memcmp(a, b, (size_t)n); }

static char *put(char *o, const char *src, int64_t n, int64_t zeros) {
    memcpy(o, src, (size_t)n);
    memset(o + n, '0', (size_t)zeros);
    return o + n + zeros;
}

static int exponent_text(int64_t e, int64_t k, char *tail) {
    int64_t first;
    if (__builtin_add_overflow(e, k - 1, &first)) snprintf(tail, 32, "e%" PRIu64, (uint64_t)e + (uint64_t)(k - 1));
    else snprintf(tail, 32, "e%" PRId64, first);
    return (int)strlen(tail);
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

/* ---- diagnostic channel (spec/diagnostics.md) ---- */

static void diag_write(const char *p, size_t n) {
    fflush(stdout);
    fwrite(p, 1, n, stderr);
}

void fx_diag_text(fx_string *s) {
    diag_write(s->bytes, (size_t)s->len);
}

void fx_diag_string(fx_string *s) {
    diag_write("\"", 1);
    for (int64_t i = 0; i < s->len; i++) {
        unsigned char c = (unsigned char)s->bytes[i];
        switch (c) {
            case '\n': diag_write("\\n", 2); break;
            case '\r': diag_write("\\r", 2); break;
            case '\t': diag_write("\\t", 2); break;
            case '\\': diag_write("\\\\", 2); break;
            case '"': diag_write("\\\"", 2); break;
            default: diag_write((const char *)&c, 1); break;
        }
    }
    diag_write("\"", 1);
}

void fx_diag_int(int64_t v, int32_t bits, int32_t signed_value) {
    (void)bits;
    char buf[32];
    int n = signed_value ? snprintf(buf, sizeof buf, "%" PRId64, v)
                         : snprintf(buf, sizeof buf, "%" PRIu64, (uint64_t)v);
    diag_write(buf, (size_t)n);
}

void fx_diag_bool(bool v) {
    if (v) diag_write("true", 4);
    else diag_write("false", 5);
}

void fx_diag_char(uint32_t c) {
    diag_write("'", 1);
    if (c == '\n') diag_write("\\n", 2);
    else if (c == '\r') diag_write("\\r", 2);
    else if (c == '\t') diag_write("\\t", 2);
    else if (c == '\\') diag_write("\\\\", 2);
    else if (c == '\'') diag_write("\\'", 2);
    else {
        char b[4];
        int n;
        if (c < 0x80) { b[0] = (char)c; n = 1; }
        else if (c < 0x800) { b[0] = (char)(0xC0 | c >> 6); b[1] = (char)(0x80 | (c & 0x3F)); n = 2; }
        else if (c < 0x10000) {
            b[0] = (char)(0xE0 | c >> 12); b[1] = (char)(0x80 | (c >> 6 & 0x3F)); b[2] = (char)(0x80 | (c & 0x3F)); n = 3;
        } else {
            b[0] = (char)(0xF0 | c >> 18); b[1] = (char)(0x80 | (c >> 12 & 0x3F));
            b[2] = (char)(0x80 | (c >> 6 & 0x3F)); b[3] = (char)(0x80 | (c & 0x3F)); n = 4;
        }
        diag_write(b, (size_t)n);
    }
    diag_write("'", 1);
}

void fx_diag_f64(double v) {
    if (isnan(v)) { diag_write("NaN", 3); return; }
    if (isinf(v)) { diag_write(v > 0 ? "inf" : "-inf", v > 0 ? 3 : 4); return; }
    char buf[64];
    int prec = shortest_e(v, buf, sizeof buf);
    int exp10 = (int)strtol(strchr(buf, 'e') + 1, NULL, 10);
    if (exp10 < -4 || exp10 > 15) { diag_write(buf, strlen(buf)); return; }
    int decimals = prec - 1 - exp10 < 1 ? 1 : prec - 1 - exp10;
    int n = snprintf(buf, sizeof buf, "%.*f", decimals, v);
    diag_write(buf, (size_t)n);
}

void fx_diag_raw(int64_t v) {
    char buf[32];
    int n = snprintf(buf, sizeof buf, "0x%" PRIx64, (uint64_t)v);
    diag_write(buf, (size_t)n);
}

void fx_diag_witness(int64_t v, const fx_witness *w) {
    if (w && w->diag) w->diag(v);
    else if (w && w->size.count > 1) diag_write("<value>", 7);
    else fx_diag_raw(v);
}

/* What a closure of a package is printed as, by its tag. The link of the packages overrides both (`ClosureLink`); a program
   prints its closures by itself (`Dispatch`). */
__attribute__((weak)) const fx_string *const fx_diag_fn_table[1] = {0};
__attribute__((weak)) const int64_t fx_diag_fn_count = 0;
void fx_diag_closure(fx_header *h) {
    if (!h) {
        diag_write("<fn>", 4);
        return;
    }
    const fx_string *shown = h->tag < fx_diag_fn_count ? fx_diag_fn_table[h->tag] : NULL;
    diag_write("<fn ", 4);
    if (shown) diag_write(shown->bytes, (size_t)shown->len);
    else diag_write("?", 1);
    diag_write(">", 1);
}

/* ---- parallel lanes (spec/quantities.md Rule Q5.13, spec/memory_management.md §17) ----

   `fx_lanes` runs the loop that fills the new array `a` at the positions from `from` up to `to`. `run(env, lo, hi)` runs a
   part of it: it returns `a`, or null with a failure pending after it dropped `a`. The compiler calls it only for a loop
   whose steps change no count of a value made outside, end, and have no effect but a failure (`Lanes`), so any order of
   the positions over any threads gives what the loop gives, but for which failure comes first.

   The caller runs parts itself, each about SLICE_NS long, until what is left would take FORK_NS or more. Then it wakes
   other threads, and all of them, the caller included, take the next positions from one counter until none are left:
   one at first, then as many as take about CHUNK_NS, by what the thread's last part took. A call site remembers what it cost, so that one whose arrays are small mostly runs its loop as it is.

   A failure in a lane, or what would end the program there, ends that thread's part, and no part after it is started; the
   parts before it are complete, as the counter only grows. The caller then runs the loop from the start of the lowest
   part that failed, which fails there as the sequential loop does. So no failure crosses threads. While lanes run, `a`
   has a static cell's count, so that a lane that drops it on its way out counts nothing. Cells such a lane still held
   when the program would have ended are not freed.

   FX_CHECK_FREE (test builds): every array of two elements or more is filled by lanes, one position at a time. */

typedef void *(*fx_run)(const void *env, int64_t from, int64_t to);
typedef struct {
    double cost;         /* nanoseconds a position took, last time */
    uint32_t skip, wait; /* calls left to run unmeasured, and how many the next small one allows */
} fx_site;

#ifndef __wasm__
#ifdef FX_CHECK_FREE
#define FORK_NS 0.0
#define SLICE_NS 0
#define CHUNK_NS 0
#else
#define FORK_NS 100e3
#define SLICE_NS 5000
#define CHUNK_NS 20000
#endif

typedef struct fx_job {
    void (*work)(struct fx_job *); /* what each thread that joins runs */
    fx_run run;
    const void *env;
    int64_t to, most; /* the bound, and the most positions a part has */
    _Atomic int64_t next, failed; /* the first position not taken; the start of the lowest part that failed, or `to` */
} fx_job;

/* ---- independent calls (`fx_fork`, below) ---- */
typedef void (*fx_sides)(const void *env, int64_t i, int64_t *out, fx_area *dest);
enum { FREE, READY, TAKEN, DONE, FAILED }; /* of a task; from READY on, up to its owner's FREE, the owner waits for it */
typedef struct fx_split {
    const struct fx_split *outer;
    _Atomic bool stopped; /* an earlier side failed: what the later ones give is not used */
} fx_split;
typedef struct {
    _Atomic int state;
    fx_sides run;
    const void *env;
    int64_t i, *out;
    const fx_split *in;
    int depth;
    bool framed;  /* the result goes to an area: */
    fx_area area; /* where the thread that took the task built it */
} fx_task;
#define SLOTS 128
typedef struct {
    _Atomic int top; /* the tasks below it may be READY; only the owner moves it */
    fx_task task[SLOTS];
} fx_deque;
static fx_deque deques[MAX_LANES]; /* the program's own thread has the first */
static LANE struct {
    fx_deque *mine;
    const fx_split *in; /* the innermost fork this thread is in a side of */
    int depth, base;    /* forks from the root to here; `mine->top` when this lane began */
    bool on;            /* in a side of a fork, or looking for one to take */
} forks;

/* The other threads. `job`, `seats` (how many more may join it) and `busy` (how many have) are under `lock`. */
static pthread_mutex_t lanes_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t lanes_work = PTHREAD_COND_INITIALIZER, lanes_done = PTHREAD_COND_INITIALIZER;
static fx_job *lanes_job;
static int lanes_seats, lanes_busy, lanes_started;
#ifdef FX_STATS
static uint64_t lanes_count[sizeof count / 8]; /* what the lanes of this job counted */
static void count_move(uint64_t *to, uint64_t *from) {
    for (size_t i = 0; i < sizeof count / 8; i++) to[i] += from[i], from[i] = 0;
}
#endif

/* Run `body(x)` in a lane, which may be inside another. Whether it ended without a failure; one is discarded. */
static bool lane_try(void (*body)(const void *), const void *x) {
    jmp_buf out, *outer = lane_exit;
    char *a = fx_frame_a.top, *b = fx_frame_b.top;
    int64_t depth = caught_len, kept = abort_kept_len;
    bool left = true; /* by `lane_leave` */
    if (setjmp(out) == 0) {
        lane_exit = &out;
        body(x);
        left = false;
    }
    lane_exit = outer;
    if (!left && !aborting) return true;
    fx_failure f = failure_take();
    payload_release(f.payload, f.w);
    failures_release(&f.suppressed);
    fx_abort_caught_end(depth);
    abort_kept_len = kept;
    pending = NULL;
    fx_frame_reset(&fx_frame_a, a);
    fx_frame_reset(&fx_frame_b, b);
    return false;
}

typedef struct {
    const fx_job *j;
    int64_t lo, hi;
} fx_part;
static void part_run(const void *x) {
    const fx_part *p = x;
    p->j->run(p->j->env, p->lo, p->hi);
}

static int64_t now_ns(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1000000000LL + t.tv_nsec;
}

/* Take parts of `j` until none are left, or one fails here or failed below the next. */
static void lane_run(fx_job *j) {
    int64_t size = 1, last = now_ns();
    for (;;) {
        int64_t lo = atomic_fetch_add(&j->next, size);
        if (lo >= atomic_load(&j->failed)) return;
        int64_t hi = j->to - lo > size ? lo + size : j->to;
        if (lane_try(part_run, &(fx_part){j, lo, hi})) {
            int64_t now = now_ns(), took = now - last;
            last = now;
            if (took < CHUNK_NS / 2 && 2 * size <= j->most) size *= 2;
            if (took > 2 * CHUNK_NS && size > 1) size /= 2;
            continue;
        }
        int64_t low = atomic_load(&j->failed);
        while (lo < low && !atomic_compare_exchange_weak(&j->failed, &low, lo)) {}
        return;
    }
}

static void *lane_thread(void *deque) {
    thread_begin();
    forks.mine = deque;
    frame_next(&fx_frame_a, 0);
    frame_next(&fx_frame_b, 0);
    pthread_mutex_lock(&lanes_lock);
    for (;;) {
        while (!lanes_seats) pthread_cond_wait(&lanes_work, &lanes_lock);
        lanes_seats--;
        lanes_busy++;
        fx_job *j = lanes_job;
        pthread_mutex_unlock(&lanes_lock);
        j->work(j);
        pthread_mutex_lock(&lanes_lock);
        STAT(count_move(lanes_count, (uint64_t *)&count));
        if (!--lanes_busy) pthread_cond_signal(&lanes_done);
    }
    return NULL;
}

/* How many threads may run lanes, the caller among them: FIXED_RT_LANES, else the processors this process may use. */
static int lanes_limit(void) {
    static int limit;
    if (limit) return limit;
    const char *asked = getenv("FIXED_RT_LANES");
    int n = asked ? atoi(asked) : 0;
#ifdef __linux__
    cpu_set_t set;
    if (n < 1 && sched_getaffinity(0, sizeof set, &set) == 0) n = CPU_COUNT(&set);
#endif
    if (n < 1) n = (int)sysconf(_SC_NPROCESSORS_ONLN);
    return limit = n < 1 ? 1 : n > MAX_LANES ? MAX_LANES : n;
}

/* Start threads until there are `n` besides the caller, or the system gives no more. Each has as much stack as the
   caller, 1 GiB where that has no limit. */
static void lanes_start(int n) {
    if (lanes_started >= n) return;
    struct rlimit system;
    size_t size = stack_size();
    if (!size) size = getrlimit(RLIMIT_STACK, &system) || system.rlim_cur == RLIM_INFINITY ? (size_t)1 << 30 : (size_t)system.rlim_cur;
    pthread_t t;
    while (lanes_started < n && thread_start(&t, lane_thread, &deques[lanes_started + 1], size)) {
        pthread_detach(t);
        lanes_started++;
    }
}

/* Let up to `others` more threads join `j`. */
static void job_open(fx_job *j, int others) {
    lanes_start(others);
    pthread_mutex_lock(&lanes_lock);
    lanes_job = j;
    lanes_seats = others < lanes_started ? others : lanes_started;
    for (int i = 0; i < lanes_seats; i++) pthread_cond_signal(&lanes_work);
    pthread_mutex_unlock(&lanes_lock);
}

/* Wait for the threads that joined; who has not come yet is not waited for. */
static void job_close(void) {
    pthread_mutex_lock(&lanes_lock);
    lanes_seats = 0;
    while (lanes_busy) pthread_cond_wait(&lanes_done, &lanes_lock);
    STAT(count_move((uint64_t *)&count, lanes_count));
    pthread_mutex_unlock(&lanes_lock);
}

/* Fill the positions from `from` up to `to`, `cost` nanoseconds each, with other threads: the first position not done
   as it should be, or `to`. */
static __attribute__((noinline)) int64_t lanes_fork(fx_run run, const void *env, int64_t from, int64_t to, double cost) {
    fx_job j = {.work = lane_run, .run = run, .env = env, .to = to, .most = (to - from) / (8 * lanes_limit()), .next = from, .failed = to};
    double worth = FORK_NS > 0 ? cost * (double)(to - from) / (FORK_NS / 4) : MAX_LANES;
    int others = lanes_limit() - 1;
    if (worth < others) others = (int)worth;
    if (to - from <= others) others = (int)(to - from) - 1;
    job_open(&j, others);
    lane_run(&j);
    job_close();
    return atomic_load(&j.failed);
}

/* The loop in measured parts, then in lanes if it is worth it. */
static __attribute__((noinline)) void *lanes_measured(fx_header *a, int64_t from, int64_t to, fx_run run, const void *env,
                                                      fx_site *site) {
    int64_t at = from, step = 1, start = now_ns(), last = start;
    while (at < to) {
        int64_t hi = to - at > step ? at + step : to;
        if (SLICE_NS > 0 && !run(env, at, hi)) return NULL;
        int64_t now = now_ns(), took = now - last;
        double cost = (double)took / (double)(hi - at);
        if (SLICE_NS > 0) at = hi;
        last = now;
        if (took < SLICE_NS) {
            step *= 2;
        } else if (to - at > 1 && cost * (double)(to - at) >= FORK_NS) {
            int64_t count_word = a->rc;
            a->rc = -1;
            int64_t done = lanes_fork(run, env, at, to, cost);
            a->rc = count_word;
            *site = (fx_site){cost, 0, 0};
            return run(env, done, to);
        } else if (took > 2 * SLICE_NS && step > 1) {
            step /= 2;
        }
    }
    site->cost = (double)(last - start) / (double)(to - from);
    site->skip = site->wait;
    site->wait = 2 * site->wait + 1 < 1024 ? 2 * site->wait + 1 : 1023;
    return a;
}

void *fx_lanes(fx_header *a, int64_t from, int64_t to, fx_run run, const void *env, fx_site *site) {
    if (lane_exit || forks.on || to - from < 2 || lanes_limit() < 2) return run(env, from, to);
    if (site->skip && site->cost * (double)(to - from) < FORK_NS) {
        site->skip--;
        return run(env, from, to);
    }
    return lanes_measured(a, from, to, run, env, site);
}
/* ---- a fork of independent calls ----

   `fx_fork` runs the `n` sides of a call site that would run them one after another: `run(env, i, out, dest)` runs side `i`
   and puts the words of its result in its own place in `out`; `run(env, -1 - i, out, NULL)` frees that result, and leaves
   null there. It returns 0 if it ran none, and the caller then runs them itself, or else how many it ran:
   `n`, or up to and with the first that failed, whose failure is pending. The results are in `fx_forked`; cells of
   side `i` for the area `dest[i]` are in it, wherever they were built. The compiler calls it only where each side is what `fx_lanes` asks of a loop's steps, and none uses the result of another (`Forks`).

   The caller puts the sides but the first where other threads find them, runs the first, and then each other one that no
   thread has taken. While it waits for one that is taken, it takes work itself. The oldest task of a thread is the largest,
   so that is what others take. Forks near the root suffice: `fx_fork` runs nothing below a depth of a few more than the
   threads need, and the sequential code runs from there. So a fork costs a large call nothing that shows. Other threads
   wake when the call at the root has run for WAKE_NS; at once if the sides fork no further (`FLAT`), as nobody would look
   again before the first has ended, unless the site's calls were short before. A site whose calls end before FORK_NS mostly runs its sequential code.
   So does one whose calls are longer, but below DOUBT_NS, and gain nothing: waking the others may cost more than they save.
   To know, the site runs PAIRS calls with other threads and as many without, and compares the best times.

   A failure of a side in another thread is discarded, and the caller runs that side again when it gets there, all sides before
   it done: the failure is then the one the sequential code has.

   FX_CHECK_FREE (test builds): the first calls of each site fork at once, whatever they cost, and wait for takers. */

#define MAX_SIDES 8
enum { TESTED = 1, FLAT = 2, WORDS = 8 }; /* of the flags; from bit `WORDS` on, how many words the results have */
typedef int64_t fx_results[8 * MAX_SIDES];
LANE fx_results fx_forked;

#ifdef FX_CHECK_FREE
#define WAKE_NS (root.patient ? 0 : INT64_MAX)
#define DEEPER 0
#else
#define WAKE_NS (root.alone ? INT64_MAX : flags & FLAT && root.eager ? 0 : 10000)
#define DEEPER 4
#endif
#define DOUBT_NS 1000000
#define PAIRS 4

typedef struct {
    int64_t skip, wait;          /* the next calls to run sequentially; how many the next time */
    int64_t tried, with, without; /* of the comparison: calls so far, and the nanoseconds of the best */
    int64_t trust;               /* the next calls to fork without a comparison */
} fx_calls;

static struct {
    fx_job job;
    int64_t start; /* of the call at the root */
    int limit;     /* the depth where forks end */
    bool awake;    /* other threads look for tasks */
    bool alone;    /* no other thread is to wake */
    bool eager;    /* the last call of its site was not short */
#ifdef FX_CHECK_FREE
    bool patient;  /* wake other threads at once, and wait a little for them: the first calls of each site */
#endif
    _Atomic bool closed;
} root; /* the program's own thread writes all of it */

static inline void lane_pause(int *tries) {
    if (++*tries < 64) {
#if defined(__x86_64__) || defined(__i386__)
        __builtin_ia32_pause();
#endif
    } else if (*tries < 1024) sched_yield();
    else nanosleep(&(struct timespec){0, 50000}, NULL);
}

static inline bool task_take(fx_task *t, int to) {
    int ready = READY;
    return atomic_compare_exchange_strong(&t->state, &ready, to);
}

typedef struct {
    const fx_task *t;
    fx_area *area;
} fx_taken;
static void task_run(const void *x) {
    const fx_taken *k = x;
    k->t->run(k->t->env, k->t->i, k->t->out, k->t->framed ? k->area : NULL);
}

/* Take a task of any thread, and run it. Whether there was one. */
static bool fork_help(void) {
    for (int i = 0; i <= lanes_limit() - 1; i++) {
        fx_deque *d = &deques[i];
        int top = atomic_load_explicit(&d->top, memory_order_acquire);
        for (int k = 0; k < top; k++) {
            fx_task *t = &d->task[k];
            if (atomic_load_explicit(&t->state, memory_order_relaxed) != READY || !task_take(t, TAKEN)) continue;
            const fx_split *in = forks.in;
            int depth = forks.depth, base = forks.base;
            forks.in = t->in, forks.depth = t->depth, forks.base = forks.mine->top;
            fx_area area = {NULL, NULL, NULL}; /* on this stack: other threads read the task while the top moves */
            bool ok = lane_try(task_run, &(fx_taken){t, &area});
            if (ok) t->area = area;
            else area_free(&area);
            forks.in = in, forks.depth = depth, forks.base = base;
            atomic_store_explicit(&t->state, ok ? DONE : FAILED, memory_order_release);
            return true;
        }
    }
    return false;
}

/* What a thread that joined does until the call at the root has ended. */
static void fork_work(fx_job *unused) {
    (void)unused;
    forks.on = true;
    for (int tries = 0; !atomic_load(&root.closed);)
        if (fork_help()) tries = 0;
        else lane_pause(&tries);
    forks.on = false;
}

/* Take back the tasks of this thread from `base` on, or wait until they have ended; free their results. */
static void forks_settle(int base) {
    int top = forks.mine->top;
    for (int k = base; k < top; k++) {
        fx_task *t = &forks.mine->task[k];
        if (atomic_load(&t->state) == FREE || task_take(t, FREE)) continue;
        int state;
        for (int tries = 0; (state = atomic_load(&t->state)) < DONE;) lane_pause(&tries);
        if (state == DONE) t->run(t->env, -1 - t->i, t->out, NULL);
        if (state == DONE) area_free(&t->area);
        atomic_store(&t->state, FREE);
    }
    atomic_store(&forks.mine->top, base);
}

static void forks_leave(void) {
    if (forks.on) forks_settle(forks.base);
}

static int64_t fork_sides(fx_sides run, const void *env, int64_t n, int32_t flags, fx_area *const *dest) {
    fx_deque *d = forks.mine;
    int base = d->top;
    if (forks.depth >= root.limit || base + n > SLOTS) return 0;
    if (flags & TESTED)
        for (const fx_split *s = forks.in; s; s = s->outer)
            if (atomic_load_explicit(&s->stopped, memory_order_relaxed)) {
                memset(fx_forked, 0, sizeof fx_forked);
                fx_abort(INT64_MIN, NULL, NULL); /* no handler has this effect */
                return 1;
            }
    fx_results out;
    int64_t i;
    fx_split here = {forks.in, false};
    forks.in = &here;
    forks.depth++;
    for (i = 1; i < n; i++) {
        fx_task *t = &d->task[base + i - 1];
        t->run = run, t->env = env, t->i = i, t->out = out, t->in = &here, t->depth = forks.depth, t->framed = dest && dest[i];
        atomic_store_explicit(&t->state, READY, memory_order_release);
    }
    atomic_store_explicit(&d->top, base + (int)n - 1, memory_order_release);
    if (d == deques && !root.awake && now_ns() - root.start >= WAKE_NS) {
        root.awake = true;
        job_open(&root.job, lanes_limit() - 1);
    }
#ifdef FX_CHECK_FREE
    for (int64_t t = now_ns(); root.patient && atomic_load(&d->task[base].state) == READY && now_ns() - t < 20000;) sched_yield();
#endif
    run(env, 0, out, dest ? dest[0] : NULL);
    for (i = 1; i < n && !aborting; i++) {
        fx_task *t = &d->task[base + i - 1];
        if (!task_take(t, FREE)) {
            int state;
            for (int tries = 0; (state = atomic_load_explicit(&t->state, memory_order_acquire)) < DONE;)
                if (fork_help()) tries = 0;
                else lane_pause(&tries);
            atomic_store_explicit(&t->state, FREE, memory_order_relaxed);
            if (state == DONE) {
                if (t->framed) area_link(dest[i], &t->area);
                continue;
            }
        }
        run(env, i, out, dest ? dest[i] : NULL);
    }
    if (aborting) {
        atomic_store(&here.stopped, true);
        forks_settle(base);
        /* The caller drops the first result, as it does where the call after it fails. The others it sees only as far as it
           does not test for a failure: as null. */
        for (int64_t k = 1; k < i - 1; k++)
            run(env, -1 - k, out, NULL);
    }
    atomic_store_explicit(&d->top, base, memory_order_relaxed);
    forks.depth--;
    forks.in = here.outer;
    memcpy(fx_forked, out, (size_t)(flags >> WORDS) * sizeof *out);
    return i;
}

#ifndef FX_CHECK_FREE
/* What a site learns from a call that took `took` nanoseconds. */
static void calls_learn(fx_calls *site, int64_t took) {
    if (site->tried || (took >= (int64_t)FORK_NS && took < DOUBT_NS && !site->trust)) {
        int64_t *best = root.alone ? &site->without : &site->with;
        if (!*best || took < *best) *best = took;
        if (++site->tried < 2 * PAIRS) return;
        bool won = site->with < site->without - site->without / 8;
        *site = (fx_calls){.skip = won ? 0 : 255, .trust = won ? 255 : 0};
    } else if (took < (int64_t)FORK_NS) {
        site->skip = site->wait;
        site->wait = site->wait < 127 ? 2 * site->wait + 1 : 255;
    } else {
        site->wait = 0;
        if (site->trust) site->trust--;
    }
}
#endif

static __attribute__((noinline)) int64_t
fork_root(fx_sides run, const void *env, int64_t n, int32_t flags, fx_calls *site, fx_area *const *dest) {
    if (!root.limit) {
        root.limit = DEEPER;
        for (int lanes = lanes_limit(); lanes > 1; lanes = (lanes + 1) / 2) root.limit++;
        root.job.work = fork_work;
        forks.mine = deques;
    }
    root.closed = false;
    root.awake = false;
    root.alone = __builtin_parityll((uint64_t)site->tried); /* 01101001: calls of two sizes in turn mislead nobody */
    root.eager = !site->wait;
    root.start = now_ns();
#ifdef FX_CHECK_FREE
    root.patient = site->wait < 50 && ++site->wait;
#endif
    forks.on = true;
    int64_t done = fork_sides(run, env, n, flags, dest);
    forks.on = false;
    if (root.awake) {
        atomic_store(&root.closed, true);
        job_close();
    }
#ifndef FX_CHECK_FREE
    calls_learn(site, now_ns() - root.start);
#endif
    return done;
}

/* `flags`: TESTED if the caller tests for a failure after each side, FLAT, and how many words the results have. `dest`:
   for each side the area its result goes to, null for the heap; null if all are. */
int64_t fx_fork(fx_sides run, const void *env, int64_t n, int32_t flags, fx_calls *site, fx_area *const *dest) {
    if (forks.on) return fork_sides(run, env, n, flags, dest);
    if (lane_exit || lanes_limit() < 2) return 0;
    if (site->skip) {
        site->skip--;
        return 0;
    }
    return fork_root(run, env, n, flags, site, dest);
}
#else
typedef int64_t fx_results[64];
fx_results fx_forked;
int64_t fx_fork(
    void (*run)(const void *, int64_t, int64_t *, fx_area *), const void *env, int64_t n, int32_t flags, void *site,
    fx_area *const *dest
) {
    (void)run, (void)env, (void)n, (void)flags, (void)site, (void)dest;
    return 0;
}

void *fx_lanes(fx_header *a, int64_t from, int64_t to, fx_run run, const void *env, fx_site *site) {
    (void)a, (void)site;
    return run(env, from, to);
}
#endif

/* ---- entry point and counters ---- */

extern int8_t fx_u_main(void);

/* The program, in a thread of its own unless `thread` is null. It ends the process, so the thread's state lasts as long. */
static void *program(void *thread) {
#ifndef __wasm__
    if (thread) thread_begin();
#endif
    frame_next(&fx_frame_a, 0);
    frame_next(&fx_frame_b, 0);
#if defined(FX_STATS) && !defined(FX_CHECK_FRAME)
    char *bottom_a = fx_frame_a.top, *bottom_b = fx_frame_b.top;
#endif
    fx_u_main();
    if (aborting) {
        if (abort_is_decode) fx_panic_decode(abort_offset);
        fx_panic_arith(abort_kind, abort_at);
    }
    fflush(stdout);
#if defined(FX_STATS) && !defined(FX_CHECK_FRAME)
    /* Unchecked, a reset does not count cells: every one was released if both areas are back at their bottom. */
    if (fx_frame_a.top == bottom_a && fx_frame_b.top == bottom_b) count.frame_free = count.frame_alloc;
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
                count.alloc, count.free, count.dup, count.drop, count.reuse_excl, count.test_pass, count.test_fail, count.wop, count.frame_alloc,
                count.frame_free, count.frame_bytes, peak, wall_ns);
#else
        fprintf(stderr,
                "fixed: this binary was built without counters (`fixed ship --stats` builds them in); time and memory only\n"
                "{\"counters\":false,\"peak_rss_kb\":%" PRId64 ",\"wall_ns\":%" PRId64 "}\n",
                peak, wall_ns);
#endif
    }
    exit(0);
}

int main(void) {
    clock_gettime(CLOCK_MONOTONIC, &t_start);
#ifndef __wasm__
    pthread_t t;
    size_t size = stack_size();
    if (size && thread_start(&t, program, &t, size)) pthread_join(t, NULL);
#endif
    program(NULL);
}
