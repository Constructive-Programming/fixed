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

/* `v` in base `base` (up to 16) on standard error: the runtime uses no C format (docs/plans/runtime-into-fixed.md). */
static void err_number(uint64_t v, unsigned base) {
    char digits[20];
    size_t i = sizeof digits;
    do digits[--i] = "0123456789abcdef"[v % base];
    while (v /= base);
    fwrite(digits + i, 1, sizeof digits - i, stderr);
}

static __attribute__((noreturn, cold)) void fx_die(const char *msg, int code) {
    lane_leave();
    fflush(stdout);
    fputs("fixed: ", stderr);
    fputs(msg, stderr);
    fputc('\n', stderr);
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
#else
/* The calls of a WebAssembly module are on the engine's stack. Where it ends the engine throws, and no code of the module
   sees that, a `catch_all` neither. So the host catches it, calls this and exits with the status it returns. */
__attribute__((export_name("fixed_stack_overflow"))) int fixed_stack_overflow(void) {
    static const char msg[] = "fixed: stack overflow (the host sets its size, as `node --stack-size=n` to n KiB)\n";
    fflush(stdout);
    fputs(msg, stderr);
    return 102;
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
   CHUNK_BYTES. A larger block (a long string) comes from `malloc` and goes back to
   `free`; its header says `words` 0. Every kind of cell (constructors, closures, strings) takes
   the same path by its size. Memory on the lists is returned to the system only at exit, so a
   program without lanes that frees many cells of one size and then allocates another keeps both.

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

   Each thread has its own lists and chunk. Lanes make what their caller frees, and would take new memory for the next
   loop. So once a program has lanes, a thread gives blocks back to the chunks they are from, BATCH at a time: those it
   freed last, at every BATCH-th free of a size, if that many are on its list. A chunk whose blocks are all back is whole.
   A thread whose chunk is full bumps through a whole one, or takes the blocks of its size that some chunk has, before it
   asks the system. A whole chunk is also contiguous again, and serves any size: blocks in the order they were freed in
   made each access a cache miss (docs/plans/parallel-lanes.md, "Memory that lanes share"). A thread that frees about as
   much as it allocates keeps its blocks, and takes no lock. */

#ifdef FX_MALLOC
#define LIST_WORDS 0
#else
#define LIST_WORDS 16
#endif
#define MIN_WORDS 3
#define CHUNK_BYTES ((size_t)256 << 10)
#define FREED (-((int64_t)1 << 60))
#ifdef FX_CHECK_FREE
#define BATCH 4
#else
#define BATCH 256
#endif

/* A chunk is aligned to its size, so that a block finds it, and starts with this. All but `before` is under `spare_lock`. */
typedef struct fx_block_chunk {
    struct fx_block_chunk *before; /* the chunk its thread took before it from the system: reachable for leak checkers */
    struct fx_block_chunk *next;   /* in `whole_chunks` */
    uint32_t used, spare;          /* words: of all its blocks, 0 while a thread bumps through it; of those in `list` */
    uint32_t named;                /* bit `w` is set where `spare[w]` names it */
    uint32_t blocks[LIST_WORDS + 1];
    fx_header *list[LIST_WORDS + 1]; /* `blocks[w]` free ones of `w` words, on no thread's list */
} fx_block_chunk;

static LANE fx_header *free_list[LIST_WORDS + 1];
static LANE uint8_t freed[LIST_WORDS + 1]; /* blocks of the size this thread freed, as far as BATCH, which divides 256, asks */
static LANE char *heap_top, *heap_limit;
static LANE fx_block_chunk *heap_chunk, *heap_chunks; /* the one it bumps through, or null; the last it took from the system */

static void *room(int64_t bytes) {
    void *p = malloc((size_t)bytes);
    if (!p) fx_die("out of memory", 102);
    return p;
}

static void room_end(void *p) { free(p); }

static void bytes_copy(void *to, const void *from, int64_t n) {
    if (n) memcpy(to, from, (size_t)n);
}
static void bytes_clear(void *to, int64_t n) {
    if (n) memset(to, 0, (size_t)n);
}
static int bytes_cmp(const void *a, const void *b, int64_t n) { return n ? memcmp(a, b, (size_t)n) : 0; }

#ifndef __wasm__
static _Atomic bool lanes_on; /* this program has started lanes */

/* What threads share, under `spare_lock`. */
static pthread_mutex_t spare_lock = PTHREAD_MUTEX_INITIALIZER;
static fx_block_chunk *whole_chunks; /* none of their blocks is in use or on a thread's list */
static struct {
    fx_block_chunk **chunk; /* the `n` chunks that got blocks of this size back since they were last here, in memory for `most` */
    size_t n, most;
} spare[LIST_WORDS + 1];

static fx_block_chunk *chunk_of(const fx_header *h) { return (fx_block_chunk *)((uintptr_t)h & ~(CHUNK_BYTES - 1)); }

/* `c` has got a block back, or no thread bumps through it any more: is it whole? */
static void chunk_check(fx_block_chunk *c) {
    if (!c->used || c->spare != c->used) return;
    memset(c->list, 0, sizeof c->list);
    memset(c->blocks, 0, sizeof c->blocks);
    c->used = c->spare = 0;
    c->next = whole_chunks;
    whole_chunks = c;
}

/* This thread has freed BATCH blocks of `words` words: give the last ones to their chunks, if its list still has that many. */
static __attribute__((noinline)) void batch_give(size_t words) {
    struct {
        fx_header *first, *last;
        uint32_t n;
    } run[BATCH];
    int runs = 0;
    fx_header *h = free_list[words];
    for (int i = 0; i < BATCH; i++) {
        if (!h) return;
        if (!runs || chunk_of(run[runs - 1].last) != chunk_of(h)) run[runs++].first = h, run[runs - 1].n = 0;
        run[runs - 1].last = h;
        run[runs - 1].n++;
        memcpy(&h, h + 1, sizeof(void *));
    }
    free_list[words] = h;
    pthread_mutex_lock(&spare_lock);
    for (int i = 0; i < runs; i++) {
        fx_block_chunk *c = chunk_of(run[i].first);
        memcpy(run[i].last + 1, &c->list[words], sizeof(void *));
        c->list[words] = run[i].first;
        c->blocks[words] += run[i].n;
        c->spare += run[i].n * (uint32_t)words;
        if (!(c->named >> words & 1)) {
            c->named |= 1u << words;
            if (spare[words].n == spare[words].most) {
                spare[words].most = spare[words].most ? 2 * spare[words].most : 64;
                spare[words].chunk = realloc(spare[words].chunk, spare[words].most * sizeof(fx_block_chunk *));
                if (!spare[words].chunk) {
                    pthread_mutex_unlock(&spare_lock);
                    fx_die("out of memory", 102);
                }
            }
            spare[words].chunk[spare[words].n++] = c;
        }
        chunk_check(c);
    }
    pthread_mutex_unlock(&spare_lock);
}

#endif

/* This thread's list of `words` is empty and its chunk full: it leaves the chunk for another, or for a list of blocks. */
static void heap_refill(size_t words) {
    fx_block_chunk *c = NULL;
    uint32_t used = heap_chunk ? (uint32_t)((heap_top - (char *)(heap_chunk + 1)) / 8) : 0;
#ifndef __wasm__
    if (atomic_load_explicit(&lanes_on, memory_order_relaxed)) {
        pthread_mutex_lock(&spare_lock);
        if (heap_chunk) heap_chunk->used = used, chunk_check(heap_chunk);
        c = whole_chunks;
        if (c) whole_chunks = c->next;
        while (!c && spare[words].n && !free_list[words]) {
            fx_block_chunk *from = spare[words].chunk[--spare[words].n];
            free_list[words] = from->list[words];
            from->list[words] = NULL;
            from->spare -= from->blocks[words] * (uint32_t)words;
            from->blocks[words] = 0;
            from->named &= ~(1u << words);
        }
        pthread_mutex_unlock(&spare_lock);
    } else
#endif
        if (heap_chunk) heap_chunk->used = used;
    heap_chunk = c;
    heap_top = heap_limit = NULL;
    if (free_list[words]) return;
    if (!c) {
        c = aligned_alloc(CHUNK_BYTES, CHUNK_BYTES);
        if (!c) fx_die("out of memory", 102);
        *c = (fx_block_chunk){.before = heap_chunks};
        heap_chunk = heap_chunks = c;
    }
    heap_top = (char *)(c + 1);
    heap_limit = (char *)c + CHUNK_BYTES;
}

/* A block of `words` words, whose list is empty: from this thread's chunk or another, or from `malloc` beyond LIST_WORDS. */
static __attribute__((noinline)) fx_header *block_new(size_t words) {
    if (words > LIST_WORDS) {
        fx_header *h = room((int64_t)(8 * words));
        h->words = 0;
        return h;
    }
    if ((size_t)(heap_limit - heap_top) < 8 * words) heap_refill(words);
    fx_header *h = free_list[words];
    if (h) {
#ifdef FX_CHECK_FREE
        if (h->rc != FREED) fx_die("internal error: a freed cell was counted or written", 103);
#endif
        memcpy(&free_list[words], h + 1, sizeof(void *));
        return h;
    }
    h = (fx_header *)heap_top;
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
#ifndef __wasm__
    if (atomic_load_explicit(&lanes_on, memory_order_relaxed) && !(++freed[words] & (BATCH - 1))) batch_give(words);
#endif
}

#define DEVICE LANE
#define GLOBAL
#ifndef __wasm__
#define FX_ENDS /* `elements_end`, at the end of this file, releases the elements that nothing else holds */
static bool elements_end(fx_header *a);
#endif
#include "fixed_rt_shared.h"

/* ---- arithmetic effects at `main` (spec/effects.md Rule E3.6.j) ----

   A failed check of an integer operation calls `fx_panic_arith` with its kind (0 `Overflow`, 1
   `DivideByZero`, 2 `OutOfBounds` of Rule S4.16.b) and its position, a string constant `file:line:column`; a table entry, which has
   no position of its own, passes the one its caller gave it as a hidden argument (Rule CM4.6). Where
   code that `main` reaches installs a handler, the check calls `fx_abort_arith` instead, which
   aborts like `fx_abort`; an abort that reaches the end of `main` ends the program the same way. */

/* A panic message in pieces, as an interpolated `unreachable` prints it: the prefix, what the caller writes, then
   `fx_panic_end` finishes the line and exits with the status of a panic. */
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

__attribute__((noreturn, cold)) void fx_panic_arith(int32_t kind, fx_string *at) {
    static const char *const what[] = {"arithmetic overflow at ", "integer division by zero at ", "index out of bounds at "};
    fx_panic_begin();
    fputs(what[kind], stderr);
    fputs(at->bytes, stderr);
    fx_panic_end();
}

__attribute__((noreturn, cold)) void fx_panic_decode(uint64_t offset) {
    fx_panic_begin();
    fputs("invalid UTF-8 at byte offset ", stderr);
    err_number(offset, 10);
    fx_panic_end();
}

/** A language panic (`unreachable`, an impossible constructor mapping): `message` is the text after
 *  `fixed: panic: `, a static string. */
__attribute__((noreturn, cold)) void fx_panic_message(fx_string *message) {
    fx_panic_begin();
    fwrite(message->bytes, 1, (size_t)message->len, stderr);
    fx_panic_end();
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
   it. `fx_reuse_excl` takes one as it takes a cell of count 1, and `fx_alloc_at` leaves the count
   word of the token, so the new cell is a frame cell in the same place. A cell from `fx_frame_alloc_bare` has the descriptor and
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
static LANE fx_area fx_kframe;

/* The area for the own cells of an activation whose result goes to `dest`, null for the heap. */
fx_area *fx_frame_own(fx_area *dest) { return dest == &fx_frame_a ? &fx_frame_b : &fx_frame_a; }

/* A new chunk of at least `n` bytes, linked in after `prev`: twice its size,
   or 4 KiB for the first, doubled until `n` fits. */
static fx_chunk *chunk_new(fx_chunk *prev, size_t n) {
    size_t size = prev ? 2 * (size_t)(prev->limit - prev->data) : 4096;
    while (size < n) size *= 2;
    fx_chunk *c = room((int64_t)(sizeof *c + size));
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
    for (const fx_chunk *c = fx_kframe.chunk; c; c = c->prev)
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

#include "fixed_rt_continuation.h"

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

/* ---- console (Rule E5.4 runtime effects) ---- */

void fx_print_line(fx_string *s) {
    fwrite(s->bytes, 1, (size_t)s->len, stdout);
    fputc('\n', stdout);
}

/* `Console.writeByte`. */
void fx_write_byte(uint8_t b) { fputc(b, stdout); }

static bool is_line_end(char c) { return c == '\n' || c == '\r'; }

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

/* `fx_str_concat` that takes `a` over: `b` is added in its cell where no one else holds it, so a text made piece by
   piece takes time linear in its length. A text too long for a free list then has a block of at most a quarter more than
   it needs, of (4 + tag % 4) << tag / 4 bytes. Static texts: the empty one followed by another is that other. */
fx_string *fx_str_append(fx_string *a, fx_string *b) {
    if (a->len == 0 && a->h.rc < 0 && b->h.rc < 0) return b;
    size_t need = sizeof(fx_string) + (size_t)(a->len + b->len) + 1;
    if (a->h.rc != 1 || a == b || (a->h.words && need > 8 * (size_t)a->h.words)) {
        fx_string *s = fx_str_concat(a, b);
        fx_drop(&a->h);
        return s;
    }
    if (!a->h.words && need > ((size_t)4 + a->h.tag % 4) << a->h.tag / 4) {
        int e = 61 - __builtin_clzll((uint64_t)need);
        size_t quarters = (need >> e) + 1;
        a = realloc(a, quarters << e);
        if (!a) fx_die("out of memory", 102);
        a->h.tag = (uint16_t)(4 * e + (int)quarters - 4);
    }
    bytes_copy(a->bytes + a->len, b->bytes, b->len);
    a->len += b->len;
    a->bytes[a->len] = 0;
    return a;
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

/* ---- file system (std.io.FileSystem, Rule E5.4 runtime effects) ---- */

fx_string *fx_read_file(fx_string *path) {
    if (memchr(path->bytes, 0, (size_t)path->len) != NULL) return str_of("", 0);
    FILE *f = fopen(path->bytes, "rb");
    if (!f) return str_of("", 0);
    size_t cap = 4096, n = 0;
    fx_string *s = str_new((int64_t)cap);
    for (size_t got; (got = fread(s->bytes + n, 1, cap - n, f)) > 0;) {
        n += got;
        if (n == cap) s = str_room(s, cap *= 2);
    }
    fclose(f);
    s = str_room(s, n);
    s->len = (int64_t)n;
    s->bytes[n] = 0;
    return s;
}

void fx_write_file(fx_string *path, fx_string *content) {
    if (memchr(path->bytes, 0, (size_t)path->len) != NULL) return;
    FILE *f = fopen(path->bytes, "wb");
    if (!f) return;
    if (content->len > 0) fwrite(content->bytes, 1, (size_t)content->len, f);
    fclose(f);
}

/* ---- diagnostic channel (spec/diagnostics.md) ---- */

static void diag_write(const char *p, size_t n) {
    fflush(stdout);
    fwrite(p, 1, n, stderr);
}

void fx_diag_text(fx_string *s) {
    diag_write(s->bytes, (size_t)s->len);
}

/* Write `c` as its escape in a literal between two `quote`s; whether it has one. */
static bool diag_escaped(uint32_t c, char quote) {
    char e = c == '\n' ? 'n' : c == '\r' ? 'r' : c == '\t' ? 't' : c == '\\' || c == (uint32_t)quote ? (char)c : 0;
    if (e) diag_write((char[]){'\\', e}, 2);
    return e != 0;
}

void fx_diag_string(fx_string *s) {
    diag_write("\"", 1);
    for (int64_t i = 0; i < s->len; i++)
        if (!diag_escaped((unsigned char)s->bytes[i], '"')) diag_write(s->bytes + i, 1);
    diag_write("\"", 1);
}

void fx_diag_int(int64_t v, int32_t bits, int32_t signed_value) {
    (void)bits;
    bool negative = signed_value && v < 0;
    diag_write("-", negative);
    err_number(negative ? 0 - (uint64_t)v : (uint64_t)v, 10);
}

void fx_diag_bool(bool v) {
    if (v) diag_write("true", 4);
    else diag_write("false", 5);
}

void fx_diag_char(uint32_t c) {
    diag_write("'", 1);
    if (!diag_escaped(c, '\'')) {
        int more = c < 0x80 ? 0 : c < 0x800 ? 1 : c < 0x10000 ? 2 : 3; /* the bytes after the first in UTF-8 */
        for (int i = more; i >= 0; i--) {
            uint32_t bits = c >> 6 * i;
            char b = (char)(i < more ? 0x80 | (bits & 0x3F) : more ? 0xFF00 >> (more + 1) | bits : bits);
            diag_write(&b, 1);
        }
    }
    diag_write("'", 1);
}

void fx_diag_raw(int64_t v) {
    diag_write("0x", 2);
    err_number((uint64_t)v, 16);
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
static LANE bool runs_first; /* the next fork is the first of a loop */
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
    char *a = fx_frame_a.top, *b = fx_frame_b.top, *k = fx_kframe.top;
    fx_header *ev = fx_ev_now();
    bool left = true; /* by `lane_leave` */
    if (setjmp(out) == 0) {
        lane_exit = &out;
        body(x);
        left = false;
    }
    lane_exit = outer;
    if (!left && !failure) {
        fx_drop(ev);
        return true;
    }
    fx_header *f = fx_abort_suspend();
    if (f) failure_end(f);
    pending = NULL;
    fx_frame_reset(&fx_frame_a, a);
    fx_frame_reset(&fx_frame_b, b);
    fx_frame_reset(&fx_kframe, k);
    fx_yield_clear();
    fx_ev_leave(ev);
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
    frame_next(&fx_kframe, 0);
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
    atomic_store_explicit(&lanes_on, true, memory_order_relaxed);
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

/* ---- the end of an array whose elements hold references ----

   Once a program has lanes, its elements are released in lanes where `fx_lanes` finds that worth it: what lanes made is
   then freed in lanes too, and each has blocks for the next loop. A build with `--no-parallel` never has any. A lane takes a reference only to a cell of count 1. Nothing else refers to that
   cell, so no other thread reads its count, and what it refers to is the lane's to look at in turn. A cell of a higher
   count stays as it is, and so does the reference to it: a dead cell that has one is left for the caller, which goes on
   as `free_cell` does (spec/memory_management.md Rule PR7.3.b, formal/Fixed/Memory/Runtime/Ends.lean). */
typedef struct {
    fx_header *a;
    _Atomic(fx_header *) left; /* dead cells with a reference to a shared one, linked as `pending` links them */
    _Atomic bool shared;       /* an element is one */
} fx_end;

/* Take the reference in `slot`, onto `dead`, if it is the only one to its cell: false if the cell is shared. */
static inline bool end_take(int64_t *slot, fx_header **dead) {
    fx_header *c = (fx_header *)(uintptr_t)*slot;
    if (!c) return true;
    check_live(c);
    if (c->rc != 1) return c->rc < 0;
    STAT(count.drop++);
    *slot = 0;
    c->rc = (int64_t)(intptr_t)*dead;
    *dead = c;
    return true;
}

static bool end_elements(fx_header *a, int64_t from, int64_t to, fx_header **dead) {
    int64_t words = (a->refs & 255) / 8, *slot = (int64_t *)(a + 1) + 1 + from * words;
    bool all = true;
    for (int64_t i = from; i < to; i++, slot += words)
        for (uint32_t map = a->refs >> 8; map; map &= map - 1) all &= end_take(slot + __builtin_ctz(map), dead);
    return all;
}

static void *end_part(const void *env, int64_t from, int64_t to) {
    fx_end *e = (fx_end *)env;
    for (int64_t i = from; i < to; i++) {
        fx_header *dead = NULL;
        if (!end_elements(e->a, i, i + 1, &dead)) atomic_store_explicit(&e->shared, true, memory_order_relaxed);
        while (dead) {
            fx_header *h = dead;
            dead = (fx_header *)(intptr_t)h->rc;
            bool all = true;
            if (h->tag == ARRAY_TAG && h->refs) all = end_elements(h, 0, *(const int64_t *)(h + 1), &dead);
            else
                for (uint32_t refs = h->refs; refs; refs &= refs - 1)
                    all &= end_take((int64_t *)(h + 1) + __builtin_ctz(refs), &dead);
            if (all) {
                block_free(h);
                STAT(count.free++);
                continue;
            }
            fx_header *next = atomic_load_explicit(&e->left, memory_order_relaxed);
            do h->rc = (int64_t)(intptr_t)next;
            while (!atomic_compare_exchange_weak_explicit(&e->left, &next, h, memory_order_relaxed, memory_order_relaxed));
        }
    }
    return e->a;
}

/* Release the elements of the dead array `a`: false if it still has some, for the caller. */
static bool elements_end(fx_header *a) {
    static fx_site site; /* only the program's own thread uses it */
    fx_end e = {.a = a};
    int64_t len = *(const int64_t *)(a + 1);
    if (failure || !atomic_load_explicit(&lanes_on, memory_order_relaxed)) end_part(&e, 0, len);
    else fx_lanes(a, 0, len, end_part, &e, &site);
    for (fx_header *h = e.left, *next; h; h = next) {
        next = (fx_header *)(intptr_t)h->rc;
        h->rc = (int64_t)(intptr_t)pending;
        pending = h;
    }
    return !e.shared;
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

   The sides of a loop cut into runs whose sum may overflow (`AGAIN`, `Reductions`) may fail where the loop in order does not,
   or otherwise. There a failure of any side is discarded, and the fork gives the highest value for each result, as it does
   where the first fork of a loop (after `fx_runs`) runs nothing. The caller, which gets it for the whole loop too, then
   runs the loop in order.

   A failure of a side in another thread is discarded, and the caller runs that side again when it gets there, all sides before
   it done: the failure is then the one the sequential code has. Where the caller checks the result of a side before it would
   run the next (`AHEAD`), that check comes first. So a failure of a side but the first is discarded in every thread, and
   `fx_fork` returns how many sides ended before it: the caller then runs that side itself, after its checks.

   FX_CHECK_FREE (test builds): the first calls of each site fork at once, whatever they cost, and wait for takers. */

#define MAX_SIDES 8
enum { TESTED = 1, FLAT = 2, AHEAD = 4, AGAIN = 8, WORDS = 8 }; /* of the flags; from bit `WORDS` on, how many words the results have */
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

/* Run `t`, which this thread has taken, with a failure discarded. */
static void task_do(fx_task *t) {
    const fx_split *in = forks.in;
    int depth = forks.depth, base = forks.base;
    forks.in = t->in, forks.depth = t->depth, forks.base = forks.mine->top;
    fx_area area = {NULL, NULL, NULL}; /* on this stack: other threads read the task while the top moves */
    bool ok = lane_try(task_run, &(fx_taken){t, &area});
    if (ok) t->area = area;
    else area_free(&area);
    forks.in = in, forks.depth = depth, forks.base = base;
    atomic_store_explicit(&t->state, ok ? DONE : FAILED, memory_order_release);
}

/* Take a task of any thread, and run it. Whether there was one. */
static bool fork_help(void) {
    for (int i = 0; i <= lanes_limit() - 1; i++) {
        fx_deque *d = &deques[i];
        int top = atomic_load_explicit(&d->top, memory_order_acquire);
        for (int k = 0; k < top; k++) {
            fx_task *t = &d->task[k];
            if (atomic_load_explicit(&t->state, memory_order_relaxed) != READY || !task_take(t, TAKEN)) continue;
            task_do(t);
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

/* Run side `i` here, for a caller that does all again if this fails: whether it did not. */
static bool side_try(fx_sides run, const void *env, int64_t i, int64_t *out) {
    const fx_split *in = forks.in;
    int depth = forks.depth, base = forks.base;
    fx_task t = {.run = run, .env = env, .i = i, .out = out};
    forks.base = forks.mine->top;
    bool ok = lane_try(task_run, &(fx_taken){&t, NULL});
    forks.in = in, forks.depth = depth, forks.base = base;
    return ok;
}

/* `fx_fork` in a side, or at the root: -1 if a side failed and the caller does all again. */
static int64_t fork_sides(fx_sides run, const void *env, int64_t n, int32_t flags, fx_area *const *dest) {
    fx_deque *d = forks.mine;
    int base = d->top;
    if (forks.depth >= root.limit || base + n > SLOTS) return 0;
    bool again = flags & AGAIN, failed = false;
    if (flags & (TESTED | AGAIN))
        for (const fx_split *s = forks.in; s; s = s->outer)
            if (atomic_load_explicit(&s->stopped, memory_order_relaxed)) {
                if (again) return -1;
                memset(fx_forked, 0, sizeof fx_forked);
                fx_abort(INT64_MIN, 0, NULL); /* no handler has this effect */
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
    if (again) failed = !side_try(run, env, 0, out);
    else run(env, 0, out, dest ? dest[0] : NULL);
    for (i = 1; i < n && !failure && !failed; i++) {
        fx_task *t = &d->task[base + i - 1];
        if (flags & AHEAD && task_take(t, TAKEN)) task_do(t);
        else if (!(flags & AHEAD) && task_take(t, FREE)) {
            if (again) failed = !side_try(run, env, i, out);
            else run(env, i, out, dest ? dest[i] : NULL);
            continue;
        }
        int state;
        for (int tries = 0; (state = atomic_load_explicit(&t->state, memory_order_acquire)) < DONE;)
            if (fork_help()) tries = 0;
            else lane_pause(&tries);
        atomic_store_explicit(&t->state, FREE, memory_order_relaxed);
        if (state == DONE) {
            if (t->framed) area_link(dest[i], &t->area);
        } else if (again) failed = true;
        else if (flags & AHEAD) break;
        else run(env, i, out, dest ? dest[i] : NULL);
    }
    if (i < n || failure || failed) {
        atomic_store(&here.stopped, true);
        forks_settle(base);
    }
    if (failure) {
        /* The caller drops the first result, as it does where the call after it fails. The others it sees only as far as it
           does not test for a failure: as null. */
        for (int64_t k = 1; k < i - 1; k++)
            run(env, -1 - k, out, NULL);
    }
    atomic_store_explicit(&d->top, base, memory_order_relaxed);
    forks.depth--;
    forks.in = here.outer;
    if (failed) return -1;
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
static inline int64_t fork_offer(fx_sides run, const void *env, int64_t n, int32_t flags, fx_calls *site, fx_area *const *dest) {
    if (forks.on) return fork_sides(run, env, n, flags, dest);
    if (lane_exit || lanes_limit() < 2) return 0;
    if (site->skip) {
        site->skip--;
        return 0;
    }
    return fork_root(run, env, n, flags, site, dest);
}
int64_t fx_fork(fx_sides run, const void *env, int64_t n, int32_t flags, fx_calls *site, fx_area *const *dest) {
    if (!(flags & AGAIN)) return fork_offer(run, env, n, flags, site, dest);
    bool first = runs_first;
    runs_first = false;
    int64_t done = fork_offer(run, env, n, flags, site, dest);
    if (done > 0 || (done == 0 && !first)) return done;
    memset(fx_forked, 0xff, (size_t)(flags >> WORDS) * sizeof *fx_forked);
    return n;
}
void fx_runs(void) { runs_first = true; }
#else
typedef int64_t fx_results[64];
fx_results fx_forked;
int64_t fx_fork(
    void (*run)(const void *, int64_t, int64_t *, fx_area *), const void *env, int64_t n, int32_t flags, void *site,
    fx_area *const *dest
) {
    (void)run, (void)env, (void)site, (void)dest;
    if (!(flags & 8)) return 0; /* `AGAIN` */
    memset(fx_forked, 0xff, (size_t)(flags >> 8) * sizeof *fx_forked);
    return n;
}
void fx_runs(void) {}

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
    frame_next(&fx_kframe, 0);
#if defined(FX_STATS) && !defined(FX_CHECK_FRAME)
    char *bottom_a = fx_frame_a.top, *bottom_b = fx_frame_b.top, *bottom_k = fx_kframe.top;
#endif
    fx_u_main();
    failure_at_end();
    fflush(stdout);
#if defined(FX_STATS) && !defined(FX_CHECK_FRAME)
    /* Unchecked, a reset does not count cells: every one was released if all three areas are back at their bottom. */
    if (fx_frame_a.top == bottom_a && fx_frame_b.top == bottom_b && fx_kframe.top == bottom_k)
        count.frame_free = count.frame_alloc;
#endif
    if (getenv("FIXED_RT_STATS")) {
        struct timespec t_end;
        clock_gettime(CLOCK_MONOTONIC, &t_end);
        int64_t peak = peak_kb();
        int64_t wall_ns = (t_end.tv_sec - t_start.tv_sec) * 1000000000LL + (t_end.tv_nsec - t_start.tv_nsec);
        const struct { const char *name; uint64_t value; } stats[] = {
#ifdef FX_STATS
            {"{\"allocs\":", count.alloc}, {",\"frees\":", count.free}, {",\"dups\":", count.dup}, {",\"drops\":", count.drop},
            {",\"reuse_excl\":", count.reuse_excl}, {",\"reuse_test_pass\":", count.test_pass},
            {",\"reuse_test_fail\":", count.test_fail}, {",\"wops\":", count.wop}, {",\"frame_allocs\":", count.frame_alloc},
            {",\"frame_frees\":", count.frame_free}, {",\"frame_bytes\":", count.frame_bytes}, {",\"peak_rss_kb\":", (uint64_t)peak},
#else
            {"fixed: this binary was built without counters (`fixed ship --stats` builds them in); time and memory only\n"
             "{\"counters\":false,\"peak_rss_kb\":", (uint64_t)peak},
#endif
            {",\"wall_ns\":", (uint64_t)wall_ns}};
        for (size_t i = 0; i < sizeof stats / sizeof *stats; i++) {
            fputs(stats[i].name, stderr);
            err_number(stats[i].value, 10);
        }
        fputs("}\n", stderr);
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
