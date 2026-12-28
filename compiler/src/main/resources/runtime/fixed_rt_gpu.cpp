/* Device runtime for the amdgcn target (`fixed ship --target=amdgcn`): the contracts of
   runtime/fixed_rt.c, function for function (spec/memory_management.md Rule MM16.4), with
   - a 64 MiB arena in device memory instead of `malloc`: a block of a listed size returns to its
     free list; a larger block, a frame chunk and a run-time table are never returned;
   - Console output in a device buffer the host prints after the kernel, and standard input in a
     buffer the host filled before it;
   - a stop (a panic, an internal error, out of memory, a stack overflow) written to an error
     buffer with its status, after which the wave ends; the host prints the output so far, then `fixed: <message>` on the
     standard error, and exits with the status, as the host runtime does;
   - no libc: string scans, integer and float formatting and float parsing are written out here.
     A float is parsed and shown through an exact decimal (`decimal` below, ported from Go's
     strconv), so the results are the ones `strtod` and `snprintf` give on the host, correctly
     rounded;
   - one work item, so counts are not atomic and the abort state is one set of globals;
   - no counters and no checked build: `Gpu.ship` refuses `--stats` and checks for this target.
   Every function the host runtime exports is defined here; `GpuSuite` fails when one is missing.

   Compiled as HIP C++ with `clang++ -x hip --cuda-device-only -fgpu-rdc`; the pragma makes the
   runtime's functions device functions, which the device pass keeps as hidden definitions that
   the program's module resolves. */

#include <stdarg.h>

typedef signed char i8;
typedef unsigned char u8;
typedef unsigned int u32;
typedef int i32;
typedef unsigned short u16;
typedef signed long i64;
typedef unsigned long u64;
typedef unsigned long usize;

/* The standard names that the files shared with the host write. */
typedef i64 int64_t;
typedef u64 uint64_t;
typedef i64 intptr_t;
typedef i32 int32_t;
typedef u32 uint32_t;
typedef u16 uint16_t;
typedef u8 uint8_t;
#define INT64_MAX ((i64)(~(u64)0 >> 1))
#define INT64_MIN (-INT64_MAX - 1)
#define UINT64_MAX (~(u64)0)
#define INT32_MAX 2147483647
#define INT32_MIN (-INT32_MAX - 1)

typedef struct fx_header {
    i64 rc;
    u16 tag;
    u16 words; /* a heap cell's block in 8-byte words if it is from a free list, else 0 */
    u32 refs;
} fx_header;

typedef struct fx_string {
    fx_header h;
    i64 len;
    char bytes[];
} fx_string;

#define LIST_WORDS 16
#define MIN_WORDS 3
#define HEAP_BYTES (64u * 1024u * 1024u)
#define DEVICE __attribute__((device))
#define GLOBAL extern DEVICE /* a constant is internal in C++ unless it says otherwise */

static DEVICE u8 fx_heap[HEAP_BYTES] __attribute__((aligned(16)));
static DEVICE usize heap_used;
static DEVICE fx_header *free_list[LIST_WORDS + 1];

/* Host-visible buffers, set by the kernel. */
static DEVICE char *fx_out;
static DEVICE i64 fx_out_cap, fx_out_len;
static DEVICE const char *fx_in;
static DEVICE i64 fx_in_len, fx_in_pos;
static DEVICE char *fx_err;
static DEVICE i64 fx_err_cap, fx_err_len;
static DEVICE i64 *fx_err_code;
static DEVICE i64 *fx_out_len_p;

extern "C" DEVICE i8 fx_u_main(void);

#pragma clang force_cuda_host_device begin
static void fx_copy(char *d, const char *s, i64 n) {
    for (i64 i = 0; i < n; i++) d[i] = s[i];
}

static i64 cstr_len(const char *s) {
    i64 n = 0;
    while (s[n]) n++;
    return n;
}

static bool bytes_eq(const char *a, const char *b, i64 n) {
    for (i64 i = 0; i < n; i++)
        if (a[i] != b[i]) return false;
    return true;
}

/* ---- stopping (fx_die and fx_panic_arith of the host) ---- */

/* Append `s[0..n)` to the error message, cut at the buffer's size. */
static void err_add(const char *s, i64 n) {
    if (n > fx_err_cap - 1 - fx_err_len) n = fx_err_cap - 1 - fx_err_len;
    if (n <= 0) return;
    fx_copy(fx_err + fx_err_len, s, n);
    fx_err_len += n;
    fx_err[fx_err_len] = 0;
}

/* End the program with `code`: the host prints the output so far and the error message. */
static void stop(int code) {
    *fx_out_len_p = fx_out_len;
    *fx_err_code = code;
    asm volatile("s_waitcnt vmcnt(0) expcnt(0) lgkmcnt(0)\ns_endpgm" ::: "memory");
    __builtin_unreachable();
}

static void fx_die(const char *msg, int code) {
    err_add(msg, cstr_len(msg));
    stop(code);
}

/* The program's native stack; the host launcher (`Gpu.hostSource`) asks for 8 KiB more, for a frame
   that crosses the limit and the runtime below it (at most 2.7 KB, `fx_show_f64`). */
#define STACK_BYTES 65536u

/* What `s32` counts for one byte of a lane's stack: 1 where the stack is flat scratch, a wave's lanes
   where it is a buffer. `llvm.stacksave` divides by the lanes on both, and makes a program that uses
   no stack pay for setting one up. */
#if defined(__GFX11__) || defined(__GFX12__) || defined(__gfx942__) || defined(__gfx950__)
#define STACK_SCALE 1u
#else
#define STACK_SCALE __builtin_amdgcn_wavefrontsize()
#endif

/* `opt` puts this at the entry of each program function that is still called after inlining
   (`Gpu.build`); the name is one LLVM's pass accepts for a function without arguments. It calls nothing, so a function that needs no stack
   still needs none. */
extern "C" __attribute__((always_inline)) void __cyg_profile_func_enter_bare(void) {
    u32 top;
    asm volatile("s_mov_b32 %0, s32" : "=s"(top));
    if (__builtin_expect(top > STACK_BYTES * STACK_SCALE, 0)) {
        __builtin_memcpy(fx_err, "stack overflow\0", 16);
        stop(102);
    }
}

/* A failed integer check at `main` (spec/effects.md Rule E3.6.j): kind 0 `Overflow`, 1
   `DivideByZero`, 2 `OutOfBounds` (spec/stdlib.md Rule S4.16.b), and the position `file:line:column`; status 101, as on the host. */
extern "C" void fx_panic_arith(i32 kind, fx_string *at) {
    const char *what = kind == 2 ? "index out of bounds" : kind ? "integer division by zero" : "arithmetic overflow";
    err_add("panic: ", 7);
    err_add(what, cstr_len(what));
    err_add(" at ", 4);
    err_add(at->bytes, at->len);
    stop(101);
}

/* A language panic (`unreachable`, an impossible constructor mapping): `message` is the text after
   `panic: `, a static string. */
extern "C" void fx_panic_message(fx_string *message) {
    err_add("panic: ", 7);
    err_add(message->bytes, message->len);
    stop(101);
}

extern "C" void fx_panic_begin(void) { err_add("panic: ", 7); }

extern "C" void fx_panic_end(void) { stop(101); }

extern "C" void fx_panic_decode(u64 offset) {
    char buf[32];
    int n = 0;
    u64 v = offset;
    if (v == 0) {
        buf[n++] = '0';
    } else {
        char tmp[32];
        int k = 0;
        while (v > 0) {
            tmp[k++] = (char)('0' + (v % 10));
            v /= 10;
        }
        while (k > 0) buf[n++] = tmp[--k];
    }
    err_add("panic: invalid UTF-8 at byte offset ", 36);
    err_add(buf, n);
    stop(101);
}

/* Code the compiler proved unreachable (fixed_rt.c): no checked build here, so nothing to test. */
extern "C" void fx_unreachable(void) {}

/* ---- heap cells: a free list per size, over the arena ---- */

static usize fx_arena(usize n) {
    usize at = (heap_used + 15) & ~(usize)15;
    if (at + n > HEAP_BYTES) fx_die("out of memory", 102);
    heap_used = at + n;
    return at;
}

/* A new block of `words` words from the arena; beyond LIST_WORDS it says `words` 0. */
static fx_header *block_new(usize words) {
    fx_header *h = (fx_header *)(fx_heap + fx_arena(8 * words));
    h->words = words > LIST_WORDS ? 0 : (u16)words;
    return h;
}

/* Give back the block of the dead cell `h`: onto the list of its size; a long block is kept. */
static void block_free(fx_header *h) {
    usize words = h->words;
    if (!words) return;
    *(fx_header **)(h + 1) = free_list[words];
    free_list[words] = h;
}

extern "C" void *fx_alloc(u32 tag, u32 refs, i64 payload) {
    usize words = (sizeof(fx_header) + (usize)payload + 7) / 8;
    if (words < MIN_WORDS) words = MIN_WORDS;
    fx_header *h = words <= LIST_WORDS ? free_list[words] : 0;
    if (h) free_list[words] = *(fx_header **)(h + 1);
    else h = block_new(words);
    h->rc = 1;
    h->tag = (u16)tag;
    h->refs = refs;
    return h;
}

/* The reference in payload slot `i`: every slot is 8 bytes wide (Rule CM3.3), read as 64 bits and
   converted to a pointer, as `fixed_rt.c` reads it. */
static inline fx_header *slot_at(fx_header *h, u32 i) { return (fx_header *)(usize)((const i64 *)(h + 1))[i]; }

extern "C" void fx_drop(fx_header *h);

/* Fields moved out of a cell taken apart (Rule PR6.1.a), as `fixed_rt.c` does them. */
static void drop_children_but(fx_header *h, u32 moved) {
    for (u32 refs = h->refs & ~moved; refs; refs &= refs - 1) fx_drop(slot_at(h, __builtin_ctz(refs)));
}

extern "C" void fx_dup(fx_header *h);

static void dup_moved(fx_header *h, u32 moved) {
    for (u32 refs = moved; refs; refs &= refs - 1) fx_dup(slot_at(h, __builtin_ctz(refs)));
}

/* One reference to `h` gone, where its count is not 1: never the last one. */
static void release_shared(fx_header *h) {
    if (h->rc > 1) h->rc--;
}

static fx_header *reclaim_but(fx_header *h, u32 moved) {
    drop_children_but(h, moved);
    h->refs = 0;
    return h;
}

extern "C" void *fx_reuse_excl(fx_header *h) { return reclaim_but(h, 0); }

extern "C" void *fx_reuse_excl_moved(fx_header *h, u32 moved) { return reclaim_but(h, moved); }

extern "C" void *fx_reuse_moved(fx_header *h, u32 moved) {
    if (h->rc == 1) return reclaim_but(h, moved);
    dup_moved(h, moved);
    release_shared(h);
    return 0;
}

extern "C" void *fx_reuse(fx_header *h) {
    if (h->rc == 1) return reclaim_but(h, 0);
    fx_drop(h);
    return 0;
}

extern "C" void *fx_alloc_at(void *token, u32 tag, u32 refs, i64 payload) {
    if (!token) return fx_alloc(tag, refs, payload);
    fx_header *h = (fx_header *)token;
    h->rc = 1;
    h->tag = (u16)tag; /* the block keeps its size */
    h->refs = refs;
    return h;
}

/* The same for a cell whose size only a run knows: that of the token may be too small, and is then left unused. */
extern "C" void *fx_alloc_fit(void *token, u32 tag, u32 refs, i64 payload) {
    fx_header *h = (fx_header *)token;
    return fx_alloc_at(h && 8 * (i64)h->words < (i64)sizeof(fx_header) + payload ? 0 : h, tag, refs, payload);
}

extern "C" void fx_dup(fx_header *h) {
    if (h && h->rc > 0) h->rc++;
}

/* `clone` of a cell (Rule MM5.5.a): the cell itself, consumed and returned. */
extern "C" void *fx_clone(void *p) { return p; }

/* Holes (spec/memory_management.md §7.1): NULL, which a drop skips. */
extern "C" void *fx_hole(void) { return 0; }

/* A pointer stored into a slot is its address zero-extended to 64 bits (Rule CM3.3). */
extern "C" void fx_fill(i64 *hole, void *v) { *hole = (i64)(usize)v; }

/* One reference to `h` (not NULL) gone: whether it was the last. */
static inline bool release(fx_header *h) { return h->rc >= 0 && --h->rc == 0; }

/* Cells whose count reached zero, waiting for free_cell, linked through their count words. */
static DEVICE fx_header *pending;

/* Release the children of the dead cell `h` but the one in its highest marked slot, which it
   returns (NULL if it has none): each other child whose count reaches zero waits on `pending`. */
static fx_header *release_children_but_last(fx_header *h) {
    u32 refs = h->refs;
    if (!refs) return 0;
    u32 hi = 31 - (u32)__builtin_clz(refs);
    fx_header *last = slot_at(h, hi);
    for (refs &= ~(1u << hi); refs; refs &= refs - 1) {
        fx_header *c = slot_at(h, __builtin_ctz(refs));
        if (!c || !release(c)) continue;
        c->rc = (i64)(usize)pending;
        pending = c;
    }
    return last;
}

/* Free a dead cell and its dead children in constant stack, as the host's free_cell does. */
static void free_cell(fx_header *h) {
    for (;;) {
        fx_header *last = release_children_but_last(h);
        block_free(h);
        if (last && release(last)) {
            h = last;
            continue;
        }
        if (!pending) return;
        h = pending;
        pending = (fx_header *)(usize)h->rc;
    }
}

extern "C" void fx_drop(fx_header *h) {
    if (h && release(h)) free_cell(h);
}

/* The end of a cell taken apart (Rule PR6.1.a), as `fixed_rt.c`'s `fx_drop_moved`. */
extern "C" void fx_drop_moved(fx_header *h, u32 moved) {
    if (h->rc == 1) {
        drop_children_but(h, moved);
        block_free(h);
        return;
    }
    if (h->rc < 1) return;
    release_shared(h);
    dup_moved(h, moved);
}

/* ---- the data stacks (Rules MM6.1, MM6.2), as `fixed_rt.c`'s, chunks from the arena ---- */

typedef struct fx_chunk {
    struct fx_chunk *prev, *next;
    char *limit, *used;
    char data[];
} fx_chunk;

typedef struct fx_area {
    char *top, *limit;
    fx_chunk *chunk;
} fx_area;

/* The IR names `fx_frame_a`, `fx_frame_b` and the witnesses below as generic-address globals; `llvm-link`
   casts its references to the device address space these definitions take. */
extern "C" {
DEVICE fx_area fx_frame_a;
DEVICE fx_area fx_frame_b;
}

extern "C" fx_area *fx_frame_own(fx_area *dest) { return dest == &fx_frame_a ? &fx_frame_b : &fx_frame_a; }

/* A new chunk of at least `n` bytes, linked in after `prev`: twice its
   size, or 4 KiB for the first. */
static fx_chunk *chunk_new(fx_chunk *prev, usize n) {
    usize size = prev ? 2 * (usize)(prev->limit - prev->data) : 4096;
    while (size < n) size *= 2;
    fx_chunk *c = (fx_chunk *)(fx_heap + fx_arena(sizeof(fx_chunk) + size));
    c->prev = prev;
    c->next = 0;
    c->limit = c->data + size;
    if (prev) prev->next = c;
    return c;
}

/* Continue in the chunk kept after the current one if it holds `n` bytes, else in a new one
   (the arena keeps the old). */
static void frame_next(fx_area *a, usize n) {
    fx_chunk *c = a->chunk ? a->chunk->next : 0;
    if (!c || (usize)(c->limit - c->data) < n) c = chunk_new(a->chunk, n);
    if (a->chunk) a->chunk->used = a->top;
    a->chunk = c;
    a->top = c->data;
    a->limit = c->limit;
}

static char *frame_bump(fx_area *a, usize n) {
    n = (n + 7) & ~(usize)7;
    if ((usize)(a->limit - a->top) < n) frame_next(a, n);
    char *p = a->top;
    a->top += n;
    return p;
}

extern "C" void *fx_frame_alloc(fx_area *a, u32 tag, u32 refs, i64 payload) {
    fx_header *h = (fx_header *)frame_bump(a, sizeof(fx_header) + (usize)payload);
    h->rc = -1;
    h->tag = (u16)tag;
    h->words = 0;
    h->refs = refs;
    return h;
}

extern "C" void *fx_dest_alloc(fx_area *dest, u32 tag, u32 refs, i64 payload) {
    return dest ? fx_frame_alloc(dest, tag, refs, payload) : fx_alloc(tag, refs, payload);
}

/* The loop that fills an array, on the one work item there is (fixed_rt.c runs it in parallel lanes). */
extern "C" void *fx_lanes(void *, i64 from, i64 to, void *(*run)(const void *, i64, i64), const void *env, void *) {
    return run(env, from, to);
}

/* Independent calls: the program runs them itself, one after another. */
typedef i64 fx_results[64];
extern "C" DEVICE fx_results fx_forked;
extern "C" i64 fx_fork(void (*)(const void *, i64, i64 *, void *), const void *, i64, i32, void *, void *) { return 0; }

extern "C" void *fx_frame_alloc_bare(fx_area *a, u32 tag, u32 refs, i64 payload) {
    u16 *d = (u16 *)frame_bump(a, 8 + (usize)payload);
    d[0] = (u16)tag;
    d[1] = 0;
    *(u32 *)(d + 2) = refs;
    return d;
}

static bool in_chunk(const fx_chunk *c, const char *p) {
    return (usize)p >= (usize)c->data && (usize)p <= (usize)c->limit;
}

extern "C" void fx_frame_reset(fx_area *a, char *mark) {
    while (!in_chunk(a->chunk, mark)) a->chunk = a->chunk->prev;
    a->top = mark;
    a->limit = a->chunk->limit;
}

/* ---- value witnesses and sizes (Rules CM3.9, CM4.1, MM7.3): fixed_rt_size.h, shared with the host ---- */

extern "C" void fx_imm_keep(i64 v) { (void)v; }
extern "C" i64 fx_imm_copy(i64 v) { return v; }
extern "C" void fx_ref_dup(i64 v) { fx_dup((fx_header *)(usize)v); }
extern "C" void fx_ref_drop(i64 v) { fx_drop((fx_header *)(usize)v); }
extern "C" i64 fx_ref_copy(i64 v) {
    (void)v;
    fx_die("internal error: no copy of a reference of unknown type", 103);
    return 0;
}

static void *room(i64 bytes) { return fx_heap + fx_arena((usize)bytes); }

extern "C" {
#include "fixed_rt_size.h"
}

extern "C" double fx_u64_to_f64(u64 n) { return (double)n; }
extern "C" float fx_u64_to_f32(u64 n) { return (float)n; }
extern "C" u64 fx_f64_to_u64(double x) { return (u64)x; }
extern "C" u64 fx_f32_to_u64(float x) { return (u64)x; }

/* ---- diagnostic channel (spec/diagnostics.md): the device runtime has no standard error; the
   diagnostic sinks are accepted but write nothing on amdgcn (reported as a gap in the plan). ---- */
extern "C" void fx_diag_text(fx_string *s) { (void)s; }
extern "C" void fx_diag_string(fx_string *s) { (void)s; }
extern "C" void fx_diag_int(i64 v, i32 bits, i32 signed_value) { (void)v; (void)bits; (void)signed_value; }
extern "C" void fx_diag_bool(bool v) { (void)v; }
extern "C" void fx_diag_char(u32 c) { (void)c; }
extern "C" void fx_diag_f64(double v) { (void)v; }
extern "C" void fx_diag_raw(i64 v) { (void)v; }
extern "C" void fx_diag_witness(i64 v, const fx_witness *w) {
    if (w && w->kind && w->diag) w->diag(v);
    else fx_diag_raw(v);
}
extern "C" void fx_diag_closure(fx_header *h) { (void)h; }
extern "C" DEVICE const int64_t fx_diag_fn_count = 0;

/* ---- capability tables built at run time (Rule CM4.2), interned in the arena ---- */

typedef struct fx_table_key {
    const void *layout;
    i64 entries, n;
    void **table;
} fx_table_key;

static DEVICE fx_table_key *tables;
static DEVICE usize tables_cap, tables_len;

static usize table_hash(const void *layout, i64 n, void *const *args) {
    usize h = (usize)layout * 0x9E3779B97F4A7C15u;
    for (i64 i = 0; i < n; i++) h = (h ^ (usize)args[i]) * 0x100000001B3u;
    return h;
}

static void *const *table_args(const fx_table_key *k) { return k->table + 2 * k->entries; }

static bool table_is(const fx_table_key *k, const void *layout, i64 n, void *const *args) {
    if (k->layout != layout || k->n != n) return false;
    for (i64 i = 0; i < n; i++)
        if (table_args(k)[i] != args[i]) return false;
    return true;
}

static usize table_slot(const void *layout, i64 n, void *const *args) {
    usize i = table_hash(layout, n, args) & (tables_cap - 1);
    while (tables[i].layout && !table_is(&tables[i], layout, n, args)) i = (i + 1) & (tables_cap - 1);
    return i;
}

/* `n` pointers from the arena, zeroed. */
static void **arena_ptrs(usize n) {
    void **p = (void **)(fx_heap + fx_arena(n * sizeof(void *)));
    for (usize i = 0; i < n; i++) p[i] = 0;
    return p;
}

static void tables_grow(void) {
    fx_table_key *old = tables;
    usize old_cap = tables_cap;
    tables_cap = old_cap ? 2 * old_cap : 64;
    tables = (fx_table_key *)arena_ptrs(tables_cap * (sizeof(fx_table_key) / sizeof(void *)));
    for (usize i = 0; i < old_cap; i++)
        if (old[i].layout) tables[table_slot(old[i].layout, old[i].n, table_args(&old[i]))] = old[i];
}

extern "C" void *fx_table(const void *layout, i64 entries, i64 n, ...) {
    void *args[64];
    if (n > 64) fx_die("internal error: a table built at run time with more than 64 arguments", 103);
    va_list ap;
    va_start(ap, n);
    for (i64 i = 0; i < n; i++) args[i] = va_arg(ap, void *);
    va_end(ap);
    if (2 * (tables_len + 1) > tables_cap) tables_grow();
    usize i = table_slot(layout, n, args);
    if (tables[i].layout) return tables[i].table;
    void **t = arena_ptrs((usize)(2 * entries + n));
    for (i64 j = 0; j < 2 * entries; j++) t[j] = ((void *const *)layout)[j];
    for (i64 j = 0; j < n; j++) t[2 * entries + j] = args[j];
    tables[i] = fx_table_key{layout, entries, n, t};
    tables_len++;
    return t;
}

/* ---- abort (slice §4.6), suppressed failures as on the host ----

   As `fixed_rt.c`, with fixed capacities instead of `realloc`: 32 suspended cleanups, 32 running clauses and 8
   failures attached to one (more ends the program, status 102).
   ponytail: fixed device arrays; an arena-backed list if deeper nesting or more suppressed failures show up. */

#define FX_SUPPRESSED 8
#define FX_NESTED 32

typedef struct {
    bool is_decode;
    bool owned; /* the payload has a release (`fx_abort_owned`), as in fixed_rt.c */
    i64 effect;
    void *payload;
    const fx_witness *w;
    i32 kind;
    fx_string *at;
    u64 offset;
} fx_occurrence;

typedef struct {
    bool aborting;
    fx_occurrence o;
    fx_occurrence suppressed[FX_SUPPRESSED];
    i64 suppressed_len;
} fx_failure;

static DEVICE bool aborting;
static DEVICE fx_failure abort_now;
#define abort_effect abort_now.o.effect
#define abort_payload abort_now.o.payload
#define abort_kind abort_now.o.kind
#define abort_at abort_now.o.at
#define abort_is_decode abort_now.o.is_decode
#define abort_offset abort_now.o.offset

static void payload_release(void *p, const fx_witness *w) {
    if (w && w->kind) w->drop((i64)(usize)p);
}

static void suppress(fx_failure *f, fx_occurrence o) {
    if (f->suppressed_len == FX_SUPPRESSED) fx_die("too many failures during cleanup", 102);
    f->suppressed[f->suppressed_len++] = o;
}

static fx_failure failure_take(void) {
    fx_failure f = abort_now;
    f.aborting = aborting;
    aborting = false;
    abort_now = fx_failure{};
    return f;
}

static void failure_put(const fx_failure &f) {
    abort_now = f;
    aborting = f.aborting;
}

extern "C" void fx_abort(i64 effect, void *payload, const fx_witness *w) {
    aborting = true;
    abort_now.o = fx_occurrence{false, false, effect, payload, w, 0, 0, 0};
}

extern "C" void fx_abort_owned(i64 effect, void *payload, const fx_witness *w) {
    fx_abort(effect, payload, w);
    abort_now.o.owned = true;
}

extern "C" bool fx_aborting(void) { return aborting; }

extern "C" void fx_abort_arith(i64 effect, i32 kind, fx_string *at) {
    fx_abort(effect, 0, 0);
    abort_kind = kind;
    abort_at = at;
}

extern "C" void fx_abort_decode(i64 effect, u64 offset) {
    fx_abort(effect, (void *)(usize)offset, 0);
    abort_is_decode = true;
    abort_offset = offset;
}

static DEVICE fx_failure abort_kept[FX_NESTED];
static DEVICE i64 abort_kept_len;

extern "C" void fx_abort_suspend(void) {
    if (abort_kept_len == FX_NESTED) fx_die("cleanup nested too deeply", 102);
    abort_kept[abort_kept_len++] = failure_take();
}

extern "C" void fx_abort_resume(void) {
    fx_failure kept = abort_kept[--abort_kept_len];
    if (!kept.aborting) return;
    if (aborting) {
        fx_failure later = failure_take();
        suppress(&kept, later.o);
        for (i64 i = 0; i < later.suppressed_len; i++) suppress(&kept, later.suppressed[i]);
    }
    failure_put(kept);
}

extern "C" void fx_abort_rejoin(void) {}

/* The current handlers, as in fixed_rt.c, with room for 4096 operations of handlers around running calls. */
struct fx_evidence {
    i64 effect, op;
    fx_header *clause;
    i64 next, rest;
};
static DEVICE fx_evidence evidence[4096];
static DEVICE i64 evidence_len, evidence_now;

extern "C" i64 fx_ev_now(void) { return evidence_now; }

extern "C" i64 fx_ev_depth(void) { return evidence_len << 32 | evidence_now; }

extern "C" i64 fx_ev_enter(i64 rest) {
    i64 saved = fx_ev_depth();
    evidence_now = rest;
    return saved;
}

extern "C" void fx_ev_put(i64 effect, i64 op, fx_header *clause, i64 rest) {
    if (evidence_len == 4096) fx_die("handlers nested too deeply", 102);
    evidence[evidence_len] = {effect, op, clause, evidence_now, rest};
    evidence_now = ++evidence_len;
}

extern "C" void fx_ev_leave(i64 saved) {
    while (evidence_len > saved >> 32) fx_drop(evidence[--evidence_len].clause);
    evidence_now = saved & 0xffffffff;
}

static fx_evidence *evidence_of(i64 effect, i64 op) {
    for (i64 i = evidence_now; i; i = evidence[i - 1].next) {
        fx_evidence *e = &evidence[i - 1];
        bool tagged = (uint64_t)e->effect >> 32 && (uint64_t)effect >> 32;
        if (e->op == op && (tagged ? e->effect == effect : (e->effect & 0xffffffff) == (effect & 0xffffffff))) return e;
    }
    fx_die("internal error: a function value performs an effect that no handler around its call handles", 103);
    return 0;
}

extern "C" fx_header *fx_ev_get(i64 effect, i64 op) {
    fx_header *clause = evidence_of(effect, op)->clause;
    fx_dup(clause);
    return clause;
}

extern "C" i64 fx_ev_rest(i64 known, i64 effect, i64 op) {
    i64 rest = evidence_of(effect, op)->rest;
    return rest < known ? rest : known;
}

/* Handler snapshots for yield-bubbling (Rule E7.8), as in fixed_rt.c: a list of heap cells holding
   effect, op, clause (ref), next snapshot cell (ref), and the packed rest/next/current-handler links,
   carrying the outer entries the links name and a header-only cell for an empty narrowed snapshot. */
#define SNAP_LINK_BITS 21
#define SNAP_LINK_LIMIT (((i64)1 << SNAP_LINK_BITS) - 1)
#define SNAP_HEADER_BIT ((i64)((u64)1 << 63))

static DEVICE i64 snap_off[4097];
static DEVICE i64 snap_queue[4097];

static inline i64 snap_unlink(i64 enc, i64 new_base, i64 restore_now) {
    if (enc == 0) return 0;
    if (enc == SNAP_LINK_LIMIT) return restore_now;
    return new_base + enc;
}

static inline void snap_include(i64 at, i64 n, i64 prev_now, i64 *tail) {
    if (at <= 0 || at > n || at == prev_now || snap_off[at]) return;
    snap_off[at] = 1;
    snap_queue[(*tail)++] = at;
}

static inline i64 snap_map(i64 at, i64 prev_now, i64 n) {
    if (at == 0) return 0;
    if (at == prev_now) return SNAP_LINK_LIMIT;
    if (at > 0 && at <= n && snap_off[at]) return snap_off[at];
    return SNAP_LINK_LIMIT;
}

extern "C" fx_header *fx_ev_snapshot(i64 saved_depth) {
    i64 base = saved_depth >> 32;
    i64 prev_now = saved_depth & 0xffffffff;
    if (evidence_len <= base && evidence_now == prev_now) return 0;
    i64 n = evidence_len;
    for (i64 i = 0; i <= n; i++) snap_off[i] = 0;
    i64 tail = 0;
    for (i64 i = base + 1; i <= n; i++) snap_include(i, n, prev_now, &tail);
    snap_include(evidence_now, n, prev_now, &tail);
    for (i64 qhead = 0; qhead < tail; qhead++) {
        fx_evidence *e = &evidence[snap_queue[qhead] - 1];
        snap_include(e->next, n, prev_now, &tail);
        snap_include(e->rest, n, prev_now, &tail);
    }
    i64 count = 0;
    for (i64 i = 1; i <= n; i++)
        if (snap_off[i]) snap_off[i] = ++count;
    if (count >= SNAP_LINK_LIMIT) fx_die("handlers nested too deeply", 102);
    i64 head = snap_map(evidence_now, prev_now, n);
    if (count == 0) {
        fx_header *cell = (fx_header *)fx_alloc(0, (1u << 2) | (1u << 3), 5 * 8);
        i64 *p = (i64 *)(cell + 1);
        p[0] = 0;
        p[1] = 0;
        p[2] = 0;
        p[3] = 0;
        p[4] = SNAP_HEADER_BIT | head;
        return cell;
    }
    fx_header *list = 0;
    for (i64 i = n; i >= 1; i--) {
        if (!snap_off[i]) continue;
        fx_evidence *e = &evidence[i - 1];
        i64 rest = snap_map(e->rest, prev_now, n);
        i64 next = snap_map(e->next, prev_now, n);
        fx_header *cell = (fx_header *)fx_alloc(0, (1u << 2) | (1u << 3), 5 * 8);
        i64 *p = (i64 *)(cell + 1);
        p[0] = e->effect;
        p[1] = e->op;
        p[2] = (i64)(usize)e->clause;
        p[3] = (i64)(usize)list;
        p[4] = rest | (next << SNAP_LINK_BITS) | (head << (2 * SNAP_LINK_BITS));
        fx_dup(e->clause);
        list = cell;
    }
    return list;
}

extern "C" i64 fx_ev_restore(fx_header *snap) {
    i64 saved = fx_ev_depth();
    if (!snap) return saved;
    i64 new_base = evidence_len;
    i64 restore_now = evidence_now;
    i64 head = 0;
    bool first = true;
    for (fx_header *cell = snap; cell; cell = slot_at(cell, 3)) {
        const i64 *p = (const i64 *)(cell + 1);
        i64 packed = p[4];
        if (packed < 0) {
            head = packed & SNAP_LINK_LIMIT;
            first = false;
            break;
        }
        i64 rest = packed & SNAP_LINK_LIMIT;
        i64 next = (packed >> SNAP_LINK_BITS) & SNAP_LINK_LIMIT;
        i64 head_now = (packed >> (2 * SNAP_LINK_BITS)) & SNAP_LINK_LIMIT;
        if (first) {
            head = head_now;
            first = false;
        }
        if (evidence_len == 4096) fx_die("handlers nested too deeply", 102);
        fx_header *clause = slot_at(cell, 2);
        fx_dup(clause);
        evidence[evidence_len++] = {p[0], p[1], clause, snap_unlink(next, new_base, restore_now),
                                    snap_unlink(rest, new_base, restore_now)};
    }
    evidence_now = snap_unlink(head, new_base, restore_now);
    return saved;
}

/* Yield-bubbling state for multi-shot continuations, as in fixed_rt.c (one work item). */
static DEVICE i64 prompt_seq;
static DEVICE bool yielding;
static DEVICE i64 yield_prompt;
static DEVICE fx_header *yield_k;
static DEVICE fx_header *yield_clause;

extern "C" i64 fx_prompt_next(void) { return ++prompt_seq; }

extern "C" void fx_yield_start(i64 prompt, fx_header *clause) {
    yielding = true;
    yield_prompt = prompt;
    yield_clause = clause;
    yield_k = 0;
}

extern "C" bool fx_yielding(void) { return yielding; }

extern "C" bool fx_unwinding(void) { return aborting || yielding; }

extern "C" fx_header *fx_yield_take(void) {
    fx_header *k = yield_k;
    yield_k = 0;
    return k;
}

extern "C" void fx_yield_put(fx_header *frame) { yield_k = frame; }

extern "C" bool fx_yield_catch(i64 prompt) { return yielding && yield_prompt == prompt; }

extern "C" fx_header *fx_yield_clause(void) {
    fx_header *clause = yield_clause;
    yield_clause = 0;
    yield_prompt = 0;
    yielding = false;
    return clause;
}

static DEVICE fx_failure caught[FX_NESTED];
static DEVICE i64 caught_len;

extern "C" i64 fx_abort_caught_depth(void) { return caught_len; }

extern "C" void fx_abort_caught_end(i64 depth) {
    while (caught_len > depth) {
        fx_failure *f = &caught[--caught_len];
        payload_release(f->o.payload, f->o.w);
        for (i64 i = 0; i < f->suppressed_len; i++) {
            if (f->suppressed[i].owned)
                fx_die("a suppressed failure's payload needs a release that its receiving clause cannot run", 105);
            payload_release(f->suppressed[i].payload, f->suppressed[i].w);
        }
    }
}

/* As in fixed_rt.c: the effect's symbol in the low 32 bits, the instance's tag (0: not known) in the high 32. */
static bool effect_matches(i64 failed, i64 effect) {
    if (((u64)effect >> 32) == 0) return (failed & 0xffffffff) == effect;
    if (failed == effect) return true;
    if (((u64)failed >> 32) == 0 && failed == (effect & 0xffffffff))
        fx_die("a failure whose effect instance is not known reached a handler that tells instances apart", 104);
    return false;
}

extern "C" bool fx_abort_catch(i64 effect, i64 depth) {
    fx_abort_caught_end(depth);
    if (!aborting || !effect_matches(abort_effect, effect)) return false;
    if (caught_len == FX_NESTED) fx_die("handler clauses nested too deeply", 102);
    caught[caught_len++] = failure_take();
    return true;
}

extern "C" void *fx_abort_payload(void) {
    fx_failure *f = &caught[caught_len - 1];
    void *p = f->o.payload;
    f->o.payload = 0;
    f->o.w = 0;
    return p;
}

extern "C" i64 fx_abort_suppressed_count(void) { return caught_len ? caught[caught_len - 1].suppressed_len : 0; }

static fx_occurrence *suppressed_at(i64 i) {
    if (i < 0 || i >= fx_abort_suppressed_count()) fx_die("internal error: no such suppressed failure", 103);
    return &caught[caught_len - 1].suppressed[i];
}

extern "C" i64 fx_abort_suppressed_effect(i64 i) { return suppressed_at(i)->effect; }
extern "C" void *fx_abort_suppressed_payload(i64 i) { return suppressed_at(i)->payload; }
extern "C" const fx_witness *fx_abort_suppressed_witness(i64 i) { return suppressed_at(i)->w; }

/* `Fail.suppressed()` entries, as in fixed_rt.c. */
extern "C" void *fx_suppressed_entry(i64 i) {
    fx_occurrence *o = suppressed_at(i);
    bool ref = o->w && o->w->kind;
    fx_header *h = (fx_header *)fx_alloc(0, ref ? 1u : 0u, 2 * sizeof(i64));
    i64 *slots = (i64 *)(h + 1);
    slots[0] = (i64)(usize)o->payload;
    slots[1] = o->effect;
    if (ref) o->w->dup(slots[0]);
    return h;
}

extern "C" i64 fx_suppressed_effect(fx_header *e) { return ((i64 *)(e + 1))[1]; }

extern "C" bool fx_suppressed_is(fx_header *e, i64 effect) {
    return effect_matches(((i64 *)(e + 1))[1], effect);
}

extern "C" void *fx_suppressed_payload(fx_header *e) {
    i64 p = ((i64 *)(e + 1))[0];
    if (e->refs & 1u) fx_dup((fx_header *)(usize)p);
    return (void *)(usize)p;
}

/* Suppressed payloads a receiving clause owns, as in fixed_rt.c. */
static DEVICE fx_occurrence obligations[FX_NESTED * FX_SUPPRESSED];
static DEVICE i64 obligations_len;

extern "C" i64 fx_abort_obligations(void) {
    i64 base = obligations_len;
    if (!caught_len) return base;
    fx_failure *f = &caught[caught_len - 1];
    for (i64 i = 0; i < f->suppressed_len; i++) {
        if (obligations_len == FX_NESTED * FX_SUPPRESSED) fx_die("too many failures during cleanup", 102);
        obligations[obligations_len++] = f->suppressed[i];
    }
    f->suppressed_len = 0;
    return base;
}

extern "C" bool fx_obligation_more(i64 base) { return obligations_len > base; }

extern "C" bool fx_obligation_is(i64 effect) {
    if (!obligations_len) fx_die("internal error: no suppressed payload to release", 103);
    return effect_matches(obligations[obligations_len - 1].effect, effect);
}

extern "C" void *fx_obligation_take(void) {
    if (!obligations_len) fx_die("internal error: no suppressed payload to release", 103);
    return obligations[--obligations_len].payload;
}

extern "C" void fx_obligation_drop(void) {
    if (!obligations_len) fx_die("internal error: no suppressed payload to release", 103);
    fx_occurrence *o = &obligations[--obligations_len];
    if (o->owned) fx_die("a suppressed failure's payload needs a release that its receiving clause cannot run", 105);
    payload_release(o->payload, o->w);
}

extern "C" void fx_obligation_orphan(void) {
    fx_die("a suppressed failure's payload needs a release that its receiving clause cannot run", 105);
}

/* ---- strings ---- */

static fx_string *str_new(i64 len) {
    fx_string *s = (fx_string *)fx_alloc(0, 0, sizeof(i64) + (usize)len + 1);
    s->len = len;
    s->bytes[len] = 0;
    return s;
}

static fx_string *str_of(const char *c, i64 len) {
    fx_string *s = str_new(len);
    fx_copy(s->bytes, c, len);
    return s;
}

extern "C" fx_string *fx_str_concat(fx_string *a, fx_string *b) {
    fx_string *s = str_new(a->len + b->len);
    fx_copy(s->bytes, a->bytes, a->len);
    fx_copy(s->bytes + a->len, b->bytes, b->len);
    return s;
}

extern "C" bool fx_str_eq(fx_string *a, fx_string *b) {
    return a->len == b->len && bytes_eq(a->bytes, b->bytes, a->len);
}

extern "C" i32 fx_str_cmp(fx_string *a, fx_string *b) {
    i64 n = a->len < b->len ? a->len : b->len;
    int c = 0;
    for (i64 i = 0; i < n && !c; i++) c = (u8)a->bytes[i] - (u8)b->bytes[i];
    return c != 0 ? (c < 0 ? -1 : 1) : (a->len < b->len ? -1 : a->len > b->len ? 1 : 0);
}

/* ---- console ---- */

extern "C" void fx_print_line(fx_string *s) {
    if (fx_out_len + s->len + 1 > fx_out_cap) fx_die("output buffer overflow", 102);
    fx_copy(fx_out + fx_out_len, s->bytes, s->len);
    fx_out_len += s->len;
    fx_out[fx_out_len++] = '\n';
}

extern "C" void fx_write_byte(u8 b) {
    if (fx_out_len >= fx_out_cap) fx_die("output buffer overflow", 102);
    fx_out[fx_out_len++] = (char)b;
}

static i64 utf8_first_invalid(const u8 *b, i64 len) {
    i64 i = 0;
    while (i < len) {
        u8 c = b[i];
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

extern "C" fx_string *fx_read_bytes(void) {
    i64 start = fx_in_pos;
    while (fx_in_pos < fx_in_len && fx_in[fx_in_pos] != '\n') fx_in_pos++;
    i64 end = fx_in_pos;
    if (fx_in_pos < fx_in_len) fx_in_pos++;
    while (end > start && fx_in[end - 1] == '\r') end--;
    return str_of(fx_in + start, end - start);
}

extern "C" fx_string *fx_read_all(void) {
    i64 start = fx_in_pos;
    fx_in_pos = fx_in_len;
    return str_of(fx_in + start, fx_in_len - start);
}

extern "C" fx_string *fx_str_from_utf8(i64 decode_effect, fx_string *b) {
    i64 bad = utf8_first_invalid((const u8 *)b->bytes, b->len);
    if (bad >= 0) {
        fx_drop(&b->h);
        fx_abort_decode(decode_effect, (u64)bad);
        return 0;
    }
    return b;
}

extern "C" fx_string *fx_read_line(i64 decode_effect) {
    return fx_str_from_utf8(decode_effect, fx_read_bytes());
}

extern "C" u64 fx_bytes_len(fx_string *b) { return (u64)b->len; }

extern "C" bool fx_bytes_is_empty(fx_string *b) { return b->len == 0; }

extern "C" u8 fx_bytes_head(fx_string *b) { return b->len > 0 ? (u8)b->bytes[0] : 0; }

extern "C" fx_string *fx_bytes_tail(fx_string *b) {
    return b->len > 1 ? str_of(b->bytes + 1, b->len - 1) : str_new(0);
}

extern "C" fx_string *fx_bytes_empty(void) { return str_new(0); }

/* ---- the packed array (Array of A), the host's cell and contracts; no counters ---- */

typedef fx_string fx_array;

extern "C" fx_array *fx_array_new(i64 len, i64 width) {
    if (width > 8) fx_die("an array of references is not supported yet", 103);
    if ((u64)len > (u64)HEAP_BYTES / (u64)width) fx_die("out of memory", 102);
    fx_array *a = (fx_array *)fx_alloc(0, 0, 8 + len * width + 1);
    a->bytes[len * width] = 0; /* the caller sets the elements, as on the host */
    a->len = len;
    return a;
}

extern "C" i64 fx_array_len(fx_array *a) { return a->len; }

extern "C" fx_array *fx_array_own(fx_array *a, i64 width) {
    if (a->h.rc == 1) return a;
    fx_array *c = fx_array_new(a->len, width);
    fx_copy(c->bytes, a->bytes, a->len * width);
    fx_drop(&a->h);
    return c;
}

extern "C" fx_array *fx_array_alone(fx_array *a, i64) { return a; }

extern "C" u16 fx_array_get_u16le(fx_array *a, i64 at) {
    return (u16)((u8)a->bytes[at] | ((u8)a->bytes[at + 1] << 8));
}

extern "C" float fx_array_get_f32le(fx_array *a, i64 at) {
    u32 bits = (u32)(u8)a->bytes[at] | ((u32)(u8)a->bytes[at + 1] << 8) | ((u32)(u8)a->bytes[at + 2] << 16) |
               ((u32)(u8)a->bytes[at + 3] << 24);
    return __builtin_bit_cast(float, bits);
}

static bool array_out_bytes(fx_array *a, i64 at, i64 width, i64 size, i64 effect, fx_string *pos) {
    u64 total = (u64)(a->len * width);
    if ((u64)at <= total && total - (u64)at >= (u64)size) return false;
    fx_abort_arith(effect, 2, pos);
    return true;
}

extern "C" u16 fx_array_u16le(fx_array *a, i64 at, i64 width, i64 effect, fx_string *pos) {
    return array_out_bytes(a, at, width, 2, effect, pos) ? 0 : fx_array_get_u16le(a, at);
}

extern "C" float fx_array_f32le(fx_array *a, i64 at, i64 width, i64 effect, fx_string *pos) {
    return array_out_bytes(a, at, width, 4, effect, pos) ? 0 : fx_array_get_f32le(a, at);
}

extern "C" u8 fx_array_get_8(fx_array *a, i64 i) { return ((u8 *)a->bytes)[i]; }
extern "C" void fx_array_put_8(fx_array *a, i64 i, u8 v) { ((u8 *)a->bytes)[i] = v; }

extern "C" bool fx_array_get_bool(fx_array *a, i64 i) { return ((u8 *)a->bytes)[i] != 0; }
extern "C" void fx_array_put_bool(fx_array *a, i64 i, bool v) { ((u8 *)a->bytes)[i] = v; }

extern "C" u16 fx_array_get_16(fx_array *a, i64 i) { return ((u16 *)a->bytes)[i]; }
extern "C" void fx_array_put_16(fx_array *a, i64 i, u16 v) { ((u16 *)a->bytes)[i] = v; }

extern "C" u32 fx_array_get_32(fx_array *a, i64 i) { return ((u32 *)a->bytes)[i]; }
extern "C" void fx_array_put_32(fx_array *a, i64 i, u32 v) { ((u32 *)a->bytes)[i] = v; }

extern "C" u64 fx_array_get_64(fx_array *a, i64 i) { return ((u64 *)a->bytes)[i]; }
extern "C" void fx_array_put_64(fx_array *a, i64 i, u64 v) { ((u64 *)a->bytes)[i] = v; }

extern "C" float fx_array_get_f32(fx_array *a, i64 i) { return ((float *)a->bytes)[i]; }
extern "C" void fx_array_put_f32(fx_array *a, i64 i, float v) { ((float *)a->bytes)[i] = v; }

extern "C" double fx_array_get_f64(fx_array *a, i64 i) { return ((double *)a->bytes)[i]; }
extern "C" void fx_array_put_f64(fx_array *a, i64 i, double v) { ((double *)a->bytes)[i] = v; }

extern "C" u64 fx_array_get_slot(fx_array *a, i64 i, i64 width) {
    u64 v = 0;
    for (i64 k = 0; k < width; k++) v |= (u64)(u8)a->bytes[i * width + k] << (8 * k);
    return v;
}
extern "C" void fx_array_put_slot(fx_array *a, i64 i, u64 v, i64 width) {
    for (i64 k = 0; k < width; k++) a->bytes[i * width + k] = (char)(v >> (8 * k));
}

extern "C" fx_string *fx_bytes_cons(u8 h, fx_string *t) {
    fx_string *s = str_new(t->len + 1);
    s->bytes[0] = (char)h;
    if (t->len > 0) fx_copy(s->bytes + 1, t->bytes, t->len);
    return s;
}

/* ---- integer parsing (spec/stdlib.md Rule S4.9.b) ---- */

enum { PARSE_OK, PARSE_INVALID, PARSE_OUT_OF_RANGE };
static DEVICE int parse_status;

static bool is_digit(char c) { return (u8)(c - '0') <= 9; }

/* A range of bytes, `p` up to `end`; a scan that fails gives `p` NULL. */
typedef struct text {
    const char *p, *end;
} text;

static text text_of(const fx_string *s) { return text{s->bytes, s->bytes + s->len}; }

/* `t` after its leading decimal digits, at least one, or failed. */
static text digits(text t) {
    const char *q = t.p;
    while (q < t.end && is_digit(*q)) q++;
    return text{q > t.p ? q : 0, t.end};
}

/* Whether `t` has not failed and starts with `c`. */
static bool starts(text t, char c) { return t.p && t.p < t.end && *t.p == c; }

/* `t` after its first byte. */
static text skip(text t) { return text{t.p + 1, t.end}; }

/* The value of the decimal digits `t`: PARSE_INVALID unless they are one digit or more,
   PARSE_OUT_OF_RANGE above `limit`. */
static int decimal_value(text t, u64 limit, u64 *out) {
    if (digits(t).p != t.end) return PARSE_INVALID;
    u64 v = 0;
    for (const char *d = t.p; d < t.end; d++) {
        unsigned digit = (u8)*d - '0';
        if (v > (limit - digit) / 10) return PARSE_OUT_OF_RANGE;
        v = v * 10 + digit;
    }
    *out = v;
    return PARSE_OK;
}

extern "C" i64 fx_parse_int(fx_string *s, i32 bits, i32 sign) {
    bool neg = sign && s->len > 0 && s->bytes[0] == '-';
    u64 top = bits == 64 ? ~(u64)0 : ((u64)1 << bits) - 1;
    u64 limit = sign ? (top >> 1) + neg : top;
    u64 v = 0;
    parse_status = decimal_value(text{s->bytes + neg, s->bytes + s->len}, limit, &v);
    if (parse_status != PARSE_OK) return 0;
    return neg ? (i64)(0 - v) : (i64)v;
}

extern "C" bool fx_parse_ok(void) { return parse_status == PARSE_OK; }

extern "C" bool fx_parse_out_of_range(void) { return parse_status == PARSE_OUT_OF_RANGE; }

/* ---- decimals (cap Decimal on data BigDecimal, spec/stdlib.md §4.15): fixed_rt_decimal.h, the
   host's, and its hooks without libc. A digit buffer that grows takes a new block of the arena,
   which is never returned. ---- */

/* Whether `q`, which may be NULL, is before `end` at one of the bytes `cs`. */
static bool next_is(const char *q, const char *end, const char *cs) {
    if (q == 0 || q >= end) return false;
    for (; *cs; cs++)
        if (*q == *cs) return true;
    return false;
}

/* The end of the decimal digits at `q`, at least one, or NULL. */
static const char *digits(const char *q, const char *end) { return q == 0 ? 0 : digits(text{q, end}).p; }

extern "C" {
#include "fixed_rt_decimal.h"
}

static void bd_reserve(bigdec *x, i64 n) {
    if (n <= x->cap) return;
    i64 cap = n < 32 ? 32 : 2 * n;
    char *d = (char *)(fx_heap + fx_arena((usize)cap));
    fx_copy(d, x->d, x->n);
    x->d = d;
    x->cap = cap;
}

/* The decimal digits of `v` at the end of `buf[0..24)`; returns where they start. */
static int u64_digits(u64 v, char *buf) {
    int n = 24;
    do {
        buf[--n] = (char)('0' + v % 10);
        v /= 10;
    } while (v);
    return n;
}

static void bd_append(bigdec *x, u64 v) {
    char buf[24];
    int from = u64_digits(v, buf);
    bd_reserve(x, x->n + 24 - from);
    fx_copy(x->d + x->n, buf + from, 24 - from);
    x->n += 24 - from;
}

static void bd_set(bool neg, u64 mag, i64 exp) {
    bd.n = 0;
    bd_append(&bd, mag);
    bd.neg = neg;
    bd.exp = exp;
    bd_trim(&bd);
}

extern "C" void fx_dec_push(u8 digit) { bd_append(&bd, digit); }

static void bd_drop_leading(bigdec *x) {
    i64 lead = 0;
    while (lead < x->n && x->d[lead] == '0') lead++;
    for (i64 i = lead; i < x->n; i++) x->d[i - lead] = x->d[i];
    x->n -= lead;
}

static int digits_cmp(const char *a, const char *b, i64 n) {
    for (i64 i = 0; i < n; i++)
        if (a[i] != b[i]) return a[i] - b[i];
    return 0;
}

static char *put(char *o, const char *src, i64 n, i64 zeros) {
    fx_copy(o, src, n);
    for (i64 i = 0; i < zeros; i++) o[n + i] = '0';
    return o + n + zeros;
}

static int exponent_text(i64 e, i64 k, char *tail) {
    i64 first;
    bool over = __builtin_add_overflow(e, k - 1, &first);
    bool neg = !over && first < 0;
    char buf[24];
    int from = u64_digits(over ? (u64)e + (u64)(k - 1) : magnitude(first), buf);
    tail[0] = 'e';
    tail[1] = '-';
    fx_copy(tail + 1 + neg, buf + from, 24 - from);
    return 1 + neg + 24 - from;
}

/* ---- an exact decimal, for floats ----

   `strtod` and the shortest round-trip `show` of the host need exact arithmetic on decimals; the
   device has no libc, so this is the decimal of Go's strconv (atof.go and decimal.go), in C,
   under Go's BSD licence, whose notice is runtime/LICENSE.go-strconv beside this file: up to 800
   significant digits, enough for every double exactly (the longest has 767), with `trunc` set
   when a longer text left nonzero digits out. Shifts multiply or divide by powers of two;
   `float_bits` rounds to a binary format, ties to even. */

#define DEC_DIGITS 800
#define MAX_SHIFT 60

typedef struct decimal {
    u8 d[DEC_DIGITS]; /* digit values, most significant first */
    int nd;           /* number of digits */
    int dp;           /* the decimal point is after the first `dp` digits */
    bool trunc;       /* nonzero digits were left out */
} decimal;

static void dec_trim(decimal *a) {
    while (a->nd > 0 && a->d[a->nd - 1] == 0) a->nd--;
    if (a->nd == 0) a->dp = 0;
}

/* Store digit `v` at `w`, or note that a nonzero one did not fit. */
static void dec_put(decimal *a, int w, u64 v) {
    if (w < DEC_DIGITS) a->d[w] = (u8)v;
    else if (v) a->trunc = true;
}

/* The first digits read into `n` until it reaches 2^k: how many were read, -1 if `a` is zero. */
static int dec_rshift_lead(const decimal *a, unsigned k, u64 *n) {
    int r = 0;
    for (; (*n >> k) == 0; r++) {
        if (r >= a->nd && *n == 0) return -1;
        *n = *n * 10 + (r < a->nd ? a->d[r] : 0);
    }
    return r;
}

/* `a` divided by 2^k, k at most MAX_SHIFT. */
static void dec_rshift(decimal *a, unsigned k) {
    u64 n = 0, mask = ((u64)1 << k) - 1;
    int r = dec_rshift_lead(a, k, &n), w = 0;
    if (r < 0) {
        a->nd = 0;
        dec_trim(a);
        return;
    }
    a->dp -= r - 1;
    for (; r < a->nd; r++, w++) {
        a->d[w] = (u8)(n >> k);
        n = (n & mask) * 10 + a->d[r];
    }
    for (; n > 0; w++, n = (n & mask) * 10) dec_put(a, w, n >> k);
    a->nd = w < DEC_DIGITS ? w : DEC_DIGITS;
    dec_trim(a);
}

/* `a` times 2^k, k at most MAX_SHIFT: written from the right at most `grow` places up, then
   moved down to the first digit. */
static void dec_lshift(decimal *a, unsigned k) {
    int grow = (int)((k * 1233u) >> 12) + 1; /* at least the digits 2^k adds */
    int w = a->nd + grow, end = w < DEC_DIGITS ? w : DEC_DIGITS;
    u64 n = 0;
    for (int r = a->nd - 1; r >= 0; r--, n /= 10) {
        n += (u64)a->d[r] << k;
        dec_put(a, --w, n % 10);
    }
    for (; n > 0; n /= 10) dec_put(a, --w, n % 10);
    for (int i = w; i < end; i++) a->d[i - w] = a->d[i];
    a->nd = end - w;
    a->dp += grow - w;
    dec_trim(a);
}

static void dec_shift(decimal *a, int k) {
    if (a->nd == 0) return;
    for (; k > MAX_SHIFT; k -= MAX_SHIFT) dec_lshift(a, MAX_SHIFT);
    for (; k < -MAX_SHIFT; k += MAX_SHIFT) dec_rshift(a, MAX_SHIFT);
    if (k > 0) dec_lshift(a, (unsigned)k);
    if (k < 0) dec_rshift(a, (unsigned)-k);
}

/* Whether cutting `a` to `nd` digits (0 <= nd < a->nd) rounds up: above half, or half and the kept
   digit odd, ties to even; a truncated text is above half. */
static bool dec_round_up(const decimal *a, int nd) {
    if (a->d[nd] == 5 && nd + 1 == a->nd) return a->trunc || (nd > 0 && a->d[nd - 1] % 2 == 1);
    return a->d[nd] >= 5;
}

/* `a` rounded to `nd` significant digits. */
static void dec_round(decimal *a, int nd) {
    if (nd < 0 || nd >= a->nd) return;
    if (!dec_round_up(a, nd)) {
        a->nd = nd;
        dec_trim(a);
        return;
    }
    int i = nd - 1;
    while (i >= 0 && a->d[i] == 9) i--;
    if (i < 0) {
        a->d[0] = 1;
        a->nd = 1;
        a->dp++;
        return;
    }
    a->d[i]++;
    a->nd = i + 1;
}

/* The integer part of `a`, rounded; `a` below 2^64. */
static u64 dec_rounded_integer(const decimal *a) {
    u64 n = 0;
    for (int i = 0; i < a->dp; i++) n = n * 10 + (i < a->nd ? a->d[i] : 0);
    return a->dp >= 0 && a->dp < a->nd && dec_round_up(a, a->dp) ? n + 1 : n;
}

/* A binary floating-point format: fraction bits, exponent bits and bias. */
typedef struct float_format {
    int mant, exp, bias;
} float_format;

static constexpr float_format F64 = {52, 11, -1023};
static constexpr float_format F32 = {23, 8, -127};

/* A shift by which a decimal point `dp` places from 0 moves towards it without passing it. */
static int point_shift(int dp) {
    const int powtab[9] = {1, 3, 6, 9, 13, 16, 19, 23, 26};
    return dp >= 9 ? 27 : powtab[dp];
}

static bool below_half(const decimal *a) { return a->dp < 0 || (a->dp == 0 && a->d[0] < 5); }

/* The binary exponent that brings `a` into [1/2, 1), applied to `a` (Go's `floatBits`, first half). */
static int dec_normalise(decimal *a) {
    int exp = 0;
    for (int n; a->dp > 0; exp += n) {
        n = point_shift(a->dp);
        dec_shift(a, -n);
    }
    for (int n; below_half(a); exp -= n) {
        n = point_shift(-a->dp);
        dec_shift(a, n);
    }
    return exp;
}

/* The significand of `a`, in [1, 2) times 2^`*exp`, rounded to `f`; `*exp` is the bias for a
   subnormal. */
static u64 float_round(decimal *a, float_format f, int *exp) {
    dec_shift(a, 1 + f.mant);
    u64 mant = dec_rounded_integer(a);
    if (mant == (u64)2 << f.mant) {
        mant >>= 1;
        ++*exp;
    }
    if (!(mant & ((u64)1 << f.mant))) *exp = f.bias;
    return mant;
}

/* The magnitude `a` in format `f`, rounded to nearest, ties to even; `*over` when it exceeds the
   largest finite value. `a` is positive (the sign is the caller's) and consumed. */
static u64 float_bits(decimal *a, float_format f, bool *over) {
    int top = (1 << f.exp) - 1;
    *over = false;
    if (a->nd == 0 || a->dp < -330) return 0;
    int exp = a->dp > 310 ? top + f.bias : dec_normalise(a) - 1;
    if (exp < f.bias + 1) {
        dec_shift(a, -(f.bias + 1 - exp));
        exp = f.bias + 1;
    }
    u64 mant = exp - f.bias < top ? float_round(a, f, &exp) : 0;
    *over = exp - f.bias >= top;
    return *over ? (u64)top << f.mant : (mant & (((u64)1 << f.mant) - 1)) | ((u64)(exp - f.bias) << f.mant);
}

/* ---- float parsing (Rule S4.9.c) ---- */

static text signed_digits(text t) { return digits(starts(t, '-') ? skip(t) : t); }

/* Whether `s` is `-?digits[.digits][(e|E)-?digits]`, the whole string. */
static bool float_text(const fx_string *s) {
    text t = signed_digits(text_of(s));
    if (starts(t, '.')) t = digits(skip(t));
    if (starts(t, 'e') || starts(t, 'E')) t = signed_digits(skip(t));
    return t.p == t.end;
}

/* The exponent `t`, `-?digits`, saturated at 10^9: beyond any float's range even after the
   point has moved past every digit a text can hold. */
static int exponent_of(text t) {
    bool neg = starts(t, '-');
    int e = 0;
    for (const char *p = t.p + neg; p < t.end; p++) e = e < 100000000 ? e * 10 + (*p - '0') : e;
    return neg ? -e : e;
}

/* Add the mantissa digit `c` to `a`: a leading zero only moves the point. */
static void dec_digit(decimal *a, char c, bool fraction) {
    if (c == '0' && a->nd == 0) {
        a->dp -= fraction;
        return;
    }
    dec_put(a, a->nd, (u64)(c - '0'));
    a->nd += a->nd < DEC_DIGITS;
    a->dp += !fraction;
}

/* The decimal a valid float text denotes, without its sign. */
static void dec_parse(decimal *a, const fx_string *s) {
    const char *p = s->bytes + (s->bytes[0] == '-'), *end = s->bytes + s->len;
    bool fraction = false;
    a->nd = a->dp = 0;
    a->trunc = false;
    for (; p < end && *p != 'e' && *p != 'E'; p++) {
        if (*p == '.') fraction = true;
        else dec_digit(a, *p, fraction);
    }
    if (p < end) a->dp += exponent_of(text{p + 1, end});
    dec_trim(a);
}

/* The bits of `s` in format `f`, and `parse_status`. */
static u64 parse_float(fx_string *s, float_format f) {
    bool valid = float_text(s), over = false;
    u64 bits = 0;
    if (valid) {
        decimal a;
        dec_parse(&a, s);
        bits = float_bits(&a, f, &over) | ((u64)(s->bytes[0] == '-') << (f.mant + f.exp));
    }
    parse_status = !valid ? PARSE_INVALID : over ? PARSE_OUT_OF_RANGE : PARSE_OK;
    return parse_status == PARSE_OK ? bits : 0;
}

extern "C" double fx_parse_f64(fx_string *s) { return __builtin_bit_cast(double, parse_float(s, F64)); }

extern "C" float fx_parse_f32(fx_string *s) { return __builtin_bit_cast(float, (u32)parse_float(s, F32)); }

/* ---- trim (spec/stdlib.md Rule S3.7.b) ---- */

static bool ascii_space(char c) { return c == ' ' || (c >= '\t' && c <= '\r'); }

/* The UTF-8 of the White_Space code points beyond ASCII (U+0085, U+00A0, U+1680, U+2000..U+200A,
   U+2028, U+2029, U+202F, U+205F, U+3000); the two that start with C2 are two bytes long. */
static DEVICE const u8 wide_spaces[19][3] = {
    {0xC2, 0x85, 0},    {0xC2, 0xA0, 0},    {0xE1, 0x9A, 0x80}, {0xE2, 0x80, 0x80}, {0xE2, 0x80, 0x81},
    {0xE2, 0x80, 0x82}, {0xE2, 0x80, 0x83}, {0xE2, 0x80, 0x84}, {0xE2, 0x80, 0x85}, {0xE2, 0x80, 0x86},
    {0xE2, 0x80, 0x87}, {0xE2, 0x80, 0x88}, {0xE2, 0x80, 0x89}, {0xE2, 0x80, 0x8A}, {0xE2, 0x80, 0xA8},
    {0xE2, 0x80, 0xA9}, {0xE2, 0x80, 0xAF}, {0xE2, 0x81, 0x9F}, {0xE3, 0x80, 0x80}};

/* The length of the wide space code point that `t` starts with, or ends with if `back`, or 0. */
static i64 wide_space(text t, bool back) {
    for (int i = 0; i < 19; i++) {
        i64 w = wide_spaces[i][0] == 0xC2 ? 2 : 3;
        if (w <= t.end - t.p && bytes_eq(back ? t.end - w : t.p, (const char *)wide_spaces[i], w)) return w;
    }
    return 0;
}

/* The length of the white space code point that `t` starts with, or ends with if `back`, or 0. */
static i64 edge_space(text t, bool back) {
    if (t.p < t.end && ascii_space(back ? t.end[-1] : *t.p)) return 1;
    return wide_space(t, back);
}

/* `s[lo..hi)`: `s` itself where that is all of it. */
static fx_string *str_slice(fx_string *s, i64 lo, i64 hi) {
    if (lo == 0 && hi == s->len) return s;
    fx_string *t = str_of(s->bytes + lo, hi - lo);
    fx_drop(&s->h);
    return t;
}

extern "C" fx_string *fx_str_trim(fx_string *s) {
    i64 lo = 0, hi = s->len, k;
    while ((k = edge_space(text{s->bytes + lo, s->bytes + hi}, false)) > 0) lo += k;
    while ((k = edge_space(text{s->bytes + lo, s->bytes + hi}, true)) > 0) hi -= k;
    return str_slice(s, lo, hi);
}

extern "C" fx_string *fx_str_trim_ascii(fx_string *s) {
    i64 lo = 0, hi = s->len;
    while (lo < hi && ascii_space(s->bytes[lo])) lo++;
    while (hi > lo && ascii_space(s->bytes[hi - 1])) hi--;
    return str_slice(s, lo, hi);
}

/* ---- scalar formatting ---- */

/* The decimal digits of `v`, after a `-` if `neg`, as a string. */
static fx_string *str_u64(u64 v, bool neg) {
    char buf[24];
    int n = u64_digits(v, buf);
    if (neg) buf[--n] = '-';
    return str_of(buf + n, 24 - n);
}

extern "C" fx_string *fx_show_i64(i64 v) { return str_u64(v < 0 ? 0 - (u64)v : (u64)v, v < 0); }

extern "C" fx_string *fx_show_u64(u64 v) { return str_u64(v, false); }

extern "C" fx_string *fx_show_bool(bool v) { return v ? str_of("true", 4) : str_of("false", 5); }

/* The magnitude of the double whose bits are `bits` (sign clear), as an exact decimal. */
static void dec_of_double(decimal *a, u64 bits) {
    int e = (int)(bits >> 52);
    u64 mant = (bits & (((u64)1 << 52) - 1)) | ((u64)(e != 0) << 52);
    a->nd = 0;
    a->trunc = false;
    for (u64 m = mant; m; m /= 10) a->nd++;
    for (int i = a->nd - 1; i >= 0; i--, mant /= 10) a->d[i] = (u8)(mant % 10);
    a->dp = a->nd;
    dec_trim(a);
    dec_shift(a, (e ? e : 1) - 1075);
}

/* The fewest significant digits, up to 17, to which `exact` rounds and reads back as `bits`, as
   the host's `%e` loop finds them; `*r` holds that rounding. */
static int shortest(const decimal *exact, u64 bits, decimal *r) {
    for (int prec = 1;; prec++) {
        *r = *exact;
        dec_round(r, prec);
        decimal back = *r;
        bool over;
        if (prec == 17 || float_bits(&back, F64, &over) == bits) return prec;
    }
}

/* The digit of `a` at place `i` (0 is the first), 0 beyond its digits. */
static char dec_char(const decimal *a, int i) { return (char)('0' + (i >= 0 && i < a->nd ? a->d[i] : 0)); }

/* `%.<prec-1>e` of `r`, already rounded: one digit, the point and the rest, `e`, the sign and at
   least two exponent digits. */
static int format_e(const decimal *r, int prec, char *out) {
    int n = 0, e = r->nd ? r->dp - 1 : 0;
    out[n++] = dec_char(r, 0);
    if (prec > 1) out[n++] = '.';
    for (int i = 1; i < prec; i++) out[n++] = dec_char(r, i);
    out[n++] = 'e';
    out[n++] = e < 0 ? '-' : '+';
    e = e < 0 ? -e : e;
    if (e >= 100) out[n++] = (char)('0' + e / 100);
    out[n++] = (char)('0' + e / 10 % 10);
    out[n++] = (char)('0' + e % 10);
    return n;
}

/* `%.<decimals>f` of `exact`: rounded at that place, the integer part, the point, the decimals. */
static int format_f(const decimal *exact, int decimals, char *out) {
    decimal r = *exact;
    dec_round(&r, r.dp + decimals);
    int n = 0;
    if (r.dp <= 0) out[n++] = '0';
    for (int i = 0; i < r.dp; i++) out[n++] = dec_char(&r, i);
    out[n++] = '.';
    for (int i = r.dp; i < r.dp + decimals; i++) out[n++] = dec_char(&r, i);
    return n;
}

/* The shortest decimal that reads back as `v`, in the host's format (fx_show_f64 in fixed_rt.c):
   plain with at least one decimal for exponents -4..15, `%e` otherwise. */
extern "C" fx_string *fx_show_f64(double v) {
    u64 bits = __builtin_bit_cast(u64, v), mag = bits & ~((u64)1 << 63);
    if (mag > (u64)0x7FF << 52) return str_of("NaN", 3);
    if (mag == (u64)0x7FF << 52) return v > 0 ? str_of("inf", 3) : str_of("-inf", 4);
    decimal exact, r;
    char buf[48];
    int n = (int)(bits >> 63);
    buf[0] = '-';
    dec_of_double(&exact, mag);
    int prec = shortest(&exact, mag, &r);
    int exp10 = r.nd ? r.dp - 1 : 0;
    bool plain = exp10 >= -4 && exp10 <= 15;
    int decimals = prec - 1 - exp10 < 1 ? 1 : prec - 1 - exp10;
    n += plain ? format_f(&exact, decimals, buf + n) : format_e(&r, prec, buf + n);
    return str_of(buf, n);
}

extern "C" fx_string *fx_show_char(u32 c) {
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

#pragma clang force_cuda_host_device end

/* ---- kernel: the host runtime's `main` ---- */

extern "C" __attribute__((global)) void fx_kernel(char *out, i64 out_cap, i64 *out_len, const char *in, i64 in_len,
                                                  char *err, i64 err_cap, i64 *err_code) {
    fx_out = out;
    fx_out_cap = out_cap;
    fx_out_len = 0;
    fx_in = in;
    fx_in_len = in_len;
    fx_in_pos = 0;
    fx_err = err;
    fx_err_cap = err_cap;
    fx_err_len = 0;
    fx_err_code = err_code;
    fx_out_len_p = out_len;
    frame_next(&fx_frame_a, 0);
    frame_next(&fx_frame_b, 0);
    fx_u_main();
    if (aborting) {
        if (abort_is_decode) fx_panic_decode(abort_offset);
        fx_panic_arith(abort_kind, abort_at);
    }
    stop(0);
}
