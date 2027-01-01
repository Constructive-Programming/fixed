/* Device runtime for the amdgcn target (`fixed ship --target=amdgcn`): the contracts of
   runtime/fixed_rt.c, function for function (spec/memory_management.md Rule MM16.4), with
   - a 64 MiB arena in device memory instead of `malloc`: a block of a listed size returns to its
     free list; a larger block, a frame chunk and a run-time table are never returned;
   - Console output in a device buffer the host prints after the kernel, and standard input in a
     buffer the host filled before it;
   - a stop (a panic, an internal error, out of memory, a stack overflow) written to an error
     buffer with its status, after which the wave ends; the host prints the output so far, then `fixed: <message>` on the
     standard error, and exits with the status, as the host runtime does;
   - no libc: string scans are written out here;
   - one work item, so counts are not atomic and the abort state is one set of globals;
   - no counters and no checked build: `Gpu.ship` refuses `--stats` and checks for this target;
   - no file system: a program that reads or writes a file is refused (`B004`).
   Every other function the host runtime exports is defined here; `GpuSuite` fails when one is missing.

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
typedef u64 uintptr_t;
typedef u64 size_t;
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
static void bytes_copy(void *to, const void *from, i64 n) {
    for (i64 i = 0; i < n; i++) ((char *)to)[i] = ((const char *)from)[i];
}
static void bytes_clear(void *to, i64 n) {
    for (i64 i = 0; i < n; i++) ((char *)to)[i] = 0;
}

static int bytes_cmp(const void *a, const void *b, i64 n) {
    int c = 0;
    for (i64 i = 0; i < n && !c; i++) c = ((const u8 *)a)[i] - ((const u8 *)b)[i];
    return c;
}

static i64 cstr_len(const char *s) {
    i64 n = 0;
    while (s[n]) n++;
    return n;
}

/* ---- stopping (fx_die and fx_panic_arith of the host) ---- */

/* Append `s[0..n)` to the error message, cut at the buffer's size. */
static void err_add(const char *s, i64 n) {
    if (n > fx_err_cap - 1 - fx_err_len) n = fx_err_cap - 1 - fx_err_len;
    if (n <= 0) return;
    bytes_copy(fx_err + fx_err_len, s, n);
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
   that crosses the limit and the runtime below it. */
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
    char buf[20];
    int at = 20;
    do buf[--at] = (char)('0' + offset % 10);
    while (offset /= 10);
    err_add("panic: invalid UTF-8 at byte offset ", 36);
    err_add(buf + at, 20 - at);
    stop(101);
}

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

static void *room(i64 bytes) { return fx_heap + fx_arena((usize)bytes); }
static void room_end(void *) {}

#define STAT(e) ((void)0)
extern "C" {
#include "fixed_rt_shared.h"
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
static DEVICE fx_area fx_kframe;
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
extern "C" void fx_runs(void) {}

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

extern "C" {
#include "fixed_rt_continuation.h"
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
extern "C" void fx_diag_raw(i64 v) { (void)v; }
extern "C" void fx_diag_witness(i64 v, const fx_witness *w) {
    if (w && w->kind && w->diag) w->diag(v);
    else fx_diag_raw(v);
}
extern "C" void fx_diag_closure(fx_header *h) { (void)h; }
extern "C" DEVICE const int64_t fx_diag_fn_count = 0;

/* ---- console ---- */

/* As on the host. The arena takes no long block back, so a text too long for a free list gets one of twice its size,
   of 1 << tag bytes. */
extern "C" fx_string *fx_str_append(fx_string *a, fx_string *b) {
    if (a->len == 0 && a->h.rc < 0 && b->h.rc < 0) return b;
    i64 len = a->len + b->len;
    usize need = sizeof(fx_string) + (usize)len + 1;
    fx_string *s = a;
    if (a->h.rc != 1 || a == b || need > (a->h.words ? 8 * (usize)a->h.words : (usize)1 << a->h.tag)) {
        bool spare = a->h.rc == 1 && need > 8 * LIST_WORDS;
        int bits = 65 - __builtin_clzll(need);
        s = str_new(spare ? ((i64)1 << bits) - (i64)sizeof(fx_string) - 1 : len);
        if (spare) s->h.tag = (u16)bits;
        bytes_copy(s->bytes, a->bytes, a->len);
    }
    bytes_copy(s->bytes + a->len, b->bytes, b->len);
    s->len = len;
    s->bytes[len] = 0;
    if (s != a) fx_drop(&a->h);
    return s;
}

extern "C" void fx_print_line(fx_string *s) {
    if (fx_out_len + s->len + 1 > fx_out_cap) fx_die("output buffer overflow", 102);
    bytes_copy(fx_out + fx_out_len, s->bytes, s->len);
    fx_out_len += s->len;
    fx_out[fx_out_len++] = '\n';
}

extern "C" void fx_write_byte(u8 b) {
    if (fx_out_len >= fx_out_cap) fx_die("output buffer overflow", 102);
    fx_out[fx_out_len++] = (char)b;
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
    frame_next(&fx_kframe, 0);
    fx_u_main();
    failure_at_end();
    stop(0);
}
