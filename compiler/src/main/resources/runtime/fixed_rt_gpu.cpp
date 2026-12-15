/* Device runtime for the amdgcn target (`fixed ship --target=amdgcn`): the contracts of
   runtime/fixed_rt.c, function for function (spec/memory_management.md Rule MM16.4), with
   - a 64 MiB arena in device memory instead of `malloc`: a block of a listed size returns to its
     free list; a larger block, a frame chunk and a run-time table are never returned;
   - Console output in a device buffer the host prints after the kernel, and standard input in a
     buffer the host filled before it;
   - a stop (a panic, an internal error, out of memory) written to an error buffer with its status,
     after which the wave ends; the host prints the output so far, then `fixed: <message>` on the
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

/* A failed integer check at `main` (spec/effects.md Rule E3.6.j): kind 0 `Overflow`, 1
   `DivideByZero`, and the position `file:line:column`; status 101, as on the host. */
extern "C" void fx_panic_arith(i32 kind, fx_string *at) {
    const char *what = kind ? "integer division by zero" : "arithmetic overflow";
    err_add("panic: ", 7);
    err_add(what, cstr_len(what));
    err_add(" at ", 4);
    err_add(at->bytes, at->len);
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

static void drop_children(fx_header *h) {
    for (u32 refs = h->refs; refs; refs &= refs - 1) fx_drop(slot_at(h, __builtin_ctz(refs)));
}

static fx_header *reclaim(fx_header *h) {
    drop_children(h);
    h->refs = 0;
    return h;
}

extern "C" void *fx_reuse_excl(fx_header *h) { return reclaim(h); }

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

extern "C" void *fx_reuse_excl_moved(fx_header *h, u32 moved) { return reclaim_but(h, moved); }

extern "C" void *fx_reuse_moved(fx_header *h, u32 moved) {
    if (h->rc == 1) return reclaim_but(h, moved);
    dup_moved(h, moved);
    release_shared(h);
    return 0;
}

extern "C" void *fx_reuse(fx_header *h) {
    if (h->rc == 1) return reclaim(h);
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
    dup_moved(h, moved);
    release_shared(h);
}

/* ---- the data stack (Rules MM6.1, MM6.2), chunks from the arena ---- */

typedef struct fx_chunk {
    struct fx_chunk *prev, *next;
    char *limit, *used;
    char data[];
} fx_chunk;

/* The IR names `fx_frame_top` and the witnesses below as generic-address globals; `llvm-link`
   casts its references to the device address space these definitions take. */
extern "C" {
DEVICE char *fx_frame_top;
}
static DEVICE char *frame_limit;
static DEVICE fx_chunk *frame_chunk;

/* A new chunk of at least `n` bytes, linked in after the current one: twice the current one's
   size, or 4 KiB for the first. */
static fx_chunk *chunk_new(usize n) {
    usize size = frame_chunk ? 2 * (usize)(frame_chunk->limit - frame_chunk->data) : 4096;
    while (size < n) size *= 2;
    fx_chunk *c = (fx_chunk *)(fx_heap + fx_arena(sizeof(fx_chunk) + size));
    c->prev = frame_chunk;
    c->next = 0;
    c->limit = c->data + size;
    if (frame_chunk) frame_chunk->next = c;
    return c;
}

/* Continue in the chunk kept after the current one if it holds `n` bytes, else in a new one
   (the arena keeps the old). */
static void frame_next(usize n) {
    fx_chunk *c = frame_chunk ? frame_chunk->next : 0;
    if (!c || (usize)(c->limit - c->data) < n) c = chunk_new(n);
    if (frame_chunk) frame_chunk->used = fx_frame_top;
    frame_chunk = c;
    fx_frame_top = c->data;
    frame_limit = c->limit;
}

static char *frame_bump(usize n) {
    n = (n + 7) & ~(usize)7;
    if ((usize)(frame_limit - fx_frame_top) < n) frame_next(n);
    char *p = fx_frame_top;
    fx_frame_top += n;
    return p;
}

extern "C" void *fx_frame_alloc(u32 tag, u32 refs, i64 payload) {
    fx_header *h = (fx_header *)frame_bump(sizeof(fx_header) + (usize)payload);
    h->rc = -1;
    h->tag = (u16)tag;
    h->words = 0;
    h->refs = refs;
    return h;
}

extern "C" void *fx_frame_alloc_bare(u32 tag, u32 refs, i64 payload) {
    u16 *d = (u16 *)frame_bump(8 + (usize)payload);
    d[0] = (u16)tag;
    d[1] = 0;
    *(u32 *)(d + 2) = refs;
    return d;
}

static bool in_chunk(const fx_chunk *c, const char *p) {
    return (usize)p >= (usize)c->data && (usize)p <= (usize)c->limit;
}

extern "C" void fx_frame_reset(char *mark) {
    while (!in_chunk(frame_chunk, mark)) frame_chunk = frame_chunk->prev;
    fx_frame_top = mark;
    frame_limit = frame_chunk->limit;
}

/* ---- value witnesses (Rules CM4.1, MM7.3): `{i64, ptr, ptr, ptr, i64}` as on the host ---- */

typedef struct fx_witness {
    i64 kind;
    void (*dup)(i64);
    void (*drop)(i64);
    i64 (*copy)(i64);
    i64 width;
} fx_witness;

static void imm_keep(i64 v) { (void)v; }
static i64 imm_copy(i64 v) { return v; }
static void ref_dup(i64 v) { fx_dup((fx_header *)(usize)v); }
static void ref_drop(i64 v) { fx_drop((fx_header *)(usize)v); }
static i64 ref_copy(i64 v) {
    (void)v;
    fx_die("internal error: no copy of a reference of unknown type", 103);
    return 0;
}

extern "C" DEVICE const fx_witness fx_w_imm1 = {0, imm_keep, imm_keep, imm_copy, 1};
extern "C" DEVICE const fx_witness fx_w_imm2 = {0, imm_keep, imm_keep, imm_copy, 2};
extern "C" DEVICE const fx_witness fx_w_imm4 = {0, imm_keep, imm_keep, imm_copy, 4};
extern "C" DEVICE const fx_witness fx_w_imm8 = {0, imm_keep, imm_keep, imm_copy, 8};
extern "C" DEVICE const fx_witness fx_w_ref = {1, ref_dup, ref_drop, ref_copy, 8};

/* ---- width witnesses and accessors (Rules CM3.5, CM3.7) ---- */

extern "C" i64 fx_w_size(const fx_witness *w) { return w->kind ? 9 : w->width; }

extern "C" i64 fx_max(i64 a, i64 b) { return a > b ? a : b; }

extern "C" const fx_witness *fx_w_fit(i64 size) {
    return size <= 1 ? &fx_w_imm1 : size <= 2 ? &fx_w_imm2 : size <= 4 ? &fx_w_imm4 : size <= 8 ? &fx_w_imm8 : &fx_w_ref;
}

static u64 width_mask(i64 width) { return width >= 8 ? ~(u64)0 : ((u64)1 << (8 * width)) - 1; }

extern "C" void *fx_reuse_open(i64 v, const fx_witness *w) { return w->kind ? fx_reuse((fx_header *)(usize)v) : 0; }

extern "C" void *fx_reuse_excl_open(i64 v, const fx_witness *w) {
    return w->kind ? fx_reuse_excl((fx_header *)(usize)v) : 0;
}

extern "C" i64 fx_imm_put(i64 bits, i64 v, i64 at, i64 width) {
    return (i64)((u64)bits | (((u64)v & width_mask(width)) << (8 * at)));
}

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

/* ---- abort (slice §4.6) ---- */

static DEVICE bool aborting;
static DEVICE i64 abort_effect;
static DEVICE void *abort_payload;
static DEVICE i32 abort_kind;
static DEVICE fx_string *abort_at;

extern "C" void fx_abort(i64 effect, void *payload) {
    aborting = true;
    abort_effect = effect;
    abort_payload = payload;
}

extern "C" bool fx_aborting(void) { return aborting; }

extern "C" void fx_abort_arith(i64 effect, i32 kind, fx_string *at) {
    fx_abort(effect, 0);
    abort_kind = kind;
    abort_at = at;
}

extern "C" bool fx_abort_catch(i64 effect) {
    if (!aborting || abort_effect != effect) return false;
    aborting = false;
    return true;
}

extern "C" void *fx_abort_payload(void) {
    void *p = abort_payload;
    abort_payload = 0;
    return p;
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
    fx_drop(&a->h);
    fx_drop(&b->h);
    return s;
}

extern "C" bool fx_str_eq(fx_string *a, fx_string *b) {
    bool eq = a->len == b->len && bytes_eq(a->bytes, b->bytes, a->len);
    fx_drop(&a->h);
    fx_drop(&b->h);
    return eq;
}

extern "C" i32 fx_str_cmp(fx_string *a, fx_string *b) {
    i64 n = a->len < b->len ? a->len : b->len;
    int c = 0;
    for (i64 i = 0; i < n && !c; i++) c = (u8)a->bytes[i] - (u8)b->bytes[i];
    i32 order = c != 0 ? (c < 0 ? -1 : 1) : (a->len < b->len ? -1 : a->len > b->len ? 1 : 0);
    fx_drop(&a->h);
    fx_drop(&b->h);
    return order;
}

/* ---- console ---- */

extern "C" void fx_print_line(fx_string *s) {
    if (fx_out_len + s->len + 1 > fx_out_cap) fx_die("output buffer overflow", 102);
    fx_copy(fx_out + fx_out_len, s->bytes, s->len);
    fx_out_len += s->len;
    fx_out[fx_out_len++] = '\n';
    fx_drop(&s->h);
}

/* The next line of standard input without its line feed and the carriage returns before it. */
extern "C" fx_string *fx_read_line(void) {
    i64 start = fx_in_pos;
    while (fx_in_pos < fx_in_len && fx_in[fx_in_pos] != '\n') fx_in_pos++;
    i64 end = fx_in_pos;
    if (fx_in_pos < fx_in_len) fx_in_pos++;
    while (end > start && fx_in[end - 1] == '\r') end--;
    return str_of(fx_in + start, end - start);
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
    fx_drop(&s->h);
    if (parse_status != PARSE_OK) return 0;
    return neg ? (i64)(0 - v) : (i64)v;
}

extern "C" bool fx_parse_ok(void) { return parse_status == PARSE_OK; }

extern "C" bool fx_parse_out_of_range(void) { return parse_status == PARSE_OUT_OF_RANGE; }

/* ---- decimals (cap Decimal on data BigDecimal, spec/stdlib.md §4.15) ----

   The host's register and functions, ported: a value is ±(its ASCII digits, without a leading or a
   trailing zero, read as an integer) × 10^exp. A digit buffer that grows takes a new block of the
   arena, which is never returned. */
#define BD_I64_MAX ((i64)(~(u64)0 >> 1))

typedef struct bigdec {
    bool neg;
    char *d;
    i64 n, cap, exp;
} bigdec;

static DEVICE bigdec bd, bd_other;
static DEVICE u64 bd_magnitude;

static void bd_reserve(bigdec *x, i64 n) {
    if (n <= x->cap) return;
    i64 cap = n < 32 ? 32 : 2 * n;
    char *d = (char *)(fx_heap + fx_arena((usize)cap));
    fx_copy(d, x->d, x->n);
    x->d = d;
    x->cap = cap;
}

static bool at(const char *q, const char *end, const char *cs) {
    if (q == 0 || q >= end) return false;
    for (; *cs; cs++)
        if (*q == *cs) return true;
    return false;
}

static const char *digits_end(const char *q, const char *end) { return q == 0 ? 0 : digits(text{q, end}).p; }

static const char *integer_part(const char *q, const char *end) {
    if (at(q, end, "0")) return q + 1;
    return at(q, end, "123456789") ? digits_end(q, end) : 0;
}

static const char *exponent_part(const char *q, const char *end, u64 *m, bool *neg) {
    if (!at(q, end, "eE")) return q;
    q++;
    *neg = at(q, end, "-");
    q += at(q, end, "+-");
    const char *e = digits_end(q, end);
    for (const char *c = q; e != 0 && c < e; c++) *m = *m > (~(u64)0 - 9) / 10 ? ~(u64)0 : *m * 10 + (u64)(*c - '0');
    return e;
}

static void append_digits(bigdec *x, const char *p, const char *q) {
    for (; p < q; p++) {
        if (x->n == 0 && *p == '0') continue;
        x->d[x->n++] = *p;
    }
}

static void drop_trailing(bigdec *x, i64 *exp) {
    while (x->n > 0 && x->d[x->n - 1] == '0') {
        x->n--;
        (*exp)++;
    }
}

/* `x`'s exponent: `base` plus or minus (`neg`) the written exponent `m`; PARSE_OUT_OF_RANGE, the
   exponent at its limit, where that leaves int64. */
static int scale(bigdec *x, i64 base, u64 m, bool neg) {
    bool over = neg ? __builtin_sub_overflow(base, m, &x->exp) : __builtin_add_overflow(base, m, &x->exp);
    if (over) x->exp = neg ? (-BD_I64_MAX - 1) : BD_I64_MAX;
    return over ? PARSE_OUT_OF_RANGE : PARSE_OK;
}

static int bd_read(const char *p, i64 len, bigdec *x) {
    const char *end = p + len;
    bool neg = at(p, end, "-"), eneg = false;
    const char *ip = p + neg, *iend = integer_part(ip, end);
    const char *fp = iend, *fend = iend;
    if (at(iend, end, ".")) fend = digits_end(fp = iend + 1, end);
    u64 m = 0;
    const char *q = fend == 0 ? 0 : exponent_part(fend, end, &m, &eneg);
    if (q != end) return PARSE_INVALID;
    i64 base = -(fend - fp);
    bd_reserve(x, (iend - ip) + (fend - fp));
    x->n = 0;
    append_digits(x, ip, iend);
    append_digits(x, fp, fend);
    drop_trailing(x, &base);
    x->neg = neg && x->n > 0;
    x->exp = 0;
    if (x->n == 0) return PARSE_OK;
    return scale(x, base, m, eneg);
}

static bool push_digit(u64 *v, u64 digit, u64 limit) {
    if (digit > limit) return false;
    if (*v > (limit - digit) / 10) return false;
    *v = *v * 10 + digit;
    return true;
}

static bool bd_integer(const bigdec *x, u64 limit, u64 *out) {
    if (x->n > 0 && x->exp < 0) return false;
    u64 v = 0;
    bool fits = true;
    for (i64 i = 0; fits && i < x->n; i++) fits = push_digit(&v, (u64)(x->d[i] - '0'), limit);
    for (i64 k = 0; fits && v > 0 && k < x->exp; k++) fits = push_digit(&v, 0, limit);
    *out = v;
    return fits;
}

static void bd_drop_leading(bigdec *x) {
    i64 lead = 0;
    while (lead < x->n && x->d[lead] == '0') lead++;
    for (i64 i = lead; i < x->n; i++) x->d[i - lead] = x->d[i];
    x->n -= lead;
}

static void bd_trim(bigdec *x) {
    bd_drop_leading(x);
    i64 zeros = 0;
    while (zeros < x->n && x->d[x->n - 1 - zeros] == '0') zeros++;
    if (x->exp > 0 && zeros > BD_I64_MAX - x->exp) zeros = BD_I64_MAX - x->exp;
    x->n -= zeros;
    x->exp += zeros;
    if (x->n == 0) x->neg = false, x->exp = 0;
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

static u64 magnitude(i64 v) { return v < 0 ? 0 - (u64)v : (u64)v; }

extern "C" void fx_dec_load_int(i64 v) { bd_set(v < 0, magnitude(v), 0); }

extern "C" void fx_dec_load_split(i64 c, i32 e) { bd_set(c < 0, magnitude(c), e); }

extern "C" void fx_dec_load_large(bool neg, i64 e) {
    bd.neg = neg;
    bd.n = 0;
    bd.exp = e;
}

extern "C" void fx_dec_push(u8 digit) { bd_append(&bd, digit); }

static char *put(char *o, const char *src, i64 n, i64 zeros) {
    fx_copy(o, src, n);
    for (i64 i = 0; i < zeros; i++) o[n + i] = '0';
    return o + n + zeros;
}

/* `e` + `k` - 1 as text after `e`, a `-` if negative; its length. */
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

static i64 significant(i64 k) {
    while (k > 1 && bd.d[k - 1] == '0') k--;
    return k;
}

static fx_string *show_exponent(i64 k, i64 e) {
    char tail[32];
    i64 shown = significant(k), tl = exponent_text(e, k, tail), point = shown > 1;
    fx_string *s = str_new(bd.neg + shown + point + tl);
    char *o = put(s->bytes + bd.neg, bd.d, 1, 0);
    o = put(o, ".", point, 0);
    o = put(o, bd.d + 1, shown - 1, 0);
    put(o, tail, tl, 0);
    return s;
}

static fx_string *show_plain(i64 k, i64 n) {
    i64 whole = n >= k ? k : n > 0 ? n : 0, lead = n > 0 ? 0 : 1 - n;
    i64 len = bd.neg + k + (n > k ? n - k : 0) + (n < k) + lead;
    fx_string *s = str_new(len);
    char *o = put(s->bytes + bd.neg, bd.d, whole, n > k ? n - k : 0);
    o = put(o, "0", n <= 0, 0);
    o = put(o, ".", n < k, lead - 1 > 0 ? lead - 1 : 0);
    put(o, bd.d + whole, k - whole, 0);
    return s;
}

extern "C" fx_string *fx_dec_show(void) {
    bd_trim(&bd);
    if (bd.n == 0) return str_of("0", 1);
    i64 k = bd.n, e = bd.exp;
    bool plain = e <= 21 - k && e > -k - 6;
    fx_string *s = plain ? show_plain(k, k + e) : show_exponent(k, e);
    if (bd.neg) s->bytes[0] = '-';
    return s;
}

extern "C" void fx_dec_parse(fx_string *s) {
    parse_status = bd_read(s->bytes, s->len, &bd);
    fx_drop(&s->h);
}

static bool in_int32(i64 v) { return v >= -2147483648L && v <= 2147483647L; }

extern "C" i32 fx_dec_kind(void) {
    u64 limit = bd.neg ? (u64)BD_I64_MAX + 1 : (u64)BD_I64_MAX;
    if (bd_integer(&bd, limit, &bd_magnitude)) return 0;
    bigdec coefficient = bd;
    coefficient.exp = 0;
    if (!in_int32(bd.exp)) return 2;
    return bd_integer(&coefficient, limit, &bd_magnitude) ? 1 : 2;
}

extern "C" i64 fx_dec_value(void) { return bd.neg ? (i64)(0 - bd_magnitude) : (i64)bd_magnitude; }

extern "C" i64 fx_dec_exponent(void) { return bd.exp; }

extern "C" bool fx_dec_negative(void) { return bd.neg; }

extern "C" i64 fx_dec_count(void) { return bd.n; }

extern "C" u8 fx_dec_digit(i64 i) { return (u8)(bd.d[i] - '0'); }

static int sign_of(const bigdec *x) { return x->n == 0 ? 0 : x->neg ? -1 : 1; }

static int order_of(i64 a, i64 b) { return (a > b) - (a < b); }

static int digits_order(const bigdec *x, const bigdec *y) {
    i64 n = x->n < y->n ? x->n : y->n;
    for (i64 i = 0; i < n; i++)
        if (x->d[i] != y->d[i]) return order_of(x->d[i], y->d[i]);
    return order_of(x->n, y->n);
}

static int magnitude_order(const bigdec *x, const bigdec *y) {
    i64 d;
    if (__builtin_sub_overflow(x->exp, y->exp, &d)) return order_of(x->exp, y->exp);
    if (d != y->n - x->n) return order_of(d, y->n - x->n);
    return digits_order(x, y);
}

extern "C" i32 fx_dec_compare(fx_string *a, fx_string *b) {
    bd_read(a->bytes, a->len, &bd);
    bd_read(b->bytes, b->len, &bd_other);
    fx_drop(&a->h);
    fx_drop(&b->h);
    int sx = sign_of(&bd), sy = sign_of(&bd_other);
    if (sx != sy) return order_of(sx, sy);
    return sx * (sx == 0 ? 0 : magnitude_order(&bd, &bd_other));
}

extern "C" bool fx_dec_is_integer(fx_string *t) {
    bd_read(t->bytes, t->len, &bd);
    fx_drop(&t->h);
    return bd.n == 0 || bd.exp >= 0;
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
    fx_drop(&s->h);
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
    frame_next(0);
    fx_u_main();
    if (aborting) fx_panic_arith(abort_kind, abort_at);
    stop(0);
}
