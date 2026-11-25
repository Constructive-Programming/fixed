/* Device runtime for the amdgcn target (`fixed ship --target=amdgcn`): the same cell, frame,
   witness and Console contracts as runtime/fixed_rt.c, with a 64 MiB arena in device memory
   instead of malloc, the Console effects buffered for the host, and one work item. No libc, no
   `fx_table` (a capability table built at run time) and no `fx_show_f64`: the compiler refuses a
   program that reaches either (`spec/memory_management.md` §16.4).

   Compiled as HIP C++ with `clang++ -x hip --cuda-device-only -fgpu-rdc`; the pragma makes the
   runtime's functions device functions, which the device pass keeps as hidden definitions that
   the program's module resolves. */

typedef signed char i8;
typedef unsigned char u8;
typedef unsigned int u32;
typedef unsigned short u16;
typedef signed long i64;
typedef unsigned long u64;
typedef unsigned long usize;

typedef struct fx_header {
    i64 rc;
    u32 tag_words; /* tag in the low 16 bits, words in the high 16 (as the host header's tag, words) */
    u32 refs;
} fx_header;

typedef struct fx_string {
    fx_header h;
    i64 len;
    char bytes[];
} fx_string;

#define LIST_WORDS 16
#define MIN_WORDS 3
#define FREED (-((i64)1 << 60))
#define HEAP_BYTES (64u * 1024u * 1024u)

static __attribute__((device)) u8 fx_heap[HEAP_BYTES] __attribute__((aligned(16)));
static __attribute__((device)) usize heap_used;
static __attribute__((device)) fx_header *free_list[LIST_WORDS + 1];

/* Host-visible buffers, set by the kernel. */
static __attribute__((device)) char *fx_out;
static __attribute__((device)) i64 fx_out_cap, fx_out_len;
static __attribute__((device)) const char *fx_in;
static __attribute__((device)) i64 fx_in_len, fx_in_pos;
static __attribute__((device)) char *fx_err;
static __attribute__((device)) i64 fx_err_cap;
static __attribute__((device)) i64 *fx_err_code;
static __attribute__((device)) i64 *fx_out_len_p;

extern "C" __attribute__((device)) i8 fx_u_main(void);

#pragma clang force_cuda_host_device begin
static void fx_copy(char *d, const char *s, i64 n) {
    for (i64 i = 0; i < n; i++) d[i] = s[i];
}

static void fx_end(void) {
    asm volatile("s_waitcnt vmcnt(0) expcnt(0) lgkmcnt(0)\ns_endpgm" ::: "memory");
    __builtin_unreachable();
}

static void fx_die(const char *msg, int code) {
    i64 n = 0;
    while (msg[n] && n + 1 < fx_err_cap) n++;
    if (fx_err && fx_err_cap > 0) {
        fx_copy(fx_err, msg, n);
        fx_err[n] = 0;
    }
    if (fx_out_len_p) *fx_out_len_p = fx_out_len;
    if (fx_err_code) *fx_err_code = code;
    fx_end();
}

static usize fx_arena(usize n) {
    usize at = (heap_used + 15) & ~(usize)15;
    if (at + n > HEAP_BYTES) fx_die("out of memory", 102);
    heap_used = at + n;
    return at;
}

static fx_header *block_new(usize words) {
    fx_header *h;
    if (words > LIST_WORDS) {
        h = (fx_header *)(fx_heap + fx_arena(8 * words));
        h->tag_words = 0; /* a long block is never freed */
        return h;
    }
    h = (fx_header *)(fx_heap + fx_arena(8 * words));
    h->tag_words = (u32)words << 16;
    return h;
}

static void block_free(fx_header *h) {
    usize words = (usize)(h->tag_words >> 16);
    if (!words) return; /* arena memory is not returned */
    *(void **)(h + 1) = free_list[words];
    free_list[words] = h;
}

static inline fx_header *slot_at(fx_header *h, u32 i) {
    return *(fx_header **)((char *)(h + 1) + 8 * (usize)i);
}

extern "C" void fx_drop(fx_header *h);

static void drop_children(fx_header *h) {
    for (u32 refs = h->refs; refs; refs &= refs - 1) fx_drop(slot_at(h, __builtin_ctz(refs)));
}

static fx_header *reclaim(fx_header *h) {
    drop_children(h);
    h->refs = 0;
    return h;
}

extern "C" void *fx_alloc(u32 tag, u32 refs, i64 payload) {
    usize words = (sizeof(fx_header) + (usize)payload + 7) / 8;
    if (words < MIN_WORDS) words = MIN_WORDS;
    fx_header *h = words <= LIST_WORDS ? free_list[words] : 0;
    if (h) free_list[words] = *(fx_header **)(h + 1);
    else h = block_new(words);
    h->rc = 1;
    h->tag_words = (tag & 0xFFFF) | ((u32)(words <= LIST_WORDS ? words : 0) << 16);
    h->refs = refs;
    return h;
}

extern "C" void *fx_alloc_at(void *token, u32 tag, u32 refs, i64 payload) {
    if (!token) return fx_alloc(tag, refs, payload);
    fx_header *h = (fx_header *)token;
    h->rc = 1;
    h->tag_words = (h->tag_words & 0xFFFF0000u) | (tag & 0xFFFF);
    h->refs = refs;
    return h;
}

extern "C" void fx_dup(fx_header *h) {
    if (!h) return;
    if (h->rc > 0) h->rc++;
}

extern "C" void *fx_reuse_excl(fx_header *h) {
    return reclaim(h);
}

extern "C" void *fx_reuse(fx_header *h) {
    if (h->rc == 1) return reclaim(h);
    fx_drop(h);
    return 0;
}

static __attribute__((device)) fx_header *pending;

static void free_cell(fx_header *h) {
    for (;;) {
        u32 refs = h->refs;
        fx_header *last = 0;
        if (refs) {
            u32 hi = 31 - (u32)__builtin_clz(refs);
            last = slot_at(h, hi);
            for (refs &= ~(1u << hi); refs; refs &= refs - 1) {
                fx_header *c = slot_at(h, __builtin_ctz(refs));
                if (!c) continue;
                if (c->rc < 0 || --c->rc != 0) continue;
                c->rc = (i64)(usize)pending;
                pending = c;
            }
        }
        block_free(h);
        if (last) {
            if (last->rc >= 0 && --last->rc == 0) {
                h = last;
                continue;
            }
        }
        if (!pending) return;
        h = pending;
        pending = (fx_header *)(usize)h->rc;
    }
}

extern "C" void fx_drop(fx_header *h) {
    if (!h) return;
    if (h->rc < 0 || --h->rc != 0) return;
    free_cell(h);
}

extern "C" void fx_panic_div(void) { fx_die("panic: integer division by zero", 101); }

/* ---- the data stack ---- */

typedef struct fx_chunk {
    struct fx_chunk *prev, *next;
    char *limit, *used;
    char data[];
} fx_chunk;

/* The IR names `fx_frame_top` and the witnesses below as generic-address globals; `llvm-link`
   casts its references to the device address space these definitions take. */
extern "C" __attribute__((device)) char *fx_frame_top;
static __attribute__((device)) char *frame_limit;
static __attribute__((device)) fx_chunk *frame_chunk;

static void frame_next(usize n) {
    usize size = frame_chunk ? 2 * (usize)(frame_chunk->limit - frame_chunk->data) : 4096;
    while (size < n) size *= 2;
    fx_chunk *c = (fx_chunk *)(fx_heap + fx_arena(sizeof(fx_chunk) + size));
    c->prev = frame_chunk;
    c->next = 0;
    c->limit = c->data + size;
    if (frame_chunk) frame_chunk->next = c;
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
    h->tag_words = tag & 0xFFFF;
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

static int in_chunk(const fx_chunk *c, const char *p) {
    return (usize)p >= (usize)c->data && (usize)p <= (usize)c->limit;
}

extern "C" void fx_frame_reset(char *mark) {
    while (!in_chunk(frame_chunk, mark)) frame_chunk = frame_chunk->prev;
    fx_frame_top = mark;
    frame_limit = frame_chunk->limit;
}

/* ---- witnesses ---- */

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

extern "C" __attribute__((device)) const fx_witness fx_w_imm1 = {0, imm_keep, imm_keep, imm_copy, 1};
extern "C" __attribute__((device)) const fx_witness fx_w_imm2 = {0, imm_keep, imm_keep, imm_copy, 2};
extern "C" __attribute__((device)) const fx_witness fx_w_imm4 = {0, imm_keep, imm_keep, imm_copy, 4};
extern "C" __attribute__((device)) const fx_witness fx_w_imm8 = {0, imm_keep, imm_keep, imm_copy, 8};
extern "C" __attribute__((device)) const fx_witness fx_w_ref = {1, ref_dup, ref_drop, ref_copy, 8};

/* ---- abort ---- */

static __attribute__((device)) bool aborting;
static __attribute__((device)) i64 abort_effect;
static __attribute__((device)) void *abort_payload;

extern "C" void fx_abort(i64 effect, void *payload) {
    aborting = true;
    abort_effect = effect;
    abort_payload = payload;
}

extern "C" bool fx_aborting(void) { return aborting; }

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
    bool eq = a->len == b->len;
    for (i64 i = 0; eq && i < a->len; i++) eq = a->bytes[i] == b->bytes[i];
    fx_drop(&a->h);
    fx_drop(&b->h);
    return eq;
}

extern "C" int fx_str_cmp(fx_string *a, fx_string *b) {
    i64 n = a->len < b->len ? a->len : b->len;
    int c = 0;
    for (i64 i = 0; i < n && !c; i++) c = (u8)a->bytes[i] - (u8)b->bytes[i];
    int order = c != 0 ? (c < 0 ? -1 : 1) : (a->len < b->len ? -1 : a->len > b->len ? 1 : 0);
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

extern "C" fx_string *fx_read_line(void) {
    i64 start = fx_in_pos;
    while (fx_in_pos < fx_in_len && fx_in[fx_in_pos] != '\n') fx_in_pos++;
    i64 end = fx_in_pos;
    if (fx_in_pos < fx_in_len) fx_in_pos++;
    while (end > start && fx_in[end - 1] == '\r') end--;
    return str_of(fx_in + start, end - start);
}

/* ---- parsing ---- */

static __attribute__((device)) bool parse_ok;

extern "C" u64 fx_parse_u64(fx_string *s) {
    u64 v = 0;
    parse_ok = s->len > 0 && s->bytes[0] >= '0' && s->bytes[0] <= '9';
    for (i64 i = 0; parse_ok && i < s->len; i++) {
        if (s->bytes[i] < '0' || s->bytes[i] > '9') {
            parse_ok = false;
            break;
        }
        v = v * 10 + (u64)(s->bytes[i] - '0');
    }
    fx_drop(&s->h);
    return parse_ok ? v : 0;
}

extern "C" bool fx_parse_ok(void) { return parse_ok; }

/* ---- scalar formatting ---- */

extern "C" fx_string *fx_show_i64(i64 v) {
    char buf[32];
    int n = 0;
    u64 u = v < 0 ? (u64)(-(v + 1)) + 1 : (u64)v;
    do {
        buf[n++] = (char)('0' + u % 10);
        u /= 10;
    } while (u);
    if (v < 0) buf[n++] = '-';
    for (int i = 0; i < n / 2; i++) {
        char t = buf[i];
        buf[i] = buf[n - 1 - i];
        buf[n - 1 - i] = t;
    }
    return str_of(buf, n);
}

extern "C" fx_string *fx_show_u64(u64 v) {
    char buf[32];
    int n = 0;
    do {
        buf[n++] = (char)('0' + v % 10);
        v /= 10;
    } while (v);
    for (int i = 0; i < n / 2; i++) {
        char t = buf[i];
        buf[i] = buf[n - 1 - i];
        buf[n - 1 - i] = t;
    }
    return str_of(buf, n);
}

extern "C" fx_string *fx_show_bool(bool v) { return v ? str_of("true", 4) : str_of("false", 5); }

extern "C" fx_string *fx_show_char(u32 c) {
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
    return str_of(b, n);
}



#pragma clang force_cuda_host_device end

/* ---- kernel ---- */

extern "C" __attribute__((global)) void fx_kernel(
    i64 *result, char *out, i64 out_cap, i64 *out_len,
    const char *in, i64 in_len, char *err, i64 err_cap, i64 *err_code) {
    fx_out = out;
    fx_out_cap = out_cap;
    fx_out_len = 0;
    fx_in = in;
    fx_in_len = in_len;
    fx_in_pos = 0;
    fx_err = err;
    fx_err_cap = err_cap;
    fx_err_code = err_code;
    fx_out_len_p = out_len;
    *result = 0;
    *out_len = 0;
    *err_code = 0;
    fx_u_main();
    *out_len = fx_out_len;
    *err_code = 0;
}
