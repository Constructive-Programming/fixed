/* Value witnesses, and how many words a value takes (spec/compilation_model.md Rules CM3.5, CM3.8, CM3.9, CM4.1),
   written once: runtime/fixed_rt.c and runtime/fixed_rt_gpu.cpp include this file, and the compiler writes it beside
   whichever of them it builds.

   C11 and C++ alike. The runtime that includes it defines before it: int64_t, uint64_t, intptr_t, bool; DEVICE, the
   storage of a global, and GLOBAL, that of one the program names (both empty on the host); fx_header, fx_reuse,
   fx_reuse_excl; imm_keep, imm_copy, fx_ref_dup, fx_ref_drop, fx_ref_copy; many_dup, many_drop, many_copy, which stop
   the program; and witness_new, room for a record that is kept until exit.
   The device includes this file inside `extern "C"`, which makes its fx_ functions its exports.

   A witness describes how to handle a value of a type the code cannot see. Fields are only ever appended, so emitted
   code reads each by its position, never by a byte offset: `kind` (1 when its slot holds a counted reference, so that it
   is the slot's reference-map bit), then the code pointers `dup`, `drop` and `copy`, which are pointer-width, `width`
   (the rest width of Rule CM3.6: 1, 2, 4 or 8 bytes), `diag`, and the numbers of `size`. Emitted code names the record
   as `%fx.witness`, which the target lays out as C lays out this struct, so the record has the same shape on every
   target. `reuse_test` and `evacuate` have no consumer before region lowering and are not here yet. */

/* What `Size` is in the compiler (Size.scala) and in formal/Fixed/Layout.lean, whose comments say why it is right. */
typedef struct fx_size {
    int64_t bytes;           /* an immediate: how many bytes of its one word it uses, 1, 2, 4 or 8; else 0 */
    int64_t count;           /* its words */
    int64_t map;             /* bit i is set where word i is a counted reference */
    int64_t at, first, free; /* no value has one of the `free` numbers from `first` on in byte `at`; in a word that is a
                                reference they are marks */
} fx_size;

typedef struct fx_witness {
    int64_t kind;
    void (*dup)(int64_t);
    void (*drop)(int64_t);
    int64_t (*copy)(int64_t);
    int64_t width;
    void (*diag)(int64_t); /* diagnostic printer of a concrete cell type (spec/diagnostics.md DG3.6) */
    fx_size size;
} fx_witness;

#define IMMEDIATE(bytes, first) \
    0, imm_keep, imm_keep, imm_copy, bytes, 0, { bytes, 1, 0, (bytes) - 1, first, 256 - (first) }
GLOBAL const fx_witness fx_w_imm1 = {IMMEDIATE(1, 256)};
GLOBAL const fx_witness fx_w_imm2 = {IMMEDIATE(2, 256)};
GLOBAL const fx_witness fx_w_imm4 = {IMMEDIATE(4, 256)};
GLOBAL const fx_witness fx_w_imm8 = {IMMEDIATE(8, 256)};
/* Types that have fewer values than their bytes can tell apart. */
GLOBAL const fx_witness fx_w_unit = {IMMEDIATE(1, 1)};
GLOBAL const fx_witness fx_w_bool = {IMMEDIATE(1, 2)};
GLOBAL const fx_witness fx_w_char = {IMMEDIATE(4, 1)};
#undef IMMEDIATE
GLOBAL const fx_witness fx_w_ref = {1, fx_ref_dup, fx_ref_drop, fx_ref_copy, 8, 0, {0, 1, 1, 0, 0, 256}};

/* ---- the size of data (Rule CM3.9) ---- */

/* The most words of data that is not a cell. */
#define MOST_WORDS 8

static int64_t fit_bytes(int64_t b) { return b <= 1 ? 1 : b <= 2 ? 2 : b <= 4 ? 4 : 8; }

/* The size of a product, `n` fields. A field takes a byte at least, so a product of more than MOST_WORDS fields is a
   reference, whatever they are, and `fs` then needs only the first MOST_WORDS + 1. */
static fx_size product_size(const fx_witness *const *fs, int64_t n) {
    int64_t bytes = 0, words = 0, map = 0;
    bool packed = true;
    if (n > MOST_WORDS) return fx_w_ref.size;
    for (int64_t i = 0; i < n; i++) {
        const fx_size *f = &fs[i]->size;
        packed = packed && f->bytes;
        bytes += f->bytes;
        map |= words <= MOST_WORDS ? f->map << words : 0;
        words += f->count;
    }
    packed = packed && bytes <= 8;
    if (!packed && words > MOST_WORDS) return fx_w_ref.size;
    fx_size s = {packed ? fit_bytes(bytes) : 0, packed ? 1 : words, packed ? 0 : map, 0, 0, 0};
    for (int64_t i = 0, o = 0; i < n; i++) {
        const fx_size *f = &fs[i]->size;
        if (i == 0 || s.free < f->free) {
            s.at = o + f->at;
            s.first = f->first;
            s.free = f->free;
        }
        o += packed ? f->bytes : 8 * f->count;
    }
    return s;
}

/* A sum while its variants are read, one after the other. */
typedef struct fx_sum {
    int64_t variants, small, large; /* variants, values of the small ones, and variants that are not small */
    fx_size one;                    /* the size of the last large variant */
    int64_t bytes;                  /* of the largest variant if every field so far is an immediate, else more than 8 */
    int64_t laid, words;            /* the words after a tag word, all variants over one another: their map and number */
} fx_sum;

/* The first word from `o` on where `f` lies over words of its own kinds, or at the end; its words are then laid. */
static int64_t lay_field(fx_sum *s, int64_t o, const fx_size *f) {
    for (;; o++) {
        int64_t both = s->words - o < f->count ? s->words - o : f->count;
        if ((((s->laid >> o) ^ f->map) & (((int64_t)1 << both) - 1)) == 0) break;
    }
    s->laid |= f->map << o;
    if (s->words < o + f->count) s->words = o + f->count;
    return o;
}

static void sum_variant(fx_sum *s, const fx_witness *const *fs, int64_t n) {
    fx_size p = product_size(fs, n);
    int64_t bytes = 0;
    s->variants++;
    if (n == 0) s->small++;
    else if (p.bytes == 1 && p.at == 0 && p.first + p.free == 256) s->small += p.first;
    else {
        s->large++;
        s->one = p;
    }
    if (n > MOST_WORDS) s->bytes = s->words = MOST_WORDS + 1;
    for (int64_t i = 0, o = 1; i < n && s->words <= MOST_WORDS; i++) {
        const fx_size *f = &fs[i]->size;
        bytes += f->bytes ? f->bytes : 9;
        o = lay_field(s, o, f) + f->count;
    }
    if (s->bytes < bytes) s->bytes = bytes;
}

static fx_size sum_size(const fx_sum *s) {
    fx_size r = {1, 1, 0, 0, s->small, 256 - s->small};
    if (s->large == 0 && s->small <= 256) return r;
    if (s->large == 1 && s->small <= s->one.free) {
        r = s->one;
        r.first += s->small;
        r.free -= s->small;
        return r;
    }
    if (s->variants > 256) return fx_w_ref.size;
    r.first = s->variants;
    r.free = 256 - s->variants;
    if (1 + s->bytes <= 8) r.bytes = fit_bytes(1 + s->bytes);
    else if (s->words <= MOST_WORDS) {
        r.bytes = 0;
        r.count = s->words;
        r.map = s->laid;
    } else return fx_w_ref.size;
    return r;
}

/* The witness of a size: one record for each, kept until exit, since a closure or a table that captures it may outlive
   the call that computed it. Equal sizes give the same record, so `fx_table` finds the table of a type again.
   ponytail: 64 lists; a program has as many records as it has sizes that only a run finds. */
typedef struct witness_list {
    fx_witness w;
    struct witness_list *next;
} witness_list;
static DEVICE witness_list *witnesses[64];

static bool same_size(const fx_size *a, const fx_size *b) {
    return a->bytes == b->bytes && a->count == b->count && a->map == b->map && a->at == b->at && a->first == b->first &&
           a->free == b->free;
}

static const fx_witness *witness_of(const fx_size *s) {
    if (same_size(s, &fx_w_ref.size)) return &fx_w_ref;
    uint64_t h = (uint64_t)(s->bytes + 16 * s->count + 256 * s->map + 65536 * s->at) * 31 + (uint64_t)s->first;
    witness_list **list = &witnesses[(h ^ h >> 8 ^ h >> 16) % 64];
    for (witness_list *l = *list; l; l = l->next)
        if (same_size(&l->w.size, s)) return &l->w;
    witness_list *l = witness_new();
    l->w = !s->map ? fx_w_imm8 : fx_w_ref;
    if (s->count > 1) {
        l->w.dup = many_dup;
        l->w.drop = many_drop;
        l->w.copy = many_copy;
    }
    l->w.width = s->bytes ? s->bytes : 8;
    l->w.size = *s;
    l->next = *list;
    *list = l;
    return &l->w;
}

/* The witness of data with `variants` variants, at arguments known only at run time. For each variant follows its number
   of fields (`int64_t`), and for each field the witness of its type. */
const fx_witness *fx_w_data(int64_t variants, ...) {
    fx_sum s = {0, 0, 0, {0, 0, 0, 0, 0, 0}, 0, 0, 1};
    va_list ap;
    va_start(ap, variants);
    for (int64_t v = 0; v < variants; v++) {
        const fx_witness *fs[MOST_WORDS + 1];
        int64_t n = va_arg(ap, int64_t);
        for (int64_t i = 0; i < n; i++) {
            const fx_witness *w = va_arg(ap, const fx_witness *);
            if (i <= MOST_WORDS) fs[i] = w;
        }
        sum_variant(&s, fs, n);
    }
    va_end(ap);
    fx_size size = sum_size(&s);
    return witness_of(&size);
}

/* ---- width witnesses and accessors (Rules CM3.5, CM3.7) ----

   Baseline code that holds an instance of a parameterised type whose layout its arguments decide
   (`Maybe of A`) computes the instance's witness from the witnesses of its fields' types, and
   reads and builds it through these. All are small and pure, and inlined where the runtime is
   linked as bitcode. Sizes and offsets are in bytes. A field read (`fx_open_get`) is emitted inline
   by the compiler, which knows where a cell's payload starts. Code built for flat values (Rule CM3.9) does not use
   them. */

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
void *fx_reuse_open(int64_t v, const fx_witness *w) { return w->kind ? fx_reuse((fx_header *)(intptr_t)v) : 0; }

void *fx_reuse_excl_open(int64_t v, const fx_witness *w) {
    return w->kind ? fx_reuse_excl((fx_header *)(intptr_t)v) : 0;
}

/* `bits` with the slot `v` stored at byte `at`, narrowed to `width` bytes (Rule CM3.6). */
int64_t fx_imm_put(int64_t bits, int64_t v, int64_t at, int64_t width) {
    return (int64_t)((uint64_t)bits | (((uint64_t)v & width_mask(width)) << (8 * at)));
}
