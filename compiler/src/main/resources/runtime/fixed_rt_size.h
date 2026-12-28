/* Value witnesses, and how many words a value takes (spec/compilation_model.md Rules CM3.5, CM3.8, CM3.9, CM4.1),
   written once: runtime/fixed_rt.c and runtime/fixed_rt_gpu.cpp include this file, and the compiler writes it beside
   whichever of them it builds.

   C11 and C++ alike. The runtime that includes it defines before it: int64_t, uint64_t, intptr_t, bool; DEVICE, the
   storage of a global that changes (each thread's own on the host), and GLOBAL, that of one the program names (empty on
   the host); fx_header, fx_reuse,
   fx_reuse_excl, fx_alloc; fx_die, which stops the program; fx_imm_keep, fx_imm_copy, fx_ref_dup, fx_ref_drop,
   fx_ref_copy; and room, memory that is kept until exit.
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
    0, fx_imm_keep, fx_imm_keep, fx_imm_copy, bytes, 0, { bytes, 1, 0, (bytes) - 1, first, 256 - (first) }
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

/* Several words are counted by code that has their witness. */
void fx_many_dup(int64_t v) {
    (void)v;
    fx_die("internal error: a value of several words counted as one", 103);
}
void fx_many_drop(int64_t v) { fx_many_dup(v); }
int64_t fx_many_copy(int64_t v) { return fx_many_dup(v), v; }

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

/* The marks: static cells whose addresses no other reference has. Mark `n` in the place of a reference is number `n` of
   the spare patterns; compiled code computes its address, and counting one does nothing. */
#define MARK {-1, 0, 0, 0}
#define MARK4 MARK, MARK, MARK, MARK
#define MARK16 MARK4, MARK4, MARK4, MARK4
#define MARK64 MARK16, MARK16, MARK16, MARK16
GLOBAL const fx_header fx_marks[256] = {MARK64, MARK64, MARK64, MARK64};
#undef MARK64
#undef MARK16
#undef MARK4
#undef MARK

/* A sum while its variants are read, one after the other. */
typedef struct fx_sum {
    int64_t variants, small, large; /* variants, values of the small ones, and variants that are not small */
    int64_t which;                  /* the last variant that is not small */
    fx_size one;                    /* its size */
    int64_t bytes;                  /* of the largest variant if every field so far is an immediate, else more than 8 */
    int64_t laid, words;            /* the words after a tag word, all variants over one another: their map and number */
} fx_sum;

/* How a value says which variant it is: by a number, a number or the fields of the one large variant, a tag byte or a tag
   word before the fields; or it is a cell. */
enum { NUMBERS, AMONG, TAG_BYTE, TAG_WORD, CELL };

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

/* One more variant, of the `n` fields `fs`: `number` gets the number of values of the small variants before it, and
   `at` the word of each field in the form TAG_WORD. */
static void sum_variant(fx_sum *s, const fx_witness *const *fs, int64_t n, int64_t *number, int64_t *at) {
    fx_size p = product_size(fs, n);
    int64_t bytes = 0;
    *number = s->small;
    if (n == 0) s->small++;
    else if (p.bytes == 1 && p.at == 0 && p.first + p.free == 256) s->small += p.first;
    else {
        s->large++;
        s->which = s->variants;
        s->one = p;
    }
    s->variants++;
    if (n > MOST_WORDS) s->bytes = s->words = MOST_WORDS + 1;
    for (int64_t i = 0, o = 1; i < n && s->words <= MOST_WORDS; i++) {
        const fx_size *f = &fs[i]->size;
        bytes += f->bytes ? f->bytes : 9;
        at[i] = lay_field(s, o, f);
        o = at[i] + f->count;
    }
    if (s->bytes < bytes) s->bytes = bytes;
}

static fx_size sum_size(const fx_sum *s, int64_t *form) {
    fx_size r = {1, 1, 0, 0, s->small, 256 - s->small};
    *form = NUMBERS;
    if (s->large == 0 && s->small <= 256) return r;
    *form = AMONG;
    if (s->large == 1 && s->small <= s->one.free) {
        r = s->one;
        r.first += s->small;
        r.free -= s->small;
        return r;
    }
    *form = CELL;
    if (s->variants > 256) return fx_w_ref.size;
    r.first = s->variants;
    r.free = 256 - s->variants;
    if (1 + s->bytes <= 8) {
        *form = TAG_BYTE;
        r.bytes = fit_bytes(1 + s->bytes);
    } else if (s->words <= MOST_WORDS) {
        *form = TAG_WORD;
        r.bytes = 0;
        r.count = s->words;
        r.map = s->laid;
    } else return fx_w_ref.size;
    return r;
}

/* ---- values in slots (Rule CM3.3) ----

   Code that does not know a type has a value of it in 64 bits: the value itself if its witness says one word, else the
   address of its words, each in a slot, in the frame of the code that made it. Such an address is never kept: a cell gets
   the words (`fx_slot_store`), and what is read out of a cell, or returned, is copied to storage of the code that asks
   (`to`, room for MOST_WORDS). Address 0 is what an aborted call returned: words that are all 0. */

int64_t fx_slot_load(const int64_t *from, const fx_witness *w, int64_t *to) {
    int64_t n = w->size.count;
    if (n == 1) return *from;
    for (int64_t i = 0; i < n; i++) to[i] = from[i];
    return (int64_t)(intptr_t)to;
}

void fx_slot_store(int64_t *at, int64_t v, const fx_witness *w) {
    int64_t n = w->size.count;
    const int64_t *from = (const int64_t *)(intptr_t)v;
    if (n == 1) *at = v;
    else
        for (int64_t i = 0; i < n; i++) at[i] = from ? from[i] : 0;
}

int64_t fx_slot_copy(int64_t v, const fx_witness *w, int64_t *to) {
    if (w->size.count == 1) return v;
    fx_slot_store(to, v, w);
    return (int64_t)(intptr_t)to;
}

/* One more, or one less, of each reference among the words of `v`, a value of a type that has some (`kind`). */
void fx_slot_dup(int64_t v, const fx_witness *w) {
    const int64_t *from = (const int64_t *)(intptr_t)v;
    if (w->size.count == 1) fx_ref_dup(v);
    else if (from)
        for (int64_t i = 0; i < w->size.count; i++)
            if (w->size.map >> i & 1) fx_ref_dup(from[i]);
}

void fx_slot_drop(int64_t v, const fx_witness *w) {
    const int64_t *from = (const int64_t *)(intptr_t)v;
    if (w->size.count == 1) fx_ref_drop(v);
    else if (from)
        for (int64_t i = 0; i < w->size.count; i++)
            if (w->size.map >> i & 1) fx_ref_drop(from[i]);
}

/* A value where there is room for `most` words only: itself, or a reference to a cell of its words. Its witness there; the
   value put there, and got from there. */
const fx_witness *fx_w_fitted(const fx_witness *w, int64_t most) { return w->size.count <= most ? w : &fx_w_ref; }

int64_t fx_fit(int64_t v, const fx_witness *w, int64_t most) {
    if (w->size.count <= most) return v;
    fx_header *h = (fx_header *)fx_alloc(0, (uint32_t)w->size.map, 8 * w->size.count);
    fx_slot_store((int64_t *)(h + 1), v, w);
    return (int64_t)(intptr_t)h;
}

int64_t fx_unfit(int64_t v, const fx_witness *w, int64_t most, int64_t *to) {
    return w->size.count <= most ? v : fx_slot_load((const int64_t *)((const fx_header *)(intptr_t)v + 1), w, to);
}

/* `v`, under witness `from`, as a value under witness `to`: where `to` has room for fewer words than `from`, a
   reference to a cell of those words (the boxed form of a flat multi-word value in a reference slot). Where `from`
   already fits, `v` itself. */
int64_t fx_slot_fit(int64_t v, const fx_witness *from, const fx_witness *to) {
    if (from->size.count <= to->size.count) return v;
    fx_header *h = (fx_header *)fx_alloc(0, (uint32_t)from->size.map, 8 * from->size.count);
    fx_slot_store((int64_t *)(h + 1), v, from);
    return (int64_t)(intptr_t)h;
}

/* ---- data whose arguments only a run knows ----

   The witness of an instance, with the form of its values: one record for each number of variants and witnesses of their
   fields, kept until exit, since a closure or a table that captures it may outlive the call that computed it. So
   `fx_table` finds the table of a type again. A thread has records of its own.

   Instances whose fields have the same sizes have one witness (`as`), that of the first of them: nothing else of a field's
   type decides how a value is handled. So a function that calls itself at a larger type each time (Rule CM4.2) makes a
   few records, not one for each call.
   ponytail: 64 lists, and a new record is compared with all others; a hash of the sizes if programs have thousands. */
typedef struct fx_field {
    const fx_witness *w;
    int64_t at; /* the field's first byte among the words, or its slot in the cell */
} fx_field;

typedef struct fx_variant {
    int64_t n, number; /* its fields, and the first number of its values */
    fx_field *parts;
    fx_header empty; /* the value of the variant without fields, where values are cells */
} fx_variant;

typedef struct fx_shape {
    fx_witness w;
    const struct fx_shape *as;
    struct fx_shape *next;
    int64_t form, large, at, first; /* the variant that is not small; where the numbers go, and the first of them */
    int64_t variants, len;
    int64_t *sig;
    fx_variant *each;
} fx_shape;

static DEVICE fx_shape *shapes[64];
static DEVICE const fx_shape *recent[64]; /* the last one that each place in the program asked for */

/* The witness of data with `variants` variants, at arguments known only at run time: `sig` has for each variant the number
   of its fields and the witness of each field's type, `len` numbers in all. */
static uint64_t shape_hash(int64_t variants, const int64_t *sig, int64_t len) {
    uint64_t h = (uint64_t)variants;
    for (int64_t i = 0; i < len; i++) h = h * 31 + ((uint64_t)sig[i] >> 4 ^ (uint64_t)sig[i]);
    return h ^ h >> 8 ^ h >> 16;
}

static inline bool shape_is(const fx_shape *s, int64_t variants, const int64_t *sig, int64_t len) {
    if (s->variants != variants || s->len != len) return false;
    for (int64_t i = 0; i < len; i++)
        if (s->sig[i] != sig[i]) return false;
    return true;
}

/* The most words of a field that is in the cell itself, for a cell of `n` fields: more are behind a reference, so that the
   references of a cell are in its first 32 slots. */
static int64_t cell_most(int64_t n) { return n <= 32 / MOST_WORDS ? MOST_WORDS : n <= 32 ? 32 / n : 1; }

/* Where the fields of a variant are: `words`, those of the form TAG_WORD. */
static void place_parts(const fx_shape *s, fx_variant *v, const int64_t *words, bool packed) {
    int64_t at = s->form == TAG_BYTE ? 1 : 0, most = cell_most(v->n);
    for (int64_t i = 0; i < v->n; i++) {
        const fx_size *f = &v->parts[i].w->size;
        v->parts[i].at = s->form == TAG_WORD ? 8 * words[i] : at;
        at += s->form == CELL ? (f->count <= most ? f->count : 1) : packed ? f->bytes : 8 * f->count;
    }
}

static fx_shape *shape_new(int64_t variants, const int64_t *sig, int64_t len) {
    int64_t parts = len - variants;
    fx_shape *s = (fx_shape *)room((int64_t)(sizeof(fx_shape) + (uint64_t)variants * sizeof(fx_variant) +
                                             (uint64_t)parts * (sizeof(fx_field) + sizeof(int64_t)) +
                                             (uint64_t)len * sizeof(int64_t)));
    fx_field *part;
    int64_t *words;
    fx_sum sum = {0, 0, 0, 0, {0, 0, 0, 0, 0, 0}, 0, 0, 1};
    s->variants = variants;
    s->len = len;
    s->each = (fx_variant *)(s + 1);
    part = (fx_field *)(s->each + variants);
    words = (int64_t *)(part + parts);
    s->sig = words + parts;
    for (int64_t i = 0; i < len; i++) s->sig[i] = sig[i];
    for (int64_t v = 0, from = 0; v < variants; v++) {
        fx_variant *e = &s->each[v];
        const fx_witness *fs[MOST_WORDS + 1];
        int64_t at[MOST_WORDS + 1] = {0};
        e->n = *sig++;
        e->parts = part + from;
        e->empty.rc = -1;
        e->empty.tag = (uint16_t)v;
        e->empty.words = 0;
        e->empty.refs = 0;
        for (int64_t i = 0; i < e->n; i++) {
            const fx_witness *w = (const fx_witness *)(intptr_t)*sig++;
            e->parts[i].w = w;
            if (i <= MOST_WORDS) fs[i] = w;
        }
        sum_variant(&sum, fs, e->n, &e->number, at);
        for (int64_t i = 0; i < e->n && i < MOST_WORDS; i++) words[from + i] = at[i];
        from += e->n;
    }
    fx_size size = sum_size(&sum, &s->form);
    s->large = s->form == AMONG ? sum.which : -1;
    s->at = s->form == AMONG ? sum.one.at : 0;
    s->first = s->form == AMONG ? sum.one.first : 0;
    if (s->form == AMONG) { /* of more words than data has: a reference, to a cell */
        const fx_variant *e = &s->each[s->large];
        int64_t n = 0;
        for (int64_t i = 0; i < e->n; i++) n += e->parts[i].w->size.count;
        if (n > MOST_WORDS) s->form = CELL;
    }
    for (int64_t v = 0; v < variants; v++)
        place_parts(s, &s->each[v], words + (s->each[v].parts - part), size.bytes != 0);
    s->w = !size.map ? fx_w_imm8 : fx_w_ref;
    if (size.count > 1) {
        s->w.dup = fx_many_dup;
        s->w.drop = fx_many_drop;
        s->w.copy = fx_many_copy;
    }
    s->w.width = size.bytes ? size.bytes : 8;
    s->w.size = size;
    return s;
}

static bool size_is(const fx_size *a, const fx_size *b) {
    return a->bytes == b->bytes && a->count == b->count && a->map == b->map && a->at == b->at && a->first == b->first &&
           a->free == b->free;
}

/* Whether the variants of `a` and `b` have as many fields, of the same sizes. */
static bool laid_alike(const fx_shape *a, const fx_shape *b) {
    if (a->variants != b->variants || a->len != b->len) return false;
    for (int64_t v = 0; v < a->variants; v++) {
        if (a->each[v].n != b->each[v].n) return false;
        for (int64_t i = 0; i < a->each[v].n; i++)
            if (!size_is(&a->each[v].parts[i].w->size, &b->each[v].parts[i].w->size)) return false;
    }
    return true;
}

/* The record whose witness the new record `s` has: itself if no other is laid out alike. */
static const fx_shape *shape_as(const fx_shape *s) {
    for (int64_t i = 0; i < 64; i++)
        for (const fx_shape *o = shapes[i]; o; o = o->next)
            if (laid_alike(o, s)) return o->as;
    return s;
}

__attribute__((noinline)) static const fx_witness *shape_find(int64_t place, int64_t variants, const int64_t *sig,
                                                              int64_t len) {
    fx_shape **list = &shapes[shape_hash(variants, sig, len) % 64], *s;
    for (s = *list; s && !shape_is(s, variants, sig, len); s = s->next) {}
    if (!s) {
        s = shape_new(variants, sig, len);
        s->as = shape_as(s);
        s->next = *list;
        *list = s;
    }
    recent[place] = s;
    return &s->as->w;
}

/* Inlined, where `len` is a constant, so that a place that asks for the same instance again pays a few comparisons. */
__attribute__((always_inline)) const fx_witness *fx_w_data(int64_t place, int64_t variants, const int64_t *sig,
                                                           int64_t len) {
    const fx_shape *s = recent[place];
    return s && shape_is(s, variants, sig, len) ? &s->as->w : shape_find(place, variants, sig, len);
}

/* An instance's witness is the first member of its shape. */
static const fx_shape *shape_of(const fx_witness *w) { return (const fx_shape *)w; }

static uint64_t width_mask(int64_t width) { return width >= 8 ? ~(uint64_t)0 : ((uint64_t)1 << (8 * width)) - 1; }

/* The address of mark `n`. */
static int64_t mark_at(int64_t n) { return (int64_t)(intptr_t)&fx_marks[n]; }

/* The number in the word `v`, where numbers go: of a mark, or from 256 on if a reference is there. */
static uint64_t number_in(const fx_shape *s, const int64_t *words) {
    int64_t v = words[s->at / 8];
    if (s->w.size.map >> (s->at / 8) & 1) return ((uint64_t)v - (uint64_t)mark_at(0)) / sizeof(fx_header);
    return (uint64_t)v >> 8 * (s->at % 8) & 255;
}

static bool small_in(const fx_shape *s, int64_t tag) { return s->form == NUMBERS || (s->form == AMONG && tag != s->large); }

static int64_t cell_new(const fx_shape *s, int64_t tag, const int64_t *fields) {
    const fx_variant *v = &s->each[tag];
    int64_t most = cell_most(v->n), slots = 0;
    uint32_t refs = 0;
    if (v->n == 0) return (int64_t)(intptr_t)&v->empty;
    for (int64_t i = 0; i < v->n; i++) {
        const fx_size *f = &fx_w_fitted(v->parts[i].w, most)->size;
        slots = v->parts[i].at + f->count;
        if (f->map) refs |= (uint32_t)f->map << v->parts[i].at;
    }
    fx_header *h = (fx_header *)fx_alloc((uint32_t)tag, refs, 8 * slots);
    for (int64_t i = 0; i < v->n; i++) {
        const fx_witness *w = v->parts[i].w;
        fx_slot_store((int64_t *)(h + 1) + v->parts[i].at, fx_fit(fields[i], w, most), fx_w_fitted(w, most));
    }
    return (int64_t)(intptr_t)h;
}

/* The value of variant `tag` of an instance with witness `w`, of the fields in the slots `fields`, which it takes over. */
int64_t fx_data_new(const fx_witness *w, int64_t tag, const int64_t *fields, int64_t *to) {
    const fx_shape *s = shape_of(w);
    const fx_variant *v = &s->each[tag];
    int64_t one, n = w->size.count, *words = n == 1 ? &one : to;
    if (s->form == CELL) return cell_new(s, tag, fields);
    for (int64_t i = 0; i < n; i++) words[i] = w->size.map >> i & 1 ? mark_at(0) : 0;
    if (small_in(s, tag)) {
        int64_t k = s->first + v->number + (v->n ? fields[0] & 255 : 0);
        words[s->at / 8] = w->size.map >> (s->at / 8) & 1 ? mark_at(k) : (int64_t)((uint64_t)k << 8 * (s->at % 8));
    } else {
        if (s->form != AMONG) words[0] = tag;
        for (int64_t i = 0; i < v->n; i++) {
            const fx_witness *f = v->parts[i].w;
            int64_t at = v->parts[i].at;
            if (f->size.bytes)
                words[at / 8] |= (int64_t)(((uint64_t)fields[i] & width_mask(f->size.bytes)) << 8 * (at % 8));
            else fx_slot_store(words + at / 8, fields[i], f);
        }
    }
    return n == 1 ? one : (int64_t)(intptr_t)to;
}

/* Field `i` of the value `v`, which is of variant `tag`: borrowed, as a field of a cell is. */
int64_t fx_data_get(int64_t v, const fx_witness *w, int64_t tag, int64_t i, int64_t *to) {
    const fx_shape *s = shape_of(w);
    const fx_field *p = &s->each[tag].parts[i];
    const int64_t *words = w->size.count == 1 ? &v : (const int64_t *)(intptr_t)v;
    if (s->form == CELL) {
        int64_t most = cell_most(s->each[tag].n);
        const int64_t *at = (const int64_t *)((const fx_header *)(intptr_t)v + 1) + p->at;
        return p->w->size.count <= most ? fx_slot_load(at, p->w, to) : fx_unfit(*at, p->w, most, to);
    }
    if (small_in(s, tag)) return (int64_t)(number_in(s, words) - (uint64_t)(s->first + s->each[tag].number)) & 255;
    if (p->w->size.bytes) return (int64_t)((uint64_t)words[p->at / 8] >> 8 * (p->at % 8) & width_mask(p->w->size.bytes));
    return fx_slot_load(words + p->at / 8, p->w, to);
}

/* The variant of the value `v`. */
int32_t fx_data_tag(int64_t v, const fx_witness *w) {
    const fx_shape *s = shape_of(w);
    const int64_t *words = w->size.count == 1 ? &v : (const int64_t *)(intptr_t)v;
    int64_t last = 0;
    uint64_t n;
    if (s->form == CELL) return ((const fx_header *)(intptr_t)v)->tag;
    if (s->form == TAG_BYTE || s->form == TAG_WORD) return (int32_t)(words[0] & 255);
    n = number_in(s, words) - (uint64_t)s->first;
    if (s->form == AMONG && n >= 256 - (uint64_t)s->first) return (int32_t)s->large;
    for (int64_t t = 0; t < s->variants; t++)
        if (t != s->large && (uint64_t)s->each[t].number <= n) last = t;
    return (int32_t)last;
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
