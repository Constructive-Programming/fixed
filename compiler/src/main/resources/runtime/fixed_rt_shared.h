/* What both runtimes have in common, written once: runtime/fixed_rt.c and runtime/fixed_rt_gpu.cpp include this file, and
   the compiler writes it beside whichever of them it builds. Counting and reuse of cells, value witnesses and the sizes of
   data, capability tables, failures and handlers, strings and packed arrays.

   C11 and C++ alike. The runtime that includes it defines before it: int64_t, uint64_t, uintptr_t and the like, bool;
   DEVICE, the storage of a global that changes (each thread's own on the host), and GLOBAL, that of one the program names
   (empty on the host); fx_header and fx_string; fx_die, which stops the program; STAT, which counts or does nothing;
   LIST_WORDS, MIN_WORDS, free_list, block_new and block_free, the memory of cells; room, memory of any other use, and
   room_end, its end, which the device ignores; bytes_copy, bytes_clear and bytes_cmp. A checked build (FX_CHECK_FRAME, FX_CHECK_FREE)
   is the host's only, with what it names. After it the runtime defines fx_read_bytes.
   The device includes this file inside `extern "C"`, which makes its fx_ functions its exports. */

/* ---- cells: counts, holes, reuse ---- */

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

/* `h`, a parameter that every call surely gives a cell of a frame, a static one or, once aborted, null
   (spec/memory_management.md Rule PR8.2.c). FX_CHECK_FRAME (test builds) verifies the claim. */
void fx_framed(const fx_header *h) {
#ifdef FX_CHECK_FRAME
    if (!h) return;
    if (on_frame_stack(h)) {
        int64_t check = ((const int64_t *)h)[-1];
        if (check <= FRAME_DEAD && check > FRAME_BARE) fx_die("internal error: a frame cell used after its scope ended", 103);
    } else if (h->rc >= 0) fx_die("internal error: a value on the heap where every call gives one on a frame", 103);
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
#define FX_HOLE 0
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

static DEVICE fx_header *failure; /* the pending one: below, "failures" */

/* Stop where a cell is made while a failure is pending (checked builds). A call that may abort is
   tested right after it, and a cleanup sets the failure aside first, so no code that builds runs
   then. The holes without a marker depend on it (spec/memory_management.md Rule MM7.1): a function
   proved unable to abort is unable to only where it is entered with none pending. */
static inline void check_not_aborting(void) {
#ifdef FX_CHECK_FREE
    if (failure) fx_die("internal error: a cell made while a failure is pending", 103);
#endif
}

void *fx_alloc(uint32_t tag, uint32_t refs, int64_t payload) {
    check_not_aborting();
    size_t words = (sizeof(fx_header) + (size_t)payload + 7) / 8;
    if (words < MIN_WORDS) words = MIN_WORDS;
    fx_header *h = words <= LIST_WORDS ? free_list[words] : 0;
    if (h) {
#ifdef FX_CHECK_FREE
        if (h->rc != FREED) fx_die("internal error: a freed cell was counted or written", 103);
#endif
        __builtin_memcpy(&free_list[words], h + 1, sizeof(void *)); /* untyped: the slot held a field of another type */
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
static inline fx_header *slot_at(fx_header *h, int64_t i) {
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

/* Test builds: what a static or frame cell refers to has no count. */
static inline void check_uncounted(fx_header *h, uint32_t refs) {
#ifdef FX_CHECK_FREE
    for (; refs; refs &= refs - 1) {
        fx_header *c = slot_at(h, __builtin_ctz(refs));
        fx_dup(c); /* stops on a freed cell or an unfilled hole */
        if (c && c->rc > 0) fx_die("internal error: a static or frame cell refers to a counted cell", 103);
    }
#endif
    (void)h, (void)refs;
}

/* The end of a cell taken apart: freed with its other children where it is uniquely held (a free,
   not a count operation); released where it is shared, and the moved references duplicated. A static or
   frame cell needs neither: what it refers to has nothing to count, as one that borrows a counted cell
   (spec/memory_management.md Rule MM4.2) never ends here. A plain build does not even read those. */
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
    check_uncounted(h, moved);
}

/* Code the compiler proved unreachable (a `match`'s excluded arm, a type with no value): test builds stop
   with an internal error where the proof was wrong; a plain build is followed by LLVM `unreachable`. */
void fx_unreachable(void) {
#ifdef FX_CHECK_EXCL
    fx_die("internal error: code marked unreachable was entered", 103);
#endif
}

/* Exclusively owned: no test. FX_CHECK_EXCL (test builds) verifies the claim. The code took the `moved` references over. */
void *fx_reuse_excl_moved(fx_header *h, uint32_t moved) {
    check_filled(h);
    check_live(h);
#ifdef FX_CHECK_EXCL
    /* A frame cell may be built again in place, a static one not: only FX_CHECK_FRAME tells them apart. */
#ifdef FX_CHECK_FRAME
    bool frame = on_frame_stack(h);
#else
    bool frame = h->rc < 0;
#endif
    if (h->rc != 1 && !frame) fx_die("internal error: reused a cell that is not exclusively owned", 103);
    if (frame) check_uncounted(h, h->refs | moved);
#endif
    STAT(count.reuse_excl++);
    return reclaim_but(h, moved);
}

void *fx_reuse_excl(fx_header *h) { return fx_reuse_excl_moved(h, 0); }

/* Shared: Koka's path. Reuse when the count says no one else holds it; else the `moved` references are duplicated and our
   share is released. */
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
    return 0;
}

void *fx_reuse(fx_header *h) { return fx_reuse_moved(h, 0); }

/* A cell for a constructor: the reuse token if there is one, else a fresh allocation. */
void *fx_alloc_at(void *token, uint32_t tag, uint32_t refs, int64_t payload) {
    if (!token) return fx_alloc(tag, refs, payload);
    check_not_aborting();
    fx_header *h = (fx_header *)token; /* its count is 1, or a frame cell's (fx_reuse_excl_moved) */
    h->tag = (uint16_t)tag; /* the block keeps its size */
    h->refs = refs;
    return h;
}

/* The same for a cell whose size only a run knows: that of the token may be too small. */
void *fx_alloc_fit(void *token, uint32_t tag, uint32_t refs, int64_t payload) {
    fx_header *h = (fx_header *)token;
    if (h && 8 * (int64_t)h->words < (int64_t)sizeof(fx_header) + payload) {
        block_free(h);
        STAT(count.free++);
        h = 0;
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

/* Count one reference to `h` (not 0) gone: whether it was the last. A static or frame cell's
   negative count is left alone, so it is never the last. */
static inline bool release(fx_header *h) {
    check_live(h);
    if (h->rc < 0) return false; /* static or frame: no count operation */
    STAT(count.drop++);
    return --h->rc == 0;
}

/* The tag of an array whose elements hold references: its `refs` is no map but what one element is (`fx_w_element`). */
#define ARRAY_TAG 0xFFFF

/* Cells whose count reached zero, waiting for free_cell, linked through their dead count words.
   Empty whenever free_cell returns, and free_cell never re-enters, so it can be static (saves a
   register across `block_free`). */
static DEVICE fx_header *pending;

/* `c`, if nothing else holds it, waits on `pending`. */
static inline void release_later(fx_header *c) {
    if (!c || !release(c)) return;
    c->rc = (int64_t)(intptr_t)pending;
    pending = c;
}

/* The same bits are set for each element of an array (formal/Fixed/Memory/Runtime/Arrays.lean, `array_bit`). */
static __attribute__((noinline)) void release_elements(fx_header *h) {
#ifdef FX_ENDS
    if (elements_end(h)) return;
#endif
    int64_t words = (h->refs & 255) / 8, len = *(const int64_t *)(h + 1);
    for (int64_t i = 0; i < len; i++)
        for (uint32_t map = h->refs >> 8; map; map &= map - 1)
            release_later(slot_at(h, 1 + i * words + __builtin_ctz(map)));
}

/* Release the children of the dead cell `h` but the one in its highest marked slot, which it
   returns (NULL if it has none, and for an array): each other child whose count reaches zero waits on `pending`. */
static inline fx_header *release_children_but_last(fx_header *h) {
    uint32_t refs = h->refs;
    if (!refs) return 0;
    if (__builtin_expect(h->tag == ARRAY_TAG, 0)) {
        release_elements(h);
        return 0;
    }
    uint32_t hi = 31 - (uint32_t)__builtin_clz(refs);
    fx_header *last = slot_at(h, hi);
    for (refs &= ~(1u << hi); refs; refs &= refs - 1) release_later(slot_at(h, __builtin_ctz(refs)));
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

/* ---- value witnesses (spec/compilation_model.md Rules CM3.5, CM3.8, CM3.9, CM4.1) ----

   A witness describes how to handle a value of a type the code cannot see. Fields are only ever appended, so emitted
   code reads each by its position, never by a byte offset: `kind` (1 when its slot holds a counted reference, so that it
   is the slot's reference-map bit), then the code pointers `dup` and `drop`, which are pointer-width, `width`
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
    int64_t width;
    void (*diag)(int64_t); /* diagnostic printer of a concrete cell type (spec/diagnostics.md DG3.6) */
    fx_size size;
} fx_witness;

/* An immediate's `dup` and `drop`: emitted code tests `kind` first and does not call it; were it
   called, the counter would show it. */
void fx_imm_keep(int64_t v) {
    (void)v;
    STAT(count.wop++);
}
void fx_ref_dup(int64_t v) {
    STAT(count.wop++);
    fx_dup((fx_header *)(intptr_t)v);
}
void fx_ref_drop(int64_t v) {
    STAT(count.wop++);
    fx_drop((fx_header *)(intptr_t)v);
}

#define IMMEDIATE(bytes, first) \
    0, fx_imm_keep, fx_imm_keep, bytes, 0, { bytes, 1, 0, (bytes) - 1, first, 256 - (first) }
GLOBAL const fx_witness fx_w_imm1 = {IMMEDIATE(1, 256)};
GLOBAL const fx_witness fx_w_imm2 = {IMMEDIATE(2, 256)};
GLOBAL const fx_witness fx_w_imm4 = {IMMEDIATE(4, 256)};
GLOBAL const fx_witness fx_w_imm8 = {IMMEDIATE(8, 256)};
/* Types that have fewer values than their bytes can tell apart. */
GLOBAL const fx_witness fx_w_unit = {IMMEDIATE(1, 1)};
GLOBAL const fx_witness fx_w_bool = {IMMEDIATE(1, 2)};
GLOBAL const fx_witness fx_w_char = {IMMEDIATE(4, 1)};
#undef IMMEDIATE
GLOBAL const fx_witness fx_w_ref = {1, fx_ref_dup, fx_ref_drop, 8, 0, {0, 1, 1, 0, 0, 256}};

/* Several words are counted by code that has their witness. */
void fx_many_dup(int64_t v) {
    (void)v;
    fx_die("internal error: a value of several words counted as one", 103);
}
void fx_many_drop(int64_t v) { fx_many_dup(v); }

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

/* `fx_framed` of each reference among the words of `v`. */
void fx_slot_framed(int64_t v, const fx_witness *w) {
    const int64_t *from = w->size.count == 1 ? &v : (const int64_t *)(intptr_t)v;
    for (int64_t i = 0; from && i < w->size.count; i++)
        if (w->size.map >> i & 1) fx_framed((const fx_header *)(intptr_t)from[i]);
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

static DEVICE fx_table_key *tables;
static DEVICE uint64_t tables_cap, tables_len;

static uint64_t table_hash(const void *layout, int64_t n, void *const *args) {
    uint64_t h = (uintptr_t)layout * 0x9E3779B97F4A7C15u;
    for (int64_t i = 0; i < n; i++) h = (h ^ (uintptr_t)args[i]) * 0x100000001B3u;
    return h;
}

/* The witnesses and tables a record holds, after its entries. */
static void *const *table_args(const fx_table_key *k) { return k->table + 2 * k->entries; }

static bool table_is(const fx_table_key *k, const void *layout, int64_t n, void *const *args) {
    return k->layout == layout && k->n == n && bytes_cmp(table_args(k), args, n * (int64_t)sizeof(void *)) == 0;
}

/* The slot of the record of `layout` and `args` in `tables`: the one that holds it, else the empty
   one where it goes. */
static uint64_t table_slot(const void *layout, int64_t n, void *const *args) {
    uint64_t i = table_hash(layout, n, args) & (tables_cap - 1);
    while (tables[i].layout && !table_is(&tables[i], layout, n, args)) i = (i + 1) & (tables_cap - 1);
    return i;
}

/* Double `tables` (64 slots the first time) and place each record again. */
static void tables_grow(void) {
    fx_table_key *old = tables;
    uint64_t old_cap = tables_cap;
    tables_cap = old_cap ? 2 * old_cap : 64;
    tables = (fx_table_key *)room((int64_t)(tables_cap * sizeof *tables));
    for (uint64_t i = 0; i < tables_cap; i++) tables[i].layout = 0;
    for (uint64_t i = 0; i < old_cap; i++)
        if (old[i].layout) tables[table_slot(old[i].layout, old[i].n, table_args(&old[i]))] = old[i];
    room_end(old);
}

void *fx_table(const void *layout, int64_t entries, int64_t n, ...) {
    void *args[64];
    if (n > 64) fx_die("internal error: a table built at run time with more than 64 arguments", 103);
    va_list ap;
    va_start(ap, n);
    for (int64_t i = 0; i < n; i++) args[i] = va_arg(ap, void *);
    va_end(ap);
    if (2 * (tables_len + 1) > tables_cap) tables_grow();
    uint64_t i = table_slot(layout, n, args);
    if (tables[i].layout) return tables[i].table;
    void **t = (void **)room((2 * entries + n) * (int64_t)sizeof(void *));
    bytes_copy(t, layout, 2 * entries * (int64_t)sizeof(void *));
    bytes_copy(t + 2 * entries, args, n * (int64_t)sizeof(void *));
    tables[i] = (fx_table_key){layout, entries, n, t};
    tables_len++;
    return t;
}

/* ---- failures (slice §4.6) ----

   A failure is one cell, an ordinary counted value: its payload in slot 0, a reference where its witness says so
   (`fx_w_ref`, or the witness of a value of parameter type that is one), else bits that nobody counts; the effect's id
   in slot 1; in slot 2 the failures suppressed on it, last first, each linked to the next by its own slot 2. So a drop
   releases it as it does any cell. Its tag says what else is known. One that owns nothing, such as that of an operation
   without arguments, is not on the heap but in `own_failure`, one for each thread, if that is free; it leaves it before
   it is linked to another, so a link always leads to a counted cell. `failure` is the pending one, NULL if there is none:
   a program is aborting while it is set. Model: `formal/Fixed/Memory/Runtime/Failure.lean`. */

enum {
    PLAIN,
    OWNED,  /* the payload has a release (Rule Q7.6.b): only that release, never a free, discharges it */
    DECODE, /* the payload is the offset */
    ARITH   /* plus its kind; the payload is its position, a literal */
};
static DEVICE fx_header *caught; /* the failure a handler clause just caught, until `fx_abort_caught_end` */

static inline int64_t *failure_slots(fx_header *f) { return (int64_t *)(f + 1); }
static inline fx_header *suppressed(fx_header *f) { return slot_at(f, 2); }
static inline void suppress(fx_header *f, fx_header *last) { failure_slots(f)[2] = slot_of(last); }
static inline int64_t effect_of(fx_header *f) { return failure_slots(f)[1]; }

static DEVICE struct {
    fx_header h;
    int64_t slots[3];
} own_failure;
static DEVICE bool own_failure_used;

static fx_header *failure_cell(uint32_t tag, uint32_t refs, int64_t payload, int64_t effect) {
    fx_header *f = (fx_header *)fx_alloc(tag, refs, 3 * sizeof(int64_t));
    failure_slots(f)[0] = payload;
    failure_slots(f)[1] = effect;
    suppress(f, 0);
    return f;
}

static void fail(uint32_t tag, int64_t effect, int64_t payload, const fx_witness *w) {
    bool counted = w && w->kind;
    fx_header *held = counted ? (fx_header *)(uintptr_t)payload : 0;
    if (tag != PLAIN || own_failure_used || (held && held->rc != -1)) {
        failure = failure_cell(tag, counted ? 5 : 4, payload, effect);
        return;
    }
    own_failure_used = true;
    fx_header *f = &own_failure.h;
    f->rc = -1;
    f->tag = PLAIN;
    f->refs = counted ? 5 : 4;
    failure_slots(f)[0] = payload;
    failure_slots(f)[1] = effect;
    suppress(f, 0);
    failure = f;
}

/* `f` as a cell that can be linked to another. No failure is pending. */
static fx_header *linkable(fx_header *f) {
    if (f != &own_failure.h) return f;
    own_failure_used = false;
    return failure_cell(PLAIN, f->refs, failure_slots(f)[0], effect_of(f));
}

void fx_abort(int64_t effect, int64_t payload, const fx_witness *w) { fail(PLAIN, effect, payload, w); }
void fx_abort_owned(int64_t effect, int64_t payload, const fx_witness *w) { fail(OWNED, effect, payload, w); }
void fx_abort_arith(int64_t effect, int32_t kind, fx_string *at) { fail(ARITH + (uint32_t)kind, effect, slot_of(at), 0); }
void fx_abort_decode(int64_t effect, uint64_t offset) { fail(DECODE, effect, (int64_t)offset, 0); }

bool fx_aborting(void) { return failure != 0; }

/* Cleanup under a pending failure (docs/plans/resource-ownership.md): `fx_abort_suspend` hands the failure to the
   caller, NULL if there is none, so that one cleanup runs in full; `fx_abort_resume` takes it back. The first failure
   wins: one the cleanup let escape is suppressed on it, after those suppressed on it before and followed by its own.
   `fx_abort_rejoin` does nothing; the code generator tests for an abort after it, as after a call. */
fx_header *fx_abort_suspend(void) {
    fx_header *f = failure;
    failure = 0;
    return f;
}

void fx_abort_resume(fx_header *kept) {
    if (!kept) return;
    if (failure) {
        fx_header *later = linkable(fx_abort_suspend());
        kept = linkable(kept);
        fx_header *last = suppressed(later), *end = last;
        suppress(later, suppressed(kept));
        while (end && suppressed(end)) end = suppressed(end);
        if (end) suppress(end, later);
        suppress(kept, end ? last : later);
    }
    failure = kept;
}

void fx_abort_rejoin(void) {}

/* A payload with a release that no clause took on to run (Rule Q7.6.b): freeing it would count a free as a
   release, and keeping it would leak it, so the program ends. */
void fx_suppressed_orphan(void) {
    fx_die("a suppressed failure's payload needs a release that its receiving clause cannot run", 105);
}

void fx_suppressed_plain(fx_header *f) {
    if (f->tag == OWNED) fx_suppressed_orphan();
}

static void failure_end(fx_header *f) {
    if (f == &own_failure.h) {
        own_failure_used = false;
        return;
    }
    for (fx_header *s = suppressed(f); s; s = suppressed(s)) fx_suppressed_plain(s);
    fx_drop(f);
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

/* True, and the failure no longer pending but caught, if the program is aborting with `effect`. The clause takes what it
   needs of it, its payload and the failures suppressed on it, and then ends it, before anything else of it runs. */
bool fx_abort_catch(int64_t effect) {
    if (!failure || !effect_matches(effect_of(failure), effect)) return false;
    caught = fx_abort_suspend();
    return true;
}

int64_t fx_abort_payload(void) {
    caught->refs &= ~1u;
    return failure_slots(caught)[0];
}

fx_header *fx_abort_suppressed(void) {
    fx_header *s = suppressed(caught);
    suppress(caught, 0);
    return s;
}

void fx_abort_caught_end(void) { failure_end(caught); }

void fx_panic_arith(int32_t kind, fx_string *at);
void fx_panic_decode(uint64_t offset);

/* What is left of a failure at the end of `main`: these kinds end the program (spec/effects.md Rule E3.6.j), and the
   types let no other come so far. */
static void failure_at_end(void) {
    if (!failure) return;
    if (failure->tag < DECODE) fx_die("internal error: a failure reached the end of the program", 103);
    if (failure->tag == DECODE) fx_panic_decode((uint64_t)failure_slots(failure)[0]);
    fx_panic_arith((int32_t)failure->tag - ARITH, (fx_string *)slot_at(failure, 0));
}

/* What a clause reads of the failures suppressed on the one it caught: whether there is one, the one before it, its
   effect, whether it is of the instance `effect` (as a tagged catch decides), and its payload. A reference is shared. */
bool fx_suppressed_any(fx_header *f) { return f != 0; }

fx_header *fx_suppressed_next(fx_header *f) {
    fx_dup(suppressed(f));
    return suppressed(f);
}

int64_t fx_suppressed_effect(fx_header *f) { return effect_of(f); }
bool fx_suppressed_is(fx_header *f, int64_t effect) { return effect_matches(effect_of(f), effect); }

int64_t fx_suppressed_payload(fx_header *f) {
    if (f->refs & 1u) fx_dup(slot_at(f, 0));
    return failure_slots(f)[0];
}

/* ---- strings ----

   A function of the runtime borrows what it is given: it neither keeps nor frees it, and the caller frees it after its
   last use. One that takes an argument over has a reason: the result may be that argument
   (`fx_str_from_utf8`), or its memory is reused (`fx_array_own`). `RuntimeCalls.scala` lists which. */

static fx_string *str_new(int64_t len) {
    fx_string *s = (fx_string *)fx_alloc(0, 0, sizeof(int64_t) + (size_t)len + 1);
    s->len = len;
    s->bytes[len] = 0;
    return s;
}

static fx_string *str_of(const char *c, int64_t len) {
    fx_string *s = str_new(len);
    bytes_copy(s->bytes, c, len);
    return s;
}

fx_string *fx_str_concat(fx_string *a, fx_string *b) {
    fx_string *s = str_new(a->len + b->len);
    bytes_copy(s->bytes, a->bytes, a->len);
    bytes_copy(s->bytes + a->len, b->bytes, b->len);
    return s;
}

fx_string *fx_str_append(fx_string *a, fx_string *b);

/* A text of at most ten digits outside the heap. Its count is that of a cell in use, so that no function takes it for a
   static one and keeps it. */
typedef union {
    fx_string text;
    char room[sizeof(fx_string) + 11];
} digits_text;

static fx_string *digits_of(digits_text *d, uint32_t v) {
    int n = 1;
    for (uint32_t w = v; w >= 10; w /= 10) n++;
    d->text.h.rc = 1;
    d->text.len = n;
    do d->text.bytes[--n] = (char)('0' + v % 10);
    while (v /= 10);
    return &d->text;
}

/* `fx_str_concat` and `fx_str_append` of the decimal text of `v`, which gets no cell (`Digits.scala`). */
fx_string *fx_str_concat_u32(fx_string *a, uint32_t v) {
    digits_text d;
    return fx_str_concat(a, digits_of(&d, v));
}

fx_string *fx_str_append_u32(fx_string *a, uint32_t v) {
    digits_text d;
    return fx_str_append(a, digits_of(&d, v));
}

bool fx_str_eq(fx_string *a, fx_string *b) {
    return a->len == b->len && bytes_cmp(a->bytes, b->bytes, a->len) == 0;
}

/* The order of two strings: negative, zero or positive as `a` is before, equal to or after `b`,
 * comparing bytes as unsigned values and a prefix before the longer string. */
int32_t fx_str_cmp(fx_string *a, fx_string *b) {
    int64_t n = a->len < b->len ? a->len : b->len;
    int c = n > 0 ? bytes_cmp(a->bytes, b->bytes, n) : 0;
    return c != 0 ? (c < 0 ? -1 : 1) : (a->len < b->len ? -1 : a->len > b->len ? 1 : 0);
}

/* Validate UTF-8 per RFC 3629 (Unicode scalar values only: no overlongs, no surrogates U+D800..U+DFFF,
   no values > U+10FFFF, no truncated sequences, no stray continuations; embedded NUL U+0000 is valid).
   Returns -1 when valid, or the byte offset of the first invalid sequence. `n` bytes follow the first one, `len` where
   none can start with it, and the first of them is in [lo, hi]. */
static int64_t utf8_first_invalid(const unsigned char *b, int64_t len) {
    for (int64_t i = 0, n; i < len; i += n + 1) {
        unsigned char c = b[i];
        if (c < 0x80) {
            n = 0;
            continue;
        }
        unsigned char lo = c == 0xE0 ? 0xA0 : c == 0xF0 ? 0x90 : 0x80, hi = c == 0xED ? 0x9F : c == 0xF4 ? 0x8F : 0xBF;
        n = c >= 0xC2 && c <= 0xDF ? 1 : (c & 0xF0) == 0xE0 ? 2 : c >= 0xF0 && c <= 0xF4 ? 3 : len;
        if (i + n >= len) return i;
        for (int64_t k = 1; k <= n; k++, lo = 0x80, hi = 0xBF)
            if (b[i + k] < lo || b[i + k] > hi) return i;
    }
    return -1;
}

fx_string *fx_read_bytes(void);

fx_string *fx_str_from_utf8(int64_t decode_effect, fx_string *b) {
    int64_t bad = utf8_first_invalid((const unsigned char *)b->bytes, b->len);
    if (bad >= 0) {
        fx_drop(&b->h);
        fx_abort_decode(decode_effect, (uint64_t)bad);
        return 0;
    }
    return b;
}

fx_string *fx_read_line(int64_t decode_effect) {
    return fx_str_from_utf8(decode_effect, fx_read_bytes());
}

/* ---- the packed array (Array of A, docs/plans/phase-5.1-numeric-arrays.md §4.2) ----

   `len` elements from offset 24 on, followed by a zero byte: immediates packed at their width (1, 2, 4 or 8 bytes), little-endian,
   and any other element as its words, 8 bytes each. What one element is, from its type or, where the code does not know
   that, from its witness (`fx_w_element`), is a number: its bytes, and above bit 8 the map of the references among its
   words. An array whose elements have some keeps that number in its header, for `fx_drop`, and is cleared when it is made,
   so that it can be dropped before it is full. It is laid out as `fx_string` is, so an
   `Array of u8` is a byte string: `Bytes` (spec/stdlib.md Rule S3.7.a), `fx_str_eq`, `fx_str_cmp` and
   `fx_str_from_utf8` take it as it is. Reads borrow the array; a write takes it
   from `fx_array_own`, which gives it back where its count is 1 and else copies it once, then puts the element. The
   count test is counted as a reuse's is. No access tests its index: the code that makes it does. */

typedef fx_string fx_array;

/* What an element of `w`'s type is. */
int64_t fx_w_element(const fx_witness *w) {
    return w->size.bytes ? w->size.bytes : 8 * w->size.count | w->size.map << 8;
}

static fx_array *array_room(int64_t len, int64_t element) {
    int64_t width = element & 255, map = element >> 8;
    if ((uint64_t)len > (uint64_t)(INT64_MAX - 64) / (uint64_t)width) fx_die("out of memory", 102);
    fx_array *a = (fx_array *)fx_alloc(map ? ARRAY_TAG : 0, map ? (uint32_t)element : 0, 8 + len * width + 1);
    a->bytes[len * width] = 0;
    a->len = len;
    return a;
}

/* A new array whose elements are not set: the caller writes each before any is read (`tabulate`'s loop). References are
   null until then. */
fx_array *fx_array_new(int64_t len, int64_t element) {
    fx_array *a = array_room(len, element);
    if (element >> 8) bytes_clear(a->bytes, len * (element & 255));
    return a;
}

/* For each reference in the elements of `a` from `lo` up to `hi`, `f`. */
static inline void each_reference(fx_array *a, int64_t lo, int64_t hi, int64_t element, void (*f)(fx_header *)) {
    int64_t words = (element & 255) / 8;
    for (int64_t i = lo; i < hi; i++)
        for (uint32_t map = (uint32_t)(element >> 8); map; map &= map - 1)
            f(slot_at(&a->h, 1 + i * words + __builtin_ctz(map)));
}

/* A new array: `gap` elements that are not set, as `fx_array_new` leaves them, then those of `a` from `lo` up to `hi`,
   none past its end. The caller's share of `a` is released. The elements are copied as one block, whatever they are. A
   reference among them moves where `a` is held alone, whose other elements are dropped and whose cell then holds none,
   and else counts once more (`formal/Fixed/Memory/Runtime/Arrays.lean`, `part_ok`). */
fx_array *fx_array_part(fx_array *a, uint64_t gap, uint64_t lo, uint64_t hi, int64_t element) {
    int64_t width = element & 255;
    if (hi > (uint64_t)a->len) hi = (uint64_t)a->len;
    if (lo > hi) lo = hi;
    int64_t n = (int64_t)(hi - lo), at = (int64_t)gap * width;
    fx_array *c = array_room((int64_t)gap + n, element);
    bytes_copy(c->bytes + at, a->bytes + (int64_t)lo * width, n * width);
    if (element >> 8) {
        bytes_clear(c->bytes, at);
        if (a->h.rc == 1) {
            each_reference(a, 0, (int64_t)lo, element, fx_drop);
            each_reference(a, (int64_t)hi, a->len, element, fx_drop);
            a->h.tag = 0;
            a->h.refs = 0;
        } else
            each_reference(c, (int64_t)gap, (int64_t)gap + n, element, fx_dup);
    }
    fx_drop(&a->h);
    return c;
}

/* A copy of `a` for a write, the caller's share of `a` released. Apart from `fx_array_own`, which is then small enough
   to be inlined at each write: the call took 14% of the cycles of `bench/programs/arrays/components`. */
static __attribute__((noinline, cold)) fx_array *array_copy(fx_array *a, int64_t element) {
    STAT(count.test_fail++);
    return fx_array_part(a, 0, 0, (uint64_t)a->len, element);
}

/* `a` held alone, for a write: itself where its count is 1, else a copy, the caller's share of `a` released. */
fx_array *fx_array_own(fx_array *a, int64_t element) {
    if (__builtin_expect(a->h.rc != 1, 0)) return array_copy(a, element);
    STAT(count.test_pass++);
    return a;
}

/* The same for an array the compiler proved held alone: no test. FX_CHECK_EXCL (test builds) verifies the claim. */
fx_array *fx_array_alone(fx_array *a, int64_t element) {
    (void)element;
#ifdef FX_CHECK_EXCL
    if (a->h.rc != 1) fx_die("internal error: wrote to an array that is not exclusively owned", 103);
#endif
    STAT(count.reuse_excl++);
    return a;
}

/* Emitted code reads and writes an element of a type it knows by itself (EmitArrays.scala). One whose type it does not
   know is here, in its slot: an immediate at the width its witness gives, zero-extended, as a slot of unknown type is
   (spec/compilation_model.md Rule CM3.3), or its words, copied to `to`, which has room for MOST_WORDS. What is read is
   borrowed; what is written is taken over, and what was there is dropped, once the other is in its place. */
int64_t fx_array_get_slot(const fx_array *a, int64_t i, const fx_witness *w, int64_t *to) {
    int64_t n = w->size.bytes;
    uint64_t v = 0;
    if (!n) return fx_slot_load((const int64_t *)a->bytes + i * w->size.count, w, to);
    bytes_copy(&v, a->bytes + i * n, n);
    return (int64_t)v;
}
void fx_array_put_slot(fx_array *a, int64_t i, int64_t v, const fx_witness *w) {
    int64_t n = w->size.bytes;
    if (n) {
        bytes_copy(a->bytes + i * n, &v, n);
        return;
    }
    int64_t *at = (int64_t *)a->bytes + i * w->size.count, old[MOST_WORDS];
    int64_t before = fx_slot_load(at, w, old);
    fx_slot_store(at, v, w);
    if (w->kind) fx_slot_drop(before, w);
}

/* How many bytes `u16Le` and `f32Le` may read of an array: none of one that holds references. */
int64_t fx_array_storage(const fx_array *a, int64_t element) { return element >> 8 ? 0 : a->len * element; }
