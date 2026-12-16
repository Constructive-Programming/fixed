/* The decimals of both runtimes (cap Decimal on data BigDecimal, spec/stdlib.md §4.15), written
   once: runtime/fixed_rt.c and runtime/fixed_rt_gpu.cpp include this file, and the compiler writes
   it beside whichever of them it builds.

   A decimal is ±(its digits read as an integer) × 10^exp, its digits ASCII, without a leading or a
   trailing zero; no digits is zero, which has no sign. The backend moves a BigDecimal through the
   register `bd`: out of one with fx_dec_load_int, fx_dec_load_split, or fx_dec_load_large and
   fx_dec_push, then fx_dec_show; into one with fx_dec_parse, then fx_dec_kind and the readers.
   The other members read the canonical text that fx_dec_show writes.

   C11 and C++ alike. The runtime that includes it defines before it: int64_t, uint64_t, int32_t,
   uint8_t, bool and their limits; DEVICE, the storage of a global (empty on the host); next_is,
   digits, str_new, str_of, fx_drop, parse_status and PARSE_*. After it, it defines the hooks
   declared below, where the host calls libc and the device, which has none, writes the loops out,
   and fx_dec_push, one digit of a Large, which the host writes with snprintf.
   The device includes this file inside `extern "C"`, which makes its fx_ functions its exports. */

typedef struct bigdec {
    bool neg;
    char *d;
    int64_t n, cap, exp;
} bigdec;

static DEVICE bigdec bd, bd_other;

/* The magnitude of the register's value where fx_dec_kind found it an integer (kind 0) or of its
   coefficient (kind 1). */
static DEVICE uint64_t bd_magnitude;

/* ---- the hooks ---- */

/* Room in `x` for `n` digits, its digits kept: the host reallocates, the device takes a new block
   of its arena. */
static void bd_reserve(bigdec *x, int64_t n);

/* The register holds sign `neg`, magnitude `mag` and exponent `exp`, normalised (bd_trim). */
static void bd_set(bool neg, uint64_t mag, int64_t exp);

/* `x` without its leading zeros. */
static void bd_drop_leading(bigdec *x);

/* The order of the digits `a[0..n)` and `b[0..n)`, as memcmp gives it. */
static int digits_cmp(const char *a, const char *b, int64_t n);

/* `n` bytes of `src`, then `zeros` zeros, at `o`; returns the end. */
static char *put(char *o, const char *src, int64_t n, int64_t zeros);

/* `e` and the exponent `e` + `k` - 1 in `tail`, at least 32 bytes, that sum taken as uint64 where
   it leaves int64; its length. */
static int exponent_text(int64_t e, int64_t k, char *tail);

/* ---- reading ---- */

/* The end of ECMA-404's integer part at `q` (`0`, or a digit 1-9 and digits), or NULL. */
static const char *integer_part(const char *q, const char *end) {
    if (next_is(q, end, "0")) return q + 1;
    return next_is(q, end, "123456789") ? digits(q, end) : 0;
}

/* The end of the exponent at `q` (`e` or `E`, `+` or `-`, digits), `q` where there is none, or
   NULL; its magnitude in `m`, saturated, never expanded, and its sign in `neg`. */
static const char *exponent_part(const char *q, const char *end, uint64_t *m, bool *neg) {
    if (!next_is(q, end, "eE")) return q;
    q++;
    *neg = next_is(q, end, "-");
    q += next_is(q, end, "+-");
    const char *e = digits(q, end);
    for (const char *c = q; e != 0 && c < e; c++) *m = *m > (UINT64_MAX - 9) / 10 ? UINT64_MAX : *m * 10 + (uint64_t)(*c - '0');
    return e;
}

/* `x` holds the digits of `[p, q)`, without leading zeros. */
static void append_digits(bigdec *x, const char *p, const char *q) {
    for (; p < q; p++) {
        if (x->n == 0 && *p == '0') continue;
        x->d[x->n++] = *p;
    }
}

/* `x`'s digits without trailing zeros, each one taken off raising `*exp`. */
static void drop_trailing(bigdec *x, int64_t *exp) {
    while (x->n > 0 && x->d[x->n - 1] == '0') {
        x->n--;
        (*exp)++;
    }
}

/* `x`'s exponent: `base` plus or minus (`neg`) the written exponent `m`; PARSE_OUT_OF_RANGE, the
   exponent at its limit, where that leaves int64. */
static int scale(bigdec *x, int64_t base, uint64_t m, bool neg) {
    bool over = neg ? __builtin_sub_overflow(base, m, &x->exp) : __builtin_add_overflow(base, m, &x->exp);
    if (over) x->exp = neg ? INT64_MIN : INT64_MAX;
    return over ? PARSE_OUT_OF_RANGE : PARSE_OK;
}

/* Read the ECMA-404 number `p[0..len)` into `x`, normalised: PARSE_INVALID outside the grammar
   (`-`?, the integer part, `.` and digits?, the exponent?), PARSE_OUT_OF_RANGE where the exponent
   of the last digit leaves int64. The exponent's digits are never expanded, so `1e999999999999`
   allocates nothing by its exponent. Zero is zero whatever its exponent. */
static int bd_read(const char *p, int64_t len, bigdec *x) {
    const char *end = p + len;
    bool neg = next_is(p, end, "-"), eneg = false;
    const char *ip = p + neg, *iend = integer_part(ip, end);
    const char *fp = iend, *fend = iend;
    if (next_is(iend, end, ".")) fend = digits(fp = iend + 1, end);
    uint64_t m = 0;
    const char *q = fend == 0 ? 0 : exponent_part(fend, end, &m, &eneg);
    if (q != end) return PARSE_INVALID;
    int64_t base = -(fend - fp);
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

/* `*v` times ten plus `digit`, where that is at most `limit`. */
static bool push_digit(uint64_t *v, uint64_t digit, uint64_t limit) {
    if (digit > limit) return false;
    if (*v > (limit - digit) / 10) return false;
    *v = *v * 10 + digit;
    return true;
}

/* The magnitude of `x`'s value where it is an integer of at most `limit`. */
static bool bd_integer(const bigdec *x, uint64_t limit, uint64_t *out) {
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
static void bd_trim(bigdec *x) {
    bd_drop_leading(x);
    int64_t zeros = 0;
    while (zeros < x->n && x->d[x->n - 1 - zeros] == '0') zeros++;
    if (x->exp > 0 && zeros > INT64_MAX - x->exp) zeros = INT64_MAX - x->exp;
    x->n -= zeros;
    x->exp += zeros;
    if (x->n == 0) x->neg = false, x->exp = 0;
}

/* ---- the register ---- */

static uint64_t magnitude(int64_t v) { return v < 0 ? 0 - (uint64_t)v : (uint64_t)v; }

void fx_dec_load_int(int64_t v) { bd_set(v < 0, magnitude(v), 0); }

void fx_dec_load_split(int64_t c, int32_t e) { bd_set(c < 0, magnitude(c), e); }

void fx_dec_load_large(bool neg, int64_t e) {
    bd.neg = neg;
    bd.n = 0;
    bd.exp = e;
}

/* The register's first `k` digits without the trailing zeros that bd_trim keeps where the exponent
   is at its largest. */
static int64_t significant(int64_t k) {
    while (k > 1 && bd.d[k - 1] == '0') k--;
    return k;
}

/* The register's text in exponent form: the first digit, a point and the others if any, `e` and
   the exponent of the first digit, which may exceed int64 by up to the digits' count. A program's
   own Large beyond that limit shows its value, which `parse` reads as out of range. */
static fx_string *show_exponent(int64_t k, int64_t e) {
    char tail[32];
    int64_t tl = exponent_text(e, k, tail), shown = significant(k), point = shown > 1;
    fx_string *s = str_new(bd.neg + shown + point + tl);
    char *o = put(s->bytes + bd.neg, bd.d, 1, 0);
    o = put(o, ".", point, 0);
    o = put(o, bd.d + 1, shown - 1, 0);
    put(o, tail, tl, 0);
    return s;
}

/* The register's text in plain form with the point after `n` of its `k` digits, `n` <= 21: the
   digits and zeros where k <= n; with a point inside where 0 < n < k; `0.`, -n zeros and the
   digits where n <= 0. */
static fx_string *show_plain(int64_t k, int64_t n) {
    int64_t whole = n >= k ? k : n > 0 ? n : 0, lead = n > 0 ? 0 : 1 - n;
    int64_t len = bd.neg + k + (n > k ? n - k : 0) + (n < k) + lead;
    fx_string *s = str_new(len);
    char *o = put(s->bytes + bd.neg, bd.d, whole, n > k ? n - k : 0);
    o = put(o, "0", n <= 0, 0);
    o = put(o, ".", n < k, lead - 1 > 0 ? lead - 1 : 0);
    put(o, bd.d + whole, k - whole, 0);
    return s;
}

/* The canonical text of the register (spec/stdlib.md §4.15): with k digits and the point after the
   first n of them (n = k + exp), ECMAScript's choice of form, without a `+` in the exponent: plain
   where -6 < n <= 21, else the exponent form. */
fx_string *fx_dec_show(void) {
    bd_trim(&bd);
    if (bd.n == 0) return str_of("0", 1);
    int64_t k = bd.n, e = bd.exp;
    bool plain = e <= 21 - k && e > -k - 6;
    fx_string *s = plain ? show_plain(k, k + e) : show_exponent(k, e);
    if (bd.neg) s->bytes[0] = '-';
    return s;
}

/* Parse `s` into the register (Decimal.parse); fx_parse_ok tells whether it is a number. */
void fx_dec_parse(fx_string *s) {
    parse_status = bd_read(s->bytes, s->len, &bd);
    fx_drop(&s->h);
}

static bool in_int32(int64_t v) { return v >= INT32_MIN && v <= INT32_MAX; }

/* The variant of BigDecimal that holds the register's value: 0 SimpleInt, an integer in int64;
   1 Split, a coefficient in int64 and an exponent in int32; 2 Large. */
int32_t fx_dec_kind(void) {
    uint64_t limit = bd.neg ? (uint64_t)INT64_MAX + 1 : (uint64_t)INT64_MAX;
    if (bd_integer(&bd, limit, &bd_magnitude)) return 0;
    bigdec coefficient = bd;
    coefficient.exp = 0;
    if (!in_int32(bd.exp)) return 2;
    return bd_integer(&coefficient, limit, &bd_magnitude) ? 1 : 2;
}

int64_t fx_dec_value(void) { return bd.neg ? (int64_t)(0 - bd_magnitude) : (int64_t)bd_magnitude; }

int64_t fx_dec_exponent(void) { return bd.exp; }

bool fx_dec_negative(void) { return bd.neg; }

int64_t fx_dec_count(void) { return bd.n; }

uint8_t fx_dec_digit(int64_t i) { return (uint8_t)(bd.d[i] - '0'); }

/* ---- order ---- */

static int sign_of(const bigdec *x) { return x->n == 0 ? 0 : x->neg ? -1 : 1; }

static int order_of(int64_t a, int64_t b) { return (a > b) - (a < b); }

/* The order of the magnitudes of two nonzero decimals: the place of the first digit (exp + n),
   then the digits from the first; of two with the same digits so far, the longer is larger. */
static int magnitude_order(const bigdec *x, const bigdec *y) {
    int64_t d;
    if (__builtin_sub_overflow(x->exp, y->exp, &d)) return order_of(x->exp, y->exp);
    if (d != y->n - x->n) return order_of(d, y->n - x->n);
    int c = digits_cmp(x->d, y->d, x->n < y->n ? x->n : y->n);
    return c != 0 ? order_of(c, 0) : order_of(x->n, y->n);
}

/* The order of the values of two canonical texts: negative, zero or positive. */
int32_t fx_dec_compare(fx_string *a, fx_string *b) {
    bd_read(a->bytes, a->len, &bd);
    bd_read(b->bytes, b->len, &bd_other);
    fx_drop(&a->h);
    fx_drop(&b->h);
    int sx = sign_of(&bd), sy = sign_of(&bd_other);
    if (sx != sy) return order_of(sx, sy);
    return sx * (sx == 0 ? 0 : magnitude_order(&bd, &bd_other));
}

/* Whether a canonical text is an integer. */
bool fx_dec_is_integer(fx_string *t) {
    bd_read(t->bytes, t->len, &bd);
    fx_drop(&t->h);
    return bd.n == 0 || bd.exp >= 0;
}
