/* rbset.fixed: a red-black set (Okasaki's insertion), n keys inserted in a scattered order, then 3n
 * lookups. The tree is updated in place: Fixed's fold owns the tree, so every cell on the insertion
 * path is reused, which is what writing into it does. The lists of keys are counted loops (fused in
 * Fixed too). An empty tree is NULL.
 * Since 2026-11-24 the two children are an array and one `bal` serves both sides (it was `bal_l` and
 * `bal_r`): the result is the same; the program runs 299.1 M instructions where it ran 245.6 M, in the
 * same cycles (213 M against 216 M). Reports before that date have the old numbers in their C columns. */
#include "../bench.h"

struct set {
    bool red;
    struct set *kid[2]; /* left, right */
    uint64_t k;
};

static bool is_red(const struct set *t) { return t && t->red; }

/* `t` is black; its child on side `d` may be red with a red child: rotate the two reds apart. One
 * function serves both sides: `d` is the side of the child, `!d` the other. */
static struct set *bal(struct set *t, int d) {
    struct set *c = t->kid[d];
    if (!is_red(c)) return t;
    if (is_red(c->kid[d])) {
        c->kid[d]->red = false;
        t->kid[d] = c->kid[!d];
        c->kid[!d] = t;
        return c;
    }
    if (is_red(c->kid[!d])) {
        struct set *b = c->kid[!d];
        c->kid[!d] = b->kid[d];
        c->red = false;
        t->kid[d] = b->kid[!d];
        b->kid[d] = c;
        b->kid[!d] = t;
        return b;
    }
    return t;
}

static struct set *leaf(uint64_t x) {
    struct set *t = malloc(sizeof *t);
    *t = (struct set){true, {NULL, NULL}, x};
    return t;
}

static struct set *ins(struct set *t, uint64_t x) {
    if (!t) return leaf(x);
    if (x == t->k) return t;
    int d = x > t->k;
    t->kid[d] = ins(t->kid[d], x);
    return t->red ? t : bal(t, d);
}

static bool has(const struct set *t, uint64_t x) {
    while (t && t->k != x) t = t->kid[x > t->k];
    return t != NULL;
}

static void release(struct set *t) {
    if (!t) return;
    release(t->kid[0]);
    release(t->kid[1]);
    free(t);
}

static void run(void) {
    uint64_t n = read_size(), c = 0;
    struct set *t = NULL;
    for (uint64_t i = 0; i < n; i++) {
        t = ins(t, i * 7919 % n * 3);
        t->red = false;
    }
    for (uint64_t q = 0; q < 3 * n; q++) c += has(t, q);
    printf("%" PRIu64 "\n", c);
    release(t);
}
