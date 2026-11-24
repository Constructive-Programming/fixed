/* rbset.fixed: a red-black set (Okasaki's insertion), n keys inserted in a scattered order, then 3n
 * lookups. The tree is updated in place: Fixed's fold owns the tree, so every cell on the insertion
 * path is reused, which is what writing into it does. The lists of keys are counted loops (fused in
 * Fixed too). An empty tree is NULL. */
#include "bench.h"

struct set {
    bool red;
    struct set *l;
    uint64_t k;
    struct set *r;
};

static bool is_red(const struct set *t) { return t && t->red; }

static struct set *mk(struct set *c, bool red, struct set *l, uint64_t k, struct set *r) {
    *c = (struct set){red, l, k, r};
    return c;
}

/* `t` is black; its left child may be red with a red child: rotate the two reds apart. */
static struct set *bal_l(struct set *t) {
    struct set *l = t->l;
    if (is_red(l) && is_red(l->l)) {
        l->l->red = false;
        t->l = l->r;
        return mk(l, true, l->l, l->k, t);
    }
    if (is_red(l) && is_red(l->r)) {
        struct set *b = l->r, *b1 = b->l, *b2 = b->r;
        l->r = b1;
        l->red = false;
        t->l = b2;
        return mk(b, true, l, b->k, t);
    }
    return t;
}

static struct set *bal_r(struct set *t) {
    struct set *r = t->r;
    if (is_red(r) && is_red(r->r)) {
        r->r->red = false;
        t->r = r->l;
        return mk(r, true, t, r->k, r->r);
    }
    if (is_red(r) && is_red(r->l)) {
        struct set *a = r->l, *a1 = a->l, *a2 = a->r;
        t->r = a1;
        r->l = a2;
        r->red = false;
        return mk(a, true, t, a->k, r);
    }
    return t;
}

static struct set *ins(struct set *t, uint64_t x) {
    if (!t) return mk(malloc(sizeof *t), true, NULL, x, NULL);
    if (x < t->k) {
        t->l = ins(t->l, x);
        return t->red ? t : bal_l(t);
    }
    if (x > t->k) {
        t->r = ins(t->r, x);
        return t->red ? t : bal_r(t);
    }
    return t;
}

static bool has(const struct set *t, uint64_t x) {
    while (t && t->k != x) t = x < t->k ? t->l : t->r;
    return t != NULL;
}

static void release(struct set *t) {
    if (!t) return;
    release(t->l);
    release(t->r);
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
