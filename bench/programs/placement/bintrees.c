/* bintrees.fixed: a complete tree of depth d built, counted (a leaf counts 1), measured for height
 * and freed. A leaf is NULL, as Fixed's `Leaf` is a static value. */
#include "../bench.h"

struct tree {
    struct tree *left, *right;
};

static struct tree *make(uint64_t d) {
    if (d == 0) return NULL;
    struct tree *t = malloc(sizeof *t);
    t->left = make(d - 1);
    t->right = make(d - 1);
    return t;
}

static uint64_t count(const struct tree *t) { return t ? count(t->left) + count(t->right) + 1 : 1; }

static uint64_t height(const struct tree *t) {
    if (!t) return 0;
    uint64_t l = height(t->left), r = height(t->right);
    return (l > r ? l : r) + 1;
}

static void release(struct tree *t) {
    if (!t) return;
    release(t->left);
    release(t->right);
    free(t);
}

static void run(void) {
    struct tree *t = make(read_size());
    uint64_t c = count(t);
    printf("%" PRIu64 " %" PRIu64 "\n", c, height(t));
    release(t);
}
