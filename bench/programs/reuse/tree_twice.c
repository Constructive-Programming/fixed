/* tree_twice.fixed: a tree of n labelled nodes in heap order built, mapped to a new tree that is
 * summed and freed, then the original counted and freed. An empty tree is NULL. */
#include "../bench.h"

struct tree {
    struct tree *left;
    uint64_t v;
    struct tree *right;
};

static struct tree *build(uint64_t i, uint64_t n) {
    if (i >= n) return NULL;
    struct tree *t = malloc(sizeof *t);
    *t = (struct tree){build(2 * i + 1, n), i, build(2 * i + 2, n)};
    return t;
}

static struct tree *map(const struct tree *t) {
    if (!t) return NULL;
    struct tree *u = malloc(sizeof *u);
    *u = (struct tree){map(t->left), t->v * 2 + 1, map(t->right)};
    return u;
}

static uint64_t sum(const struct tree *t) { return t ? sum(t->left) + t->v + sum(t->right) : 0; }

static uint64_t count(const struct tree *t) { return t ? count(t->left) + 1 + count(t->right) : 0; }

static void release(struct tree *t) {
    if (!t) return;
    release(t->left);
    release(t->right);
    free(t);
}

static void run(void) {
    struct tree *t = build(0, read_size());
    struct tree *u = map(t);
    uint64_t s = sum(u);
    release(u);
    printf("%" PRIu64 " %" PRIu64 "\n", s, count(t));
    release(t);
}
