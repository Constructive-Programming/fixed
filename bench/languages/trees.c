// Binary trees: build many short-lived complete trees, measure each twice, free it.
// A leaf is a null pointer, so every version makes the same number of nodes.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct Tree { struct Tree *left, *right; } Tree;

static Tree *make(uint64_t depth) {
    if (depth == 0) return NULL;
    Tree *t = malloc(sizeof *t);
    if (!t) exit(1);
    t->left = make(depth - 1);
    t->right = make(depth - 1);
    return t;
}

static uint64_t check(const Tree *t) { return t ? 1 + check(t->left) + check(t->right) : 1; }

static uint64_t height(const Tree *t) {
    if (!t) return 0;
    uint64_t l = height(t->left), r = height(t->right);
    return 1 + (l > r ? l : r);
}

static uint64_t measure(const Tree *t) { return check(t) + height(t); }

static void drop(Tree *t) {
    if (!t) return;
    drop(t->left);
    drop(t->right);
    free(t);
}

static uint64_t once(uint64_t depth) {
    Tree *t = make(depth);
    uint64_t n = measure(t);
    drop(t);
    return n;
}

int main(void) {
    printf("%lu\n", once(18));
    Tree *retained = make(17);
    for (uint64_t depth = 4, n = 131072; depth <= 16; depth += 2, n /= 4) {
        uint64_t total = 0;
        for (uint64_t i = 0; i < n; i++) total += once(depth);
        printf("%lu\n%lu\n%lu\n", n, depth, total);
    }
    printf("%lu\n", measure(retained));
    drop(retained);
}
