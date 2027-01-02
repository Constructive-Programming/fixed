/* inversions.fixed: the inversions of a scattered permutation of n keys in a list, counted by walking
 * the rest of the list from each node (the `para` step folds the original rest). */
#include "../bench.h"

struct list {
    uint64_t head;
    struct list *tail;
};

static void run(void) {
    uint64_t n = read_size(), acc = 0;
    struct list *xs = NULL, **tail = &xs;
    for (uint64_t i = 0; i < n; i++) {
        *tail = malloc(sizeof **tail);
        **tail = (struct list){i * 7919 % n, NULL};
        tail = &(*tail)->tail;
    }
    for (const struct list *h = xs; h; h = h->tail)
        for (const struct list *y = h->tail; y; y = y->tail) acc += y->head < h->head;
    printf("%" PRIu64 "\n", acc);
    while (xs) {
        struct list *next = xs->tail;
        free(xs);
        xs = next;
    }
}
