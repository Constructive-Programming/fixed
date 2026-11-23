/* shared_map.fixed: a list of n kept while it is mapped r times; each map builds a fresh list (the
 * original is shared), which is summed and freed. */
#include "bench.h"

struct list { uint64_t head; struct list *tail; };

static struct list *upto(uint64_t n) {
    struct list *head = NULL, **tail = &head;
    for (uint64_t i = 0; i < n; i++) {
        struct list *c = malloc(sizeof *c);
        *c = (struct list){i, NULL};
        *tail = c;
        tail = &c->tail;
    }
    return head;
}

static uint64_t sum_and_release(struct list *xs) {
    uint64_t a = 0;
    while (xs) {
        struct list *next = xs->tail;
        a += xs->head;
        free(xs);
        xs = next;
    }
    return a;
}

static uint64_t bump_sum(const struct list *xs) {
    struct list *head = NULL, **tail = &head;
    for (; xs; xs = xs->tail) {
        struct list *c = malloc(sizeof *c);
        *c = (struct list){xs->head + 1, NULL};
        *tail = c;
        tail = &c->tail;
    }
    return sum_and_release(head);
}

static void run(void) {
    struct list *base = upto(read_size());
    uint64_t r = read_size(), t = 0;
    for (uint64_t i = 0; i < r; i++) t += bump_sum(base);
    printf("%" PRIu64 "\n", t + sum_and_release(base));
}
