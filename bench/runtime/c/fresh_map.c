/* fresh_map.fixed: r times, a fresh list of n built, mapped and summed. The map is in place: Fixed's
 * `map` reuses each cell after its `rc == 1` test passes. The last `upto(n).fold` is a counted loop
 * (fused in Fixed too). */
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

static uint64_t bump_sum(struct list *xs) {
    for (struct list *c = xs; c; c = c->tail) c->head += 1;
    uint64_t a = 0;
    while (xs) {
        struct list *next = xs->tail;
        a += xs->head;
        free(xs);
        xs = next;
    }
    return a;
}

static void run(void) {
    uint64_t n = read_size(), r = read_size(), t = 0;
    for (uint64_t i = 0; i < r; i++) t += bump_sum(upto(n));
    for (uint64_t x = 0; x < n; x++) t += x;
    printf("%" PRIu64 "\n", t);
}
