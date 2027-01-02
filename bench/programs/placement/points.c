/* points.fixed: a list of n points kept, and r times shifted into a fresh list, weighed and summed.
 * A point is inline in its list node, as a `P` (an immediate) is in Fixed's cell. `narrow` (a
 * counted conversion in Fixed, which has none) is a cast; the rounds are a counted loop. */
#include "../bench.h"

struct p {
    uint32_t x, y;
};

struct list {
    struct p head;
    struct list *tail;
};

static struct p shift(struct p p) { return (struct p){p.x + 1, p.y + 2}; }

static uint32_t weight(struct p p) { return p.x + p.y; }

static uint32_t round_(const struct list *ps) {
    struct list *head = NULL, **tail = &head;
    for (; ps; ps = ps->tail) {
        *tail = malloc(sizeof **tail);
        **tail = (struct list){shift(ps->head), NULL};
        tail = &(*tail)->tail;
    }
    uint32_t acc = 0;
    while (head) {
        struct list *next = head->tail;
        acc += weight(head->head);
        free(head);
        head = next;
    }
    return acc;
}

static void run(void) {
    uint32_t n = (uint32_t)read_size();
    struct list *ps = NULL, **tail = &ps;
    for (uint32_t i = 0; i < n; i++) {
        *tail = malloc(sizeof **tail);
        **tail = (struct list){{i, i % 7}, NULL};
        tail = &(*tail)->tail;
    }
    uint64_t r = read_size();
    uint32_t acc = 0;
    for (uint64_t i = 0; i < r; i++) acc = (acc + round_(ps)) % 1000003;
    printf("%" PRIu32 "\n", acc);
    while (ps) {
        struct list *next = ps->tail;
        free(ps);
        ps = next;
    }
}
