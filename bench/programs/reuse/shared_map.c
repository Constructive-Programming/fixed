/* shared_map.fixed: a list of n kept while it is mapped r times; each map builds a fresh list (the
 * original is shared), which is folded to a checksum (starting at the round's index) and freed. */
#include "../bench.h"

struct list {
    uint64_t head;
    struct list *tail;
};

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

static uint64_t bump_sum(const struct list *xs, uint64_t start) {
    struct list *head = NULL, **tail = &head;
    for (; xs; xs = xs->tail) {
        struct list *c = malloc(sizeof *c);
        *c = (struct list){xs->head + 1, NULL};
        *tail = c;
        tail = &c->tail;
    }
    uint64_t a = start;
    while (head) {
        struct list *next = head->tail;
        a = (a * 31 + head->head) % 1000003;
        free(head);
        head = next;
    }
    return a;
}

static void run(void) {
    struct list *base = upto(read_size());
    uint64_t r = read_size(), t = 0;
    for (uint64_t i = 0; i < r; i++) t += bump_sum(base, i);
    while (base) {
        struct list *next = base->tail;
        t += base->head;
        free(base);
        base = next;
    }
    printf("%" PRIu64 "\n", t);
}
