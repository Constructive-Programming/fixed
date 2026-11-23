/* fail_chain.fixed: r times, a list of n built and summed by a check that aborts at element n - 9.
 * The abort is an early return with a flag: C has no effect handlers, and setjmp/longjmp is not
 * what a C programmer writes for this. The list exists in Fixed too (it is passed to `total`); the
 * loop over the r rounds is a counted loop (fused in Fixed). */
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

static void release(struct list *xs) {
    while (xs) {
        struct list *next = xs->tail;
        free(xs);
        xs = next;
    }
}

/* The sum of `xs`, or false where the check fails. */
static bool total(const struct list *xs, uint64_t n, uint64_t *sum) {
    uint64_t acc = 0;
    for (; xs; xs = xs->tail) {
        if (xs->head + 9 >= n) return false;
        acc += xs->head;
    }
    *sum = acc;
    return true;
}

static uint64_t attempt(uint64_t n) {
    struct list *xs = upto(n);
    uint64_t v;
    uint64_t r = total(xs, n, &v) ? v : 1;
    release(xs);
    return r;
}

static void run(void) {
    uint64_t n = read_size(), r = read_size(), acc = 0;
    for (uint64_t i = 0; i < r; i++) acc += attempt(n);
    printf("%" PRIu64 "\n", acc);
}
