/* pairs.fixed: a list of n (u32, u32) pairs kept, r times mapped to a fresh list of optional u32 and
 * summed, and its second fields summed. The pair and the optional value are inline in their list
 * nodes, as C writes them. In Fixed's default build each is an immediate in its list cell too;
 * with `--no-specialise` each is a heap cell of its own. `narrow` (a counted conversion in Fixed,
 * which has none) is a cast. */
#include "../bench.h"

struct pairs {
    uint32_t first, second;
    struct pairs *tail;
};
struct maybes {
    bool just;
    uint32_t value;
    struct maybes *tail;
};

static uint32_t round_(const struct pairs *xs) {
    struct maybes *ms = NULL, **tail = &ms;
    for (const struct pairs *p = xs; p; p = p->tail) {
        *tail = malloc(sizeof **tail);
        **tail =
            p->second == 0 ? (struct maybes){false, 0, NULL} : (struct maybes){true, p->first % 1000 + p->second, NULL};
        tail = &(*tail)->tail;
    }
    uint32_t a = 0, b = 0;
    while (ms) {
        struct maybes *next = ms->tail;
        if (ms->just) a += ms->value;
        free(ms);
        ms = next;
    }
    for (const struct pairs *p = xs; p; p = p->tail) b += p->second;
    return a + b;
}

static void run(void) {
    uint32_t n = (uint32_t)read_size();
    struct pairs *xs = NULL, **tail = &xs;
    for (uint32_t i = 0; i < n; i++) {
        *tail = malloc(sizeof **tail);
        **tail = (struct pairs){i, i % 7, NULL};
        tail = &(*tail)->tail;
    }
    uint64_t r = read_size();
    uint32_t acc = 0;
    for (uint64_t i = 0; i < r; i++) acc = (acc + round_(xs)) % 1000003;
    printf("%" PRIu32 "\n", acc);
    while (xs) {
        struct pairs *next = xs->tail;
        free(xs);
        xs = next;
    }
}
