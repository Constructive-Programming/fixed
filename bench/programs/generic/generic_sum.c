/* generic_sum.fixed: `total` and `above` over a list of u64 and a list of u32, r times each. C has no
 * capability-bounded generics: the two versions per function are written out, as the default build's
 * clones are; `--no-specialise`'s calls through tables have no counterpart here. `narrow` (a counted
 * conversion in Fixed, which has none) is a cast. */
#include "../bench.h"

struct wide {
    uint64_t head;
    struct wide *tail;
};
struct narrow {
    uint32_t head;
    struct narrow *tail;
};

static uint64_t total_wide(const struct wide *xs) {
    uint64_t a = 0;
    for (; xs; xs = xs->tail) a += xs->head;
    return a;
}

static uint32_t total_narrow(const struct narrow *xs) {
    uint32_t a = 0;
    for (; xs; xs = xs->tail) a += xs->head;
    return a;
}

static uint64_t above_wide(const struct wide *xs, uint64_t lim) {
    uint64_t c = 0;
    for (; xs; xs = xs->tail) c += xs->head > lim;
    return c;
}

static uint64_t above_narrow(const struct narrow *xs, uint32_t lim) {
    uint64_t c = 0;
    for (; xs; xs = xs->tail) c += xs->head > lim;
    return c;
}

static void run(void) {
    uint64_t n = read_size();
    struct wide *wide = NULL, **wt = &wide;
    struct narrow *narrowed = NULL, **nt = &narrowed;
    for (uint64_t i = 0; i < n; i++) {
        *wt = malloc(sizeof **wt);
        **wt = (struct wide){i, NULL};
        wt = &(*wt)->tail;
    }
    for (uint32_t i = 0; i < (uint32_t)n; i++) {
        *nt = malloc(sizeof **nt);
        **nt = (struct narrow){i % 1000, NULL};
        nt = &(*nt)->tail;
    }
    uint64_t r = read_size(), w = 0, c = 0;
    uint32_t s = 0;
    for (uint64_t i = 0; i < r; i++) w += total_wide(wide) % 1000 + above_wide(wide, i);
    for (uint64_t i = 0; i < r; i++) s = (s + total_narrow(narrowed)) % 1000003;
    for (uint64_t i = 0; i < r; i++) c += above_narrow(narrowed, 500);
    printf("%" PRIu64 " %" PRIu32 " %" PRIu64 "\n", w, s, c);
    while (wide) {
        struct wide *next = wide->tail;
        free(wide);
        wide = next;
    }
    while (narrowed) {
        struct narrow *next = narrowed->tail;
        free(narrowed);
        narrowed = next;
    }
}
