/* temps.fixed: n records of three u64 built, read and dropped once per step. The record is a stack
 * value (Fixed places it on its frame); the list is a counted loop, fused in Fixed too. */
#include "bench.h"

struct box3 {
    uint64_t a, b, c;
};

static struct box3 make(uint64_t i) { return (struct box3){i, i + 1, i % 5}; }

static uint64_t volume(struct box3 b) { return b.a + b.b * 2 + b.c; }

static void run(void) {
    uint64_t n = read_size(), acc = 0;
    for (uint64_t i = 0; i < n; i++) acc += volume(make(i));
    printf("%" PRIu64 "\n", acc);
}
