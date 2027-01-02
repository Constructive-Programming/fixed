/* acc_loop.fixed. `upto(n).fold` is a counted loop: Rule 7.4.b.1 guarantees that Fixed fuses it too.
 * The accumulator is a struct value; Fixed rebuilds it as a record, one heap cell reused each step. */
#include "../bench.h"

struct acc {
    uint64_t n, s;
};

static struct acc step(struct acc a, uint64_t i) { return (struct acc){a.n + 1, (a.s * 31 + i) % 1000003}; }

static void run(void) {
    uint64_t n = read_size();
    struct acc r = {0, 0};
    for (uint64_t i = 0; i < n; i++) r = step(r, i);
    printf("%" PRIu64 "\n", r.n + r.s);
}
