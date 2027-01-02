/* list_pipeline.fixed: r times, 0 .. n - 1 mapped twice and folded to a checksum. `upto(n)`, both
 * `map`s and the `fold` are one counted loop: Rule 7.4.b.1 guarantees that Fixed fuses them too. */
#include "../bench.h"

static uint64_t pipeline(uint64_t n, uint64_t start) {
    uint64_t acc = start;
    for (uint64_t i = 0; i < n; i++) acc = (acc * 31 + (i * 3 + 1)) % 1000003;
    return acc;
}

static void run(void) {
    uint64_t n = read_size(), r = read_size(), acc = 0;
    for (uint64_t i = 0; i < r; i++) acc += pipeline(n, i);
    printf("%" PRIu64 "\n", acc);
}
