/* nat_loop.fixed: r times, a Nat of depth n unfolded and folded to a checksum. The Nat is a counted
 * loop: Rule 7.4.b.1 guarantees that Fixed fuses it too. */
#include "../bench.h"

static uint64_t steps(uint64_t n, uint64_t start) {
    uint64_t acc = start;
    for (uint64_t k = 0; k < n; k++) acc = (acc * 31 + 7) % 1000003;
    return acc;
}

static void run(void) {
    uint64_t n = read_size(), r = read_size(), acc = 0;
    for (uint64_t i = 0; i < r; i++) acc += steps(n, i);
    printf("%" PRIu64 "\n", acc);
}
