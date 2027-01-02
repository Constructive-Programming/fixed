/* generic_chain.fixed: r times, 0 .. n - 1 mapped twice by x % 1000 + 1 and folded to a checksum
 * starting at the round's index. The list and both maps are one counted loop: Fixed inlines the
 * clones of `checksum`, `twice` and `through` and fuses them with the `unfold` (Rule 7.4.b.1). */
#include "../bench.h"

static uint64_t bump(uint64_t x) { return x % 1000 + 1; }

static uint64_t checksum(uint64_t n, uint64_t start) {
    uint64_t a = start;
    for (uint64_t x = 0; x < n; x++) a = (a * 31 + bump(bump(x))) % 1000003;
    return a;
}

static void run(void) {
    uint64_t n = read_size(), r = read_size(), t = 0;
    for (uint64_t i = 0; i < r; i++) t += checksum(n, i);
    printf("%" PRIu64 "\n", t);
}
