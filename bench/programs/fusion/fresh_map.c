/* fresh_map.fixed: r times, 0 .. n - 1 mapped and folded to a checksum starting at the round's
 * index, then 0 .. n - 1 summed. The lists and the map are counted loops: Fixed inlines `bump_sum`
 * and fuses it with its argument's `unfold` (Rule 7.4.b.1), and fuses the last fold too. */
#include "../bench.h"

static uint64_t bump_sum(uint64_t n, uint64_t start) {
    uint64_t a = start;
    for (uint64_t x = 0; x < n; x++) a = (a * 31 + (x + 1)) % 1000003;
    return a;
}

static void run(void) {
    uint64_t n = read_size(), r = read_size(), t = 0;
    for (uint64_t i = 0; i < r; i++) t += bump_sum(n, i);
    for (uint64_t x = 0; x < n; x++) t += x;
    printf("%" PRIu64 "\n", t);
}
