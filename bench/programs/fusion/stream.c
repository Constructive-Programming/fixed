/* stream.fixed: r times, each odd number below n and its successor, times 3, folded to a checksum: two nested loops. The
 * Fixed program writes it as five stages of a stream, which Rule 7.7.d fuses. */
#include "../bench.h"

static uint64_t pipeline(uint64_t n, uint64_t start) {
    uint64_t acc = start;
    for (uint64_t i = 0; i < n; i++)
        if (i & 1)
            for (uint64_t k = 0; k < 2; k++) acc = (acc * 31 + (i + k) * 3) % 1000003;
    return acc;
}

static void run(void) {
    uint64_t n = read_size(), r = read_size(), acc = 0;
    for (; r > 0; r--) acc += pipeline(n, r);
    printf("%" PRIu64 "\n", acc);
}
