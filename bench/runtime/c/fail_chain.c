/* fail_chain.fixed: r times, a checksum of 0 .. n - 1 (starting at the round's index) by a check that
 * aborts at the first x with x + 9 >= n (element 0 when n <= 9) with the checksum so far, which the
 * handler returns. The list is
 * a counted loop (Fixed inlines `total` and fuses it with its argument's `unfold`, Rule 7.4.b.1).
 * The abort is an early return of the checksum so far: C has no effect handlers, and setjmp/longjmp is not
 * what a C programmer writes for this. */
#include "bench.h"

/* The checksum of 0 .. n - 1 from `start`, or, where the check fails, the checksum so far (the
 * abort's payload, which the handler returns). */
static uint64_t attempt(uint64_t n, uint64_t start) {
    uint64_t acc = start;
    for (uint64_t x = 0; x < n; x++) {
        if (x + 9 >= n) return acc;
        acc = (acc * 31 + x) % 1000003;
    }
    return acc;
}

static void run(void) {
    uint64_t n = read_size(), r = read_size(), acc = 0;
    for (uint64_t i = 0; i < r; i++) acc += attempt(n, i);
    printf("%" PRIu64 "\n", acc);
}
