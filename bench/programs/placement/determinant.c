/* determinant.fixed: n matrices of nine u64, each built from the determinant of the one before. The matrix is a value
 * that the C compiler splits into its fields, as Fixed does. */
#include "../bench.h"

struct matrix {
    uint64_t a, b, c, d, e, f, g, h, i;
};

static struct matrix make(uint64_t n) { return (struct matrix){n, 1, 2, 3, n + 4, 5, 6, 7, n + 8}; }

static uint64_t determinant(struct matrix m) {
    return m.a * (m.e * m.i - m.f * m.h) - m.b * (m.d * m.i - m.f * m.g) + m.c * (m.d * m.h - m.e * m.g);
}

static void run(void) {
    uint64_t n = read_size(), acc = 0;
    for (uint64_t i = 0; i < n; i++) acc = determinant(make(acc + i));
    printf("%" PRIu64 "\n", acc);
}
