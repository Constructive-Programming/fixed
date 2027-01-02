/* temps.fixed: n matrices of nine u64, each built, applied 4 times to a vector and dropped. The matrix is a stack
 * value (Fixed places it on its frame); the list is a counted loop, fused in Fixed too. */
#include "../bench.h"

struct matrix {
    uint64_t a, b, c, d, e, f, g, h, i;
};

static struct matrix make(uint64_t n) { return (struct matrix){n, 1, 2, 3, n + 4, 5, 6, 7, n + 8}; }

static uint64_t apply(const struct matrix *m, uint64_t times, uint64_t x, uint64_t y, uint64_t z) {
    for (; times != 0; times--) {
        uint64_t p = m->a * x + m->b * y + m->c * z;
        uint64_t q = m->d * x + m->e * y + m->f * z;
        z = m->g * x + m->h * y + m->i * z;
        x = p;
        y = q;
    }
    return x + y + z;
}

static void run(void) {
    uint64_t n = read_size(), acc = 0;
    for (uint64_t i = 0; i < n; i++) {
        struct matrix m = make(i);
        acc += apply(&m, 4, 1, i, 1);
    }
    printf("%" PRIu64 "\n", acc);
}
