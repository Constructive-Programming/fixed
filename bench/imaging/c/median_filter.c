/* median_filter.fixed: smooth image with impulse noise, 5x5 median by a partial exchange sort, sum of differences. */
#include "../../runtime/c/bench.h"
#include <math.h>

static uint64_t near(uint64_t x, uint64_t d, uint64_t n) {
    return x + d < 2 ? 0 : x + d - 2 >= n ? n - 1 : x + d - 2;
}

static float clean(uint64_t x, uint64_t y) { return (float)(int64_t)((x * 97 + y * 61 + x * y / 8) % 8192 + 20000); }

static void run(void) {
    uint64_t n = read_size(), size = n * n;
    float *img = malloc(size * sizeof *img), *out = malloc(size * sizeof *out);
    for (uint64_t i = 0; i < size; i++) {
        uint64_t x = i % n, y = i / n, r = (x * 7919 + y * 104729 + x * y * 31) % 211;
        img[i] = r < 10 ? 0 : r < 20 ? 65535 : clean(x, y);
    }
    for (uint64_t p = 0; p < size; p++) {
        uint64_t x = p % n, y = p / n;
        float w[25];
        for (uint64_t i = 0; i < 25; i++) w[i] = img[near(y, i / 5, n) * n + near(x, i % 5, n)];
        for (uint64_t i = 0; i < 13; i++)
            for (uint64_t j = i + 1; j < 25; j++)
                if (w[j] < w[i]) {
                    float a = w[i];
                    w[i] = w[j];
                    w[j] = a;
                }
        out[p] = w[12];
    }
    double sum = 0;
    for (uint64_t y = 0; y < n; y++)
        for (uint64_t x = 0; x < n; x++) sum += (double)fabsf(out[y * n + x] - clean(x, y));
    printf("%.17g\n", sum);
    free(img);
    free(out);
}
