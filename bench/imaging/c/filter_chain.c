/* filter_chain.fixed: gradient image, Gaussian 5x5, Sobel magnitude, histogram equalisation, checksum. */
#include "../../runtime/c/bench.h"
#include <math.h>

static uint64_t near(uint64_t x, uint64_t d, uint64_t n) {
    return x + d < 2 ? 0 : x + d - 2 >= n ? n - 1 : x + d - 2;
}

static void run(void) {
    uint64_t n = read_size(), size = n * n;
    float *img = malloc(size * sizeof *img);
    for (uint64_t i = 0; i < size; i++) {
        uint64_t x = i % n, y = i / n;
        img[i] = (float)(int64_t)((x * 3 + y * 5 + x * y / 64) % 256);
    }
    const float one[5] = {1, 4, 6, 4, 1};
    float w[25];
    for (int i = 0; i < 25; i++) w[i] = one[i / 5] * one[i % 5] / 256.0f;

    float *soft = malloc(size * sizeof *soft);
    for (uint64_t i = 0; i < size; i++) {
        uint64_t x = i % n, y = i / n;
        float acc = 0;
        for (uint64_t dy = 0; dy < 5; dy++) {
            uint64_t row = near(y, dy, n) * n;
            for (uint64_t dx = 0; dx < 5; dx++) acc += img[row + near(x, dx, n)] * w[dy * 5 + dx];
        }
        soft[i] = acc;
    }
    free(img);

    float *mag = malloc(size * sizeof *mag);
    for (uint64_t i = 0; i < size; i++) {
        uint64_t x = i % n, y = i / n, l = near(x, 1, n), r = near(x, 3, n);
        const float *up = soft + near(y, 1, n) * n, *mid = soft + y * n, *down = soft + near(y, 3, n) * n;
        float gx = up[r] + mid[r] * 2.0f + down[r] - up[l] - mid[l] * 2.0f - down[l];
        float gy = down[l] + down[x] * 2.0f + down[r] - up[l] - up[x] * 2.0f - up[r];
        mag[i] = sqrtf(gx * gx + gy * gy);
    }
    free(soft);

    float most = 0;
    for (uint64_t i = 0; i < size; i++)
        if (most < mag[i]) most = mag[i];
    float scale = 255.0f / most;
    uint64_t h[256] = {0};
    for (uint64_t i = 0; i < size; i++) h[whole(mag[i] * scale)]++;
    for (int i = 0; i < 255; i++) h[i + 1] += h[i];
    float *eq = malloc(size * sizeof *eq);
    for (uint64_t i = 0; i < size; i++) eq[i] = (float)(int64_t)h[whole(mag[i] * scale)] * 255.0f / (float)(int64_t)size;
    free(mag);

    double acc = 0;
    for (uint64_t i = 0; i < size; i++) acc += (double)eq[i] * real(i % 7 + 1);
    printf("%.17g\n", acc);
    free(eq);
}
