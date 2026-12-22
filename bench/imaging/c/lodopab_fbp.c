/* lodopab_fbp.fixed: a LoDoPaB-CT sinogram and its ground truth, Ram-Lak filter in space, back-projection, PSNR. */
#include "../../runtime/c/bench.h"
#include <math.h>

enum { angles = 1000, detectors = 513, side = 362 };

static const double pi = 3.14159265358979323846, half_side = 0.13;

static double centre(uint64_t i, uint64_t n, double half) { return ((double)i + 0.5) * 2.0 * half / (double)n - half; }

static double *image(uint64_t size) { return malloc(size * sizeof(double)); }

/* The next `size` little-endian `f32` values of standard input. */
static double *read_image(uint64_t size) {
    float *raw = malloc(size * sizeof(float));
    double *img = image(size);
    if (fread(raw, sizeof(float), size, stdin) != size) exit(1);
    for (uint64_t i = 0; i < size; i++) img[i] = (double)raw[i];
    free(raw);
    return img;
}

static void run(void) {
    double half = half_side * sqrt(2.0), step = 2.0 * half / (double)detectors, last = (double)(detectors - 1);
    double *sino = read_image(angles * detectors), *truth = read_image(side * side);

    double *h = image(detectors);
    for (uint64_t k = 0; k < detectors; k++)
        h[k] = k == 0 ? 0.25 / step : k % 2 == 0 ? 0.0 : -1.0 / ((double)k * (double)k * pi * pi * step);
    double *q = image(angles * detectors);
    for (uint64_t i = 0; i < angles * detectors; i++) {
        uint64_t d = i % detectors, row = i - d;
        double acc = 0;
        for (uint64_t j = 0; j < detectors; j++) acc += sino[row + j] * h[j < d ? d - j : j - d];
        q[i] = acc;
    }
    free(sino);
    free(h);

    double *cs = image(angles), *sn = image(angles), *back = image(side * side);
    for (uint64_t k = 0; k < angles; k++) cs[k] = cos(((double)k + 0.5) * pi / (double)angles);
    for (uint64_t k = 0; k < angles; k++) sn[k] = sin(((double)k + 0.5) * pi / (double)angles);
    for (uint64_t i = 0; i < side * side; i++) {
        double px = centre(i / side, side, half_side), py = centre(i % side, side, half_side), acc = 0;
        for (uint64_t k = 0; k < angles; k++) {
            double u = (px * cs[k] + py * sn[k] + half) / step - 0.5;
            if (0.0 <= u && u < last) {
                uint64_t d = (uint64_t)u, j = k * detectors + d;
                double f = u - (double)d;
                acc = acc + q[j] * (1.0 - f) + q[j + 1] * f;
            }
        }
        back[i] = acc * (pi / (double)angles);
    }

    double most = truth[0], least = truth[0], sum = 0;
    for (uint64_t i = 0; i < side * side; i++) {
        if (most < truth[i]) most = truth[i];
        if (truth[i] < least) least = truth[i];
        sum += (back[i] - truth[i]) * (back[i] - truth[i]);
    }
    printf("%.17g\n", 10.0 * log((most - least) * (most - least) * (double)(side * side) / sum) / log(10.0));
    free(truth); free(cs); free(sn); free(q); free(back);
}
