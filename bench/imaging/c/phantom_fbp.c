/* phantom_fbp.fixed: Shepp-Logan phantom, Radon transform, Ram-Lak filter in space, back-projection, RMSE. */
#include "../../runtime/c/bench.h"
#include <math.h>

static const double pi = 3.14159265358979323846;

typedef struct { double v, a, b, x, y, c, s; } ellipse;

static ellipse make(double v, double a, double b, double x, double y, double degrees) {
    double t = degrees * pi / 180.0;
    return (ellipse){v, a, b, x, y, cos(t), sin(t)};
}

static double value_at(const ellipse *e, double px, double py) {
    double dx = px - e->x, dy = py - e->y;
    double u = (dx * e->c + dy * e->s) / e->a, w = (dy * e->c - dx * e->s) / e->b;
    return u * u + w * w <= 1.0 ? e->v : 0.0;
}

static double centre(uint64_t i, uint64_t n) { return ((double)i + 0.5) * 2.0 / (double)n - 1.0; }

static double bilinear(const double *img, uint64_t n, double u, double w) {
    double last = (double)(n - 1);
    if (!(0.0 <= u && u < last && 0.0 <= w && w < last)) return 0.0;
    uint64_t x = (uint64_t)u, y = (uint64_t)w, i = y * n + x;
    double fx = u - (double)x, fy = w - (double)y;
    return (img[i] * (1.0 - fx) + img[i + 1] * fx) * (1.0 - fy) + (img[i + n] * (1.0 - fx) + img[i + n + 1] * fx) * fy;
}

static double *image(uint64_t size) { return malloc(size * sizeof(double)); }

static void run(void) {
    uint64_t n = read_size(), size = n * n;
    double step = 2.0 / (double)n, half = (double)n / 2.0, last = (double)(n - 1);
    const ellipse es[] = {
        make(1.0, 0.69, 0.92, 0.0, 0.0, 0.0),        make(-0.8, 0.6624, 0.874, 0.0, -0.0184, 0.0),
        make(-0.2, 0.11, 0.31, 0.22, 0.0, -18.0),    make(-0.2, 0.16, 0.41, -0.22, 0.0, 18.0),
        make(0.1, 0.21, 0.25, 0.0, 0.35, 0.0),       make(0.1, 0.046, 0.046, 0.0, 0.1, 0.0),
        make(0.1, 0.046, 0.046, 0.0, -0.1, 0.0),     make(0.1, 0.046, 0.023, -0.08, -0.605, 0.0),
        make(0.1, 0.023, 0.023, 0.0, -0.606, 0.0),   make(0.1, 0.023, 0.046, 0.06, -0.605, 0.0)};

    double *img = image(size);
    for (uint64_t i = 0; i < size; i++) {
        double px = centre(i % n, n), py = centre(i / n, n), acc = 0;
        for (size_t e = 0; e < sizeof es / sizeof *es; e++) acc += value_at(&es[e], px, py);
        img[i] = acc;
    }
    double *cs = image(n), *sn = image(n);
    for (uint64_t k = 0; k < n; k++) cs[k] = cos((double)k * pi / (double)n);
    for (uint64_t k = 0; k < n; k++) sn[k] = sin((double)k * pi / (double)n);

    double *sino = image(size);
    for (uint64_t i = 0; i < size; i++) {
        double t = centre(i % n, n), c = cs[i / n], s = sn[i / n], acc = 0;
        for (uint64_t j = 0; j < n; j++) {
            double r = centre(j, n);
            acc += bilinear(img, n, (t * c - r * s + 1.0) * half - 0.5, (t * s + r * c + 1.0) * half - 0.5);
        }
        sino[i] = acc * step;
    }

    double *h = image(n);
    for (uint64_t k = 0; k < n; k++)
        h[k] = k == 0 ? 0.25 / step : k % 2 == 0 ? 0.0 : -1.0 / ((double)k * (double)k * pi * pi * step);
    double *q = image(size);
    for (uint64_t i = 0; i < size; i++) {
        uint64_t d = i % n, row = i - d;
        double acc = 0;
        for (uint64_t j = 0; j < n; j++) acc += sino[row + j] * h[j < d ? d - j : j - d];
        q[i] = acc;
    }
    free(sino);
    free(h);

    double *back = image(size);
    for (uint64_t i = 0; i < size; i++) {
        double px = centre(i % n, n), py = centre(i / n, n), acc = 0;
        for (uint64_t k = 0; k < n; k++) {
            double u = (px * cs[k] + py * sn[k] + 1.0) * half - 0.5;
            if (0.0 <= u && u < last) {
                uint64_t d = (uint64_t)u, j = k * n + d;
                double f = u - (double)d;
                acc = acc + q[j] * (1.0 - f) + q[j + 1] * f;
            }
        }
        back[i] = acc * (pi / (double)n);
    }

    double sum = 0;
    for (uint64_t i = 0; i < size; i++) sum += (back[i] - img[i]) * (back[i] - img[i]);
    printf("%.17g\n", sqrt(sum / (double)size));
    free(img); free(cs); free(sn); free(q); free(back);
}
