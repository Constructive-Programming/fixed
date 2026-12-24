/* sirt.fixed: Shepp-Logan phantom, Radon transform, ten rounds of SIRT, RMSE. */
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

static void radon(double *out, const double *img, const double *cs, const double *sn, uint64_t n) {
    double step = 2.0 / (double)n, half = (double)n / 2.0;
    for (uint64_t i = 0; i < n * n; i++) {
        double t = centre(i % n, n), c = cs[i / n], s = sn[i / n], acc = 0;
        for (uint64_t j = 0; j < n; j++) {
            double r = centre(j, n);
            acc += bilinear(img, n, (t * c - r * s + 1.0) * half - 0.5, (t * s + r * c + 1.0) * half - 0.5);
        }
        out[i] = acc * step;
    }
}

static void back_project(double *out, const double *q, const double *cs, const double *sn, uint64_t n) {
    double half = (double)n / 2.0, last = (double)(n - 1);
    for (uint64_t i = 0; i < n * n; i++) {
        double px = centre(i % n, n), py = centre(i / n, n), acc = 0;
        for (uint64_t k = 0; k < n; k++) {
            double u = (px * cs[k] + py * sn[k] + 1.0) * half - 0.5;
            if (0.0 <= u && u < last) {
                uint64_t d = (uint64_t)u, j = k * n + d;
                double f = u - (double)d;
                acc = acc + q[j] * (1.0 - f) + q[j + 1] * f;
            }
        }
        out[i] = acc;
    }
}

static double over(double a, double b) { return 0.0 < b ? a / b : 0.0; }

static void run(void) {
    uint64_t n = read_size(), size = n * n;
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

    double *measured = image(size), *lengths = image(size), *weights = image(size);
    double *f = image(size), *rest = image(size), *back = image(size);
    for (uint64_t i = 0; i < size; i++) f[i] = 1.0;
    radon(measured, img, cs, sn, n);
    radon(lengths, f, cs, sn, n);
    back_project(weights, f, cs, sn, n);
    for (uint64_t i = 0; i < size; i++) f[i] = 0.0;
    for (int round = 0; round < 10; round++) {
        radon(rest, f, cs, sn, n);
        for (uint64_t i = 0; i < size; i++) rest[i] = over(measured[i] - rest[i], lengths[i]);
        back_project(back, rest, cs, sn, n);
        for (uint64_t i = 0; i < size; i++) f[i] += over(back[i], weights[i]);
    }

    double sum = 0;
    for (uint64_t i = 0; i < size; i++) sum += (f[i] - img[i]) * (f[i] - img[i]);
    printf("%.17g\n", sqrt(sum / (double)size));
    free(img); free(cs); free(sn); free(measured); free(lengths); free(weights); free(f); free(rest); free(back);
}
