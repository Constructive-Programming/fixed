/* phantom_cone.fixed: 3D Shepp-Logan phantom, cone-beam projections on a circle, FDK reconstruction, RMSE or a slice. */
#include "../../runtime/c/bench.h"
#include <math.h>

static const double pi = 3.14159265358979323846, radius = 4.0;

typedef struct { double v, a, b, h, x, y, z, c, s; } ellipsoid;

static ellipsoid make(double v, double a, double b, double h, double x, double y, double z, double degrees) {
    double t = degrees * pi / 180.0;
    return (ellipsoid){v, a, b, h, x, y, z, cos(t), sin(t)};
}

static double value_at(const ellipsoid *e, double px, double py, double pz) {
    double dx = px - e->x, dy = py - e->y;
    double u = (dx * e->c + dy * e->s) / e->a, v = (dy * e->c - dx * e->s) / e->b, w = (pz - e->z) / e->h;
    return u * u + v * v + w * w <= 1.0 ? e->v : 0.0;
}

static double centre(uint64_t i, uint64_t n) { return ((double)i + 0.5) * 2.0 / (double)n - 1.0; }

static double between(double a, double b, double f) { return a * (1.0 - f) + b * f; }

/* The four neighbours of column x + fx and row y + fy in plane z, weighted. */
static double bilinear(const double *v, uint64_t n, uint64_t x, uint64_t y, uint64_t z, double fx, double fy) {
    uint64_t i = (z * n + y) * n + x;
    return between(between(v[i], v[i + 1], fx), between(v[i + n], v[i + n + 1], fx), fy);
}

static bool inside(double u, double last) { return 0.0 <= u && u < last; }

static double trilinear(const double *img, uint64_t n, double u, double v, double w) {
    double last = (double)(n - 1);
    if (!(inside(u, last) && inside(v, last) && inside(w, last))) return 0.0;
    uint64_t x = (uint64_t)u, y = (uint64_t)v, z = (uint64_t)w;
    double fx = u - (double)x, fy = v - (double)y;
    return between(bilinear(img, n, x, y, z, fx, fy), bilinear(img, n, x, y, z + 1, fx, fy), w - (double)z);
}

static double *image(uint64_t size) { return malloc(size * sizeof(double)); }

static void run(void) {
    uint64_t n = read_size(), size = n * n * n;
    double step = 2.0 / (double)n, half = (double)n / 2.0, last = (double)(n - 1);
    const ellipsoid es[] = {
        make(1.0, 0.69, 0.92, 0.81, 0.0, 0.0, 0.0, 0.0),        make(-0.8, 0.6624, 0.874, 0.78, 0.0, -0.0184, 0.0, 0.0),
        make(-0.2, 0.11, 0.31, 0.22, 0.22, 0.0, 0.0, -18.0),    make(-0.2, 0.16, 0.41, 0.28, -0.22, 0.0, 0.0, 18.0),
        make(0.1, 0.21, 0.25, 0.41, 0.0, 0.35, -0.15, 0.0),     make(0.1, 0.046, 0.046, 0.05, 0.0, 0.1, 0.25, 0.0),
        make(0.1, 0.046, 0.046, 0.05, 0.0, -0.1, 0.25, 0.0),    make(0.1, 0.046, 0.023, 0.05, -0.08, -0.605, 0.0, 0.0),
        make(0.1, 0.023, 0.023, 0.02, 0.0, -0.606, 0.0, 0.0),   make(0.1, 0.023, 0.046, 0.02, 0.06, -0.605, 0.0, 0.0)};

    double *img = image(size);
    for (uint64_t i = 0; i < size; i++) {
        double px = centre(i % n, n), py = centre(i / n % n, n), pz = centre(i / n / n, n), acc = 0;
        for (size_t e = 0; e < sizeof es / sizeof *es; e++) acc += value_at(&es[e], px, py, pz);
        img[i] = acc;
    }
    double *cs = image(n), *sn = image(n);
    for (uint64_t k = 0; k < n; k++) cs[k] = cos(2.0 * pi * (double)k / (double)n);
    for (uint64_t k = 0; k < n; k++) sn[k] = sin(2.0 * pi * (double)k / (double)n);

    double *depths = image(n);
    for (uint64_t m = 0; m < n; m++) depths[m] = centre(m, n);
    double *p = image(size);
    for (uint64_t i = 0; i < size; i++) {
        double a = centre(i % n, n), b = centre(i / n % n, n), c = cs[i / n / n], s = sn[i / n / n], acc = 0;
        for (uint64_t m = 0; m < n; m++) {
            double depth = depths[m], shrink = 1.0 - depth / radius, t = a * shrink;
            acc += trilinear(img, n, (depth * c - t * s + 1.0) * half - 0.5, (depth * s + t * c + 1.0) * half - 0.5,
                             (b * shrink + 1.0) * half - 0.5);
        }
        p[i] = acc * step * (sqrt(radius * radius + a * a + b * b) / radius);
    }
    double *pw = image(size);
    for (uint64_t i = 0; i < size; i++) {
        double a = centre(i % n, n), b = centre(i / n % n, n);
        pw[i] = p[i] * (radius / sqrt(radius * radius + a * a + b * b));
    }
    free(p);

    double *h = image(n);
    for (uint64_t k = 0; k < n; k++)
        h[k] = k == 0 ? 0.25 / step : k % 2 == 0 ? 0.0 : -1.0 / ((double)k * (double)k * pi * pi * step);
    double *q = image(size);
    for (uint64_t i = 0; i < size; i++) {
        uint64_t d = i % n, row = i - d;
        double acc = 0;
        for (uint64_t m = 0; m < n; m++) acc += pw[row + m] * h[m < d ? d - m : m - d];
        q[i] = acc;
    }
    free(pw);
    free(h);

    double *grows = image(size), *columns = image(size);
    for (uint64_t i = 0; i < size; i++) {
        double px = centre(i / n % n, n), py = centre(i / n / n, n), c = cs[i % n], s = sn[i % n];
        grows[i] = radius / (radius - px * c - py * s);
        columns[i] = ((py * c - px * s) * grows[i] + 1.0) * half - 0.5;
    }
    double *back = image(size);
    for (uint64_t i = 0; i < size; i++) {
        const double *grow = grows + i % (n * n) * n, *column = columns + i % (n * n) * n;
        double pz = centre(i / n / n, n), acc = 0;
        for (uint64_t k = 0; k < n; k++) {
            double u = column[k], v = (pz * grow[k] + 1.0) * half - 0.5;
            if (inside(u, last) && inside(v, last)) {
                uint64_t x = (uint64_t)u, y = (uint64_t)v;
                acc += grow[k] * grow[k] * bilinear(q, n, x, y, k, u - (double)x, v - (double)y);
            }
        }
        back[i] = acc * (pi / (double)n);
    }

    char line[8];
    if (fgets(line, sizeof line, stdin) && strncmp(line, "pgm", 3) == 0) {
        printf("P5\n%" PRIu64 " %" PRIu64 "\n255\n", n, n);
        for (uint64_t i = n / 2 * n * n; i < (n / 2 + 1) * n * n; i++)
            putchar(back[i] < 0.0 ? 0 : 1.0 <= back[i] ? 255 : (int)(back[i] * 255.0));
    } else {
        double sum = 0;
        for (uint64_t i = 0; i < size; i++) sum += (back[i] - img[i]) * (back[i] - img[i]);
        printf("%.17g\n", sqrt(sum / (double)size));
    }
    free(depths); free(grows); free(columns);
    free(img); free(cs); free(sn); free(q); free(back);
}
