/* registration.fixed: rigid registration by mutual information, pattern search at two sizes, corner error. */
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

static double centre(uint64_t i, uint64_t n) { return (real(i) + 0.5) * 2.0 / real(n) - 1.0; }

static double bilinear(const double *img, uint64_t n, double u, double w) {
    double last = real(n - 1);
    if (!(0.0 <= u && u < last && 0.0 <= w && w < last)) return 0.0;
    uint64_t x = whole(u), y = whole(w), i = y * n + x;
    double fx = u - real(x), fy = w - real(y);
    return (img[i] * (1.0 - fx) + img[i + 1] * fx) * (1.0 - fy) + (img[i + n] * (1.0 - fx) + img[i + n + 1] * fx) * fy;
}

typedef struct { double x, y, angle; } pose;
typedef struct { double cost; pose at; } found;

static ellipse es[10];

static void set_ellipses(void) {
    const ellipse all[] = {
        make(1.0, 0.69, 0.92, 0.0, 0.0, 0.0),        make(-0.8, 0.6624, 0.874, 0.0, -0.0184, 0.0),
        make(-0.2, 0.11, 0.31, 0.22, 0.0, -18.0),    make(-0.2, 0.16, 0.41, -0.22, 0.0, 18.0),
        make(0.1, 0.21, 0.25, 0.0, 0.35, 0.0),       make(0.1, 0.046, 0.046, 0.0, 0.1, 0.0),
        make(0.1, 0.046, 0.046, 0.0, -0.1, 0.0),     make(0.1, 0.046, 0.023, -0.08, -0.605, 0.0),
        make(0.1, 0.023, 0.023, 0.0, -0.606, 0.0),   make(0.1, 0.023, 0.046, 0.06, -0.605, 0.0)};
    for (int i = 0; i < 10; i++) es[i] = all[i];
}

static double *image(uint64_t size) { return malloc(size * sizeof(double)); }

static double head(double px, double py) {
    double acc = 0;
    for (int e = 0; e < 10; e++) acc += value_at(&es[e], px, py);
    return acc;
}

static double *halved(const double *img, uint64_t n) {
    uint64_t m = n / 2;
    double *out = image(m * m);
    for (uint64_t i = 0; i < m * m; i++) {
        const double *p = img + i / m * 2 * n + i % m * 2;
        out[i] = (p[0] + p[1] + p[n] + p[n + 1]) / 4.0;
    }
    return out;
}

static uint64_t level(double v) {
    uint64_t l = whole(v * 31.0 + 0.5);
    return l < 32 ? l : 31;
}

static double cost(const double *a, const double *b, uint64_t n, pose t) {
    uint64_t counts[1024] = {0}, rows[32] = {0}, columns[32] = {0}, total = 0;
    double c = cos(t.angle), s = sin(t.angle), half = real(n) / 2.0, acc = 0;
    for (uint64_t y = 0; y < n; y++) {
        double py = centre(y, n) - t.y;
        for (uint64_t x = 0; x < n; x++) {
            double px = centre(x, n) - t.x;
            double v = bilinear(b, n, (px * c + py * s + 1.0) * half - 0.5, (py * c - px * s + 1.0) * half - 0.5);
            counts[level(a[y * n + x]) * 32 + level(v)]++;
        }
    }
    for (int i = 0; i < 1024; i++) rows[i / 32] += counts[i], columns[i % 32] += counts[i];
    for (int i = 0; i < 32; i++) total += rows[i];
    for (int i = 0; i < 1024; i++) {
        if (counts[i] == 0) continue;
        double p = real(counts[i]), all = real(total);
        acc += p / all * log(p * all / (real(rows[i / 32]) * real(columns[i % 32])));
    }
    return 0.0 - acc;
}

static pose registered(const double *a, const double *b, uint64_t n, pose start, double step, int rounds) {
    found best = {cost(a, b, n, start), start};
    for (; rounds > 0; rounds--) {
        found near = {0};
        for (int k = 0; k < 6; k++) {
            double by = k % 2 ? 0.0 - step : step;
            pose q = best.at;
            if (k < 2) q.x += by; else if (k < 4) q.y += by; else q.angle += by;
            double v = cost(a, b, n, q);
            if (k == 0 || v < near.cost) near = (found){v, q};
        }
        if (near.cost < best.cost) best = near; else step /= 2.0;
    }
    return best.at;
}

static double apart(pose t, pose u, double px, double py) {
    double dc = cos(t.angle) - cos(u.angle), ds = sin(t.angle) - sin(u.angle);
    double dx = px * dc - py * ds + t.x - u.x, dy = px * ds + py * dc + t.y - u.y;
    return sqrt(dx * dx + dy * dy);
}

static void run(void) {
    uint64_t n = read_size(), size = n * n;
    pose truth = {0.07, -0.05, 0.14};
    double c = cos(truth.angle), s = sin(truth.angle);
    set_ellipses();
    double *a = image(size), *b = image(size);
    for (uint64_t i = 0; i < size; i++) a[i] = head(centre(i % n, n), centre(i / n, n));
    for (uint64_t i = 0; i < size; i++) {
        double px = centre(i % n, n), py = centre(i / n, n);
        double v = head(px * c - py * s + truth.x, px * s + py * c + truth.y);
        b[i] = 4.0 * v * (1.0 - v);
    }
    double *ha = halved(a, n), *hb = halved(b, n);
    pose at = registered(ha, hb, n / 2, (pose){0, 0, 0}, 0.0625, 20);
    at = registered(a, b, n, at, 0.0078125, 20);
    double most = 0;
    for (int k = 0; k < 4; k++) most = fmax(most, apart(at, truth, k % 2 ? -1.0 : 1.0, k / 2 ? -1.0 : 1.0));
    printf("%.17g\n", most * real(n) / 2.0);
    free(a); free(b); free(ha); free(hb);
}
