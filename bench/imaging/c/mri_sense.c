/* mri_sense.fixed: CG-SENSE on a phantom, eight coils, a fourfold undersampled Cartesian grid. */
#include "../../runtime/c/bench.h"
#include <math.h>

static const double pi = 3.14159265358979323846;
enum { COILS = 8, ROUNDS = 10 };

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

typedef struct { double *re, *im; } wave;

static wave blank(uint64_t len) { return (wave){malloc(len * sizeof(double)), malloc(len * sizeof(double))}; }
static void drop(wave w) { free(w.re); free(w.im); }

/* One butterfly of rows i and j, n numbers each, and its inverse but for a factor of 2. */
static void apart(wave w, uint64_t n, uint64_t i, uint64_t j, double c, double s) {
    for (uint64_t x = 0; x < n; x++) {
        double a = w.re[i + x], b = w.im[i + x], u = w.re[j + x], v = w.im[j + x];
        w.re[i + x] = a + u; w.im[i + x] = b + v;
        w.re[j + x] = (a - u) * c - (b - v) * s; w.im[j + x] = (a - u) * s + (b - v) * c;
    }
}
static void together(wave w, uint64_t n, uint64_t i, uint64_t j, double c, double s) {
    for (uint64_t x = 0; x < n; x++) {
        double a = w.re[i + x], b = w.im[i + x], p = w.re[j + x], q = w.im[j + x];
        double u = p * c - q * s, v = p * s + q * c;
        w.re[i + x] = a + u; w.im[i + x] = b + v;
        w.re[j + x] = a - u; w.im[j + x] = b - v;
    }
}

static double *cs, *sn;

static void forward(wave w, uint64_t n) {
    for (uint64_t half = n / 2; half > 0; half /= 2)
        for (uint64_t b = 0; b < n; b += 2 * half)
            for (uint64_t k = 0; k < half; k++)
                apart(w, n, (b + k) * n, (b + k + half) * n, cs[k * (n / (2 * half))], -sn[k * (n / (2 * half))]);
}
static void inverse(wave w, uint64_t n) {
    for (uint64_t half = 1; half < n; half *= 2)
        for (uint64_t b = 0; b < n; b += 2 * half)
            for (uint64_t k = 0; k < half; k++)
                together(w, n, (b + k) * n, (b + k + half) * n, cs[k * (n / (2 * half))], sn[k * (n / (2 * half))]);
}
static wave turned(wave w, uint64_t n) {
    wave t = blank(n * n);
    for (uint64_t y = 0; y < n; y++) for (uint64_t x = 0; x < n; x++) t.re[y * n + x] = w.re[x * n + y];
    for (uint64_t y = 0; y < n; y++) for (uint64_t x = 0; x < n; x++) t.im[y * n + x] = w.im[x * n + y];
    drop(w);
    return t;
}
static wave spectrum(wave w, uint64_t n) { forward(w, n); w = turned(w, n); forward(w, n); return w; }
static wave image(wave w, uint64_t n) { inverse(w, n); w = turned(w, n); inverse(w, n); return w; }

static uint64_t reversed(uint64_t i, uint64_t n) {
    uint64_t r = 0;
    for (uint64_t m = 1; m < n; m *= 2) { r = 2 * r + i % 2; i /= 2; }
    return r;
}

static wave times(wave a, wave b, uint64_t len) {
    wave t = blank(len);
    for (uint64_t i = 0; i < len; i++) { t.re[i] = a.re[i] * b.re[i] - a.im[i] * b.im[i]; }
    for (uint64_t i = 0; i < len; i++) { t.im[i] = a.re[i] * b.im[i] + a.im[i] * b.re[i]; }
    return t;
}
static double dot(wave a, wave b, uint64_t len) {
    double s = 0;
    for (uint64_t i = 0; i < len; i++) s += a.re[i] * b.re[i] + a.im[i] * b.im[i];
    return s;
}

static double *mask;
static wave coil[COILS], data[COILS];

static wave seen_by(wave map, wave s, uint64_t n) {
    uint64_t len = n * n;
    wave g = blank(len);
    for (uint64_t i = 0; i < len; i++) { g.re[i] = s.re[i] * mask[i]; g.im[i] = s.im[i] * mask[i]; }
    g = image(g, n);
    for (uint64_t i = 0; i < len; i++) {
        double a = g.re[i], b = g.im[i];
        g.re[i] = a * map.re[i] + b * map.im[i]; g.im[i] = b * map.re[i] - a * map.im[i];
    }
    return g;
}

/* Coils k to k + m - 1, added in halves: the images of their samples, or of what they see of p. */
static wave gathered(uint64_t k, uint64_t m, const wave *p, uint64_t n) {
    uint64_t len = n * n;
    if (m > 1) {
        wave a = gathered(k, m / 2, p, n), b = gathered(k + m / 2, m / 2, p, n);
        for (uint64_t i = 0; i < len; i++) { a.re[i] += b.re[i]; a.im[i] += b.im[i]; }
        drop(b);
        return a;
    }
    if (!p) return seen_by(coil[k], data[k], n);
    wave s = spectrum(times(*p, coil[k], len), n), g = seen_by(coil[k], s, n);
    drop(s);
    return g;
}

/* a + f * b, in the arrays of a. */
static void add(wave a, double f, wave b, uint64_t len) {
    for (uint64_t i = 0; i < len; i++) { a.re[i] += f * b.re[i]; a.im[i] += f * b.im[i]; }
}

static void run(void) {
    uint64_t n = read_size(), len = n * n;
    cs = malloc(n / 2 * sizeof(double)); sn = malloc(n / 2 * sizeof(double));
    for (uint64_t k = 0; k < n / 2; k++) { double t = 2 * pi * real(k) / real(n); cs[k] = cos(t); sn[k] = sin(t); }
    const ellipse es[] = {
        make(1.0, 0.69, 0.92, 0.0, 0.0, 0.0),        make(-0.8, 0.6624, 0.874, 0.0, -0.0184, 0.0),
        make(-0.2, 0.11, 0.31, 0.22, 0.0, -18.0),    make(-0.2, 0.16, 0.41, -0.22, 0.0, 18.0),
        make(0.1, 0.21, 0.25, 0.0, 0.35, 0.0),       make(0.1, 0.046, 0.046, 0.0, 0.1, 0.0),
        make(0.1, 0.046, 0.046, 0.0, -0.1, 0.0),     make(0.1, 0.046, 0.023, -0.08, -0.605, 0.0),
        make(0.1, 0.023, 0.023, 0.0, -0.606, 0.0),   make(0.1, 0.023, 0.046, 0.06, -0.605, 0.0)};
    double *truth = malloc(len * sizeof(double));
    mask = malloc(len * sizeof(double));
    for (uint64_t i = 0; i < len; i++) {
        double s = 0;
        for (int e = 0; e < 10; e++) s += value_at(&es[e], centre(i % n, n), centre(i / n, n));
        truth[i] = s;
        uint64_t kx = reversed(i / n, n), ky = reversed(i % n, n);
        mask[i] = ky % 2 == 0 && (kx + ky / 2) % 2 == 0 ? 1.0 / real(len) : 0.0;
    }
    for (int c = 0; c < COILS; c++) {
        double t = 2 * pi * real(c) / COILS, ux = cos(t), uy = sin(t);
        coil[c] = blank(len);
        wave seen = blank(len);
        for (uint64_t i = 0; i < len; i++) {
            double px = centre(i % n, n), py = centre(i / n, n), dx = px - 1.2 * ux, dy = py - 1.2 * uy;
            double m = exp(-(dx * dx + dy * dy) / 1.28), f = t + (px * uy - py * ux);
            coil[c].re[i] = m * cos(f); coil[c].im[i] = m * sin(f);
            seen.re[i] = coil[c].re[i] * truth[i]; seen.im[i] = coil[c].im[i] * truth[i];
        }
        data[c] = spectrum(seen, n);
    }
    wave r = gathered(0, COILS, 0, n), x = blank(len), p = blank(len);
    for (uint64_t i = 0; i < len; i++) { x.re[i] = x.im[i] = 0; p.re[i] = r.re[i]; p.im[i] = r.im[i]; }
    double rr = dot(r, r, len);
    for (int k = 0; k < ROUNDS; k++) {
        wave q = gathered(0, COILS, &p, n);
        double a = rr / dot(p, q, len);
        add(x, a, p, len);
        add(r, -a, q, len);
        drop(q);
        double next = dot(r, r, len), b = next / rr;
        rr = next;
        for (uint64_t i = 0; i < len; i++) { p.re[i] = r.re[i] + b * p.re[i]; p.im[i] = r.im[i] + b * p.im[i]; }
    }
    double e = 0;
    for (uint64_t i = 0; i < len; i++) {
        double d = sqrt(x.re[i] * x.re[i] + x.im[i] * x.im[i]) - truth[i];
        e += d * d;
    }
    printf("%.17g\n", sqrt(e / real(len)));
}
