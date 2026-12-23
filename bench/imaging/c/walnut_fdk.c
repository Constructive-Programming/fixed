/* walnut_fdk.fixed: a measured cone-beam scan of a walnut and its reference, FDK reconstruction, PSNR. */
#include "../../runtime/c/bench.h"
#include <math.h>

enum { places = 120, width = 192, height = 243, side = 100 };

static const double pi = 3.14159265358979323846, cell = 0.4;

typedef struct { double x, y, z; } vec;
typedef struct { vec source, middle, right, down, normal; double far, near; } place;

static double dot(vec a, vec b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static vec along(vec a, vec b, double t) { return (vec){a.x + b.x * t, a.y + b.y * t, a.z + b.z * t}; }
static vec cross(vec a, vec b) {
    return (vec){a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x};
}
static double length(vec a) { return sqrt(dot(a, a)); }

static vec vec_at(const double *g) { return (vec){g[0], g[1], g[2]}; }

static place place_at(const double *geometry, uint64_t k) {
    const double *g = geometry + k * 12;
    place p = {.source = vec_at(g), .right = vec_at(g + 6), .down = vec_at(g + 9)};
    p.middle = along(vec_at(g + 3), p.source, -1.0);
    vec across = cross(p.right, p.down);
    double sign = dot(across, p.middle) < 0.0 ? -1.0 : 1.0;
    p.normal = along((vec){0.0, 0.0, 0.0}, across, sign / length(across));
    p.far = dot(p.middle, p.normal);
    p.near = -dot(p.source, p.normal);
    return p;
}

static double middle_of(uint64_t n) { return ((double)n - 1.0) / 2.0; }

/* Coordinate c of the ray from the source of place k to the cell a columns and b rows from the detector's middle. */
static double ray(const double *geometry, uint64_t c, uint64_t k, double a, double b) {
    const double *g = geometry + k * 12 + c;
    return g[3] - g[0] + g[6] * a + g[9] * b;
}

/* Row r of the matrix of a place, as a direction. */
static vec direction(const place *at, uint64_t r) {
    vec d = r == 0 ? at->right : at->down, zero = {0.0, 0.0, 0.0};
    double middle = r == 0 ? middle_of(width) : middle_of(height);
    if (r == 2) return along(zero, at->normal, 1.0 / at->near);
    double square = dot(d, d);
    return along(along(zero, d, at->far / square / at->near), at->normal,
                 (middle - dot(at->middle, d) / square) / at->near);
}

static double applied(const double *m, uint64_t r, uint64_t k, double px, double py, double pz) {
    const double *row = m + (k * 3 + r) * 4;
    return row[0] * px + row[1] * py + row[2] * pz + row[3];
}

static double between(double a, double b, double f) { return a * (1.0 - f) + b * f; }

static double bilinear(const double *v, uint64_t x, uint64_t y, uint64_t z, double fx, double fy) {
    uint64_t i = (z * height + y) * width + x;
    return between(between(v[i], v[i + 1], fx), between(v[i + width], v[i + width + 1], fx), fy);
}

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
    uint64_t cells = places * width * height, size = side * side * side;
    double *geometry = read_image(places * 12), *p = read_image(cells), *truth = read_image(size);
    place first = place_at(geometry, 0);
    double step = length(first.right) * first.near / first.far;

    double *far = image(places), *pw = image(cells);
    for (uint64_t k = 0; k < places; k++) far[k] = place_at(geometry, k).far;
    for (uint64_t i = 0; i < cells; i++) {
        uint64_t k = i / width / height;
        double a = (double)(i % width) - middle_of(width), b = (double)(i / width % height) - middle_of(height);
        double x = ray(geometry, 0, k, a, b), y = ray(geometry, 1, k, a, b), z = ray(geometry, 2, k, a, b);
        pw[i] = p[i] * (far[k] / sqrt(x * x + y * y + z * z));
    }
    free(p);
    free(far);

    double *h = image(width);
    for (uint64_t k = 0; k < width; k++)
        h[k] = k == 0 ? 0.25 / step : k % 2 == 0 ? 0.0 : -1.0 / ((double)k * (double)k * pi * pi * step);
    double *q = image(cells);
    for (uint64_t i = 0; i < cells; i++) {
        uint64_t d = i % width, row = i - d;
        double acc = 0;
        for (uint64_t m = 0; m < width; m++) acc += pw[row + m] * h[m < d ? d - m : m - d];
        q[i] = acc;
    }
    free(pw);
    free(h);

    double *m = image(places * 12);
    for (uint64_t i = 0; i < places * 12; i++) {
        place at = place_at(geometry, i / 12);
        vec d = direction(&at, i / 4 % 3);
        uint64_t c = i % 4;
        m[i] = c == 0 ? d.x : c == 1 ? d.y : c == 2 ? d.z : -dot(d, at.source);
    }
    free(geometry);

    double *back = image(size);
    for (uint64_t i = 0; i < size; i++) {
        double px = ((double)(i % side) - middle_of(side)) * cell, py = ((double)(i / side % side) - middle_of(side)) * cell;
        double pz = ((double)(i / side / side) - middle_of(side)) * cell, acc = 0;
        for (uint64_t k = 0; k < places; k++) {
            double grow = 1.0 / applied(m, 2, k, px, py, pz);
            double u = applied(m, 0, k, px, py, pz) * grow, v = applied(m, 1, k, px, py, pz) * grow;
            if (0.0 <= u && u < (double)(width - 1) && 0.0 <= v && v < (double)(height - 1)) {
                uint64_t x = (uint64_t)u, y = (uint64_t)v;
                acc += grow * grow * bilinear(q, x, y, k, u - (double)x, v - (double)y);
            }
        }
        back[i] = acc * (pi / (double)places);
    }

    double most = truth[0], least = truth[0], sum = 0;
    for (uint64_t i = 0; i < size; i++) {
        if (most < truth[i]) most = truth[i];
        if (truth[i] < least) least = truth[i];
        sum += (back[i] - truth[i]) * (back[i] - truth[i]);
    }
    printf("%.17g\n", 10.0 * log((most - least) * (most - least) * (double)size / sum) / log(10.0));
    free(truth); free(q); free(m); free(back);
}
