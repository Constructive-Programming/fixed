/* octree_cast.fixed: a volume cast through an octree of its uniform parts, the same samples as without it. The volume
 * is a flat array and a node a cell of `malloc`, as in Fixed: a tag, its side, the value of a uniform leaf
 * and, in a node, eight pointers. The parts of a node are an array here, so a position picks one by its index; Fixed has eight
 * fields and compares. Eight equal leaves are freed when they become one. With `check` it casts both ways and prints
 * how many pixels differ. */
#include "../../runtime/c/bench.h"
#include <math.h>

static const double pi = 3.14159265358979323846;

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

static double centre(uint64_t i, uint64_t n) { return (real(i) + 0.5) * 2.0 / real(n) - 1.0; }

static double *phantom(uint64_t n) {
    const ellipsoid es[] = {
        make(1.0, 0.69, 0.92, 0.81, 0.0, 0.0, 0.0, 0.0),       make(-0.8, 0.6624, 0.874, 0.78, 0.0, -0.0184, 0.0, 0.0),
        make(-0.2, 0.11, 0.31, 0.22, 0.22, 0.0, 0.0, -18.0),   make(-0.2, 0.16, 0.41, 0.28, -0.22, 0.0, 0.0, 18.0),
        make(0.1, 0.21, 0.25, 0.41, 0.0, 0.35, -0.15, 0.0),    make(0.1, 0.046, 0.046, 0.05, 0.0, 0.1, 0.25, 0.0),
        make(0.1, 0.046, 0.046, 0.05, 0.0, -0.1, 0.25, 0.0),   make(0.1, 0.046, 0.023, 0.05, -0.08, -0.605, 0.0, 0.0),
        make(0.1, 0.023, 0.023, 0.02, 0.0, -0.606, 0.0, 0.0),  make(0.1, 0.023, 0.046, 0.02, 0.06, -0.605, 0.0, 0.0)};
    double *img = malloc(n * n * n * sizeof(double));
    for (uint64_t i = 0; i < n * n * n; i++) {
        double px = centre(i % n, n), py = centre(i / n % n, n), pz = centre(i / n / n, n), acc = 0;
        for (int e = 0; e < 10; e++) acc += value_at(&es[e], px, py, pz);
        img[i] = acc;
    }
    return img;
}

typedef struct { double x, y, z; } vec;
typedef struct { vec low, high; } box;
typedef struct { vec origin, step; } ray;
typedef struct { double r, g, b, a; } colour;
typedef struct { vec eye, right, up; } camera;

static vec plus(vec a, vec b) { return (vec){a.x + b.x, a.y + b.y, a.z + b.z}; }
static vec times(vec a, double f) { return (vec){a.x * f, a.y * f, a.z * f}; }
static vec cross(vec a, vec b) { return (vec){a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x}; }
static vec unit(vec a) { return times(a, 1.0 / sqrt(a.x * a.x + a.y * a.y + a.z * a.z)); }

static bool inside(const box *b, vec p) {
    return b->low.x <= p.x && p.x < b->high.x && b->low.y <= p.y && p.y < b->high.y && b->low.z <= p.z && p.z < b->high.z;
}

static double between(double a, double b, double f) { return a + (b - a) * f; }

static double trilinear(const double *img, uint64_t n, vec p) {
    double last = real(n - 1);
    if (!(0.0 <= p.x && p.x < last && 0.0 <= p.y && p.y < last && 0.0 <= p.z && p.z < last)) return 0.0;
    uint64_t x = whole(p.x), y = whole(p.y), z = whole(p.z);
    double fx = p.x - real(x), fy = p.y - real(y);
    const double *v = img + (z * n + y) * n + x, *w = v + n * n;
    return between(between(between(v[0], v[1], fx), between(v[n], v[n + 1], fx), fy),
                   between(between(w[0], w[1], fx), between(w[n], w[n + 1], fx), fy), p.z - real(z));
}

typedef enum { uniform, mixed, split } kind;
typedef struct tree { kind is; uint64_t side; double value; struct tree *part[]; } tree;

static tree *leaf(const double *img, uint64_t n, uint64_t x, uint64_t y, uint64_t z, uint64_t side) {
    uint64_t last = n - 1;
    double first = img[(z * n + y) * n + x];
    bool same = true;
    for (uint64_t k = 0; k <= side; k++)
        for (uint64_t j = 0; j <= side; j++) {
            uint64_t row = ((z + k < last ? z + k : last) * n + (y + j < last ? y + j : last)) * n;
            for (uint64_t i = 0; i <= side; i++) same = same && img[row + (x + i < last ? x + i : last)] == first;
        }
    tree *t = malloc(sizeof(tree));
    t->is = same ? uniform : mixed;
    t->side = side;
    t->value = first;
    return t;
}

static tree *octree(const double *img, uint64_t n, uint64_t x, uint64_t y, uint64_t z, uint64_t side) {
    if (side <= 4) return leaf(img, n, x, y, z, side);
    uint64_t half = side / 2;
    tree *part[8];
    for (int i = 0; i < 8; i++) part[i] = octree(img, n, x + i % 2 * half, y + i / 2 % 2 * half, z + i / 4 * half, half);
    bool same = part[0]->is == uniform;
    for (int i = 1; same && i < 8; i++) same = part[i]->is == uniform && part[i]->value == part[0]->value;
    if (same) {
        for (int i = 1; i < 8; i++) free(part[i]);
        part[0]->side = side;
        return part[0];
    }
    tree *t = malloc(sizeof(tree) + sizeof part);
    t->is = split;
    t->side = half;
    memcpy(t->part, part, sizeof part);
    return t;
}

static void release(tree *t) {
    if (t->is == split) for (int i = 0; i < 8; i++) release(t->part[i]);
    free(t);
}

static const tree *found(const tree *t, uint64_t x, uint64_t y, uint64_t z) {
    while (t->is == split) t = t->part[x / t->side % 2 + y / t->side % 2 * 2 + z / t->side % 2 * 4];
    return t;
}

typedef struct { double low, high, most; } window;

static colour shade(const window *w, double v) {
    if (v < w->low) return (colour){0, 0, 0, 0};
    double t = (v - w->low) / (w->high - w->low), u = t < 1.0 ? t : 1.0;
    return (colour){1.0, sqrt(u), u, w->most * u};
}

static bool full(colour c) { return 0.99 <= c.a; }

static colour over(colour seen, colour c) {
    if (full(seen)) return seen;
    double w = (1.0 - seen.a) * c.a;
    return (colour){seen.r + w * c.r, seen.g + w * c.g, seen.b + w * c.b, seen.a + w};
}

static vec sample(const ray *r, uint64_t k) { return plus(r->origin, times(r->step, real(k))); }

static camera set_camera(void) {
    vec eye = {2.4, -2.8, 1.7}, ahead = unit(times(eye, -1.0)), right = unit(cross(ahead, (vec){0, 0, 1}));
    return (camera){eye, right, cross(right, ahead)};
}

static ray ray_at(const camera *c, uint64_t i, uint64_t j, uint64_t m, uint64_t n) {
    double half = real(n) / 2.0, mid = half - 0.5;
    vec target = plus(times(c->right, 1.1 * centre(i, m)), times(c->up, -1.1 * centre(j, m)));
    vec ahead = unit(plus(target, times(c->eye, -1.0)));
    return (ray){plus(times(c->eye, half), (vec){mid, mid, mid}), times(ahead, 0.5)};
}

static double meets(double origin, double step, double at, double never) {
    return step == 0.0 ? never : (at - origin) / step;
}

static double far(double origin, double step, double low, double high) {
    return meets(origin, step, 0.0 < step ? high : low, 1000000000.0);
}

static double near(double origin, double step, double low, double high) {
    return meets(origin, step, 0.0 < step ? low : high, 0.0);
}

static double smaller(double a, double b) { return b < a ? b : a; }
static double larger(double a, double b) { return a < b ? b : a; }

static double leaves(const ray *r, const box *b) {
    vec o = r->origin, s = r->step;
    return smaller(smaller(far(o.x, s.x, b->low.x, b->high.x), far(o.y, s.y, b->low.y, b->high.y)),
                   far(o.z, s.z, b->low.z, b->high.z));
}

static double enters(const ray *r, const box *b) {
    vec o = r->origin, s = r->step;
    return larger(larger(near(o.x, s.x, b->low.x, b->high.x), near(o.y, s.y, b->low.y, b->high.y)),
                  larger(near(o.z, s.z, b->low.z, b->high.z), 0.0));
}

static uint64_t behind(const ray *r, const box *b, uint64_t k) {
    uint64_t last = whole(leaves(r, b));
    if (last <= k) return k + 1;
    return inside(b, sample(r, last)) ? last + 1 : last;
}

static box cell(const box *all, uint64_t x, uint64_t y, uint64_t z, uint64_t side) {
    vec low = {real(x - x % side), real(y - y % side), real(z - z % side)};
    double s = real(side);
    return (box){low, {smaller(low.x + s, all->high.x), smaller(low.y + s, all->high.y), smaller(low.z + s, all->high.z)}};
}

static colour cast(const double *img, uint64_t n, const tree *t, const window *w, ray r) {
    double last = real(n - 1);
    box all = {{0, 0, 0}, {last, last, last}};
    double from = enters(&r, &all), to = leaves(&r, &all);
    colour seen = {0, 0, 0, 0};
    if (to < from) return seen;
    uint64_t k = whole(from), end = whole(to) + 1;
    while (k < end && !full(seen)) {
        vec p = sample(&r, k);
        if (!inside(&all, p)) { k++; continue; }
        uint64_t x = whole(p.x), y = whole(p.y), z = whole(p.z);
        const tree *at = found(t, x, y, z);
        box b = cell(&all, x, y, z, at->side);
        uint64_t next = behind(&r, &b, k);
        if (at->is == uniform) {
            colour c = shade(w, at->value);
            if (c.a != 0.0) for (; k < next; k++) seen = over(seen, c);
        } else {
            for (; k < next; k++) seen = over(seen, shade(w, trilinear(img, n, sample(&r, k))));
        }
        k = next;
    }
    return seen;
}

static colour plain(const double *img, uint64_t n, const window *w, ray r) {
    double last = real(n - 1);
    box all = {{0, 0, 0}, {last, last, last}};
    double from = enters(&r, &all), to = leaves(&r, &all);
    colour seen = {0, 0, 0, 0};
    if (to < from) return seen;
    for (uint64_t k = whole(from), end = whole(to) + 1; k < end; k++) {
        vec p = sample(&r, k);
        if (inside(&all, p)) seen = over(seen, shade(w, trilinear(img, n, p)));
    }
    return seen;
}

static void run(void) {
    uint64_t n = read_size(), m = 2 * n;
    char line[16] = "";
    bool check = fgets(line, sizeof line, stdin) && strncmp(line, "check", 5) == 0;
    double *img = phantom(n), sum = 0;
    tree *t = octree(img, n, 0, 0, 0, n);
    window w = {0.1, 1.0, 0.04};
    camera c = set_camera();
    colour *seen = malloc(m * m * sizeof(colour));
    for (uint64_t i = 0; i < m * m; i++) seen[i] = cast(img, n, t, &w, ray_at(&c, i % m, i / m, m, n));
    for (uint64_t i = 0; i < m * m; i++) {
        colour a = seen[i];
        if (check) {
            colour b = plain(img, n, &w, ray_at(&c, i % m, i / m, m, n));
            sum += a.r == b.r && a.g == b.g && a.b == b.b && a.a == b.a ? 0.0 : 1.0;
        } else {
            sum += a.r + a.g + a.b + a.a;
        }
    }
    printf("%.17g\n", check ? sum : sum / real(4 * m * m));
    release(t);
    free(img);
    free(seen);
}
