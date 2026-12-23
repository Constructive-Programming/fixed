/* components.fixed: connected components by union-find, the sum of the squared areas. */
#include "../../runtime/c/bench.h"

static uint64_t root(const uint64_t *parent, uint64_t i) {
    while (parent[i] < i) i = parent[i];
    return i;
}

static void join(uint64_t *parent, uint64_t a, uint64_t b) {
    uint64_t ra = root(parent, a), rb = root(parent, b);
    if (ra < rb) parent[rb] = ra;
    else if (rb < ra) parent[ra] = rb;
}

static void run(void) {
    uint64_t n = read_size(), size = n * n;
    uint8_t *m = malloc(size);
    for (uint64_t i = 0; i < size; i++) {
        uint64_t x = i % n, y = i / n;
        m[i] = (x * x / 64 + y * y / 32 + x * y / 48) % 16 < 9;
    }
    uint64_t *parent = malloc(size * sizeof *parent);
    for (uint64_t i = 0; i < size; i++) parent[i] = i;
    for (uint64_t i = 0; i < size; i++) {
        if (!m[i]) continue;
        if (i % n > 0 && m[i - 1]) join(parent, i - 1, i);
        if (i >= n && m[i - n]) join(parent, i - n, i);
    }
    for (uint64_t i = 0; i < size; i++) parent[i] = parent[parent[i]];
    uint64_t *a = calloc(size, sizeof *a);
    for (uint64_t i = 0; i < size; i++)
        if (m[i]) a[parent[i]]++;
    uint64_t squares = 0;
    for (uint64_t i = 0; i < size; i++) squares += a[i] * a[i];
    printf("%" PRIu64 "\n", squares);
    free(m);
    free(parent);
    free(a);
}
