/* beer_lambert.fixed: raw little-endian u16 counts to -log(I / I0), and their sum. Reads as `readAll` does. */
#include "../../runtime/c/bench.h"
#include <math.h>

static void run(void) {
    size_t cap = 1 << 16, len = 0, got;
    unsigned char *raw = malloc(cap);
    while ((got = fread(raw + len, 1, cap - len, stdin)) > 0) {
        len += got;
        if (len == cap) raw = realloc(raw, cap *= 2);
    }
    size_t n = len / 2;
    double *lines = malloc(n * sizeof *lines);
    for (size_t i = 0; i < n; i++) {
        uint16_t c;
        memcpy(&c, raw + i * 2, sizeof c);
        lines[i] = -log((double)c / 65535.0);
    }
    double acc = 0;
    for (size_t i = 0; i < n; i++) acc += lines[i];
    printf("%.17g\n", acc);
    free(raw);
    free(lines);
}
