// Recursion, a generator, and copies of an array that several branches hold.
// Standard input is 100 * n + workload, numbered as in run.py.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t step(uint32_t x) { return (x * 25173 + 13849) % 65521; }

static uint32_t fib(uint32_t n) { return n < 2 ? n : fib(n - 1) + fib(n - 2); }

// Each nonempty node consumes a key and opens two ordered child slots.
static uint32_t trees(uint32_t keys, uint32_t slots) {
    if (keys == 0) return 1;
    if (slots == 0) return 0;
    return trees(keys - 1, slots + 1) + trees(keys, slots - 1);
}

static uint32_t queens(uint32_t rows, uint32_t cols, uint32_t left, uint32_t right) {
    if (rows == 0) return 1;
    uint32_t total = 0;
    for (uint32_t b = 1; b < 8192; b *= 2)
        if (((cols | left | right) & b) == 0)
            total += queens(rows - 1, cols + b, (left + b) * 2, (right + b) / 2);
    return total;
}

static uint32_t digest(const uint32_t *a, size_t len, uint32_t h) {
    for (size_t i = 0; i < len; i++) h = (step(h) + a[i]) % 65521;
    return h;
}

static uint32_t snapshots(uint32_t log) {
    size_t len = (size_t)1 << log, bytes = len * sizeof(uint32_t);
    uint32_t *base = malloc(bytes), total = 0;
    if (!base) exit(1);
    for (size_t i = 0; i < len; i++) base[i] = step((uint32_t)i % 65521);
    for (uint32_t k = 1; k < 5; k++) {
        uint32_t *branch = malloc(bytes);
        if (!branch) exit(1);
        memcpy(branch, base, bytes);
        branch[len / 2 + k] = k;
        total += digest(branch, len, k);
        free(branch);
    }
    free(base);
    return total;
}

static uint32_t generator(uint32_t n) {
    uint32_t x = 17;
    for (uint32_t i = 1; i <= n; i++) {
        uint32_t sum = 0;
        for (int j = 0; j < 128; j++) {
            sum = (sum + x) % 65521;
            x = step(x);
        }
        x = ((sum + x) % 65521 + i) % 65521;
    }
    return x;
}

int main(void) {
    uint32_t input, result = 0;
    if (scanf("%u", &input) != 1) return 1;
    uint32_t n = input / 100;
    switch (input % 100) {
    case 1: result = fib(n); break;
    case 3: result = generator(n); break;
    case 7: result = trees(n, 1); break;
    case 8:
        for (uint32_t i = n / 100; i < 13; i += n % 100) {
            uint32_t b = 1u << i;
            result += queens(12, b, b * 2, b / 2);
        }
        break;
    case 10: result = snapshots(n); break;
    default: return 1;
    }
    printf("%u\n", result);
}
