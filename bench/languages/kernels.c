// Serial arithmetic, a data-dependent loop, and short-lived strings.
// Standard input is 10 * n + kernel: 1 recurrence, 2 gcd, 3 decimal.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static uint32_t step(uint32_t x) { return (x * 25173 + 13849) % 65521; }

static uint32_t gcd(uint32_t a, uint32_t b) {
    while (b != 0) {
        uint32_t r = a % b;
        a = b;
        b = r;
    }
    return a;
}

int main(void) {
    uint32_t input;
    if (scanf("%u", &input) != 1) return 1;
    uint32_t n = input / 10, x = 17, total = 0;
    switch (input % 10) {
    case 1:
        for (uint32_t i = 0; i < n; i++) x = step(x);
        total = x;
        break;
    case 2:
        for (uint32_t i = 0; i < n; i++) {
            uint32_t y = step(x);
            total = (total + gcd(x, y)) % 1000000007;
            x = y;
        }
        break;
    default:
        for (uint32_t i = 0; i < n; i++) {
            char text[16];
            x = step(x);
            snprintf(text, sizeof text, "1%u", x);
            total = (total + (uint32_t)strtoul(text, NULL, 10)) % 1000000007;
        }
    }
    printf("%u\n", total);
}
