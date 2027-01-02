/* palindromes.fixed: the digits of each number below n as a list, turned round in place and compared with a second list
 * of them. The cells are on the heap, each freed after its number, as C has no frame for a list of any length. */
#include "../bench.h"

typedef struct digits {
    uint64_t value;
    struct digits *rest;
} digits;

static digits *digits_of(uint64_t n) {
    digits *first = NULL, **end = &first;
    for (; n != 0; n /= 10) {
        digits *d = malloc(sizeof *d);
        d->value = n % 10;
        d->rest = NULL;
        *end = d;
        end = &d->rest;
    }
    return first;
}

static void release(digits *d) {
    while (d) {
        digits *rest = d->rest;
        free(d);
        d = rest;
    }
}

static bool palindrome(uint64_t n) {
    digits *left = digits_of(n), *turned = NULL, *all = digits_of(n);
    while (left) {
        digits *rest = left->rest;
        left->rest = turned;
        turned = left;
        left = rest;
    }
    const digits *a = turned, *b = all;
    while (a && b && a->value == b->value) {
        a = a->rest;
        b = b->rest;
    }
    bool same = !a && !b;
    release(turned);
    release(all);
    return same;
}

static void run(void) {
    uint64_t n = read_size(), acc = 0;
    for (uint64_t i = 0; i < n; i++) acc += palindrome(i);
    printf("%" PRIu64 "\n", acc);
}
