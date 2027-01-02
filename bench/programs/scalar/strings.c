/* strings.fixed: n keys "key-<number>" built in a scattered order, each compared with the one before
 * it. A key is formatted once into its own allocation (Fixed builds the number's string, then the
 * concatenation: two), and compared once by strcmp (Fixed's `<`, then `==` when it is not less). */
#include "../bench.h"

static void run(void) {
    uint64_t n = read_size(), c = 0;
    char *prev = calloc(1, 1);
    for (uint64_t i = 0; i < n; i++) {
        char *k = malloc(32);
        snprintf(k, 32, "key-%" PRIu64, i * 7919 % n);
        int o = strcmp(k, prev);
        c += o < 0 ? 1 : o == 0 ? 1000000 : 0;
        free(prev);
        prev = k;
    }
    free(prev);
    printf("%" PRIu64 "\n", c);
}
