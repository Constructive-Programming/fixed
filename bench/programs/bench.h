/* Shared by the C versions of the programs in bench/programs (one per program, the same algorithm on
 * the same data structures, built by run.sh with the same `clang -O2`). Each program defines `run`,
 * which reads its sizes with `read_size` and prints its result. `main` times `run` as the Fixed
 * runtime times `main` (fixed_rt.c): with FIXED_RT_STATS set it prints `peak_rss_kb` and `wall_ns`
 * on standard error. */
#define _POSIX_C_SOURCE 200809L
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <time.h>

/* The next line of standard input as a number, 0 if it is not one (`readSize` in the programs). */
static uint64_t read_size(void) {
    char line[64], *end;
    if (!fgets(line, sizeof line, stdin)) return 0;
    line[strcspn(line, "\r\n")] = '\0';
    if (line[0] < '0' || line[0] > '9') return 0;
    uint64_t v = strtoull(line, &end, 10);
    return *end == '\0' ? v : 0;
}

/* A count as a `double`, and a number that is not negative as a count, both below 2^63. x86-64 has an instruction for
 * the signed conversion only: that of a `uint64_t` takes about five. */
#define real(n) ((double)(int64_t)(n))
#define whole(x) ((uint64_t)(int64_t)(x))

static void run(void);

int main(void) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    run();
    fflush(stdout);
    if (getenv("FIXED_RT_STATS")) {
        struct rusage ru;
        clock_gettime(CLOCK_MONOTONIC, &t1);
        getrusage(RUSAGE_SELF, &ru);
        fprintf(stderr, "{\"peak_rss_kb\":%ld,\"wall_ns\":%" PRId64 "}\n", ru.ru_maxrss,
                (int64_t)(t1.tv_sec - t0.tv_sec) * 1000000000 + (t1.tv_nsec - t0.tv_nsec));
    }
    return 0;
}
