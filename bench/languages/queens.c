// 13 queens on several threads: 256 two-column prefixes, handed out by a counter.
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const uint32_t full = (1u << 13) - 1;
static atomic_uint next;
static uint32_t counts[256];

static uint32_t count(uint32_t cols, uint32_t left, uint32_t right) {
    if (cols == full) return 1;
    uint32_t total = 0;
    for (uint32_t open = full & ~(cols | left | right); open; open &= open - 1) {
        uint32_t bit = open & -open;
        total += count(cols | bit, (left | bit) << 1, (right | bit) >> 1);
    }
    return total;
}

static uint32_t prefix(uint32_t slot) {
    uint32_t id = slot * 137 % 256, a = 1u << (id >> 4), b = 1u << (id & 15);
    if ((a | b) > full || ((a | a << 1 | a >> 1) & b)) return 0;
    return count(a | b, (a << 1 | b) << 1, (a >> 1 | b) >> 1);
}

static void *work(void *arg) {
    for (uint32_t i; (i = atomic_fetch_add(&next, 1)) < 256;) counts[i] = prefix(i);
    return arg;
}

int main(void) {
    const char *env = getenv("THREADS");
    int threads = env ? atoi(env) : 1;
    if (threads < 1 || threads > 64) return 1;
    pthread_t ids[64];
    for (int i = 1; i < threads; i++)
        if (pthread_create(&ids[i], NULL, work, NULL)) return 1;
    work(NULL);
    for (int i = 1; i < threads; i++) pthread_join(ids[i], NULL);
    uint32_t total = 0;
    for (int i = 0; i < 256; i++) total += counts[i];
    printf("%u\n", total);
}
