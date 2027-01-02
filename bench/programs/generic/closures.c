/* closures.fixed: a list of k functions, each with its captured constant, applied in turn to each of
 * n values. A closure is a function pointer and its capture, kept in the list's node; in Fixed the
 * node points to a closure cell. `upto(n).fold` is a counted loop (fused in Fixed too). */
#include "../bench.h"

struct op {
    uint64_t (*f)(uint64_t c, uint64_t v);
    uint64_t c;
    struct op *next;
};

static uint64_t add(uint64_t c, uint64_t v) { return (v + c) % 1000003; }
static uint64_t mul(uint64_t c, uint64_t v) { return v * c % 1000003; }

static struct op *ops(uint64_t k) {
    struct op *head = NULL, **tail = &head;
    for (uint64_t i = 0; i < k; i++) {
        struct op *o = malloc(sizeof *o);
        *o = i % 2 == 0 ? (struct op){add, i, NULL} : (struct op){mul, i + 2, NULL};
        *tail = o;
        tail = &o->next;
    }
    return head;
}

static uint64_t apply(const struct op *fs, uint64_t x) {
    for (; fs; fs = fs->next) x = fs->f(fs->c, x);
    return x;
}

static void run(void) {
    uint64_t n = read_size();
    struct op *fs = ops(read_size());
    uint64_t acc = 0;
    for (uint64_t x = 0; x < n; x++) acc = (acc + apply(fs, x)) % 1000003;
    printf("%" PRIu64 "\n", acc);
    while (fs) {
        struct op *next = fs->next;
        free(fs);
        fs = next;
    }
}
