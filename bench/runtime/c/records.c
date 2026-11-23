/* records.fixed: r times, a list of n orders built, each discounted, and the prices totalled. An
 * order is inline in its list node (Fixed's `Order` is a cell of its own, which inline layout would
 * remove); the discount is in place, as Fixed reuses both cells. The note is a static string. */
#include "bench.h"

struct order { uint64_t id; double price; uint64_t qty; const char *note; };

struct list { struct order head; struct list *tail; };

static struct list *orders(uint64_t n) {
    struct list *head = NULL, **tail = &head;
    for (uint64_t i = 0; i < n; i++) {
        struct list *c = malloc(sizeof *c);
        *c = (struct list){{i, 1.5, i % 7, "standard"}, NULL};
        *tail = c;
        tail = &c->tail;
    }
    return head;
}

static double round_(uint64_t n) {
    struct list *os = orders(n);
    for (struct list *c = os; c; c = c->tail) c->head.price = c->head.price * 0.9;
    double acc = 0.0;
    while (os) {
        struct list *next = os->tail;
        acc = acc + os->head.price * 2.0;
        free(os);
        os = next;
    }
    return acc;
}

/* `show` of an f64: the shortest decimal that reads back as the same double (fx_show_f64). */
static void print_f64(double v) {
    char buf[40];
    int prec = 1;
    for (; prec < 17; prec++) {
        snprintf(buf, sizeof buf, "%.*e", prec - 1, v);
        if (strtod(buf, NULL) == v) break;
    }
    snprintf(buf, sizeof buf, "%.*e", prec - 1, v);
    int exp10 = (int)strtol(strchr(buf, 'e') + 1, NULL, 10);
    int decimals = prec - 1 - exp10 < 1 ? 1 : prec - 1 - exp10;
    if (exp10 < -4 || exp10 > 15) printf("%s\n", buf);
    else printf("%.*f\n", decimals, v);
}

static void run(void) {
    uint64_t n = read_size(), r = read_size();
    double acc = 0.0;
    for (uint64_t i = 0; i < r; i++) acc = acc + round_(n);
    print_f64(acc);
}
