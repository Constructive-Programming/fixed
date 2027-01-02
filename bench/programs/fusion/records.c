/* records.fixed: r times, n orders built, those of more than 3 items discounted, and the prices
 * totalled. The list is a counted loop (Fixed inlines `total` and fuses it with the `unfold` and
 * the `map`, Rule 7.4.b.1) and an order a struct value; Fixed allocates each `Order` as a cell
 * and rebuilds it in place, which inline layout would remove. The note is a static string. */
#include "../bench.h"

struct order {
    uint64_t id;
    double price;
    uint64_t qty;
    const char *note;
};

static struct order discount(struct order o) {
    return (struct order){o.id, o.qty > 3 ? o.price * 0.9 : o.price, o.qty, o.note};
}

static double round_(uint64_t n) {
    double acc = 0.0;
    for (uint64_t i = 0; i < n; i++) {
        struct order o = discount((struct order){i, 1.5, i % 7, "standard"});
        acc = acc + o.price * 2.0;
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
    if (exp10 < -4 || exp10 > 15)
        printf("%s\n", buf);
    else
        printf("%.*f\n", decimals, v);
}

static void run(void) {
    uint64_t n = read_size(), r = read_size();
    double acc = 0.0;
    for (uint64_t i = 0; i < r; i++) acc = acc + round_(n);
    print_f64(acc);
}
