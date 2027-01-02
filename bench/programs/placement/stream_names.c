/* stream_names.fixed: r times, the users of a list of n that go by both words of a query, and a check of each one's
 * address: one loop, as the Fixed stream fuses to one. The three names are an array on the stack, for Fixed a list of
 * three cells on its frame. */
#include "../bench.h"

struct user {
    char *login, *full, *mail;
    struct user *next;
};

static char *text(const char *format, uint64_t i) {
    char *s = malloc(40);
    snprintf(s, 40, format, i);
    return s;
}

static bool has(const char *const names[3], const char *word) {
    for (int i = 0; i < 3; i++)
        if (strcmp(names[i], word) == 0) return true;
    return false;
}

static uint64_t hits(const struct user *u, const char *a, const char *b) {
    uint64_t n = 0;
    for (; u; u = u->next) {
        const char *names[3] = {u->login, u->full, u->mail};
        if (has(names, a) && has(names, b)) n += strcmp(u->mail, b) == 0 ? 2 : 1;
    }
    return n;
}

static void run(void) {
    uint64_t n = read_size(), r = read_size(), acc = 0;
    struct user *us = NULL, **end = &us;
    for (uint64_t i = 0; i < n; i++) {
        struct user *u = malloc(sizeof *u);
        *u = (struct user){text("u%" PRIu64, i), text("User %" PRIu64, i), text("u%" PRIu64 "@example.org", i), NULL};
        *end = u;
        end = &u->next;
    }
    for (; r > 0; r--) {
        char *a = text("User %" PRIu64, r), *b = text(r % 2 == 0 ? "u%" PRIu64 : "u%" PRIu64 "@example.org", r);
        acc += hits(us, a, b);
        free(a);
        free(b);
    }
    while (us) {
        struct user *next = us->next;
        free(us->login);
        free(us->full);
        free(us->mail);
        free(us);
        us = next;
    }
    printf("%" PRIu64 "\n", acc);
}
