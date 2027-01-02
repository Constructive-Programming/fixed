/* scopes.fixed: the same interpreter on the same tree of an expression. A binding lives on the stack of the call that
 * makes it; Fixed has each on the heap, as its `let` is a tail call. */
#include "../bench.h"

enum kind { NUM, VAR, ADD, MUL, LET, SUM };

struct expr {
    enum kind kind;
    uint64_t value;
    const char *name;
    const struct expr *left, *right; /* for LET and SUM: the value or the count, and the body */
};

struct scope {
    const char *name;
    uint64_t value;
    const struct scope *outer;
};

static uint64_t lookup(const struct scope *s, const char *name) {
    for (; s; s = s->outer)
        if (strcmp(s->name, name) == 0) return s->value;
    return 0;
}

static uint64_t eval(const struct expr *e, const struct scope *s) {
    switch (e->kind) {
    case NUM: return e->value;
    case VAR: return lookup(s, e->name);
    case ADD: return eval(e->left, s) + eval(e->right, s);
    case MUL: return eval(e->left, s) * eval(e->right, s);
    case LET: {
        struct scope in = {e->name, eval(e->left, s), s};
        return eval(e->right, &in);
    }
    default: {
        uint64_t acc = 0;
        for (uint64_t i = eval(e->left, s); i > 0; i--) {
            struct scope in = {e->name, i - 1, s};
            acc += eval(e->right, &in);
        }
        return acc;
    }
    }
}

static const struct expr *made(struct expr e) {
    struct expr *p = malloc(sizeof *p);
    *p = e;
    return p;
}
static const struct expr *num(uint64_t n) { return made((struct expr){NUM, n, NULL, NULL, NULL}); }
static const struct expr *var(const char *x) { return made((struct expr){VAR, 0, x, NULL, NULL}); }
static const struct expr *node(enum kind k, const char *x, const struct expr *l, const struct expr *r) {
    return made((struct expr){k, 0, x, l, r});
}

static void release(const struct expr *e) {
    if (!e) return;
    release(e->left);
    release(e->right);
    free((void *)e);
}

static void run(void) {
    const struct expr *e =
        node(SUM, "i", num(read_size()),
             node(LET, "square", node(MUL, NULL, var("i"), var("i")),
                  node(SUM, "j", num(4), node(ADD, NULL, node(MUL, NULL, var("square"), var("j")), var("i")))));
    printf("%" PRIu64 "\n", eval(e, NULL));
    release(e);
}
