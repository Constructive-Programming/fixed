/* folders.fixed: r times, the space of a tree of folders and files, without what lies in a folder of one name. The
 * entries of a folder are a linked list, as in Fixed, and the folders above are one on the stack. Names are compared with
 * strcmp; a Fixed text knows its length, which most comparisons here end at. */
#include "../bench.h"

struct tree {
    char *name;
    uint64_t size;
    bool folder;
    struct tree *entries, *next;
};

struct trail {
    const char *name;
    const struct trail *above;
};

static bool inside(const struct trail *t, const char *name) {
    for (; t; t = t->above)
        if (strcmp(t->name, name) == 0) return true;
    return false;
}

static uint64_t taken(const struct tree *t, const struct trail *trail, const char *skip) {
    if (!t->folder) return inside(trail, skip) ? 0 : t->size;
    struct trail here = {t->name, trail};
    uint64_t acc = 0;
    for (const struct tree *e = t->entries; e; e = e->next) acc += taken(e, &here, skip);
    return acc + 4;
}

static struct tree *entry(const char *name, uint64_t size, struct tree *next) {
    struct tree *t = malloc(sizeof *t);
    *t = (struct tree){malloc(strlen(name) + 1), size, false, NULL, next};
    strcpy(t->name, name);
    return t;
}

static struct tree *folder(const char *name, uint64_t levels, struct tree *next) {
    struct tree *t = entry(name, 3, next);
    if (levels == 0) return t;
    char build[32];
    snprintf(build, sizeof build, "build-%" PRIu64, levels);
    t->folder = true;
    t->entries = folder(build, levels - 1, entry("notes", levels, NULL));
    t->entries = folder("src", levels - 1, folder("test", levels - 1, t->entries));
    return t;
}

static void release(struct tree *t) {
    while (t) {
        struct tree *next = t->next;
        release(t->entries);
        free(t->name);
        free(t);
        t = next;
    }
}

static void run(void) {
    struct tree *t = folder("home", read_size(), NULL);
    uint64_t r = read_size(), acc = 0;
    for (; r > 0; r--) {
        char skip[32];
        snprintf(skip, sizeof skip, "build-%" PRIu64, r % 5);
        acc += taken(t, NULL, skip);
    }
    release(t);
    printf("%" PRIu64 "\n", acc);
}
