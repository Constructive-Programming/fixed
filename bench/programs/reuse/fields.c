/* fields.fixed: n lines, each built, split into a linked list of copies of its fields, and the list read twice. C could
 * point into the line instead; a Fixed string is a copy. */
#include "../bench.h"

struct field {
    char *text;
    struct field *next;
};

static struct field *split(const char *line) {
    struct field *fields = NULL, **end = &fields;
    for (;;) {
        size_t size = strcspn(line, ",");
        struct field *f = malloc(sizeof *f);
        *f = (struct field){malloc(size + 1), NULL};
        memcpy(f->text, line, size);
        f->text[size] = '\0';
        *end = f;
        end = &f->next;
        if (line[size] == '\0') return fields;
        line += size + 1;
    }
}

static uint64_t score(const char *line) {
    struct field *fields = split(line);
    bool missing = false;
    uint64_t n = 0;
    for (struct field *f = fields; f; f = f->next) missing = missing || strcmp(f->text, "404") == 0;
    if (missing)
        for (struct field *f = fields; f; f = f->next) n += f->text[0] != '\0';
    while (fields) {
        struct field *next = fields->next;
        free(fields->text);
        free(fields);
        fields = next;
    }
    return missing ? n : 1;
}

static void run(void) {
    uint64_t acc = 0;
    for (uint64_t i = read_size(); i > 0; i--) {
        char line[64];
        snprintf(line, sizeof line, "%" PRIu64 ",GET,/item/%" PRIu64 ",%s,", i % 9, i, i % 7 == 0 ? "404" : "200");
        acc += score(line);
    }
    printf("%" PRIu64 "\n", acc);
}
