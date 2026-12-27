/* Computes the size of each type Layouts.lean prints with the C runtime's own functions, and compares: the size of data
   from the witnesses of its fields, and in data with a tag word the word of each field. Built as part of the runtime's
   own file, for its static functions. `run.sh` builds and runs it. REPLAY_GPU: the device runtime, compiled for the
   host as C++. */
#ifdef REPLAY_GPU
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#endif
#include RUNTIME

static int64_t line_no;
static const char *in;

static int64_t num(void) {
    char *end;
    int64_t v = strtoll(in, &end, 10);
    if (end == in) {
        fprintf(stderr, "layouts: line %" PRId64 " ends early\n", line_no);
        exit(1);
    }
    in = end;
    return v;
}

static void check(const char *what, int64_t want, int64_t got) {
    if (want == got) return;
    fprintf(stderr, "layouts: line %" PRId64 ": %s is %" PRId64 " here and %" PRId64 " in the model\n", line_no, what, got, want);
    exit(1);
}

enum { FIELDS = 1024 };
static int64_t places[FIELDS], placed;

static const fx_witness *type(void) {
    const fx_witness *leaf[] = {&fx_w_unit, &fx_w_bool, &fx_w_imm1, &fx_w_imm2, &fx_w_imm4, &fx_w_char, &fx_w_imm8, &fx_w_ref};
    int64_t code = num();
    if (code < 8) return leaf[code];
    fx_sum s = {0, 0, 0, {0, 0, 0, 0, 0, 0}, 0, 0, 1};
    fx_sum again = s;
    int64_t at[FIELDS], n_at = 0;
    for (int64_t variants = num(); variants > 0; variants--) {
        const fx_witness *fs[FIELDS];
        int64_t n = num();
        for (int64_t i = 0; i < n; i++) fs[i] = type();
        sum_variant(&s, fs, n);
        for (int64_t i = 0, o = 1; i < n && again.words <= MOST_WORDS; i++) {
            o = at[n_at++] = lay_field(&again, o, &fs[i]->size);
            o += fs[i]->size.count;
        }
    }
    memcpy(places, at, sizeof at);
    placed = n_at;
    fx_size size = sum_size(&s);
    const fx_witness *w = witness_of(&size);
    check("the witness of an equal size", (intptr_t)w, (intptr_t)witness_of(&size));
    return w;
}

#ifdef REPLAY_GPU
extern "C"
#endif
int8_t fx_u_main(void) {
    static char line[1 << 16];
    while (fgets(line, sizeof line, stdin)) {
        in = line;
        line_no++;
        placed = 0;
        const fx_size *s = &type()->size;
        check("the bytes of an immediate", num(), s->bytes);
        check("the number of words", num(), s->count);
        check("the map", num(), s->map);
        check("the byte with spare patterns", num(), s->at);
        check("the first of them", num(), s->first);
        check("their number", num(), s->free);
        int64_t i = 0;
        for (; *in && *in != '\n'; i++) check("the word of a field", num(), places[i]);
        if (i) check("the number of fields", placed, i);
    }
    printf("%" PRId64 " types\n", line_no);
    return 0;
}

#ifdef REPLAY_GPU
int main(void) { return fx_u_main(); }
#endif
