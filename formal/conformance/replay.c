/* Repeats the runs Conformance.lean prints against the C runtime, and compares every cell the model
   has after each call: its count, its reference map, and what each marked slot holds. Built as part
   of the runtime's own file, so that it sees the counters. `run.sh` builds and runs it.

   REPLAY_GPU: the device runtime, compiled for the host as C++. It has no counters, so a cell it
   keeps too long shows only in the counts of the others. */
#ifdef REPLAY_GPU
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#endif
#include RUNTIME
#ifdef REPLAY_GPU
static int64_t slot_of(const void *p) { return (int64_t)p; }
#endif

enum { MAX = 4096, SCALAR = 0x5ca1a7 };
static fx_header *at[MAX]; /* the model's address to the cell */
static int64_t next_cell, run, call_no;
static fx_header *statics[MAX]; /* no runtime call frees one: the replay does */
static int64_t statics_len;
/* Per scope, the program's own (0) first: the frame area of its cells, and its mark there. */
static fx_area *area[MAX] = {&fx_frame_a};
static char *mark[MAX];
static int64_t scope;

static int64_t num(void) {
    int64_t v;
    if (scanf("%" SCNd64, &v) != 1) {
        fputs("replay: the input ends early\n", stderr);
        exit(1);
    }
    return v;
}

static void check(bool ok, const char *what, int64_t cell) {
    if (ok) return;
    fprintf(stderr, "replay: program %" PRId64 ", call %" PRId64 ", cell %" PRId64 ": %s\n", run, call_no, cell, what);
    exit(1);
}

/* The slots of a new cell: the reference map, and the values to store. */
static uint32_t read_slots(int64_t n, int64_t *v) {
    uint32_t refs = 0;
    for (int64_t i = 0; i < n; i++) {
        int64_t s = num();
        v[i] = s == 0 ? SCALAR : s == 1 ? slot_of(fx_hole()) : slot_of(at[s - 2]);
        if (s) refs |= 1u << i;
    }
    return refs;
}

static void compare(void) {
    int64_t counted = 0, immortal = 0;
    for (int64_t k = num(); k > 0; k--) {
        int64_t p = num(), count = num(), n = num();
        fx_header *h = at[p];
        check(h->rc == count, "another count", p);
        counted += count > 0;
        immortal += count < 0;
        uint32_t refs = 0;
        for (int64_t i = 0; i < n; i++) {
            int64_t s = num();
            if (!s) continue;
            refs |= 1u << i;
            int64_t want = s == 1 ? slot_of(fx_hole()) : slot_of(at[s - 2]);
            check(((int64_t *)(h + 1))[i] == want, "another field", p);
        }
        check(h->refs == refs, "another reference map", p);
    }
#ifndef REPLAY_GPU
    check((int64_t)(n_alloc - n_free) == counted, "another number of live cells", -1);
#ifdef FX_CHECK_FRAME
    check((int64_t)(n_frame_alloc - n_frame_free) == immortal - statics_len, "another number of live frame cells", -1);
#else
    (void)immortal;
#endif
#endif
}

static void heap_call(int64_t op) {
    int64_t v[32];
    if (op <= 2 || op == 14) {
        fx_area *to = area[op == 14 ? num() : scope];
        int64_t n = num();
        uint32_t refs = read_slots(n, v);
        fx_header *h;
        if (op == 0) h = (fx_header *)fx_alloc(1, refs, 8 * n);
        else if (op != 1) h = (fx_header *)fx_frame_alloc(to, 1, refs, 8 * n);
        else {
            h = (fx_header *)calloc(1, sizeof *h + 8 * (size_t)n);
            h->rc = -1;
            h->refs = refs;
            statics[statics_len++] = h;
        }
        memcpy(h + 1, v, 8 * (size_t)n);
        check(next_cell < MAX, "too many cells for the replay", next_cell);
        at[next_cell++] = h;
        return;
    }
    if (op == 11) { /* the scope its result goes to, plus 1; 0 for the heap */
        int64_t d = num();
        fx_area *own = fx_frame_own(d ? area[d - 1] : NULL);
        area[++scope] = own;
        mark[scope] = own->top;
        return;
    }
    if (op == 12) {
        fx_frame_reset(area[scope], mark[scope]);
        scope--;
        return;
    }
    fx_header *h = at[num()];
    if (op == 3) fx_dup(h);
    else if (op == 4) fx_dup(slot_at(h, (uint32_t)num()));
    else if (op == 5) fx_drop(h);
    else if (op == 6) fx_drop_moved(h, (uint32_t)num());
    else if (op == 7) {
        uint32_t moved = (uint32_t)num();
        void *token = moved ? fx_reuse_moved(h, moved) : fx_reuse(h);
        check(token == (num() ? h : NULL), "another reuse token", -1);
    } else if (op == 8) {
        uint32_t moved = (uint32_t)num();
        check((moved ? fx_reuse_excl_moved(h, moved) : fx_reuse_excl(h)) == h, "another reuse token", -1);
    } else if (op == 9) {
        int64_t n = num();
        uint32_t refs = read_slots(n, v);
        check(fx_alloc_at(h, 2, refs, 8 * n) == h, "the token was not used", -1);
        memcpy(h + 1, v, 8 * (size_t)n);
    } else if (op == 10) {
        int64_t i = num();
        fx_fill((int64_t *)(h + 1) + i, at[num()]);
    } else check(false, "unknown call", op);
}

/* The outcome of a run of failures: the primary, then the suppressed in order, which a receiving
   clause takes last first. */
static void outcome(void) {
    int64_t n = num(), want[MAX];
    for (int64_t i = 0; i < n; i++) want[i] = num();
    check(fx_abort_catch(7, 0) == (n > 0), "another outcome", -1);
    if (!n) return;
    check((int64_t)(intptr_t)fx_abort_payload() == want[0], "another primary failure", -1);
    check(fx_abort_suppressed_count() == n - 1, "another number of suppressed failures", -1);
    for (int64_t i = 1; i < n; i++)
        check((int64_t)(intptr_t)fx_abort_suppressed_payload(i - 1) == want[i], "another suppressed failure", -1);
    int64_t base = fx_abort_obligations();
    while (fx_obligation_more(base))
        check((int64_t)(intptr_t)fx_obligation_take() == want[--n], "suppressed failures released in another order", -1);
    fx_abort_caught_end(0);
}

#ifdef REPLAY_GPU
extern "C"
#endif
int8_t fx_u_main(void) {
    int64_t op, calls = 0;
    char *bottom = fx_frame_a.top;
    for (; scanf("%" SCNd64, &op) == 1; calls++, call_no++) {
        if (op == 13) {
            fx_frame_reset(&fx_frame_a, bottom);
            while (statics_len) free(statics[--statics_len]);
        }
        if (op == 13 || op == 23) {
            if (op == 23) outcome();
            next_cell = 0;
            call_no = -1;
            run++;
        } else if (op == 20) fx_abort(7, (void *)(intptr_t)num(), NULL);
        else if (op == 21) fx_abort_suspend();
        else if (op == 22) fx_abort_resume();
        else {
            heap_call(op);
            compare();
        }
    }
    check(run > 0, "no input", -1);
    printf("%" PRId64 " programs, %" PRId64 " calls: the runtime agrees with the model\n", run, calls);
    return 0;
}

#ifdef REPLAY_GPU
int main(void) {
    frame_next(&fx_frame_a, 0);
    frame_next(&fx_frame_b, 0);
    return fx_u_main();
}
#endif
