/* Continuation runtime: the current handlers, yield-bubbling state and the local LIFO continuation
   frame area, shared by runtime/fixed_rt.c and runtime/fixed_rt_gpu.cpp.

   C11 and C++ alike. The runtime that includes it defines before it: fx_header, fx_area, fx_alloc,
   fx_dup, fx_drop, slot_at, fx_die, fx_frame_alloc, fx_frame_reset, fx_frame_a/b, and DEVICE (the
   storage of a global that changes: thread-local on the host, a device variable on the GPU). It also
   includes fixed_rt_shared.h first, for fx_slot_fit. The device includes this file inside `extern "C"`,
   which makes its fx_ functions its exports. */

#ifndef FIXED_RT_CONTINUATION_H
#define FIXED_RT_CONTINUATION_H
#ifndef DEVICE
#define DEVICE LANE
#endif

/* ---- the current handlers (spec/effects.md Rule E7.8 and Rule CM5.5) ----

   A persistent linked list of standard 6-slot cells. The current handlers are `evidence_now`; each cell holds
   effect (slot 0), op (slot 1), clause (slot 2, counted), next (slot 3, counted: the head it replaced), rest
   (slot 4, counted: the handlers of the row variable beside the effect) and seq (slot 5: its creation order).
   Since the cells themselves are shared by snapshots, a snapshot is just a counted reference to the head: no copy,
   no BFS, no reallocation, and restoring any snapshot any number of times is exact. */
#define FX_EV_REFS ((1u << 2) | (1u << 3) | (1u << 4))
static DEVICE fx_header *evidence_now;
static DEVICE int64_t evidence_seq;

static inline int64_t ev_slot_of(const void *p) { return (int64_t)(intptr_t)p; }
static inline int64_t *ev_slots(fx_header *h) { return (int64_t *)(h + 1); }
static inline int64_t ev_at(fx_header *h, int32_t i) { return ev_slots(h)[i]; }

fx_header *fx_ev_now(void) {
    fx_dup(evidence_now);
    return evidence_now;
}

/* Enter a call with `rest` as the current handlers, borrowing `rest`: the old head passes to the caller, owned. */
fx_header *fx_ev_enter(fx_header *rest) {
    fx_header *old = evidence_now;
    evidence_now = rest;
    fx_dup(evidence_now);
    return old;
}

/* Add one operation's clause, taking `clause` and borrowing `rest`: the new cell owns the old head as its next. */
void fx_ev_put(int64_t effect, int64_t op, fx_header *clause, fx_header *rest) {
    fx_header *cell = (fx_header *)fx_alloc(0, FX_EV_REFS, 6 * 8);
    int64_t *p = ev_slots(cell);
    p[0] = effect;
    p[1] = op;
    p[2] = ev_slot_of(clause);
    p[3] = ev_slot_of(evidence_now);
    fx_dup(rest);
    p[4] = ev_slot_of(rest);
    p[5] = ++evidence_seq;
    evidence_now = cell;
}

/* Leave a call with the handlers `saved`, owned: the handlers now are dropped and `saved` becomes current. */
void fx_ev_leave(fx_header *saved) {
    fx_header *old = evidence_now;
    evidence_now = saved;
    fx_drop(old);
}

static fx_header *evidence_of(int64_t effect, int64_t op) {
    for (fx_header *e = evidence_now; e; e = slot_at(e, 3)) {
        int64_t *p = ev_slots(e);
        bool tagged = (uint64_t)p[0] >> 32 && (uint64_t)effect >> 32;
        if (p[1] == op && (tagged ? p[0] == effect : (p[0] & 0xffffffff) == (effect & 0xffffffff))) return e;
    }
    fx_die("internal error: a function value performs an effect that no handler around its call handles", 103);
    return 0;
}

/* The clause of the innermost handler of `effect.op`, owned. */
fx_header *fx_ev_get(int64_t effect, int64_t op) {
    fx_header *clause = slot_at(evidence_of(effect, op), 2);
    fx_dup(clause);
    return clause;
}

/* The handlers `known` stands for, less those of the call that gave the one of this operation. Both are borrowed;
   the older head (smaller `seq`, 0 oldest) is returned as an owned reference. */
fx_header *fx_ev_rest(fx_header *known, int64_t effect, int64_t op) {
    fx_header *rest = slot_at(evidence_of(effect, op), 4);
    int64_t rs = rest ? ev_at(rest, 5) : 0;
    int64_t ks = known ? ev_at(known, 5) : 0;
    fx_header *chosen = rs < ks ? rest : known;
    fx_dup(chosen);
    return chosen;
}

/* A snapshot of the handlers now, owned: the head itself, counted. */
fx_header *fx_ev_snapshot(void) {
    fx_dup(evidence_now);
    return evidence_now;
}

/* Restore snapshot `snap`, borrowing it, as `fx_ev_enter`: return the old handlers, owned. */
fx_header *fx_ev_restore(fx_header *snap) { return fx_ev_enter(snap); }

/* ---- yield-bubbling state (spec/effects.md, formal/Fixed/Continuation.lean) ----

   One thread-local (or one work item's) yield at a time. A frame being unwound takes the continuation cell chain,
   wraps it in its own cell (allocating while `yielding` is true, which `fx_alloc` allows), and puts the new head
   back. The matching handler takes the clause or operation once the chain is gone, which clears the yield.
   A direct operation start (`fx_yield_start_op`) records a 0- or 1-argument operation's index and argument as two
   scalars, with no heap allocation and no runner closure. */
static DEVICE int64_t prompt_seq;
static DEVICE bool yielding;
static DEVICE int64_t yield_prompt;
static DEVICE fx_header *yield_k;
static DEVICE fx_header *yield_clause;
static DEVICE int64_t yield_op;
static DEVICE int64_t yield_arg;

int64_t fx_prompt_next(void) { return ++prompt_seq; }

static inline void fx_yield_clear(void) {
    fx_header *k = yield_k;
    fx_header *c = yield_clause;
    yielding = false;
    yield_prompt = 0;
    yield_k = 0;
    yield_clause = 0;
    yield_op = 0;
    yield_arg = 0;
    fx_drop(k);
    fx_drop(c);
}

void fx_yield_start(int64_t prompt, fx_header *clause) {
#ifdef FX_CHECK_FREE
    if (failure) fx_die("internal error: a yield was started while a failure is pending", 103);
    if (yielding) fx_die("internal error: a yield is already underway", 103);
    if (prompt == 0) fx_die("internal error: a yield prompt is zero", 103);
    if (!clause) fx_die("internal error: a yield clause is null", 103);
    if (yield_k || yield_clause) fx_die("internal error: a yield's previous state was not cleared", 103);
#endif
    yielding = true;
    yield_prompt = prompt;
    yield_clause = clause;
    yield_op = -1;
    yield_arg = 0;
    yield_k = 0;
}

/* Start a yield for operation `op` with argument `arg`, taken directly by the handler: no clause closure. */
void fx_yield_start_op(int64_t prompt, int64_t op, int64_t arg) {
#ifdef FX_CHECK_FREE
    if (failure) fx_die("internal error: a yield was started while a failure is pending", 103);
    if (yielding) fx_die("internal error: a yield is already underway", 103);
    if (prompt == 0) fx_die("internal error: a yield prompt is zero", 103);
    if (yield_k || yield_clause) fx_die("internal error: a yield's previous state was not cleared", 103);
#endif
    yielding = true;
    yield_prompt = prompt;
    yield_clause = 0;
    yield_op = op;
    yield_arg = arg;
    yield_k = 0;
}

bool fx_yielding(void) { return yielding; }

fx_header *fx_yield_take(void) {
#ifdef FX_CHECK_FREE
    if (!yielding) fx_die("internal error: a yield continuation was taken while not yielding", 103);
    if (failure) fx_die("internal error: a yield continuation was taken while a failure is pending", 103);
#endif
    fx_header *k = yield_k;
    yield_k = 0;
    return k;
}

void fx_yield_put(fx_header *frame) {
#ifdef FX_CHECK_FREE
    if (!yielding) fx_die("internal error: a yield continuation was put while not yielding", 103);
    if (yield_k) fx_die("internal error: a yield continuation was put twice", 103);
    if (!frame) fx_die("internal error: a yield continuation frame is null", 103);
#endif
    yield_k = frame;
}

bool fx_yield_catch(int64_t prompt) { return yielding && yield_prompt == prompt; }

fx_header *fx_yield_clause(void) {
#ifdef FX_CHECK_FREE
    if (!yielding) fx_die("internal error: a yield clause was taken while not yielding", 103);
    if (yield_k) fx_die("internal error: a yield clause was taken while continuation cells remain", 103);
    if (!yield_clause) fx_die("internal error: a yield clause is null", 103);
#endif
    fx_header *clause = yield_clause;
    yield_clause = 0;
    yield_prompt = 0;
    yielding = false;
    return clause;
}

/* The operation index of a direct yield. */
int64_t fx_yield_op(void) {
#ifdef FX_CHECK_FREE
    if (!yielding) fx_die("internal error: a yield operation was taken while not yielding", 103);
#endif
    return yield_op;
}

/* The argument of a direct yield; clears the yield, as `fx_yield_clause` does. */
int64_t fx_yield_arg(void) {
#ifdef FX_CHECK_FREE
    if (!yielding) fx_die("internal error: a yield argument was taken while not yielding", 103);
    if (yield_k) fx_die("internal error: a yield argument was taken while continuation cells remain", 103);
#endif
    int64_t arg = yield_arg;
    yield_arg = 0;
    yield_op = 0;
    yield_prompt = 0;
    yielding = false;
    return arg;
}

/* ---- the local LIFO continuation frame area ----

   A capturing handler that stays local (HandlerKind.CapturingLocal), whose continuation frames hold only scalars
   besides their inner splice and are never resumed across another prompt, allocates its frames in this bump area.
   The handler and every resume remember its mark and reset it on exit: no frame cell is ever counted or freed, and
   the reset owes no reference count (Rule MM4.2). FX_CHECK_FRAME poisons and verifies each reset, and
   `on_frame_stack` includes the area so a clone of one is refused. */


char *fx_kframe_mark(void) { return fx_kframe.top; }

void *fx_kframe_alloc(uint32_t tag, uint32_t refs, int64_t payload) {
    return fx_frame_alloc(&fx_kframe, tag, refs, payload);
}

void fx_kframe_reset(char *mark) { fx_frame_reset(&fx_kframe, mark); }

#endif
