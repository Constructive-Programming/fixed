# Frame and heap memory safety

> [Formal models](README.md) · [normative specification guide](../docs/specification.md) · [documentation guide](../docs/README.md).

The first memory milestone is checked in Lean: **closing an innermost frame
leaves all surviving roots and object fields pointing only to live storage**.
This formalizes the nested-frame part of `spec/memory_management.md` MM4.1 and
normal scope exit in MM5.1.

The second milestone adds **heap ownership tickets, scoped borrows, and exact
release of frame drop obligations**, following MM4.2, PR3.2–PR3.4, PR5.5, and
PR8.2. A combined machine checks both protocols with synchronized scope exit.
The third milestone adds **immutable heap fields, recursive drops, and concrete
reference-count headers**, with a proved refinement from concrete execution to
the owned-field graph. These are safety and refinement proofs, not verification
of the runtime or memory-analysis pass.

A fourth, `Fixed/Memory/Runtime/`, models **the heap as the C runtime implements it**:
moved fields, static and frame cells, holes, reuse in place, drops on the way out of an
abort, and failures during cleanup. Its runs are repeated against the runtime. See
[README.md](README.md#the-runtime-heap-and-its-replay); it is the model to extend when a
decision about memory changes.

Run `cd formal && lake build`. The default build checks the model, proofs,
regression examples, and axiom dependencies.

## What the models do not cover in the compiler as built

Checked on 2026-12-22 against the Lean sources, `spec/memory_management.md` and the
backend. The theorems below are about the Lean machines. Read none of them as a
statement about the compiler's memory management except where this section says the
machine still describes it.

**Still a description of the design.** Core soundness for the small calculus
(`Core.lean`, `Checker.lean`); the quantity algebra (`Quantity.lean`); capture
scaling of Rule Q5.7 and erasure of pure arguments of Rule Q6.1.3, each on that
calculus (`Resource/Lowering.lean`, `Resource/Erasure.lean`); frame lifetimes,
containment (Rule MM4.1) and reset (`Frames.lean`); abstract ownership tickets,
drop lists (Rule MM4.2) and scoped borrow lifetimes (`Heap/`).

**A description of the runtime, tested against it.** `Runtime/`: heap, static and frame
cells, holes, reuse, drops, the pending failure.

**Assumed by the older graph and resource machines, false in the compiler.** `Runtime/`
drops the first three assumptions; the resource machine is built on `Graph/Rc.lean` and
keeps them.

- *Every count equals the number of owning references.* A static or frame cell holds the
  immortal sentinel instead (Rule PR3.1), and a cell reused in place still holds its old
  field, already released, until the fill (Rule MM7.1).
- *A constructor counts its children.* `Graph/Rc.lean` increments each child and keeps
  the caller's root. The compiler moves the reference in: no count changes.
- *Every field points to an older, complete, live cell.* Derived builders allocate a
  tree's node, or a list's cell, before its children (Rule MM7.1).
- *Every value is a cell.* The resource machine keeps `unit` and `bool` inline but puts
  every closure in an RC heap cell, and its frames are slot lists, not cells. The
  compiler places a closure whose environment does not escape on a frame (Rule PR5.6),
  and has immediates, also of parameterised types, decided by witnesses (Rule MM3.3);
  values only read are never built, also where their layout is decided by witnesses
  (Rule MM3.4); and, the other way, a `clone` is always a heap cell even where only read
  (Rule MM5.5.a).

**Decided or specified, not built, and so in no model of the compiler as built.** Frame
cells that hold heap references, borrowed or on a drop list
(Rule MM4.2; `Heap/` proves drop lists for tickets); counted regions (Rule MM5.4).

**Modelled and built, with a gap.** Values of several words (`spec/compilation_model.md` Rules CM3.8 and CM3.9):
`Fixed/Layout.lean` has the sizes (compared with the compiler and the runtimes by
`conformance/run.sh`), `Runtime/Flat.lean` the counts and the cells that hold such values. The machine of
`Runtime/` does not run them: its values are single words. `Fixed/Address.lean` proves a call that passes a value by the
address of its words equal to one that passes the value, without a heap and so without counts.

**Modelled and built.** Frame cells with holes (Rule MM7.1, `Runtime/`), and results built in
a caller's scope: `Machine.lean`
gives an activation its destinations and `Stacks.lean` proves where the cells may lie: with
one destination a function, two stacks that swap roles, stated for `k` destinations and
`k + 1` stacks. The C runtime has the two stacks, and the replay covers them. Fibers, a handler that resumes, and an abort that leaves
several activations at once are not in that proof.

**Lanes that only borrow** (Rules MM17.1 and MM17.2, `Runtime/Lanes.lean`; built in `backend/Lanes.scala`
and `backend/Forks.scala`). In that model a lane's return frees the frame cells of that lane; that they lie
on two stacks of its own is joined to `Stacks.lean` by `Runtime/Splice.lean` for what it leaves, the cells of its
result in an area of its own: linked into the parent's area, they are freed by the parent's reset, a mark from
before the fork stays good, and no chunk is lost or freed twice. A function of the runtime may borrow an argument in
place of taking it over (Rule PR8.2.b, `runtime_lend`), and a lane may then call it on a value it shares
(`Fork.runtime_ok`). How the runtime hands work to threads (`fx_lanes`,
`fx_fork`), and how threads share freed memory (Rule MM17.2.a), is not modelled; ThreadSanitizer checks it on test programs.
The release of an array's elements in lanes (Rule PR7.3.b) is, in `Runtime/Ends.lean`. Counts that a lane logs for the
parent (Rule MM17.3) are neither modelled nor built.

**A sequential walk that borrows its tree** (Rule PR8.2.c, `Runtime/Borrow.lean`, `Framed.lean` and `Spare.lean`; built in
`Consume.onFrames`). The model has one tree parameter, scalar results and
arguments, and calls of the function to itself. It leaves out:

- that `Rc.scala` places counts whose run is not refused (`same_end` assumes it; `check_ran` proves it for one function);
- where the arguments of a call come from. `Framed.lean` proves that `Frames.framed` is right (`framed_lands`) if the
  origins it is given are (`Facts.origins`), if a cell placed in a function's own area is there when it is passed on
  (`Frames.place`), and if every call that is not direct goes to a function it knows to be open. A mistake there costs
  time or memory, not safety: only `frame_free` and what follows from it ask where the value lies. Calls made in a lane
  of a `par` are not in `Runs`. All of this is tested where a test program runs: a checked build stops when a parameter in
  `Frames.framed` gets a cell of the heap or of a frame already reset (`fx_framed`);
- some of what demand inference is given. `Spare.lean` proves `spare` of `Consume.apply` right (`spare_reads`) for a table
  that one more round does not change. What a runtime function does with each argument (`RuntimeCalls`), which argument has
  no other reference (`Demands.exclusive`) and which cell a constructor reuses (`Demands.reuse`) are inputs there. That the
  rounds end is not proved. The result of a call or a branch is not followed: a `ret` counts as keeping it;
- the versions: the needs are inferred before `Versions` and `Kept` copy functions, and `Consume` uses them for each copy
  (`Fn.instance`). That a copy does no more with a parameter than its original is not proved but checked, on every program
  of the corpora and of the backend suites (`CopyNeeds.scala`, `README.md`, "Counted code"): the needs are inferred
  again from the code built;
- that the Scala code is what `Framed.lean` and `Spare.lean` define: compared by reading. `added_right` also takes the
  parameters to have the same numbers before and after the unused ones are erased, which `Consume.apply` translates;
- the caller's side: that it keeps the value, or its frame, until the call is over, also where the call was a tail call;
- the native stack, and time. That borrowing pays on a frame is measured, not proved.

**A result that is borrowed** (`Runtime/Results.lean`; `spec/memory_management.md` Rule PR8.5). The model is code
without its counts: that `Rc.scala` places them so is not in it, but checked on the code of each test program
(`Counting/Check.lean`). That a fork frees no result that is lent where another side fails is tested, not proved. A cell that a function
owns is there while the call runs; when it ends is not modelled, only that its reference is no borrowed result. A flat
value of several words, of which some are references, is no single result there. For lanes, `lane_same` is about one
call, and `Reduce.lean` about the value of a loop that is cut; the two are not joined.

**A frame cell that borrows a counted reference** (Rule MM4.2, case 1; `Runtime/Lent.lean`). A counted field that a frame
cell owns is not legal in `Runtime/`. One that it borrows is a word there, with the address in a table beside the heap,
and no legal call looks at it. The C code's `fx_drop_moved` counts nothing for the fields of a frame cell, so owning code
would take a reference that nobody made (`Borrow.lean`, "A frame cell with a heap field"): such a cell is only lent. The
model leaves out which owner the compiler picks and when it drops it, and it assumes that no step fills a hole that the
callers can reach. A call may be given a caller's cell to fill: then that cell counts as the callee's, and the loan needs
another owner. `Counting/Check.lean` refuses a loan of a cell with an open hole and of what such a cell reaches, on the
code of each test program. That this meets the assumption is argued, not proved.

**Checked, not proved.** Which `dup`, `drop` and reuse the compiler emits
(`backend/Rc.scala`): `Runtime/` states what a legal sequence is, and `Counting/` checks
the counted code of the test programs against those rules, holes, frame cells,
destinations and exclusive versions included. Neither the checker nor `Rc.scala` is proved; random programs run on the model
of `Runtime/` test the checker
([README](README.md#counted-code)).

**Not modelled at all.** The free of an exclusively owned heap cell without reading its
count (Rules MM3.2, PR3.5); the uncounted address of a hole (`Rhs.Hole`); value
witnesses (Rule MM7.3) and the `kind` test before a `dup` or `drop` in generic code
(Rule MM7.4, `spec/compilation_model.md` Rule CM4.1); accessors of instances whose
layout witnesses decide (Rule CM3.7); borrows inside loops and into fields; copies of a
loop for its known step (§10.6); calls through capability tables; ownership clones and
exclusive versions (Rule PR6.3.a, `spec/quantities.md` Rule Q9.3); fusion; handlers
that resume (§14).

**Frame reservation is not a hole.** `Frames.lean` lets a field point to a cell
that is reserved but not yet initialised, and `init` writes the whole cell once.
This resembles a hole and is not one: a hole is one field of a cell, filled after the
others, and the frame machine has neither counts nor an abort path. Holes, of heap
cells and of frame cells (Rule MM7.1, "Frames"), are in `Runtime/`.

## Machine and checker

`Fixed/Memory/Frames.lean` defines a store indexed by logical addresses, nested
frame depths, a fresh-address counter, and scoped roots. Smaller depths outlive
larger depths. Frame 0 is the base scope and cannot be closed by an operation;
it does not represent Fixed's `Static` class. The initial state has no cells or
roots. Allocations use monotonically increasing identities, even across resets.
A new dynamic frame may reuse a depth but cannot revive a reclaimed address.

The five operations are:

- `enter`: open an inner frame.
- `reserve frame`: reserve a fresh address in any active frame. Choosing an outer
  frame models the placement aspect of a caller-supplied destination. The address
  is the state's old `next` counter.
- `init address fields`: initialize a reserved cell exactly once. Every target
  must already exist in the same frame or an outer frame. Completed fields are
  immutable. Reserving before initialization permits an older cell to point to
  a younger cell in the same frame, as MM4.1 requires.
- `root frame address`: register a pointer held by that scope. The target must
  exist and outlive its holder. This models the lifetime obligation of a local,
  returned reference, or externally held closure. Captures stored in an object
  use the ordinary field rule.
- `leave`: remove all cells and roots of the current inner frame and return to
  its parent. Heap references are absent from this isolated frame store;
  `Combined` pairs this operation with heap cleanup.

`Step` specifies permitted transitions through local premises. `execute` checks
those premises and returns a successor or `none`; `run` checks a finite list and
fails at the first rejection. Neither checks the global invariant by scanning
all allocated cells. `Valid` separately states freshness, live placement, and
containment for every object field and root.

## Guarantees

- `execute_iff`: the executable checker accepts exactly the transitions in `Step`.
- `accepted_preserves` and `run_preserves`: accepted operations preserve `Valid`.
- `reset_lookup_iff`: a cell survives reset exactly when it belongs to an outer
  frame, and its complete record is unchanged. `reset_removes` proves reclamation
  of current-frame cells.
- `reset_no_dangling`: every address reachable from a surviving root still
  designates the same live outer-frame cell.
- `accepted_no_dangling`: every successfully checked sequence from the initial
  state has no dangling root-reachable pointer. The stronger `Valid.edges`
  invariant also covers fields in objects not reachable from roots.
- `run_absent_stays_absent`: an absent address below the fresh counter stays
  absent through all subsequently accepted operations. Frame-depth reuse cannot
  turn a stale logical pointer into a pointer to a different allocation.

`Fixed/Memory/Examples.lean` checks accepted same-frame and outer-frame references,
destination placement, exact reset results, and rejection of escaping roots,
escaping fields, fabricated pointers, inactive frames, repeated initialization,
base-frame reset, and stale-address use after reopening a frame.

## Heap ownership and borrows

`Fixed/Memory/Heap/Model.lean` adds a separate machine with independently stored
heap liveness, monotonically fresh object addresses and ownership tickets, and
a list of active scoped borrows. Each ticket maps to an owner record containing
one object address and the frame responsible for releasing that obligation.
Several tickets can own the same object. A frame's drop list is the finite
projection of tickets whose owner record names that frame; it is not a second
mutable list that could fall out of sync with the ledger.

The heap operations are:

- `alloc frame`: create a fresh opaque object and one fresh ownership ticket.
  Their identities are the old `nextAddr` and `nextTicket` counters.
- `dup ticket frame`: create another ticket owning the same object, registered
  to the specified active frame. It does not copy the object.
- `move ticket frame`: change the responsible frame, preserving ticket identity,
  object address, and ownership count. Every active borrow tied to that ticket
  must still fit within its owner's lifetime.
- `borrow ticket frame`: register a borrow backed by that ticket. Its frame must
  be active and cannot outlive the owner. No ownership obligation is added.
- `drop ticket`: remove an existing, unborrowed ticket. Free its object exactly
  when no other ticket owns it.
- `enter` and `leave`: open a scope, or end its borrows, discharge its ownership
  obligations, and reclaim objects with no remaining owner. Base-scope exit is
  rejected, as in the frame machine.

Borrows last until their specified scope exits; there is no early-end operation
yet. Repeated borrows are allowed. A borrow is tied to a particular ticket, so
another alias keeping the object alive does not authorize dropping that ticket
or moving it to a scope shorter than the borrow. Moving ownership outward and
duplicating into an outer frame are supported ways to keep a heap result alive.
Ownership is independent of the 0/1/many quantity algebra.

As with frames, `Step` has local premises, and `execute_iff` proves the checker
accepts exactly those transitions. The separate `Valid` invariant requires
fresh/live tickets, live objects below the address counter, a live object
**iff** at least one ticket owns it, and a covering owner for every active borrow.
Collection queries the finite ledger to compute the final live heap. It is a
specification-level bulk operation, not a proposed runtime scanning algorithm.

## Heap guarantees and combined scope exit

- `Heap.accepted_preserves` and `Heap.run_preserves` establish invariant
  preservation for single operations and finite accepted sequences.
- `Heap.borrow_live` proves every registered borrow actually has a backing owner
  and a live target. `Heap.accepted_no_dangling` covers modeled owned and borrowed
  access from the empty state.
- `Heap.drop_live_iff` and `Heap.reset_live_iff` characterize exactly which objects
  survive cleanup. `Heap.last_owner_freed` proves reclamation at the last owner;
  other owners keep a shared object live.
- `Heap.reset_borrow_live` proves a surviving borrow keeps the same owner record
  and points to a live object after reset.
- `Heap.reset_exactly_once` proves the cleanup receipt list has no duplicates
  and contains exactly the tickets of the closing frame. `transfer_dropList`
  proves a moved ticket belongs to its new frame's drop list.
- `Heap.no_double_release` proves a released ticket cannot occur in any cleanup
  receipt list after a checked continuation. Both explicit drop and frame
  cleanup are instances of this collection theorem. Object identities also
  cannot revive (`run_heap_absent_stays_absent`).
- `Heap.addOwner_count`, `transfer_count`, `borrow_count`, and `drop_count` prove
  the expected effects on the number of owning tickets: +1 for allocation/dup,
  unchanged for move/borrow, and −1 for dropping an existing ticket.
  `collect_balance` proves per-object conservation: retained obligations plus
  released obligations equal the original count, including shared aliases.

`Fixed/Memory/Combined.lean` pairs the frame and heap machines and requires equal
scope depths. Its `enter` and `leave` act on both components. Individual component
commands may not change scope depth. `Combined.execute_iff` connects this checker
to the combined transition relation; `Combined.accepted_no_dangling` proves live
frame references, live heap accesses, and backing owners for all remaining
borrows in accepted mixed traces. Scope exit is atomic here: the final state
models ending local borrows and discharging heap obligations before reclaiming
frame storage. No intermediate runtime instruction ordering has been verified.

`Fixed/Memory/Heap/Examples.lean` checks 40 heap/combined cases: shared aliases,
last-owner reclamation, ownership returned to a caller or moved into a callee,
borrow lifetimes, repeated borrows, moved drop obligations, exact receipts, stale
tickets, invalid scopes, and paired frame/heap cleanup. These are kernel-checked
`by decide` examples, included in the default build alongside the theorem audit.

## Heap fields, recursive drops, and concrete headers

`Fixed/Memory/Graph/Model.lean` defines an independent immutable heap DAG. Every
root occurrence and every field occurrence owns one reference; duplicate fields
therefore have multiplicity. Construction requires rooted, already completed
children, and validity requires every edge to point to a lower live address.
`Release` and `Releases` specify last-owner recursive cleanup, while `releaseFuel`
is the executable left-to-right traversal.

`Fixed/Memory/Graph/Safety.lean` proves exact root-multiplicity accounting,
validity and subheap preservation, deterministic release, and `release_total`:
the `next` fuel bound suffices for every valid rooted DAG. `execute_drop_iff`
connects executable and declarative drops, and `accepted_no_dangling` covers
roots after accepted finite traces.

`Fixed/Memory/Graph/Rc.lean` gives each cell an independently stored natural-
number `count`. `Valid.headers` requires this count to equal the exact number of
incoming root and field references. Allocation increments each child once per
field occurrence, `dup` increments one root target, shared drop decrements one
count, and last-owner unlink transfers outgoing edges to temporary roots without
changing child counts. Execution compares only the local header with one; it
does not scan the heap to decide whether to free.

`Fixed/Memory/Graph/RcRefinement.lean` proves that concrete allocation,
duplication, and fueled recursive drop erase to the corresponding graph
operations while preserving concrete validity. `Rc.accepted_refines` extends
this to finite runs from the empty state. `Rc.accepted_release` connects a
concrete drop to declarative graph release, and `Rc.accepted_no_dangling` shows
that every remaining concrete root has a live cell. The graph and RC regression
modules check shared aliases, duplicate fields, branching and recursive cleanup,
exact counts, and stale-root rejection.

The RC model uses unbounded natural numbers and logical addresses. It does not
model finite-header overflow, tags, byte layout, alignment, allocation failure,
static negative counts, or exclusive-versus-shared specialization.

## Resource-aware core execution

`Fixed/Memory/Resource/` combines concrete RC cells with scoped frames, closure
code metadata, and core terms containing runtime values. `executeStep` implements
literal, sequence and closure allocation, left-to-right application, beta substitution,
conditional cleanup, reads without a bounds check, tests of two sizes, and
empty-elimination congruence. A sequence is one cell that owns no other. `runSteps` canonicalizes
each resulting frame and stops when the one-step checker returns `none`.

`executeStep_config` and `runSteps_config` preserve `ConfigValid`: exact frame
roots, live RC cells, closures and sequences that agree with their cells (`Known`), and coherent current-frame slots.
`executeStep_erasure` and `runSteps_erasure` connect accepted execution to the
core's `Step`/`Steps`; allocation stutters while the other rules mirror core
reduction. `ofCore_runSteps_config` and `ofCore_runSteps_erasure` specialize these
results to source terms from the empty state. `Lowering.lean` adds quantity-
annotated terms and contexts. Its checked `lower` erases annotations, invokes the
verified core type checker, and accepts only locally and externally bounded
usage. `lower_sound`, `lower_runSteps_config`, and `lower_runSteps_erasure` connect
that checker to typing, resource preservation, and core `Steps`. Quantity usage
is a static bound, not a claim about exact transient RC counts; this is not a
proof of the Scala quantity pass. Capture usage follows Q5.7: a returned closure
scales captured uses by its result quantity, while an immediately called closure
runs once. `Erasure.lean` separately implements Q6.1 for closed direct-call
terms. Pure zero-argument calls with closed bodies are removed by `eraseZero`;
`eraseZero_correct` proves quantity-zero reduction, and `eraseLower` checks
closedness and direct calls. Indirect applications and open-body redexes are
rejected rather than assigned de Bruijn-unsafe semantics. The erasure examples
show an unused closure argument allocated before erasure and no allocation after.
`Progress.lean` proves `executeStep_progress` for typed configurations and
`runChecked_good`, with `runChecked_ne_rejected` and `runChecked_ne_stuck` as
corollaries. This is progress, not merely preservation: a reachable well-typed
configuration is a value or can step. Fuel exhaustion remains a separate
`timeout`, distinct from resource rejection and source-level stuckness.
`Indexed.lean` carries this to programs with indexed types (README, "Types indexed by
sizes").
`Integration/CompilerExport.lean` holds `QTerm` fixtures meant for a compiler
export, with execution proofs; the export itself is deferred (README, "Compiler
export: deferred"), so no Scala output is compared with them. The erasure proof
requires closed core terms and closed runtime values, since runtime replacement
does not rename inside closure values. Fuel-bounded execution is not a
termination proof. The older `runSteps` helper remains fuel-bounded and
conflates normal completion with rejection; `checkedStep` and `runChecked` make
value, timeout, stuck, and rejected outcomes explicit.

## Boundaries and next extension

The frame, ticket, and owned-field graph machines remain separate from the core
term evaluator; the resource machine is the checked core connection described
above. Every externally held frame pointer must be represented by a scoped root for the
root-reachability theorem to cover it. There is no proof yet that compiler roots,
closure captures, destination arguments, or emitted operations satisfy this
representation. Manually constructed states need a `Valid` proof; only states
reached from `initial` inherit that guarantee automatically.

The frame and ticket stores remain disjoint, and the ticket machine's objects
remain opaque. The new graph/RC machine is independent rather than another field
on `Heap.State`; it is not composed with scoped borrows or synchronized frame
exit. Scoped heap owners and borrows represent external handles, including
obligations that a future lowering might attach to frame values. There is no
representation theorem connecting any of these machines to pointer slots in
frame objects, mixed aggregates, or closures. Heap-to-frame exclusion and mixed
frame/heap aggregates still need a composed model.

Ticket identities are specification-level capabilities in a global machine, not
source variable bindings or an ABI. Moving a ticket changes its responsible scope;
the model does not prove that a compiler invalidates the former source binding.
It checks lifetime and release discipline for operations supplied to the machine,
not borrow inference or caller access authority.

Reserved frame cells are allocated storage and may be referenced during construction.
This proves address lifetime safety, not that a program only reads fully
initialized, correctly typed values. Frame graph cycles and sharing are allowed;
there is no alias-sensitive mutation or exclusive reuse. Fresh identities
abstract away physical address reuse,
finite-address overflow, byte layout, alignment, allocation failure, and allocator
correctness. Normal frame exit is modeled; tail calls, panic unwinding, handlers,
continuations and parallel lanes (`Runtime/Lanes.lean`) are not.

The ticket machine's ownership count is still derived from its ledger; the RC
refinement targets the owned-field graph, not a proved translation of that
ledger. Cleanup receipts specify which ticket obligations are released once, not
execution of destructors or a concrete frame drop-list traversal. Neither model
proves that programs eventually release all owners: the base scope can retain
tickets, graph roots can remain live, and executions can keep running. This is
not whole-program leak-freedom. Concrete RC correctness is proved for the Lean
machines, not for `Rc.scala` or generated LLVM; `fixed_rt.c` is tested against
`Runtime/`, not proved.

The next extensions are a checked connection to compiler lowering, counted regions and
evacuation; `Runtime/` composes frames with the heap and has exclusive reuse. Address
ordering is only a termination device of the graph machine, which `Runtime/` does
without. Core execution still assumes no active borrows and uses
RC-heap closures; it does not establish Fixed's mostly headerless, borrow-heavy
execution model. Full-language memory safety and compiler-to-native-runtime
simulation remain open.
