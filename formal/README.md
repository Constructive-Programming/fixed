# Fixed in Lean: verified core and memory protocols

> [Memory model](Memory.md) · [normative specification guide](../docs/specification.md) · [documentation guide](../docs/README.md).

This is a starting point for formalizing Fixed, **not a proof of the full language
or its Scala compiler**. It is a standalone Lean 4.37.1 project with no external
library dependencies. The core supports variables, annotated functions,
application, unit, booleans, conditionals, empty elimination, sequences of a known
size read without a bounds check, and a test of two sizes. A layer on top has
[types indexed by sizes](#types-indexed-by-sizes). A separate
[memory model](Memory.md) proves reference safety for checked frame allocation,
construction, scoped roots, heap ownership, borrows, scope cleanup, immutable
heap fields, and recursive drops. It also refines concrete reference-count
headers to the owned-field graph. The frame and ticket machines compose with
synchronized scope exit. A model of the runtime heap follows `fixed_rt.c` function by
function, holes, in-place reuse and multi-shot continuation cells included, and its runs are repeated against that
file ([below](#the-runtime-heap-and-its-replay)). A resource-aware machine connects RC headers, frames,
closures, and recursive drops to the modeled core evaluator; neither machine is
connected to compiler lowering.

With [elan](https://github.com/leanprover/elan) installed:

```sh
cd formal
lake build
```

The default build includes the examples and axiom audit. `Fixed/Audit.lean` uses
`#guard_msgs` to check the exact axiom dependencies of the principal results;
introducing an admitted proof or a new axiom into those results fails the build.
The core results depend only on Lean's standard `propext`; those about indexed
types also use `Quot.sound`. The memory safety
results also use `Quot.sound`, and most of them `Classical.choice`, which Lean's
own `omega` and library lemmas bring in. These are standard Lean axioms, with exact dependencies
guarded in the audit. There are no `sorry`, `admit`, custom axioms, or external solver oracles.

## What is proved

- `Core.lean`: extrinsic typing over raw de Bruijn terms; capture-avoiding
  renaming and simultaneous substitution preserve typing. `Step` defines
  left-to-right call-by-value reduction independently of typing.
- `preservation`: one reduction preserves the type, including for open terms.
- `progress`: a closed typed term is a value or can reduce.
- `soundness`: every state reachable by finitely many reductions from a closed
  typed term is a value or can reduce. This is absence of stuck states, not
  termination.
- `consistency`: no closed core term has type `empty`. This uses a propositional
  model (`unit` and `bool` map to `True`, arrows to implication, `empty` to
  `False`), not a normalization argument. The model intentionally forgets boolean
  values; it proves uninhabitability, not operational correctness of evaluation.
- `Checker.lean`: the executable, annotation-directed `infer` accepts exactly
  the declarative typing relation (`infer_iff`). `accepted_safe` and
  `rejects_empty` connect the checker to the safety and consistency results.
- `Indexed.lean`: types indexed by sizes, a checker for them, and their translation to
  the core ([below](#types-indexed-by-sizes)).
- `Quantity.lean`: the tables in `spec/quantities.md` §3 form a commutative
  semiring; exclusive-branch join is associative, commutative and idempotent;
  its induced order has the least-upper-bound property, and addition and
  multiplication are monotone. These are algebraic results, not a proof of the
  quantity pass or memory management.
- `Parallel.lean`: a forked `tabulate` (`spec/quantities.md` Rule Q5.13.c). `same_result`: whatever
  order the lanes take the elements in, and whatever they skip after an abort, the join has the
  elements of the sequential loop, or the abort of the lowest index. `par_same`: a `par`, whose arguments have
  different types, always has what the call needs, and ends as the call without `par`.
- `Concurrent.lean`: `par` and `race` (`spec/effects.md` Rule E4.7). `quiet_unique`: a program without
  `race` has one result. `race_differs`: with it there may be two. `leftFirst_ends`: a handler that runs
  the left side only gives a result the program may have.
- `LocalClause.lean`: a handler with clauses that resume, built with no saved continuation
  (`backend/LocalClauses.scala`), over the machine of `Continuation.lean`. `local_clause_equiv`: where each operation is
  followed by the rest of the subject as a function, the `handle` and a copy of its subject that runs the clause at the
  operation, with a call of the rest for each `resume`, reach the same outcomes on every stack. This holds for any number
  of resumptions, also none, for a failure that the `handle` catches in one of them, and for a clause that fails after
  some. `uninstalled`: the copy finds the handlers of other effects that the subject found, though it installs none;
  `uninstalled_needs_no_border`: not at a border of `Handlers.lean`. Runs without an end are not covered.
- `Spines.lean`: a `fold` of cells that the same function has made, without the cells (`backend/Spines.scala`,
  `spec/compilation_model.md` Rule CM5.5). `read_eval`: for a Core of cells, branches, calls, and operations that may fail
  and act on a world, running code while some of its cells are in sight leaves the same operations in the same order, with
  the same value or failure, for any functions and number of steps. `fold_unfolds`: of the two loops of a derived `fold`
  and any list in sight, that leaves the callbacks alone; `fold_correct`: with the result of the recursive definition.
  `part_refused`: a list whose end is not in sight is left whole. Scope: the model, without reference counts, the limit on
  size, or the Scala pass.
- `Continuation.lean`: multi-prompt delimited continuations with mixed per-operation contracts
  (`spec/effects.md` Rules E3.5, E6.4, E7.4; `spec/quantities.md` Rule Q5.11). `bubble_equiv`:
  direct delimited semantics and yield-bubbling agree on every expression and observation.
  `tail_resume_equiv`: a direct tail `resume(f arg)` runs in place with no yield and no continuation-frame
  allocation. `multishot_equiv`: two-shot and nested multi-shot handlers return the expected trees and
  leaves, and the captured chain is immutable across shots. `abort_interacts_cleanly`: an abort in a
  resumed shot unwinds without building frames and is caught by an inner reinstalled or outer handler.
  `mixed_ops_equiv`: on one prompt, linear, multishot and abortive operations dispatch by contract; the
  linear operation runs in place, the multishot one bubbles and resumes twice, the abortive one aborts
  without frames, and the optimized mixed machine agrees with the uniform direct and yield semantics.
- `Handlers.lean`: which handlers resumed code finds (`spec/effects.md` Rules E7.4 and E7.8), with the register of the current
  handlers that compiled code reads. `finds_nearest`: whatever a program did, with any number of continuations resumed anywhere, a
  lookup finds the nearest handler on the stack where it runs, if a handler whose clause may resume elsewhere is a border.
  `whole_is_wrong`: with a register that is saved whole and restored it does not.
- `Facts.lean`: checks that the prover removes (`spec/effects.md` Rule E3.6.d), in order and in lanes. `remove_ok`: under a true
  premise the check changes nothing. `after_ok`: what follows a call may rely on what holds where the call returns. `lanes_same`: a
  lane may rely on what holds before the fork. `lanes_wrong`: on what its neighbour gives, it may not, even if it uses no value of it.
  `lanes_after`: once that neighbour has returned, the ones that rely on it may share lanes. `repeated_ok`: a lane may rely on a test
  that it makes itself. `ahead_ok`: it need not wait for a check that it does not rely on. `same_value`: a value does not show what it
  relies on, so the compiler notes it before it rewrites (`backend/Relied.scala`).
- `Derived.lean`: the members a declaration gives, on data with an invariant (`docs/feature-matrix.md`, cut 10). `fold_knows`: the function
  given to a derived `fold` may rely on the invariant. `map_keeps`: a `map` keeps it exactly if its function does.
- `Induction.lean`: the static prover's induction (`spec/properties.md` Rule P7.2.d). `by_parts`, `by_below`, `by_above`: a goal that
  follows from itself at the smaller values of one variable, whatever the others are, holds of all. Smaller is a part of a finite data
  value, or an integer nearer to one end of its type. `by_order`: the same for any number of variables in an order, where the first falls,
  or stays and those after it fall. `passed`: the calls of a function that calls itself with one function given to it are a function that
  takes none, with its equation (Rule P4.2.c).
- `Derivation.lean`: the laws of a derived `==`, shown once for its step (`spec/stdlib.md` Rule S4.7.d). `laws`: a step that keeps three
  laws makes an equivalence of every type of a program, recursive and mutual ones too. `sameField_laws`: the prelude's step keeps them.
  `same_fields`: with it, two values of one variant are equal exactly if each field is. `differ_joins`: if two
  variants can be equal, all their values are. The same for `compare` (Rule S4.8.b): `orders`, from two laws of a step, and
  `orderField_laws`. `agree`: `compare` gives `Equal` exactly where `==` holds. `ord_laws`: every law of `Ord` follows from these.
  `array_laws` and `array_orders`: the same for arrays, whose elements are their fields (Rule S4.7.f). `same_by_position` and
  `compare_by_position`: the loop over positions, with the sizes first or last, computes the derived members.
- `Divergence.lean`: elements that may not end. `lanes_same` needs each to end, which `Parallel.lean` takes for granted;
  `lanes_hang` shows why. `no_self_data`: where a function can be given itself, through data or an effect,
  not every function returns a value, so what uses such a field or operation performs `Diverge` (`spec/type_system.md` Rule 7.4.n).
- `Reduce.lean`: a fold cut into runs (site 3 of Rule Q5.13.a, `backend/Reductions.scala`). `call_same`: however the range is cut, the
  lanes' result is the loop's, or its failure, for an `op` that is associative as far as it returns, if the loop runs again in
  order when a run fails. `assoc_unsigned`: a checked sum of unsigned numbers is. `signed_differs` and `product_differs`: a
  signed sum and a checked product are not. A search is cut too (`backend/Choice.scala`): `call_pick`, for the first of the highest by an order such as that of a key (`order_key`), without an identity, since
  each run starts with what the loop starts with; `last_differs`, not for the last of them; `call_first`, for the first match (not built;
  docs/plans/parallel-lanes.md, "A borrowed value so far").
- `RecursiveInline.lean`: bounded self-inlining and dominating pure-call sharing (`backend/RecursiveInline.scala`,
  `spec/compilation_model.md` §5.5). Over a first-order call-by-value ANF model with deterministic pure/trapping
  operations and fueled evaluation (modelling divergence): `splice_equiv` and `split_equiv` prove ANF splicing
  and continuation splitting across `if` preserve exact outcomes; `inline_call_equiv` proves once-only ANF
  self-inlining preserves values, traps, and divergence; `helper_equiv` proves the same of another function's body in
  place of its call (`backend/Rebuilds.scala`, and the partners that `RecursiveInline.scala` joins), and `helper_needs_its_body` why that function may not call itself; `share_dominating_equiv` proves replacing a later
  self-call with the result of a dominating pure deterministic call on the same argument preserves values, traps,
  and divergence for duplicable values; `affine_add_assoc`, `affine_add_sub_cancel`, and `affine_fib_overlap`
  verify modular `BitVec w` affine identities; `saturating_not_affine`, `effectful_share_differs`,
  `linear_resource_share_differs`, and `trap_reorder_differs` exhibit why saturating arithmetic, observable
  effects, linear/affine resources, and trap reordering are excluded. Scope: proves soundness of the modeled
- `FirstStep.lean`: the first round of a loop as a function of its own (`backend/FirstStep.scala`,
  `spec/compilation_model.md` §5.5). `peel_equiv`: if every state a round makes has a property on which the later step does
  what the step did, the split loop has the loop's result, failure or lack of an end. `add_range`, `sub_range`,
  `mul_range`, `div_range` and `rem_range`: the ranges of the pass hold. `checksum_peel` and `checksum_boundary` are
  the loop of `bench/programs/fusion/nat_loop` and the greatest start that does not fail. `unproved_start_differs`: the first
  round needs its checks. Scope: the model of the change, not the Scala pass or LLVM.
- `BitOps.lean`: fixed-width bit manipulation over `BitVec w` (`spec/stdlib.md` Rule S4.9.m,
  `docs/plans/bit-manipulation.md`). Proves poison-free safe-count shift lowering agrees with total `u64`
  shifts (`safeZeroDist_lt`, `safeClampDist_lt`, `safeDist_trunc_exact`, `safeShl_eq_total`,
  `safeLShr_eq_total`, `safeAShr_eq_total`), built-in unsigned range facts (`and_le_left`, `and_le_right`,
  `and_255_bound`, `totalLShr_le_self`, `totalLShr_const_bound`), `bitIndex` lowering and count bounds
  (`bitIndexLowered_eq_spec`, `popcount_le_width`, `popcount_not_add`, `leadingZeros_le_width`,
  `trailingZeros_le_width`, `leading_add_trailing_lt`), lowest-set-bit partition, strict ordering and
  bounded `foldSetBits` termination/reconstruction (`lowestBit_eq_oneHot`, `lowestBit_disjoint_clear`,
  `lowestBit_or_clear`, `clearLowest_eq_and_sub`, `popcount_clearLowest`, `trailingZeros_clearLowest_gt`,
  `foldSetBitsBounded_fuel_indep`, `foldSetBits_reconstructs`, `foldSetBits_visits_countOnes`), and
  rotation laws including LLVM funnel-shift truncation (`rotl_mod_width`, `rotr_mod_width`,
  `rot_trunc_mod_exact`, `rotateLeft_eq_shift_or`, `rotateRight_eq_shift_or`, `rotr_rotl`, `rotl_rotr`,
  `popcount_rotl`, `popcount_rotr`). All 35 theorems are audited in `Fixed/Audit.lean`.
  ANF rewrites under explicit purity, determinism, and duplicability assumptions, not a verified translation
  from the Scala pass or LLVM code generation.
- `Measure.lean`: the measures of `spec/type_system.md` Rule 7.4.h. `remove`: a measure that rises at no call takes away the calls at which it
  falls, and if the others end, all do. `finite`: an integer made of machine integers has a least value, so to fall is
  enough, also from below 0; `spin_ends`: a counter that only rises ends by its overflow; `wrap_spins`: one that wraps
  does not end. `fill_ends`, `kids_end`: filling an array and
  a walk over children in a list end. `fold_list`, `fold_tree`: what a `fold` builds weighs no more than what it folds, if no step gives
  more than its variant weighs; `quick_ends`: so a quicksort ends.
- `Packages.lean`: `export_needs_witness`, `at_instance` and `all_released`: what an interface must carry about witnesses and releases.
- `Layout.lean`: how many words a value takes (`spec/compilation_model.md` Rules CM3.8 and CM3.9). `size_small`:
  every type has a size, of one to eight words, given those of its parameters. `size_subst`: code compiled once for all
  types computes the size that code for one type has as a constant. `endless`: why data that contains itself is a cell.
  `wrapper_free`: data with one variant of one field has the size of the field, its spare patterns too.
  `count_fits`: a size has
  room for the type's cardinality beside the patterns it calls spare. `read_full`, `read_empty`, `locate_number`: with the
  small variants numbered in those patterns, a value says its variant without a tag, and what is left serves the next sum
  (`full_avoids`, `empty_avoids`). `place_ok`: variants that lie over one another agree on which words are references.
  `stored_fits`: a cell with at most 32 fields stays within its reference map for any type arguments. `stored_alone`:
  whether a field is in its cell follows from its own size and the number of fields. `read_field`: a field
  is found from the sizes alone. `jump_ok`: a generic loop may pass its variables on in any order through a second storage.
  `Layouts.lean`, beside the proofs, prints a list of types with their sizes, which the compiler and both runtimes are
  tested against (below, "Replay").
- `Address.lean`: values passed by the address of their words, as generic code has to (Rule CM3.9). A small
  language of first-order functions with records, field reads, tests, calls, tail calls and jumps runs once with values and
  once with addresses. `address_ok`: the two agree, and a call changes nothing of its caller's storage but the place of the
  result. It needs that place not to be an argument's (`over_argument_wrong`), and a jump to copy through a second storage.
- `Examples.lean`: accepted and rejected terms, a beta step, substitution under
  nested binders, empty elimination, reusable functions, and branch versus
  sequential quantities.

### Types indexed by sizes

`Indexed.lean` models §3 to §5 of `docs/decisions/P10-indexed-types.md`, which the
compiler does not have yet. A program is a list of functions. Each has index names,
premises over them, a type and a body; a size is a term, such as `n + 3` or `w * h`.

- *Equal types.* Two sizes are equal where every choice of numbers that meets the
  premises makes them so (`Proved`). A test of two sizes is a premise in its branches.
- *`inst_typing`.* Any numbers that meet the premises turn the program into a term of
  `Core.lean` with the corresponding type. There a size is a number and type equality is
  `=`, so the core, its checker and the machines need no rule for names or premises.
- *`soundness`, `accepted_safe`.* An accepted program is never stuck. A read past the end
  is stuck, so no read without a check is out of bounds.
- *`link_strip`.* Two instances of a function differ in type annotations only. An index
  asks for no copy per size.
- *`indexed_runChecked_good`* (`Memory/Resource/Indexed.lean`). The same on the
  reference-counted machine: a value or a timeout, never stuck, never refused by the rules of its counts.
- *`uncallable`* (`Indexed/Examples.lean`). A function with contradictory premises is
  accepted and could read out of bounds. No call of it has a type, because a call must
  prove the premises.

The prover is a parameter: `infer` takes any `Prover` with a proof that it never proves
what is false. That is an **assumption** about the compiler's prover. `infer_sound` is one
direction only, unlike the core's `infer_iff`, since a prover may leave a true equation
open. Not modeled: recursive functions, `_`, invariants of data types, refinements,
capabilities with an index (P10 §9), and machine integers that wrap around.

The frame machine adds `Fixed.Memory.execute_iff`, `accepted_preserves`,
`reset_no_dangling`, `accepted_no_dangling`, and `run_absent_stays_absent`.
These connect an executable checker with local guards to preservation of a
separate global lifetime invariant, safe reclamation, and non-revival of stale
logical addresses.

`Memory/Heap/` adds an independent live heap, ownership tickets, scoped borrows,
transfer, duplication, explicit drop, and frame drop lists. It proves preservation,
borrow liveness, exact cleanup, no repeated release, and ownership-count accounting.
These counts are computed from the specification's tickets, not runtime headers.
`Memory/Combined.lean` checks mixed traces with synchronized frame and heap scopes.
`Memory/Graph/` adds immutable owned fields and recursive drops, proves cleanup
totality and determinism, and refines explicit RC headers to that graph.
`Memory/Resource/` adds frames, closure metadata, literal and closure allocation,
beta reduction, branch cleanup, and fueled core execution over that RC machine.
`executeStep_config` and `runSteps_config` preserve resource validity;
`executeStep_erasure` and `runSteps_erasure` relate execution to core `Step` and
`Steps`, with literal/closure allocation as stutters. Erasure requires closed core
terms and closed runtime values so replacement remains capture-safe.
`Memory/Resource/Lowering.lean` adds quantity-annotated terms and contexts,
sequential/exclusive usage accounting, and checked lowering. Q5.7 scales captures
by a closure's result usage while preserving captures of immediately called
closures. `lower_sound` proves typing and usage bounds; `lower_runSteps_config`
and `lower_runSteps_erasure` extend resource preservation and core simulation.
`Erasure.lean` separately implements Q6.1 for closed direct-call terms: pure
zero-argument calls with closed bodies are erased before execution, while
indirect calls and open-body redexes are rejected. `eraseZero_correct` justifies
the transformation by quantity-zero reduction steps, and examples check that an
unused closure argument allocates before erasure but not after.
`Progress.lean` proves `executeStep_progress` for typed configurations and
`runChecked_good`: a reachable well-typed run ends as a value or timeout, never
resource rejection or source-level stuckness.
`Integration/CompilerExport.lean` runs four hand-written `QTerm` fixtures
(identity, capture, a closure called twice, a conditional) through Lean lowering
and execution; nothing compares them with compiler output today (see "Compiler
export: deferred" below). The default build includes heap/combined, graph/RC,
frame, resource/core, lowering, and export-fixture regression examples. See
[the model and proof boundaries](Memory.md), and its section "What the models do
not cover in the compiler as built" before reading any theorem as a statement
about the compiler.

## The runtime heap and its replay

`Memory/Runtime/` models the heap as the compiler's C runtime
(`compiler/src/main/resources/runtime/fixed_rt.c`) implements it, one definition per
function, with the decisions of `spec/memory_management.md` that the older machines
leave out: a constructor moves its fields in and counts nothing; static and frame
cells are immortal; a cell may be older than its fields (holes, Rule MM7.1); a cell
is taken apart with some fields moved out (Rule PR6.1.a) or rebuilt in its own block
(§11); a drop works through a list of dead cells (Rule PR7.3).

- `step_ok`, `exec_good` (`Machine.lean`): a program whose calls are `legal` (it owns
  what it gives away, reuses without a test only what it holds alone, fills a hole
  only in a cell it is building, with a value that cell may point to) never makes the runtime touch a freed cell. Every
  count equals the number of owning references, and no cycle arises.
- `exec_no_leak`: once such a program owns nothing, no counted cell is left.
- `held_live`, `part_lend`: a part of a value lives as long as the program owns the value, and a `dup` and a `drop` of
  the part between leave the heap as it was. So the compiler may leave both out (Rule PR5.4.b).
- `rebuild_ok` (`Cells.lean`): a frame cell rebuilt in place from cells of its own scope and static ones leaves
  every count exact, and held nothing that has one (Rule MM11.4, F3).
- `exclusive_iff` (`Cells.lean`): a count of 1 is exclusive ownership (Q4.1.b, PR6.3).
- `reset_ok`: resetting a frame owes no drop, given what a frame cell may hold as
  built (Rule MM4.2). With `fill_ok` this covers frame cells with holes (Rule MM7.1):
  a hole takes what a field may hold, a static cell or a cell of the same frame or an
  outer one, so a reset owes nothing, with holes still open too. `reaches_ok`: such a
  fill ties no cycle where the value does not reach the cell, which `legal` asks for
  because a frame cell has no count to show it. The compiler builds lists and trees
  from such cells (`Frames.scala`).
- `Stacks.lean`: where frame cells lie when a function builds its results in a scope of
  a caller (its destinations, Rule MM7.1). Its own cells go on a stack that none of its
  destinations uses. `pop_is_reset`: moving that one stack back to its mark frees the
  cells of its scope and no other, so never a caller's result. `run_ok`: a program runs
  on the stacks exactly as in `Machine.lean`. `loop_ok`: after a call, or a loop of any
  number of steps, that stack is as it was, and the others have gained only cells of
  the results; `dests_apart`: two results are never on one stack. `stacks_enough`: with
  at most `k` destinations a function, `k + 1` stacks hold everything at any depth of
  calls. The design has `k = 1` (`two_stacks`, `loop_one`): a function whose result is on
  one of two stacks uses the other, and one whose result is on the heap uses the first
  (`own_of_one`, `own_of_none`). The C runtime chooses so in `fx_frame_own`, which the
  replay below tests.
- `Local.lean`: what a call touches. `step_within`: from references into a part of the heap, a call
  changes only cells of that part and gives the same result whatever the other cells hold, also where
  they are missing. So it does not read them either.
- `Lanes.lean`: lanes over one heap whose calls interleave (`spec/memory_management.md` §17). A lane
  starts with no counted reference and fills its own slots of the parent's array. `Fork.start_ok`,
  `Fork.exec_ok`: every count stays exact in any interleaving. `Fork.Ok.alone`: a lane's call does not
  depend on what the others write, so the counts need not be atomic. `Fork.join_good`: the parent goes
  on as after a legal program, and what it lent is unchanged. `Fork.stop_ok`: a lane can drop what it
  owns at any point, as one that aborts does. An example shows why lanes borrow: with `Node(t, t)`, lanes
  that each consumed a field would both own `t`. `runtime_lend`: a function of the runtime that takes an argument over
  does what one that borrows it does, followed by the caller's drop, so the compiler may choose. `Fork.runtime_ok`,
  `Fork.runtime_no`: a lane may call the second kind on anything, and the first only on what it owns.
- `Borrow.lean`: a recursive function that only reads a tree, with an operation that may abort between its calls of itself
  (`spec/memory_management.md` Rule PR8.2.c, which borrows such a parameter where every call passes a value on a frame;
  built in `Consume.onFrames`). One code (`Walk`) is read twice, `owned` with its counts and `lent` without them.
  `same_end`, `same_divergence`: both return the same value, stop at the same abort or both diverge, if the owning run is
  not refused. `lent_live`, `lent_safe`: the borrowed run reads no freed cell, and after a return or an abort at any point
  the caller's drop is legal. `same_heap`: that drop leaves the cells and counts that the owning run leaves. None of these
  asks where the value lies. `frame_deep`: a value on a frame reaches only frame and static cells. `frame_free`: there the
  owning run frees nothing, so borrowing keeps nothing longer; on the heap it does. `builds_ok`, `builds_stop`: the same
  safety where the borrowing function also makes, keeps, reuses and drops cells or opens frames, if the borrowed value
  has no open hole (`Whole`). `check_borrows`: all of it for the checked count of a tree, with no assumption on
  its counts. `Examples` shows what breaks without each hypothesis, and why the two calls stay in order: `fork_hangs`,
  `fork_differs`.
- `Framed.lean`: which parameters surely get a value on a frame (`Frames.framed`, the condition of Rule PR8.2.c).
  `framed_fixed`, `framed_most`: the compiler's repeated removal ends at the greatest set that agrees with itself;
  `framed_not`: one argument that may be on the heap, or of unknown origin, keeps a parameter out. `framed_lands`: at
  every direct call, in any legal run of the program, a parameter in the set gets a cell of an open frame or a static
  one, because no call in between can free or change the class of a cell on a caller's frame (`step_rests`, `runs_ok`).
  `framed_free`: so owning code would free nothing there and end alike. `onFrames_adds`: the rule adds only such
  parameters. `lent_shared`: a heap cell that is borrowed and given on needs a `dup` and is then shared, which is why
  callers of a `fip fn` and texts that grow are left out. The origins of each argument are an input; checked builds test
  what the compiler makes of them, at every entry of such a function (`fx_framed`).
- `Spare.lean`: which parameters a function only reads (`spare` of `Consume.scala`), the other condition of Rule PR8.2.c.
  `hits_need`: demand inference (`Demands.scala`) is right; whatever a run does with a value, under other names, in parts
  read out of it and in the functions it is given to, recursive ones included, the inferred need allows. So a spare
  parameter is never stored, returned or handed to what keeps it, and no part of it is written in place without a test
  (`spare_reads`); a parameter of need zero is not used (`zero_unused`). `growing_iff`, `spare_short`: the search for
  texts that may grow finds all of them and no other. `added_right`: each parameter that the rule adds is spare and gets
  a value on a frame at every call. Examples show a program that breaks each condition.
- `Results.lean`: functions whose result is a part of what they borrow, with no count of it
  (`spec/memory_management.md` Rule PR8.5; built in `Results.scala` and `Rc.scala`). `Lends` is the check that the
  compiler makes; it takes a set of functions for granted, and any set that passes will do, so a function that calls itself may be in it. `run_fine`, `result_live`: the
  result is a part of an argument or a constant, it lives as long as they do, and code that goes on with it reads no freed
  cell. `run_kept`: it is the same in any heap that keeps what is owned. `read_same`: a caller that only reads it needs no
  `dup` and `drop`; `take_ok`, `take_drop`: one that keeps it makes the reference first, and may then give the value up.
  `builds_lend`: the function may make and drop cells of its own meanwhile. `lane_same`, `join_take`: a lane may make such
  a call at any moment, and may give the result to the parent, which makes one reference at the join. `Examples`: the sum of
  the lengths of an array's strings and the longest of them, in halves, and what breaks without each condition.
- `Lent.lean`: a frame cell that borrows a counted reference (Rule MM4.2, case 1), a *loan*. In the model it is a word, as
  no count knows of it, and a table says which address the word is; `shown` is the heap as memory has it. `step_shown`: no
  legal call of the runtime looks at a loan, also where what was lent is gone. `exec_real`: so a program with loans keeps
  exact counts on the real heap, and the reset of a frame gives no loan up. `loan_live`: from the store to the use, while
  the owner keeps its reference, what was lent is there with the same fields, and a `dup` makes an owned reference of it.
  The callers may be building lists on the heap at that time, one that has nothing to do with the loan included: no legal
  step reaches a hole in a heap cell that a caller holds. `loan_live_spared`: the same where a caller builds a list on a
  frame, if no step fills a hole that the callers can reach. No count says that, so it is an assumption. It does not hold
  for a cell passed on with its hole, which the callee may fill: for that call the cell is counted as the callee's, not
  the callers', and the loan needs another owner. The checker asks for the cell beside each hole that is passed, and lets
  no cell with an open hole be read or lent. That it so keeps the assumption is argued and tested, not proved.
  `loan_join`: a loan made before a fork is good after the join. `lane_refuses`: a lane may not count, drop, take apart or
  return what the parent's loan names. `Examples`: an owner that goes too early leaves a cell that refers to a freed one,
  and a cell, or what it borrows, that escapes is refused.
- `Gifts.lean`: references that the parent makes for its lanes (Rule MM17.1.a). `give_ok`: any number of them, before the
  fork. `Fork.Ok.unseen`: no other lane can tell what a cell holds that such a reference was moved into. `Fork.keep_ok`:
  at the join every count is exact, and is the one from before. `Fork.take_back`: the parent can drop what a lane that
  aborted did not use. In the model the lane leaves a hole and the parent fills it at the join; the code writes at once.
- `Keeps.lean`: the model of a proposal, which the compiler does not follow (`docs/plans/parallel-lanes.md`, "Proposal: a lane
  keeps what it is lent"). A lane makes the reference itself. `Fork.Ok.keep`: a reference to a value from before the fork can be
  made at any moment. `Fork.Ok.keep_step`: it changes places with any step of any lane. `Fork.run_join`: however the steps and
  the references are mixed, the run ends as if the parent had made them all at the join. `release_gain`: one can be given back at
  any moment.
- `Flat.lean`: values of several words (`spec/compilation_model.md` Rule CM3.9), which own the references among
  their words and have no count. `share_ok`, `unshare_ok`: a `dup` and a `drop` of one keep every count exact. `cell_map`:
  the map of a cell that holds such values follows from their sizes, so a drop of it needs no type. `mark_ok`,
  `written_map`: a value has its type's map whichever variant it is, and an unused word holds a static cell, so a `dup` or
  a `drop` need not know the variant. `build_ok`: a new cell
  takes over their references. `refill_ok`: a dead cell with as many words can be filled with others. The sizes are those of
  `Fixed/Layout.lean`, below.
- `Continuation.lean` (`Memory/Runtime/Continuation.lean`): multi-shot continuation cells
  (`spec/effects.md` Rule E7.4; `spec/memory_management.md` §14). A continuation frame is an
  ordinary counted `Heap` cell whose slot 0 is the inner cell (or a word) and whose other slots are
  the live references of the yield point, with a `refs` bitmask. `capture_ok`: allocating a cell
  moves those references in, keeping exact counts, no dangling reference and no cycle (`Ok`).
  `dup_shot_ok`: preparing another shot does one `dup` of the head cell only. `resume_unique_ok`:
  `rc == 1` takes the cell apart with `dropMoved` zero-copy, frees it, and leaves no counted leak.
  `resume_shared_ok`: `rc > 1` duplicates each moved child, decrements the head count and leaves the
  cell live for the remaining shots. `drop_unresumed_ok`: dropping an unresumed chain releases the
  unshared frames and decrements a shared outer cell with no leak. `excl_reuse_unsound`: unconditional
  exclusive reuse of a live-across-yield variable with `rc == 2` is rejected by the runtime;
  `guarded_reuse_ok`: guarded `reuse` copies on the shared shot and reuses in place on the unique
  final shot. `frame_across_yield_unsound`: a `Frame` cell live across a reset dangles (no `Valid`),
  while the same cell promoted to `Heap` survives the reset legally. `local_kframe_reset_ok`: two-shot
  LIFO execution keeps a continuation frame in the local `fx_kframe` area valid across deeper scope
  resets and frees it at the outer reset with no counted leak. `kframe_heap_ref_requires_heap`: a local
  frame cell holding a counted heap reference makes scope reset invalid, while counted `Heap` promotion
  preserves `Ok` and legal reset. These make 15 audited Lean 4 continuation theorems in all (5 in
  `Continuation.lean` and 10 in `Memory/Runtime/Continuation.lean`), each axiom-guarded in `Audit.lean`.
- `Arrays.lean`: arrays whose elements hold references (`spec/compilation_model.md` Rule CM3.6). `array_bit`: the header
  has the number of words of one element and its map, and that says of every word whether it is a reference, so a drop
  needs no type. `new_ok`: a new array is cleared, so it can be dropped before it is full. `read_ok`: a read borrows, as a
  field's does. `write_ok`, `write_acyclic`: a write takes its value over, releases the one before it, and makes no
  cycle. `part_ok`: an array of a part of another (`tail`, `cons`, a copy before a write) keeps every count right, whether
  the references move, as where the old array is held alone, or are counted once more. `part_elements`: a block of
  words is a block of elements, so the copy needs their size alone.
- `Ends.lean`: dead cells freed in lanes (`spec/memory_management.md` Rule PR7.3.b). A lane takes a reference only to a cell
  of count 1. `EndStep.ok`: every step keeps the counts exact. `once`: one slot only refers to such a cell, so no two lanes
  want it. `ends_ok`: the caller frees what the lanes left, whatever the order they worked in.
- `abort_drop_ok` (`Holes.lean`): a builder that aborts part-way frees what it built,
  its unfilled holes skipped. `unmarked_drop_ok`: where the marker is left out, every
  drop but the builder's own is still safe, because nothing else reaches the cell.
- `Abort.total_sound` (`Total.lean`): the functions `Aborts.total` finds are never
  left with an abort pending, if they are entered with none. The premise is needed
  (an example shows it); checked builds test it.
- `Failure.cleanup_all`, `cleanup_attempts`, `cleanup_primary` (`Failure.lean`):
  during cleanup every owned value's release is attempted once, in reverse order; no
  failure is lost or repeated; the first one stays primary. `attach_holds`: in memory, where a
  failure is a cell linked to those suppressed on it, last first, the three links that
  `fx_abort_resume` writes give that order.
- `Examples.lean`: a list built in order, a tree node first, a list rebuilt in place
  and the same list held twice, an abort part-way with and without the marker; a list
  and a tree on a frame, and the heap cell that would leak if a frame's hole took it;
  an `unfold` on two stacks and on one, and a `partition` on three.

**Replay.** These are theorems about the model. What ties the model to the C code is
a test, not a proof: `conformance/run.sh` has `Conformance.lean` print about 181 000
programs (every short one over small cells, then 600 long random ones and 2 000 runs
of failures, the same each time) and `conformance/replay.c` repeats each call on the
runtime, comparing every cell's count, reference map and fields after each. It does so
for a checked build, a plain one, one under AddressSanitizer, and the device runtime
(`fixed_rt_gpu.cpp`) compiled for the host. It takes about 15 seconds and needs clang;
CI runs it after the proofs.

The same script does this for the sizes of types: `Layouts.lean` prints 703 types with the
size that `Layout.lean` gives each, and `conformance/layouts.c` computes them with both
runtimes. The list is `compiler/src/test/fixed/layouts.txt`, which the compiler's own function
(`Size.scala`) is tested with. The script fails if the file is not what the model prints.

```sh
formal/conformance/run.sh
```

A change to a heap function of either runtime needs the same change in
`Memory/Runtime/Model.lean`; the replay fails until both agree.

Not covered: that the code generator emits only legal programs (for what `Rc.scala`
places, see the next section); strings, closures and tables; bare frame cells; the release of payloads;
the compiler's lowering of general resuming clauses (the models cover the runtime semantics,
continuation cells and local `fx_kframe` area, while the yield-point memory barriers of
`spec/memory_management.md` Rule PR9.4 are modeled by `excl_reuse_unsound`, `guarded_reuse_ok`,
`frame_across_yield_unsound` and `kframe_heap_ref_requires_heap`). For lanes: the allocator of each lane, loads from what a lane
borrows (only that those cells do not change), scalar elements, the pool that runs them. `Parallel.lean`
takes an element for a function of its index; that the heap calls of a lane compute one is not stated.

## Counted code

`Counting/` checks the other side: whether the `dup`, `drop` and reuse that
`Rc.scala` places keep the ownership rules `legal` states. `CountedCore.scala`, in the
compiler's tests, writes the Core the code generator is given, the runs of cut loops
included, in four build modes;
`Counting/Check.lean` reads it and follows, function by function, which references each
point owns, what it only borrows and from where, and whether an abort may be pending.
It reports where

- a reference is given up twice, never, or not on every branch;
- a borrowed value is used after the last value that kept it alive is gone;
- a mask names a field that was not read, or a reuse token is lost or used twice;
- a hole is filled twice, left open (by a call that aborted too), or passed on without
  the value that holds its cell; a cell with an open hole is read, duplicated, passed to
  other code, or filled into itself;
- a cell is made or a function called while an abort may be pending, or a reference is
  returned then;
- a cell of a frame, or of a destination, is used against the rules of "Frames and
  destinations", below.

What it assumes of a function (where its arguments and its result may be, whether its
destination is always an area, whether it may leave an abort pending) it first takes for
granted and withdraws where a body or a call disagrees, until nothing changes.
`Counting/Examples.lean` has small functions it accepts and the same with a fault.
The last of them are the checked count of a tree, owned and borrowed (`Memory/Runtime/Borrow.lean`), aborted at every
addition.

```sh
sbt "compiler/Test/runMain fixed.backend.CountedCore /var/tmp/counted.txt compiler/src/test/fixed/modes examples bench"
cd formal && lake build counting && .lake/build/bin/counting /var/tmp/counted.txt
```

With `FIXED_SOURCES=<directory>` set, the backend suites keep every program they compile
there; named as one more path, those programs are checked too. CI does both, after the
tests.

The first command also fails where a copy of a function does more with a parameter than
the compiler took from its original (`CopyNeeds.scala`): it infers the demands again from the
copies and compares each parameter that is erased as unused or taken to be only read, and
each spare one in the code that `Lending` built. `Memory/Runtime/Spare.lean` proves what such
demands say of the code they are inferred from.

### The text

A list of words, with spaces or ends of lines between them. A construct is a letter and its
parts, a list its length and its items. A line that starts with `#` is left out. A name has
no space in it: `CountedCore.scala` writes `_` for each.

- *Program:* `program <name> <list of functions called through a pointer> <list of functions>`.
- *Function:* `fn <name> <list of parameters> <expression>`, or `fl` in place of `fn` for one
  that **lends its result** (Rule PR8.5), or `fd` for one with a **destination** (Rule MM7.1).
  The destination is hidden: it is not among the parameters. A parameter is a variable and 1 if it is borrowed, else 0.
- *Variable:* its class and its name in one word, the same word each time: `b` a reference,
  `s` a slot, `h` the address of a hole, `w` several words that travel together, `o` none of these. An *atom* is a variable, `+` or
  `-` for a known condition, `"` for a string literal, or `_` for what else holds no reference.
  The address of a hole is a parameter or an argument only after the cell with the hole.
  The mark of a flat value (Rule CM3.9) is written as a string literal: both are static. What a join of words (`w`) takes over
  and what a word taken out of it gives are followed; that each word is taken once is not. Words joined by
  `fx_words_lent` are lent: the join takes nothing over, and a word is read out of them with `g`, as a field.
- *Place:* **0** the heap, **1** the function's own frame, **2** its destination, which only an
  `fd` has. A cell without fields is static, whatever its place.
- *Expression:* `R a` a result, of the function or of a branch; `D x e` a `dup`, then `e`; `X x e` a `drop`; `L x r e` binds
  `x` to `r`, one of these:

| Word | Parts | Meaning |
|---|---|---|
| `c` | function, atoms | a call; one of an `fd` function gives it null, so it builds on the heap |
| `d` | place, function, atoms | a call of an `fd` function that gives it an area: 1, the caller's own frame, or 2, the caller's destination, null where the caller's own is |
| `t` | function, atoms | a call under a handler (`Rhs.Catch`); it gives null |
| `v` | atoms | a call through a closure, the first atom, or a table, which is not written; it gives null |
| `r` | function, may abort, lent, mask, atoms | a call of the runtime; bit *i* of `lent`: it only borrows argument *i*, and takes the others over; bit *i* of the mask: field *i* of the first atom, read before, is moved out. `Check.lean` knows `fx_hole`, `fx_open_get`, `fx_drop_moved`, `fx_reuse…`, `fx_abort…` and `fx_panic…` by name |
| `k` | place, atoms | a cell and its fields; an immediate is no cell, but a `p` |
| `b` | lent, atoms | a cell on the function's own frame; bit *i* of `lent`: it borrows field *i*, and holds the others as a `k 1` does |
| `l` | list of functions, place, atoms | a closure, its code and that for its last use if there is one, and what it captures |
| `q` | atom, function | whether a closure holds this code, its shared entry: a condition. In the branch where it does, its captures are read from slot 2 on and the code is called directly |
| `u` | token, atoms | a cell in the memory of a reuse token, on the heap |
| `g` | atom, slot | a field read |
| `h`, `f` | atom, slot; hole, atom | the address of a hole; a fill |
| `m`, `p` | atom; may abort, atoms | another name; a scalar operation |
| `i`, `s` | atom, two expressions, the one for true first; atom, list of expressions | a branch |
| `P` | | a panic |

The function's own frame ends when it returns, and at a call of itself in tail position:
`L x c f …` or `L x d 2 f …` and then `R x` at the end of the body, or of a branch whose
result is the function's. A call of another function there, and a `t`, leave it open. The
compiler may reset the frame earlier, as soon as nothing that follows uses it (Rule MM5.1).
The format does not show where, so the checker does not see a reset that is too early: only
a checked build does (`FX_CHECK_FRAME`).

### Frames and destinations

A destination is an area or null, and the function does not know which. So a cell made there
is counted like one of the heap (on a frame, `dup` and `drop` do nothing), but it must also
be right on a frame. Where every call in the program gives an area, the cell is known to be
on a frame, and needs no `drop`. The checker accepts

- *what a cell holds* (Rules MM4.1, MM7.1), as a field or filled into a hole. Every cell may
  hold a static one. Besides that, a heap cell holds heap cells only. A cell of the
  function's own frame holds what no count changes: a cell of that frame or an outer one,
  or a cell of its destination where that is an area at every call. A destination cell holds
  cells of the same destination only: a counted value would leak where it is on a frame.
  Of a `b`, the fields marked are lent and not owned (Rule MM4.2, case 1); a counted field that is not marked is refused;
- *a cell that borrows* lives no longer than every value that it borrows, as what is read out of a cell does. So the cell,
  and each part of it, is used only before the first of those owners gives up its reference, on each path: an owner
  dropped too early is refused. The cell and its parts are read, lent to calls, and put into other cells that borrow.
  The same holds of several words lent as one (`fx_words_lent`), through branches and through functions that lend their
  result. They are not duplicated, since a second reference to a frame cell keeps nothing alive; not returned, stored in another
  cell, passed on to the next step of a loop, taken apart, or given to what takes over its arguments;
- *a hole that is a parameter* takes what the cell with the hole may hold at every call: a
  static cell; a cell of the destination, where each caller gives as destination the place
  of the cell with the hole (`d 1` and a cell of its own frame, `d 2` and one of its
  destination, null and one of the heap); and a heap cell, where all have it on the heap;
- *a frame cell with a hole* under the same rule, and it is held to what a counted cell with a
  hole is: until the fill it is not read, passed on without its hole, or filled into itself.
  Once it is put into another cell it belongs to that one, as no count shows it. One that a
  call was to fill is not used after it, unless the call only borrowed it;
- *a result:* a function returns no cell of its own frame, and passes none to itself in tail
  position. The result of a call given the caller's own frame is a frame value, uncounted,
  only if every value the function returns is uncounted at every call or a cell of its
  destination. An argument handed back counts as a cell of the destination where every call
  passes such a cell. Given the caller's destination, the result is uncounted only where that
  is always an area; given null, only where no value returned is counted. Any other result
  is counted;
- *calls:* a function given null sees its destination as the heap: an argument on a frame does
  not go into it. A function does not give its own frame to itself in tail position, as that
  frame ends. Code called through a pointer, and a runtime function that takes over its
  arguments, are given no cell that may be on a frame;
- *reuse:* a cell that may be on a frame is taken without a test (`fx_reuse_excl`) only where it is one of an
  argument, and the new cell then takes static ones and cells of the same area only. Which arguments of a function are
  of one area at every call is assumed and withdrawn as the rest is: both on the heap, both cells of the caller's own
  frame that reach no other, or both of arguments of the caller for which the same holds. After that nobody reads the
  cell, or one that it reaches or is reached from, in the caller either, nor is one given to another parameter of the
  same call. What a function that takes a whole value may have reused includes every cell that shares a part with it:
  the checker follows a part through a cell it is put into, the result of branches, a hole that a callee fills, and the
  result of a call, for which it finds which arguments may share a cell with it (`Sig.shares`). It takes two fields read
  out of one cell for different cells: that a cell reused without a test was held once is not looked for (below). A text (`fx_str_append`) is never on a frame: no `k` makes one. With the
  test, a frame cell is left alone and the new one is made on the heap;
- *an abort:* after a call that may have aborted before it filled a hole, the cell is not read
  or handed on before a test says that no abort is pending. A handler tests at once whether
  it caught one. The words of a call's result may be taken before the test: an aborted call
  returns zeros;
- *a yield:* where `fx_yielding` says that the program yields, no abort is pending. A yield
  starts with none, and an abort clears one.

### How the checker is tested

The checker itself is tested against the heap model. `Counting/Run.lean` runs counted code
on `Memory/Runtime/Model.lean`, the model whose rules are proved and whose runs are repeated
against the C runtime. A run stops where a freed cell is touched, a reference is given up
that nobody owns, a hole is read, or a call is made while an abort is pending; at the end no
counted cell may be left. A run has the frame of each call: its cells are gone when it
returns or jumps to its start, and what they hold is not given up, so a frame cell used
after that and a counted reference stored in one both show. A call, or the runtime, may read all that it is given, so a
run also stops where that reaches a cell that borrows what is gone. A destination is the frame a
caller gave, or the heap. `CountingRuns.lean` makes random programs with right counts, which
the checker must accept, and for each nine that may be wrong: three with one to three faults
put in, three that disregard one rule (one of the rules: a second
reference to a cell that borrows keeps nothing alive), and three of the right programs of
`Counting/Examples.lean` with faults put in. It runs each on up to 60 paths and fails if the
checker accepts one that a run stops, which it first makes small. It counts how many
accepted programs ran well and did each of these: gave a call an area, its caller's
destination, or null; took the address of a hole of a frame cell; filled one of an outer
frame; took a frame cell without a test; read what a frame cell borrows. It fails if no program does one
of these.

```sh
cd formal && lake build counting-runs && .lake/build/bin/counting-runs [programs] [seed]
```

CI runs it with 6,000 programs, which takes about 50 seconds.

**This is a check of the programs exported, by a checker that is tested, not proved.** No
theorem says that code it accepts makes only `legal` calls. What shows that it finds
faults is that test, and faults put into `Rc.scala` on purpose
(`docs/plans/implementation-plan.md`, "Lean proofs"). The test covers small programs, runs
a `switch` by its cell's number of fields, as the export has no tags, and gives no verdict
on a run that is too long or goes wrong in a way the checker does not look for. The checker
does not look for: that a heap cell reused without a test (`fx_reuse_excl`), or an array
written without one (`fx_array_alone`), is held once, which `FX_CHECK_EXCL` tests at run time; which of the two scratch stacks a cell is
on (`FX_CHECK_FRAME`), as a run has a frame for each call; reading a field of the null an
aborted call returned; the witness a slot's `dup` goes through; the order of drops; code generation after it.

## Compiler export: deferred

`backend/FormalExport.scala`, written with these proofs, exported the compiler's
pure unit/bool fragment with single-parameter lambdas to `QTerm`;
`FormalExportSuite` compared that export with the fixtures of
`Integration/CompilerExport.lean`. Both are left out of the project (owner's
decision of 2026-11-25): the export read each binder's quantity through
`QuantityTable.of`, an accessor the compiler removed on purpose, and no accessor is
to return for tests alone. The export waits for the quantity work "B1", whose
signature-level quantity it will read. Until then the fixtures are unchecked from
the Scala side: they still build, and they prove facts about the Lean terms only.

## Correspondence and boundaries

`Ty.unit`, `Ty.bool`, `Ty.empty`, and `Ty.arr` model `UnitType`,
`PrimType("bool")`, the return-value aspect of `NeverType`, and pure `ArrowType`
in `compiler/src/main/scala/fixed/core/Types.scala`. Function application and
lexical binding model the simply typed fragment of `spec/type_system.md` §4.2
and §5.5. Explicit `absurd` represents empty elimination (§5.6); there is no
implicit subtyping rule. The core is monomorphic and nonrecursive. Its functions
can be copied and discarded. It contains no universe and no dependent types.
`Ty.fin n` and `Ty.vec n` stand for `u64 is below(n)` and a sequence of `n` cells; an
index term is no program, so `Indexed.lean` adds no evaluation to type equality.

This correspondence is a design mapping, not a verified translation. Neither
`Typer.scala` nor its unifier calls this checker. How `Quantity.lean` matches
`compiler/src/main/scala/fixed/qtt/Quantity.scala`, by reading only, is in the
header of `Quantity.lean`.

**Runtime safety and logical consistency need different scopes.** Fixed permits
`unreachable : !` and `impossible` constructor mappings that panic
(`spec/type_system.md` §5.6, §8.2). Thus the unrestricted source language already
has a closed expression of never type. That does not make its runtime type
system unsound, but rules out treating every source expression as a logical
proof. The core omits panic and general recursion. No termination theorem is
included yet. An empty effect row alone must not be assumed to certify totality
or panic-freedom in Fixed. `tested` and `assumed` properties must not enter the
logical context as proofs (`spec/properties.md` §7.7).

## Inspiration and next proof obligations

[BendTT](https://github.com/bendlang/bend/blob/main/paper/BendTT.pdf) ties its
metatheory to an executable checker and separates live from erased code. We
follow the checker-to-theorem connection. Its termination argument restricts
copying functions and recursive calls; Fixed permits reusable closures, so we
cannot import that argument or infer that `Type : Type` is safe here. We have
not ported or verified BendTT's mechanization.

[Koka's effect paper](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/koka-effects-2013.pdf)
connects effect typing with operational guarantees such as absence of unhandled
exceptions. The next extension should give Fixed computations explicit outcomes
(value, panic, operation request), latent arrow effects, and handler semantics;
prove preservation and progress with those outcomes. Fixed's rows are sets
(`spec/effects.md`), whereas this Koka paper permits duplicate labels. Row
operations must follow Fixed rather than silently adopting Koka's rules.

[Neut](https://vekatze.github.io/neut/overview.html) translates types into
copy/discard functions and uses them to linearize runtime use. For Fixed this
suggests a separate resource-aware target and a semantics-preserving translation
from the quantity-annotated core. The finite algebra and the small-core resource
machine are prerequisites; quantity-indexed elaboration and destination
construction still need proofs.

[Goose's specification](https://aardappel.github.io/goose/docs/goose_spec.html)
is the van Oortmerssen language cited in Fixed's memory spec, not the unrelated
Go verification project. Its stack, root, and outlives rules inform a later heap
and region invariant. The memory machines now formalize nested-frame containment,
heap ownership and borrow obligations, normal scope cleanup, recursive heap
fields, and concrete RC headers. Counted regions, frame/graph composition, and
compiler-generated memory operations remain outside these proofs.

The remaining work should proceed in independently checked extensions:

1. Products, sums, and positive recursive data with explicit folds. Prove their
   typing and reduction rules; separately prove normalization for the chosen
   logical fragment before admitting recursive proof definitions.
2. Effectful computations and handlers, including abortive `!` operations and
   single-shot resume. Resolve the quantity/effect interaction called out in
   OQ-Q5 before claiming resource preservation for handlers.
3. Capability dictionaries, `satisfies`, and representation selection. Show
   elaboration preserves types and selected representations fulfill obligations;
   address coherence before claiming equivalent elaborations behave the same.
4. Prove that the counted code `Counting/Check.lean` accepts makes only `legal` calls of
   `Memory/Runtime/Machine.lean`: an evaluator of counted code over the runtime heap, and
   the checker as total functions. Then add counted regions, and
   extend the checked quantity-indexed lowering to the actual compiler contexts.
5. Refinements and dependent parameters with a defined total proof fragment and
   checked evidence for `proved` properties. PBT acceptance supplies no evidence.
6. A checked elaboration boundary from the actual compiler's typed trees to the
   modeled core, followed by preservation through lowering and code generation.

Each extension must restate the theorem scope and keep the checker, operational
semantics, and proof obligations aligned. The current verified slice deliberately
leaves these obligations open rather than postulating their correctness.
