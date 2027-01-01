# Lean proofs

The directory
[`formal/`](https://github.com/Constructive-Programming/fixed/tree/main/formal)
holds a standalone [Lean 4](https://lean-lang.org/) project, with no external
library, that proves properties of small models of Fixed.

## What is proved

- **A small core.** For a simply typed calculus with unit, booleans,
  functions, conditionals, sequences and empty elimination: a reduction step keeps the
  type, a closed typed term is a value or can step, and no closed term has
  the empty type. The executable checker accepts exactly the typing rules.
- **Types indexed by sizes.** This part of the language is proposed and not
  built; the model came first. Sizes may be names, sums and products. Whatever
  the sizes are, a program that is accepted never reads a sequence out of
  bounds, although its reads have no check, and one code serves all sizes. The
  proof takes any prover that never proves what is false, and it needs every
  call to prove the premises of the function it calls.
- **Quantities.** The tables of 0, 1 and ω form a commutative semiring,
  and the join of exclusive branches is a lattice.
- **Abstract memory.** Frames keep only pointers to cells that outlive
  them, and a reset leaves nothing dangling; ownership tickets and scoped
  borrows release each obligation exactly once; recursive drops over exact
  reference counts free a cell at its last owner; a run of the core over
  that memory keeps it valid, scales captures by the closure's use and
  erases unused pure arguments.

- **Resuming handlers.** A direct delimited-continuation semantics and a
  yield-bubbling semantics agree on every expression and observation
  (`bubble_equiv`). A direct tail `resume` runs in place with no yield
  and no continuation frame (`tail_resume_equiv`). Multi-shot handlers
  return the expected values and nested tree, and their captured
  continuation chain is immutable across shots (`multishot_equiv`). An
  abort in a resumed shot unwinds without building frames and is caught
  by an inner reinstalled or enclosing handler
  (`abort_interacts_cleanly`). On one prompt, linear, multishot and
  abortive operations follow their own contracts, and the optimized
  mixed machine agrees with the uniform direct and yield-bubbling
  semantics (`mixed_ops_equiv`). Resumed code finds the nearest
  handler around `resume`, wherever and however often it is resumed
  (`finds_nearest`). Together with the ten continuation-cell
  and local `fx_kframe` theorems below, all 15 continuation theorems are
  audited for custom axioms in `formal/Fixed/Audit.lean`.

- **Handlers without a saved continuation.** Where each operation is
  followed by the rest of the subject as a function, as the compiler builds
  a handler whose rest it knows, a `handle` and a copy
  of its subject that runs the clause at the operation, with a call of the
  rest for each `resume`, reach the same outcomes on every stack
  (`local_clause_equiv` in `formal/Fixed/LocalClause.lean`). This covers
  any number of resumptions, also none, a failure that the `handle` catches
  in one of them, and a clause that fails after some. The copy finds the
  handlers that the subject found, except at a border (`uninstalled`,
  `uninstalled_needs_no_border`). Runs without an end are not covered.

- **A fold of a list in sight.** Where a function writes out a list and
  folds it, the compiler may run the loops of the `fold` itself and leave
  only the calls of its functions. For a small core language, what is left
  does the same operations in the same order, with the same value or failure
  (`read_eval` in `formal/Fixed/Spines.lean`). For any such list no loop and
  no cell is left (`fold_unfolds`), and the result is that of the recursive
  definition (`fold_correct`). Reference counts are not part of this model.

- **The runtime heap.** A model of the compiler's C runtime, function by
  function: moved fields, static and frame cells, fields filled after their
  cell is built, cells rebuilt in place. Whatever a program does within the
  ownership rules, no freed cell is touched, every count is exact, no cycle
  arises, and nothing is left once the program owns nothing. A frame cell's
  late field takes only what the cell could have held from the start, so a
  reset owes no release. The compiler builds lists and trees from such cells. A
  function may also build its result in its caller's frame: with two stacks,
  one for the result and one for its own cells, a return frees its own cells
  and nothing else, at any depth of calls. The compiler passes that place to
  functions it calls directly, for a cell that is in the result on every path;
  one that is taken apart and rebuilt in place, as a list is when it is folded,
  stays in the frame it was made in (`rebuild_ok`). A
  builder that fails part-way frees what it built. During cleanup
  every release is attempted once and no failure is lost. A multi-shot
  continuation is a normal counted cell whose slot 0 is the inner
  continuation and whose other slots are the live references of the
  yield point, with a `refs` bitmask. Capturing a frame moves those
  references into a fresh cell; preparing another shot duplicates only
  the head cell; resuming a unique shot (`rc == 1`) takes the cell apart
  zero-copy, resuming a shared shot (`rc > 1`) duplicates the moved
  children and decrements the head, and dropping an unresumed chain
  releases it without leak or dangling reference (`capture_ok`,
  `dup_shot_ok`, `resume_unique_ok`, `resume_shared_ok`,
  `drop_unresumed_ok`). Exclusive reuse of a value live across a yield
  is rejected as unsound (`excl_reuse_unsound`), guarded reuse works on
  both shots (`guarded_reuse_ok`), a `Frame` cell live across a
  reset dangles while a promoted `Heap` cell stays valid
  (`frame_across_yield_unsound`), a local `fx_kframe` frame survives
  deeper scope resets and is freed at the outer reset without counted
  leak (`local_kframe_reset_ok`), and a local frame cell holding a
  counted heap reference makes reset invalid while `Heap` promotion
  stays valid (`kframe_heap_ref_requires_heap`).

- **Parallel lanes.** The compiler computes the elements of a large array, and
  the subtrees of a tree, in parallel, a sum over a range or an array, and the arguments of a call after `par`. The model came before the code. A lane
  only borrows what existed before it started, and changes reference counts
  only of cells it made. Then no lane touches what another one writes, whatever
  the timing, and the counts need no atomic operations. Where an argument of `par` keeps an existing
  value in its result, the caller counts that reference before the lanes start. A lane that builds part of
  a tree for its caller does so in memory of its own, which is linked to the
  caller's when the lanes end; the caller then frees all of it at once. The result is that of
  the sequential program, and if several parts fail, the failure that comes
  first in that order is the one reported. A sum is cut into runs only if the way to combine is associative, and
  if one run fails the loop runs again in order (`Reduce.call_same`). A search for the first of the highest
  values is cut in the same way (`call_pick`). One for the first match could be (`call_first`); the compiler does not do so yet. A `race`, whose result does depend
  on timing, is not built; it will have an effect of its own, `Concurrent`.
  Lanes also free what a large array holds. A lane frees only what nothing else refers to, so
  no two lanes want the same cell (`once`), and the caller frees the rest (`ends_ok`).

- **A frame cell that borrows.** A cell on a frame may hold a heap value that
  it does not own, where the owner surely outlives the cell. The model shows
  that no step of the runtime looks at such a loan (`step_shown`). The value
  lives for as long as its owner keeps its reference (`loan_live`), even while
  callers build lists on the heap, or on a frame if nothing fills a hole that
  they can reach (`loan_live_spared`). It also lives across lanes that run in
  between (`loan_join`), and a lane cannot take
  it over (`lane_refuses`). The compiler makes such cells only in a program it
  compiles whole: from source, or from packages that a release link compiles
  again together. That it keeps to the conditions is checked
  on the counted code of every test program, not proved.

- **Reading a tree without owning it.** A function that only reads a tree may
  borrow it, even when a checked operation that can abort stands between its
  calls of itself: it returns the same value, or stops at the same error, reads
  no freed cell, and leaves the same memory once its caller has dropped the tree
  (`same_end`, `lent_safe`, `same_heap`). This holds wherever the tree lies. Where
  it lies decides the cost: a tree on a frame is freed with the frame in any case,
  while one on the heap lives longer when it is borrowed. Borrowing alone does
  not let the two calls run at the same time. So
  the compiler lends a tree to such a function where every call passes one that is
  on a frame. How it finds these functions is proved too, given where each argument
  comes from: at every direct call the value is on an open frame or static
  (`framed_lands`), so owning it would free nothing (`framed_free`). Test builds
  check this as they run: they stop where such a value is on the heap. That the
  function only reads the tree is proved of the inference that says so: no run
  stores or returns it, or writes a part of it in place (`hits_need`, `spare_reads`).
  The compiler then copies functions; that no copy does more is checked on every
  test program, not proved.

- **Returning a part without owning it.** A function that finds an element in an
  array can return it without counting a reference: the result lives as long as
  the array does, a caller that only reads it needs no count, and one that keeps
  it makes the reference itself (`result_live`, `read_same`, `take_drop`). So parallel
  lanes may call such a function on an array of strings that they share
  (`lane_same`). The compiler does this for every
  function that returns a part of what it borrows. That it places the counts as the
  model does is checked on every test program, not proved.

- **Values of several words.** The compiler and the runtimes compute the size of a
  type as the model does, and are tested against it.
  Every type has a size, also in code that is compiled once for all types: it
  computes the size from what it is told about its type parameters, and finds
  the same number as code that knows the type. A value of up to eight words
  then needs no memory of its own. A type that wraps one field has the size of
  that field, so [a wrapper costs nothing](cookbook/capabilities-not-data.md). The size follows the form of the type, as
  the number of its values does: `Maybe of A` is `A` and a tag, and needs no tag
  where `A` has fewer values than its bits can tell apart. The counts stay exact
  when such a value is shared, dropped or stored, and code that passes the
  address of a value does what code that passes the value does.

- **Bounded recursive inlining.** Over a first-order call-by-value ANF model
  with deterministic pure and trapping operations and fueled evaluation
  (`formal/Fixed/RecursiveInline.lean`): ANF splicing (`splice_equiv`),
  continuation splitting across `if` (`split_equiv`), once-only self-inlining
  (`inline_call_equiv`), the body of a helper in place of its call
  (`helper_equiv`), also of one through which a function calls itself, and
  replacing a later self-call with the result of a
  dominating pure deterministic call on the same argument
  (`share_dominating_equiv`) preserve values, traps, and divergence identically
  for duplicable values. Modular `BitVec w` affine identities
  (`affine_add_assoc`, `affine_add_sub_cancel`, `affine_fib_overlap`) justify
  symbolic offset matching, while counterexamples (`saturating_not_affine`,
  `effectful_share_differs`, `linear_resource_share_differs`,
  `trap_reorder_differs`) exhibit why saturating arithmetic, observable effects,
  linear/affine resources, and trap reordering are excluded. As with the other
  proofs, this verifies the modeled ANF rewrites rather than a verified
  translation of the Scala compiler or LLVM code generation.

- **First round of a loop apart.** Where every state that a round makes passes a
  check, the later rounds may leave it out (`formal/Fixed/FirstStep.lean`,
  `peel_equiv`). The loop gives the same result or fails in the same round, and
  one of no rounds gives what it was given (`peel_zero`). The ranges that the
  compiler computes for `+`, `-`, `*`, `/` and `%` hold (`mul_range`,
  `div_range`, `rem_range`). A counterexample (`unproved_start_differs`) shows
  why the first round keeps its checks. This is the model of the change, not of
  the Scala code or of LLVM.

- **Fixed-width bit manipulation.** Over `BitVec w` (`formal/Fixed/BitOps.lean`):
  poison-free safe-count LLVM shift lowering agrees with total `u64`-distance
  shifts (`safeShl_eq_total`, `safeLShr_eq_total`, `safeAShr_eq_total`,
  `safeDist_trunc_exact`); built-in unsigned mask and shift range facts
  (`and_le_left`, `and_le_right`, `and_255_bound`, `totalLShr_le_self`,
  `totalLShr_const_bound`) and bit-count bounds hold; `bitIndex` lowering agrees
  with zero-based lookup returning `false` at or above width (`bitIndexLowered_eq_spec`);
  lowest-set-bit extraction (`x &&& (-x)`) and clearing (`x ^^^ bit = x &&& (x - 1)`)
  disjointly partition any nonzero word, strictly decrease `countOnes` by one and
  advance bit positions strictly, so bounded `W`-step `foldSetBits` terminates
  without truncation, reconstructs the word under `or` and visits exactly
  `countOnes` bits (`foldSetBitsBounded_fuel_indep`, `foldSetBits_reconstructs`,
  `foldSetBits_visits_countOnes`); and rotations satisfy modulo-`W` reduction,
  exact `u64`-to-`iW` funnel-shift truncation (`rot_trunc_mod_exact`),
  shift-and-OR constant evaluation, round-trip inverses and population
  preservation (`rotr_rotl`, `rotl_rotr`, `popcount_rotl`, `popcount_rotr`). All
  35 theorems are audited for custom axioms in `formal/Fixed/Audit.lean`.

- **How features meet.** A check may go where its condition is known, and after a
  call one may rely on what holds where the call returns. A lane may rely only
  on what held before it started, or on what it tests itself. Every part has to
  end for lanes to give the sequential result, so `Diverge` may not enter one.
  A fold may be cut into runs if its operation is associative; a checked sum of
  unsigned numbers keeps its overflow then, and one of signed numbers does not.
  The rule for recursions with counters, or with lists that get shorter, accepts
  only recursions that end. An interface of a package has to name the witnesses
  and the releases that its importers need.

The model of the runtime heap is also tested against the runtime itself: about 181 000 of
its programs run on the C code, and on the GPU runtime compiled for the host, and every cell is compared after
every call.

## What is not proved

These are proofs about the models, not about the compiler. Nothing proves
that the compiler emits only programs that keep the ownership rules. That is
checked instead: a checker written in Lean, itself not proved, reads the
counted code of every program the backend's tests compile and follows each
reference from where it is made to where it is given up. It also checks which
values may lie in a function's own frame or in its caller's. The checker in turn
is tested: random small programs, most of them with a fault, run on the model
of the runtime's heap, and no program that breaks a rule there may pass the
checker. The machine that runs the small core still
uses an older, simpler heap: counts on every cell, children built before
their parents, and a cell for every closure. Values never built are in
no model, and of immediates and witnesses only the sizes are. The
compiler's lowering of general resuming clauses is not modeled; the
continuation runtime, its cells, the local `fx_kframe` area and the
yield-point memory barriers of `spec/memory_management.md` Rule PR9.4
are modeled (15 audited Lean 4 continuation theorems).
[`formal/Memory.md`](https://github.com/Constructive-Programming/fixed/blob/main/formal/Memory.md)
lists each gap with its rule of the specification.

## Building

With [elan](https://github.com/leanprover/elan) installed, which reads the
toolchain from `formal/lean-toolchain`:

```sh
cd formal
lake build
```

The build checks the proofs, the examples, and an audit of the axioms the
main theorems use; an admitted proof or a new axiom fails it.
`formal/conformance/run.sh` runs the model's programs on the runtime; it needs
clang. CI runs the Lean build, the runtime replay, the check of the compiler's
counted code, and the test of that checker
([how to run it](https://github.com/Constructive-Programming/fixed/blob/main/formal/README.md#counted-code)).
