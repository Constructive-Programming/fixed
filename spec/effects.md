# Fixed Effects

> Part of the [Fixed specification guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/specification.md) · [documentation guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/README.md).

**Status:** Draft v0.3.91
**Specifies:** algebraic effect declarations, the arithmetic effects, effect-row inference, handler semantics, and evidence-passing compilation for Fixed v0.4.4 source.
**Last revised:** 2027-01-02

**Changes from v0.3.90.** §3.6, "Compilation", as built: a failed check whose failure aborts branches to the way out of its function, with no test where the check holds. No program changes its result.

**Changes from v0.3.89.** §3.6, "Compilation", as built: a failed check in a package aborts to a handler that another package installs. Before, it ended the program there where the packages were linked as compiled, as by `fixed link --dev`, unless the package itself had a handler of an arithmetic effect.

**Changes from v0.3.88.** (User's requests of 2027-01-01.) Rule E3.6.k, "Proved exact": the prover removes `Rounding` where it shows that a value is exact, of a conversion, of `+`, `-`, `*` and `/` on floats and decimals, of `roundTo` and of `parse` of a literal text; what is proved exact performs no `Overflow` and no `DivideByZero` either. Before, no proof removed it. What the numbers of a type are, the type says itself, by `Precision` (`spec/stdlib.md` Rule S4.9.p). Rules E3.6.e.1 and E3.6.e.4: the effect summary table covers `Rounding` as the other two; and a call in a body of a `fn` whose effect is never removable, or that has no body, has an entry, that the conditions which lead to it do not hold, as an operation performed by name has, and neither has one under no condition. Rule E3.6.d, item 2: the prover bounds a product of two variables by the constants that conditions compare them with, or that bound their types, so `a * b` performs no `Overflow` under `a < 1000 && b < 1000`. Rule E3.6.e.7: a float that may be negative and is below an integer is, truncated, at most that integer. Rule E3.6.c: a literal with a point, an exponent or more digits than an `i64` has is, at a type parameter or a data type, the call of a member of `FromDecimal` (`spec/stdlib.md` §4.9), with that call's row; at a known type no literal performs `Rounding`, as Rule E3.6.k says, which `5 is Decimal64` did, as built; and `f64.fromI64(n)` and `f32.fromI64(n)` perform no `Overflow`, which they did.

**Changes from v0.3.87.** Rule E3.6.d, item 4: the elements of `FoldingSequence.indices(n)` are below `n`, also where the compiler chooses its type.

**Changes from v0.3.86.** Rule E8.8 holds for a value of a type parameter too. A row with no place for the read of one is no mismatch: the function takes no resource there.

**Changes from v0.3.85.** New Rule E8.8 (owner's decision of 2027-01-01, `docs/decisions/P15-reading-an-owner.md`): a row names the resources that the function reads from outside it.

**Changes from v0.3.84.** The third arithmetic effect, `Rounding` (owner's decisions of 2026-12-31: "the marker should be an effect `Rounding` and f32 and f64 can then also implement it", and every operation that rounds performs it, with "a hierarchy of these marker effects, so code doesn't get too verbose"). New Rule E3.6.k: `Rounding` marks a value that is the nearest one its type has; it has no operation, no handler and no cost, `+`, `-`, `*` and `/` on `f32` and `f64` perform it, and so do the conversions that may round; `rounded` marks a value and `nearest` gives one without the mark. `Arithmetic` now names the three. New Rule E4.5.f: an alias of several effects in a `with` clause is a group, of which a body performs any part. Before, `f32` and `f64` performed no effect, and `Arithmetic` was `W081` where a body performed one of its two. Migration: a function that computes with floats, or that adds in generic code, declares `with Rounding` or `with Arithmetic`.

**Changes from v0.3.83.** Rule E3.6.c: a satisfaction the prelude writes in Fixed for one of its data types performs what its body performs, as a program's does: a call of the member on that type (`x.negate()` with `x: Decimal64`) has the requirement's row less what the body's effect summary table removes (Rule E3.6.e.4). Before, such a call had the requirement's row. An operator or an integer literal at a data type is a call of the member it runs, and has that call's row (`-x` that of `negate`), as item 1 says; before, it had the requirement's row (`spec/stdlib.md` §4.9). `fromI64` is the member of the new `FromInteger` (`spec/stdlib.md` §4.9), `with Overflow`: on `BigDecimal` and `Decimal64` it performs nothing, since their bodies do not, while through a bound it has the requirement's `Overflow`. Before, `Decimal`'s own `fromI64` declared no effect.

**Changes from v0.3.82.** Rule E8.6: an argument for a parameter of a data type that stands in a row is compared as a row.

**Changes from v0.3.81.** Rule E3.6.d, item 5, written anew: what the step of an `unfold` keeps of the integers in its seed. New: an integer at any depth of the seed, not of the first level alone; a lower bound under a limit that is no constant, as the upper one was; the lower bound of a value that is multiplied and starts at an unknown one of an unsigned type; a next seed that a function makes, also one with `let`s and calls in it; one bad component no longer takes the bounds of the others.

**Changes from v0.3.80.** Rule E3.6.d, item 2: a name that a tuple, a nested or a struct pattern binds, or the pattern of a `let`, is a path of the value taken apart, as that of a flat variant pattern was, and the value may be a field of a binding. So `match p: (Pos.Pos(k), n) => n / k` knows the invariant of `Pos`. Rule E3.6.e, "The result of a `fold` of an `unfold`" (clarification, no rule changes): a branch of the step that returns a value it did not build shows nothing of the fields of that value, so there is no proof by induction. The compiler took the refinement as proved. Rule E3.6.d, item 5: which way a seed goes is what the static prover shows, in place of a list of forms.

**Changes from v0.3.79.** Rules E6.4.a, E6.4.b and E7.8, items 5 and 6 (owner's decision): resumed code finds the handlers that are current where `resume` is called, not those of the time when it was suspended. `resume` performs the row of its `handle`, which counts where it stands in a function: a function with a `resume` in it is no longer of a type without effects if the `handle` performs any. Before, the code found the old handlers, or none, and the program failed.

**Changes from v0.3.78.** Rules E3.5.c and E7.4, item 3 (clarifications, no rule changes): a direct tail resume inferred for one handler of an operation says nothing of its other handlers, also not of those in another package; and what a computation fills in place belongs to one shot. The compiler departed from both and gave wrong results.

**Changes from v0.3.77.** Rule E3.6.e.9 (owner's decision of 2026-12-30): a `fold` that passes on a data value keeps the sizes of its fields, too, and a `fold` inside a step is shown with the one around it.

**Changes from v0.3.76.** Rule E3.6.e.16, point 4: arithmetic in an argument of the generator (`spec/type_system.md` Rule 6.3.3) is computed by the test, and may need `Overflow` in the row of the function.

**Changes from v0.3.75.** Rule E3.6.e.9: the proof that a step of a `fold` keeps the size may take the size of what the step gets to be that of `init`, so a step may build its value anew.

**Changes from v0.3.74.** Rule E3.6.e.15, point 1 (owner's decision of 2026-12-30): what a call states of the size of its result is known where the call is written as an argument, too.

**Changes from v0.3.73.** Rule E3.6.e (owner's decision of 2026-12-30): a static member may refine its result, `-> Self is ofSides(w, h)`.

**Changes from v0.3.72.** Rule E3.6.e.15, point 4 (owner's decision of 2026-12-30): a refinement of a data value reads the size or the sides of a field known by a bound.

**Changes from v0.3.71.** New Rule E3.6.e.16 (owner's decision of 2026-12-30): a requirement on a parameter may name the effect of a call that does not prove it, `b: is Line + sameSizeAs(a) else OutOfBounds`.

**Changes from v0.3.70.** New Rule E3.6.e.15 (owner's decision of 2026-12-30): a refinement of a value known by a bound, by its size or its sides.

**Changes from v0.3.69.** Rule E3.6.e (owner's decision of 2026-12-30): a member of a capability may refine the parameters of a function it takes, as `Updating.tabulate` does; each satisfaction's body proves them. A function with refined parameters may be passed where the function type states as much. The positions of a `tabulate` hold of every type.

**Changes from v0.3.68.** Rule E3.6.e.3 (owner's decision of 2026-12-30): `OutOfBounds` too leaves the row of an operation by proof, that of a read whose position is in range (`spec/stdlib.md` Rule S4.16.e).

**Changes from v0.3.67.** Rule E3.6.d, item 5 (owner's request of 2026-12-30): in the step of an `unfold` too, a seed component that no recursive seed moves past its start is bounded by that start. Rule E3.6.e, "The result of a `fold` of an `unfold`": a refinement of it is proved by induction.

**Changes from v0.3.66.** Rule E3.6.d, item 5 (owner's request of 2026-12-29): a seed component may also go to a remainder by a constant, whose bounds are proved from the props of `Integral`.

**Changes from v0.3.65.** Rule E3.6.e.4: an `if` or a `match` has the values of its branches in every range goal, and `wrappingAdd`, `wrappingSub` and `wrappingMul` their exact value where it is in range, where only the goal of a read, the measure of a recursion and the result of a call had them. So `9 / (if i < 4: 3 else: 5)` performs nothing. Rule E3.6.d, item 2: a field read of a call, of an `if` or of a value built in place knows the invariants of the type, or the arguments of the constructor. A `bool` field is read in a condition, and a `let` of a constructor call knows the fields. Rule E3.6.e.6 follows.

**Changes from v0.3.64.** Rule E4.7 (owner's decision of 2026-12-30; not built): `race` cancels the side that did not end first.

**Changes from v0.3.63.** Four kinds of fact that were lost (owner's request of 2026-12-30, gaps 12, 20, 21 and 25 of `docs/feature-matrix.md`). Rule E3.6.e, "When the prover runs": a type that is not known where an operation, a literal or a proof needs it is the one that the round before solved, so `once(5, (k) -> if k == 0: 0 else: k - 1)` is judged at the type of `k`. Before, an operation was judged at every integer type, and float operations, literals of generic code and proofs about arrays each had a rule of their own. Rule E3.6.d, item 4, and Rule E3.6.e.11: what is known of the elements of an array that `tabulate` fills, or that a type states, is known of the element that a `fold`, a `map` or `a.at(i)` takes, as it was of a `List`. Rule E3.6.d, item 2: a quotient and a remainder by a constant are related to each other as those by a variable are, also in a condition and a refinement. Rule E3.6.d, item 3: a refined result that a `let` binds is a premise of every goal after it, also of one that does not name it. For a generator made of others see `spec/properties.md` Rule P3.4.

**Changes from v0.3.62.** Rule E3.6.e.13 is replaced (owner's decision of 2026-12-30: "Integral should NOT be enough to remove any effects, it just means its not a Decimal"): a bound removes no effect, whatever laws it has. What v0.3.61 said of a type parameter as a range of integers with 0 to 127 is withdrawn, in Rules E3.6.c, E3.6.d, E3.6.e.4 and E3.6.e.12 too. It let a program's type with a wrong conversion read outside an array. Rule E3.6.e.12, item 1: a literal is no number for the prover at a type parameter either, where a bound on `Integral` had made it one.

**Changes from v0.3.61.** New Rule E3.6.e.14, and Rule E3.6.d, item 2 (owner's request of 2026-12-30, gap 9 of `docs/feature-matrix.md`): what holds at each call of a nested `fn`, or of a lambda bound by `let`, holds in its code; what holds where a nested `fn` is declared holds in its body; and the code after an `if` with a branch that does not return knows the condition of the other. Before, such operations kept their effect, and a refinement or an invariant there was `E107` or `E111`.

**Changes from v0.3.60.** New Rule E3.6.e.13, and Rules E3.6.c, E3.6.d, E3.6.e.4 and E3.6.e.12 (owner's request of 2026-12-30, gap 6 of `docs/feature-matrix.md`): the prover reads a type parameter whose bound reaches `Integral` as integers of an unknown range. Conditions, refinements and invariants in a generic body remove the effects of its operations, a literal from 0 to 127 performs nothing there, and a call reads the entries of a generic function at the types it passes. Before, each such operation and literal performed its effect at every type.

**Changes from v0.3.59.** New Rule E3.6.e.12, a correction: a refinement among the bounds of a type parameter, `N is Numeric + between(0, 150)`, is an obligation at each call. Before, a call was accepted whatever it passed.

**Changes from v0.3.58.** Sections 3.6, 6.4, 7.1–7.4, 7.7–7.8 and "Lanes": bounded-unfold seed invariants (`UnfoldBounds`, Rule E3.6.d); handler evidence entries are persistent 6-slot `fx_header` linked-list cells (`effect`, `op`, `clause`, `next`, `rest`, `seq`) with O(1) counted snapshots (`fx_ev_snapshot`/`fx_ev_restore`), no stack handler frame and no prompt field, statically gated and stripped when unused (`DirectEvidence`, `stripUnusedEvidence`); capturing clauses dispatch with `fx_yield_start_op` (direct scalar operation dispatch, zero heap allocation for 0/1 scalar args) or `fx_yield_start`, and `Yields` splits yielding functions into continuation frames dispatched by per-site monomorphic `fx.resume.<site>` (whole-program) or link-tagged closures (`ClosureLink`, package mode); a lane may install and handle its own local capturing/multi-shot handlers (`tabulate`, `par`) because yield and `fx_kframe` state are thread-local and reset on lane abort (`lane_try`), while only unhandled resuming effects escaping a lane are `E113`.

**Changes from v0.3.57.** Sections 3.1, 3.5, 6.4 and 7.4–7.8: three resumption contracts, `linear`, `affine` (the default for an unmarked resumable operation) and `multishot`, both per operation in a plain mixed effect and as enforced uniform effect contracts; declaration consistency rules are `E083`. A declared contract is part of the package ABI (Rule CM7.1); a locally inferred direct tail resume lowers direct-style without strengthening it. Multi-shot continuations use lazy yield-bubbling into Perceus continuation cells (`fx_prompt_next`, `fx_yield_*`, `fx.resume`, lazy `fx_ev_snapshot`/`fx_ev_restore`, prompt-indexed nested handlers), with zero overhead in non-yielding functions. Closes OQ-E1.

**Changes from v0.3.56.** Rules E3.6.e.1 and E3.6.g: the number of elements is `Sized.size`, which declares no `Overflow` (`spec/stdlib.md` Rule S4.14.a); `Sequencing.length`, which did, is gone, and a `List` is no exception any more.

**Changes from v0.3.55.** Rule E3.6.e.4, a correction: an effect that a `release` of the program may perform is never removable. A call whose table proved every entry lost the effect although the callee also released a value, so the caller could abort by an effect it did not declare. An effect that a function declares and its body does not perform has no entry to prove, at a call of a `fn` as at one of a member: the rows are those of before, found in fewer rounds.

**Changes from v0.3.54.** Rule E3.6.e.11 (new; owner's decisions of 2026-12-28): a refinement of the elements of an array, `Array of u8 is ascii()`, and where it is shown. Rule E3.6.e.2: `String.fromUtf8` needs no second function, since the proof removes its `Decode`.

**Changes from v0.3.53.** Rule E3.6.e: the results of the prelude's range goals come with the compiler. No row changes.

**Changes from v0.3.52.** Rule E3.6.e: the prelude's bodies are typed once, and its range goals are no longer recorded in a package's `props.lock`. No row changes.

**Changes from v0.3.51.** Section 7: flat values are built (`spec/compilation_model.md` Rule CM3.9).

**Changes from v0.3.50.** Owner's decision of 2026-12-27 (`docs/decisions/P12-effect-rows.md`, which replaces P6 D14): a row of effects is an ordinary part of a type. New Rules E8.5 (the unnamed row variable), E8.6 (rows are compared wherever function types are) and E8.7 (a function that is not at hand and may perform one effect for two handlers). Rule E5.5.a follows from them. Rule E7.8 says how handlers reach a function value; before, the value captured their evidence. Rule E5.5.b (confinement) is removed: no function value depends on a handler that its type does not tell of. Rules E4.3 and E4.4, §8.3 and §10.1 follow. Before, a function in a list, or one that takes a function, could be called in another way than its type said, and ended the program with a segmentation fault.

**Changes from v0.3.49.** Rule E3.6.d, item 4: the `unfold` of `spec/type_system.md` Rule 7.4.b.

**Changes from v0.3.48.** Rule E8.4.b: the row of a function type that owns type parameters (`spec/type_system.md` Rule 5.1.4) has `Cleanup of T` for each of them, written or not.

**Changes from v0.3.47.** Section 7: an entry passes a flat value as `spec/compilation_model.md` Rule CM3.9 says (not built).

**Changes from v0.3.46.** The same decision. Rule E3.6.e: a refinement on a parameter of a function type may name an earlier parameter of that type.

**Changes from v0.3.45.** The same decision. Rule E3.6.d, item 2: an equality of two data values that is known to hold states what Rule P3.2.b of `spec/properties.md` says of their fields. Rule E3.6.e, a correction: a call of a static member of a data type, `Key.make(5)`, was read as a constructor call where a refinement names a field of its argument, so a refinement was taken as proved that did not hold; it is a value of which only its type and the refinements of its result are known.

**Changes from v0.3.44.** The same decision. Rule E3.6.e: the result of a capability's method may be refined, which each body proves and each call takes; a member that restates a parent's adds no refinement, which is a correction: a call through the parent did not prove one, so a body could divide by zero without a check. Capability props: `spec/properties.md` Rule P3.1.a.

**Changes from v0.3.43.** Owner's decision of 2026-12-27 (`docs/decisions/P11-metaprogramming.md`, level 0). Rule E3.6.e.4: a call of a member whose body is known takes a table, as a call of a `fn` does, and an entry reads the fields of a data parameter. Rule E3.6.d, item 2: a callback of the derived `fold` or `para` knows the invariants of the value whose fields it takes.

**Changes from v0.3.42.** Rules E3.6.d, item 2, and E3.6.e.4 (owner's request of 2026-12-26): a `match` on a condition states the condition as an `if` does; `wrappingSub` has its exact value where that is in range, as `wrappingAdd` and `wrappingMul` have, and the three have it in the measure of a recursion and in the result of a call too.

**Changes from v0.3.41.** Rule E3.6.e.10 (new; owner's request of 2026-12-26): the conversion of a `u64` proved below 2^63 to a float, or of a float to one, is that of a signed integer. Rule E3.6.e.6: the limit of 2^63 is that of the count and the sides of a `tabulate` that runs its lambda, and so of the positions.

**Changes from v0.3.40.** Rules E3.6.b to E3.6.d (owner's request of 2026-12-26): the conversions between integer types are built (`spec/stdlib.md` Rule S4.9.l). One that every value of its source fits performs nothing, and the prover removes the `Overflow` of any other as that of an operator.

**Changes from v0.3.40.** Rule E4.7: `par` takes the place of `both`.

**Changes from v0.3.39.** Rule E4.7 (new; owner's decision of 2026-12-25; not built): `Concurrent` is the effect of a program whose result depends on timing, such as a `race`. §7, "Lanes": a lane may perform abortive effects (`spec/quantities.md` Rule Q5.13.a.1).

**Changes from v0.3.38.** Rule E3.6.e.9 (new; owner's request of 2026-12-24): the size of what a `fold` passes from step to step. Rule E3.6.e: a refinement that names `self` is a premise in the body of a satisfaction, but for a type with an `at` of its own, and a proof takes the size of what `tabulate` and `set` give on every type.

**Changes from v0.3.37.** Rule E3.6.e, "The places a refinement is established" (owner's decision of 2026-12-24): a parameter of a capability's method may be refined, and the refinement may name `self`. A refinement's argument may be a value of a bound that has a size.

**Changes from v0.3.36.** Rule E3.6.d, item 1: a constant remainder whose quotient does not fit is `T025`, as the operation is `Overflow` at run time. Before, `MIN % -1` compiled to an undefined machine operation.

**Changes from v0.3.35.** Rule E3.6.d, item 2 (`docs/decisions/P9-algebraic-props.md`, stage 5): what is true of a quotient and a remainder by a variable is stated by the laws of division of `Integral` (`spec/stdlib.md` Rule S4.9.k).

**Changes from v0.3.34.** Rule E3.6.d, item 2 (`docs/decisions/P9-algebraic-props.md`, stage 4): what multiplication makes true of a product is stated by props of the prelude (`spec/stdlib.md` Rule S4.9.k.1), which products of three or more factors match too. Rule E3.6.e, "Where a refinement is established": a `let` that names a value, or a field of one, is that value.

**Changes from v0.3.33.** Rule E3.6.e, "Where a refinement is established" (`docs/decisions/P9-algebraic-props.md`, stage 3): on a parameter whose argument is another parameter, on a parameter of a function type, on a result, and on a data type; a refined parameter of a `pub fn` is `E107`. Rule E3.6.d, item 2: a product of three or more factors of unsigned types is not negative.

**Changes from v0.3.32.** Rule E3.6.d, item 2: the props at the top level are premises, by the instances that match the goal (`spec/properties.md` Rule P7.2.c).

**Changes from v0.3.31.** Rule E3.6.d, item 2: a product with a factor that a premise equates with a constant is one of the products that have premises.

**Changes from v0.3.30.** Rule E3.6.e.5: a call proves an entry with the fields of its arguments, those that only an invariant names among them, each at its own type.

**Changes from v0.3.29.** Rule E3.6.e.6 (`docs/plans/phase-5.1-numeric-arrays.md`, slice S10): the positions of a `tabulate` are among the premises, with their limit of 2^63 (`spec/stdlib.md` Rule S4.16.e).

**Changes from v0.3.28.** Rule E3.6.e.8 (new; `docs/plans/phase-5.1-numeric-arrays.md`, slice S9): an operation proved to fit its type is compiled as one that cannot overflow, which the optimiser relies on.

**Changes from v0.3.27.** Rule E3.6.e.7 (new; `docs/plans/phase-5.1-numeric-arrays.md`, slice S8): the truncation of a float that conditions bound has no check, and the integer is known to be below the one the float was compared with; its effect stays.

**Changes from v0.3.26.** Rule E3.6.e.6 (new; `docs/plans/phase-5.1-numeric-arrays.md`, slice S7): an operation has no check where a proof with the premises of a read shows that it fits, in its body or at a call; its effect stays. Rule E3.6.d, item 2: a lemma for a square. Rule E3.6.e.4 follows.

**Changes from v0.3.25.** Rule E3.6.e.5 (`docs/plans/phase-5.1-numeric-arrays.md` §4.5): a read of a `Grid` has entries, and the table states the width and height of a grid the `fn` returns. Rule E3.6.d, item 2: a quotient or remainder by a variable is read in every premise, an invariant's among them; the goal of a read takes `wrappingAdd` and `wrappingMul` as the sum and the product where they are in range.

**Changes from v0.3.24.** Rule E3.6.e.5 (new; the same slice): entries for reads, and the size of a result. Rule E3.6.e.4: the names of a tuple pattern equal the components of a tuple.

**Changes from v0.3.23.** Rule E3.6.e.4: a result of more than 200 comparisons is not stated.

**Changes from v0.3.22.** Rule E3.6.d, item 2 (the same slice): products of variables have lemmas, and the quotient and the remainder of a division by a variable are premises. Rule E3.6.e.4 follows.

**Changes from v0.3.21.** Rule E3.6.e.4 (`docs/plans/phase-5.1-numeric-arrays.md`, slice S5b): the table states the result of a `fn` whose body is an `if` or a `match`.

**Changes from v0.3.20.** Rule E5.4: `OutOfBounds` (`spec/stdlib.md` Rule S4.16.b) joins the effects `main` may leave unhandled; the runtime ends the program with status 101 and the position of the operation.

**Changes from v0.3.19.** Rule E3.3.a specifies borrowed inspection and clause-exit cleanup of suppressed resource payloads. Rule E8.4.a covers mixed rows with an empty remainder.

**Changes from v0.3.18.** Rule E3.3.a (item 52, `docs/plans/resource-ownership.md`): the `Fail.fail` clause that receives a failure reads the failures suppressed on it with `Fail.suppressed()`, a `List of SuppressedFailure` in occurrence order; an entry gives its instance's name (`effectName()`) and its payload at the `E` of an expected `Maybe of E` (`payload()`), `Just` only for an entry of exactly `Fail of E`. No syntax is added; a lookup outside such a clause is `T009`.

**Changes from v0.3.16.** Rule E3.6.e: range goals are recorded as `goal` records of the versioned JSON Lines `props.lock` (`spec/properties.md` Rule P7.1.b), with lossless filenames and keys, reasons, deterministic order, legacy migration, strict malformed-input rejection, a stable sibling lock and atomic replacement.

**Changes from v0.3.15.** §5.3 (owner's decision of 2026-12-16, "55-1: A"): the body of each suggested clause is `...`, to be written (`spec/pattern_matching.md` Rule M6.4.c).

**Changes from v0.3.14.** §5.3 (owner's decision of 2026-12-16, "point 3: A"; the coordinator's queue, item 55): a handler that misses an operation is `E093` in the compiler too (it was `T018`), with the clause heads to paste.

**Changes from v0.3.13.** No rule changes. Two rules the compiler does not have yet say so, as the plan already did: Rule E4.5's `E084` (an alias that mixes capabilities and effects) and Rule E3.6.h's `widen` with `T026`.

**Changes from v0.3.12.** Rule E3.6.d, item 2, as built: an earlier case's guard is also a premise where the scrutinee is a binding typed only by bounds (`let r = u8.parse(s)` matched with `Parsed.Ok(v)`), each variant pattern read as the data type it names; before, such a `match` had no premise and a later case's range goal stayed open (coordinator's queue, item 45).

**Changes from v0.3.11.** Rule E4.5.c.1: a clause that names an alias of several effects is `E086`, an effects code; it was numbered `E097`, which is the code of variant patterns of two data types at one place (`spec/pattern_matching.md` Rule M6.1). Not built (`docs/plans/implementation-plan.md` row 41).

**Changes from v0.3.10.** Rule E3.6.d, item 2 (owner's decision of 2026-12-01, "the invariants of a data type are checked where a value is built"): the invariants of a data type are premises of a range goal wherever it names a field of a value of the type, as built; every site that builds a value is checked (`spec/properties.md` Rule P3.2.a).

**Changes from v0.3.9.** Rule E3.6.d, item 2 (owner's decision of 2026-11-30, item 8): an earlier `match` case's guard is a premise of a later case, which holds that the earlier pattern did not match or its guard was false, with the earlier case's binders read as paths of the scrutinee.

**Changes from v0.3.8.** Rule E3.6.g, prop bodies (owner's decision of 2026-11-30, item 6): a call in a prop body takes its callee's effect summary table, and a builder's elements, and enters the rounds; an arithmetic effect it keeps is `E103`, since nothing in a prop may abort. Rule E3.6.e.3: `E103`, like `E080` and `E107`, does not end the rounds.

**Changes from v0.3.7.** Rule E3.6.g, prop bodies (owner's decisions of 2026-11-26, evening, and 2026-11-27): an operation of a prop body has its operand type's meaning and must be shown free of `Overflow` and `DivideByZero` by Rules E3.6.b and E3.6.d, or it is `E103`; its range goals are decided and recorded; the mathematical integers of point 8 of 2026-11-25 are retired.

**Changes from v0.3.6.** Applies decision P8 (`docs/decisions/P8-pbt-repositioning.md`) as the owner amended it on 2026-11-25: the status `tested` is retired and `fixed verify` with it (Rules E3.6.e, E3.6.g, §11); finite enumeration runs in the static prover at the package compile (`spec/properties.md` Rule P7.3). Rule E3.6.g: a prop body's integer operations decide no range goal and perform nothing; its integers are mathematical (owner's point 8, replacing the sketch of a prop proved together with the range of each operation).

## 1. Scope

This document specifies Fixed's algebraic effect system end-to-end: declarations, the type-level effect-row machinery, the inference algorithm, the runtime semantics of handlers, and how all of the above is compiled to evidence vectors. It covers:

- How `effect E: fn op(...) -> T` declarations are typed (§3).
- The arithmetic effects `Overflow`, `DivideByZero` and `Rounding` (§3.6).
- What an **effect row** is and how `+` composes them (§4).
- The inference algorithm that derives a function's `with` clause from its body (§5).
- The operational semantics of `handle SUBJECT: clauses` (§6).
- The runtime mechanism — explicit evidence vectors, indirect-call dispatch, continuation capture (§7).
- How effect rows participate in polymorphism (§8).

It does **not** specify:

- The base type system or capability machinery — see `spec/type_system.md`.
- Resume's quantity and resumption contracts beyond a brief recap — see `spec/quantities.md` Rule Q5.11 and §3.5 here.
- Memory of handler-captured continuations, abort resets and continuation cells — see `spec/memory_management.md` §14.
- How `!` (the never type) is typed beyond the effect-relevant rules — see `spec/type_system.md` §5.6.

## 2. Dependencies and theoretical basis

- `spec/syntax_grammar.ebnf` v0.4.29 — `EffectDecl`, `EffectMember`, `WithClause`, `EffectRow`, `EffectBound`, `HandleExpr`, `HandlerClause`, `resume` keyword.
- `spec/type_system.md` v0.4.x — Rule 4.1 (typevar introduction), §5.6 (`!` type), §9 (brief reference forwarding to this doc).
- `spec/quantities.md` v0.6.33 — Rule Q5.11 (`resume` quantity by resumption contract), Rule Q7.4 (handler invocation and capture quantities), Rule Q7.6 (multi-shot resource ownership barrier).
- `spec/compilation_model.md` — evidence as a hidden parameter (Rule CM4.3), clone keys (Rule CM5.1).
- `spec/memory_management.md` v0.5.74 — Rule MM4.1 (regions), §14 (handler memory and continuation cells), §20.1 (escape sets).
- `spec/diagnostics.md` — `inspect` and `trace`, which are not effects (Rule E4.6).
- Plotkin & Pretnar, *"Handlers of Algebraic Effects"*, ESOP 2009. The model.
- Leijen, *"Type Directed Compilation of Row-Typed Algebraic Effects"*, POPL 2017. The evidence-passing compilation strategy Fixed adopts.
- Xie & Leijen, *"Generalized Evidence Passing for Effect Handlers"*, ICFP 2021. Refinements used in Koka, the closest production reference.

## 3. Effect declarations

### 3.1 Syntactic form (recap)

```fixed
("linear" | "affine" | "multishot")? effect E [of OfArgs]:
    ("linear" | "affine" | "multishot")? fn op1(args) -> T1 [with EffectRow]
    ("linear" | "affine" | "multishot")? fn op2(args) -> T2
    ...
```

Per the grammar (v0.4.29, `EffectModifier`, `EffectDecl` and `EffectMember`), an effect and each of its operations may carry an optional resumption modifier: `linear`, `affine` or `multishot`. A uniform effect modifier applies to every operation of the effect; in a plain `effect` each operation declares its own contract. Per the grammar (since v0.4), each operation also has the shape of `InstanceMethodDecl`: it may carry `TypeParamsHint?`, `FnParamList?`, a return type via `->`, and an optional `WithClause?`. Effect members are abstract — they declare what operations exist; the *handler* supplies the actual implementation. Section 3.5 defines the three contracts, the consistency rules (`E083`), and the difference between a declared contract and a locally inferred direct tail resume.

### 3.2 Operation typing (Rule E3.2)

Each operation declared inside `effect E:` is treated as a method on the effect type. A call site `E.op(args)`:

1. Type-checks the arguments against the operation's parameter types.
2. Adds `E` (with its `of` arguments resolved against the call-site context) to the caller's inferred effect row (§5.1).
3. The expression's type is the operation's declared return type.

```fixed
effect Console:
    fn printLine(msg: String) -> ()
    fn readLine -> String

// Console.printLine("hi")     : ()      with Console
// Console.readLine             : String  with Console
```

### 3.3 The `!` return type and abortive operations (Rule E3.3)

An operation declared with return type `!` (the never type) is **abortive**: it transfers control to its handler clause and never returns to the call site.

```fixed
effect Fail of E:
    fn fail(error: E) -> !
```

A handler clause for an abortive operation **must not** call `resume` — there is no continuation to resume. The clause body's value becomes the result of the surrounding `handle` block. The typer enforces this:

- Inside the clause body for an abortive operation, `resume` is a compile error.
- The clause body's value type must match the `handle` block's expected type.

This is what makes `Fail` ergonomically usable as exceptions: throwing transfers control directly; the handler returns a final value without re-entering the failing path.

**Rule E3.3.a (Suppressed failures).** While a cleanup runs for a pending failure, a failure that escapes it is suppressed on the pending one, in occurrence order, repeats included; the pending failure keeps its instance, payload and handler (`docs/plans/resource-ownership.md`, "Failure precedence and suppression"). The clause of the prelude's `Fail.fail` that receives a failure reads those with `Fail.suppressed()`, a compiler intrinsic, not an operation: it performs no effect, and existing handlers ignore it.

1. `Fail.suppressed()` is typed only where `Fail` names the prelude's effect, inside the body of a `Fail.fail` clause, lambdas included; it reads the failure of the innermost such clause. Elsewhere it is `error[T009]`: in no clause, in the clause of another operation, or in a nested `fn` of a clause. A program's own effect named `Fail` has no such call (`T001`).
2. The result is a `List of SuppressedFailure` in occurrence order, empty when nothing was suppressed. Entries are opaque. Repeated reads in a clause see the same snapshot. Nested clauses have independent snapshots. The list may escape and retains instance names and ordinary payloads. Keeping or copying an entry never transfers ownership of a resource. The primary payload belongs to the receiving clause parameter (Rule Q7.6.a).
3. `e.effectName()` is the name of the entry's effect instance (`Fail of IOError`); `Fail` alone where the instance was not known where the failure was raised.
4. `e.payload()` requires an expected `Maybe of E` with `E` known, else `T002`. It yields `Just` only for the exact instance `Fail of E` (Rule E4.2), and `Nothing` for a different instance. Unknown instance identity follows Rule E6.1.a. An ordinary payload is shared. If `E` carries an ownership obligation, the projection is a borrow under Rule Q7.6.b, including through the `Maybe` wrapper. A program's own members with these names remain ordinary members.
5. The compiler retains each suppressed ownership obligation until the receiving clause exits, even when the clause never calls `Fail.suppressed()`. Inspection does not perform cleanup. A resource projection requires proof that the entry belongs to a still-active receiving clause. An escaped snapshot alone supplies no such proof. The compiler must preserve exact instance identity through generic calls and specialization.
6. Run pending payload cleanups on normal and abortive clause exit, while their handler evidence is available. Release each still-owned mandatory payload once in reverse acquisition order. Keep the order of the failure log independent of the order of cleanup. A failure escaping cleanup joins the pending failure in occurrence order, including repeats. Its own payload is subject to the same rule. Never restart a release already attempted or re-enter the clause that is leaving.
7. Apply first-failure precedence to the outcome leaving the clause. If the clause is already aborting, append subsequent failures to that abort. If it has recovered and produced a result, the first failure of exit cleanup becomes the outgoing primary and subsequent failures are suppressed on it. Protect an undelivered owned result under Rule Q7.6. A previously returned snapshot is unchanged. The enclosing effect row must account for the cleanup effects, including transitive ones and any required `Diverge` (Rule 7.4.h.1).

A handler selects a clause using the primary failure alone. If that failure passes through a handler, its suppressed failures and their cleanup obligations travel with it, even when that handler covers their instances. For example, a clause for `Fail of H` cannot intercept an `H` suppressed on a primary `Fail of String`. The clause that receives the string must still arrange cleanup of `H`. A residual effect row alone may therefore omit information needed for cleanup. Preserve that information across calls without adding a catchable primary instance.

### 3.4 Parametrized effects

Effects may carry `of` type arguments (per `CapOfParams` in the grammar):

```fixed
effect Fail of E:
    fn fail(error: E) -> !

effect Channel of A:
    fn send(value: A) -> ()
    fn receive -> A
```

`Fail of String` and `Fail of i64` are **distinct effects** for inference and handling purposes. Identity is by name × `of` arguments (§4.2).

### 3.5 Resumption contracts: linear, affine and multishot (Rule E3.5)

Every non-abortive operation has one of three **declared resumption contracts**:

| Contract | `resume` may run | Clause and continuation rules | Quantity of `resume` |
|---|---|---|---|
| `linear` | exactly once, as the direct tail action, on every feasible path | no continuation capture; checked by Rule E3.5.a–c; `E083` | 1 (Rule Q5.11) |
| `affine` | zero or one time on every path | capturing closure allowed only where the compiler establishes at most one local invocation; escape or second use is `E072` (Rule Q5.11.a) | 1 (Rule Q5.11) |
| `multishot` | zero, one or many times | captures may be called repeatedly and may escape; continuation cells are shared Perceus cells (`spec/memory_management.md` §14) | ω (Rule Q5.11) |

Abortive operations (`-> !`, §3.3) have no resumption contract and `resume` is never legal in their clauses.

**Where a contract is written.** A plain `effect` may give each operation its own modifier: `linear fn`, `affine fn`, `multishot fn`, or none. An unmarked resumable operation defaults to `affine`; an unmarked `-> !` operation remains abortive. A uniform `linear effect`, `affine effect` or `multishot effect` applies its contract to every operation and is enforced:

- A written operation modifier that matches the uniform effect modifier is redundant and allowed.
- A written operation modifier that differs from the uniform effect modifier is `E083`.
- An explicit `linear`, `affine` or `multishot` modifier on an abortive `-> !` operation is `E083`.
- An unmarked `-> !` operation is allowed in a plain, `affine` and `multishot` effect and is `E083` in a `linear effect`.
- Stacking two modifiers on one effect or operation is a parse error, `P002` (grammar).

A computation may invoke an operation zero, one or many times. Effect rows remain sets (Rule E4.1); two occurrences of the same effect in a sequence require one row entry. A mixed effect carries all three resumption contracts and abortive operations at once:

```fixed
effect Search:
    linear fn visited(node: u64) -> ()
    multishot fn choose() -> bool
    affine fn hint() -> u64
    fn prune -> !
```

`Search.visited` must resume exactly once in direct tail position (`E083` otherwise); `Search.choose` may resume any number of times and may capture or escape its continuation; `Search.hint` and any unmarked resumable operation are affine at most once per path (`E072` otherwise); `Search.prune` is abortive and never resumes. In one handler, each operation is checked against its own declared contract.

A linear contract promises that each invocation of a linear operation resumes its caller exactly once in tail position. A computation may invoke the operation zero, one or many times; each invocation has its own clause and continuation.

```fixed
linear effect Tick:
    fn tick -> ()

fn twice() -> () with Tick =
    Tick.tick()
    Tick.tick()

fn run() -> () =
    handle twice():
        Tick.tick() => resume(())
```

The clause runs twice, each time with a fresh continuation. The contract starts at dispatch, after the operation's arguments have been evaluated, and ends when control returns to that call site. It imposes no termination requirement on the remaining subject. The normal-completion `return` clause has its own row (Rule E6.6) and no resumption obligation.

**Declared contract versus locally inferred implementation.** The declared operation contract (or the uniform effect contract) is part of an effect's package ABI: it travels in the interface JSON as the effect `modifier` and per-operation `resumption`, participates in the declaration's SHA-256 identity, and a caller or handler in another package may rely on it (Rule CM7.1). Separately, the compiler infers whether a particular handler clause is a direct tail resume, including for an `affine` or `multishot` operation whose clause happens to be `resume(v)` in tail position. A known handler installation or specialized callback with a verified direct tail-resume clause is lowered direct-style (Rule PR9.2) and allocates no continuation cell or handler snapshot; that inferred fact applies only to the implementation and evidence checked and never strengthens the operation's public contract. An `affine` or `multishot` operation remains resumable at its declared contract at every indirect or unknown call site.

**Rule E3.5.a (Checking a linear declaration and its handlers).** Every operation of a declared `linear effect` or declared `linear fn` must return a value; a uniform `linear effect` with an unmarked or explicitly modified abortive operation is `E083` (above). Check every handler, even if the operation is never called. On every feasible path the last action of its clause must be a direct `resume(v)` targeting that invocation. Check both arms of an `if`, all reachable `match` bodies and guard fall-through, and the final expression of a block. Earlier expressions, conditions, guards and the evaluation of `v` must satisfy Rule E3.5.b and must not resume this invocation. A nested handler's resume belongs to its own clause. Returning without resuming, zero resumptions, doing work after resuming, or capturing the continuation even in a locally called closure violates this contract. Ordinary single-shot errors on an `affine` or unmarked operation still use `E072` (Rule Q5.11.a). Report `E083` for contract failures of a declared linear operation, without duplicating an `E072` for the same use.

**Rule E3.5.b (Control before resumption).** The compiler must establish that evaluation reaches the tail resume without suspending, transferring control out of the clause, diverging or panicking. Check the transitive computation, including calls, operations' own additional effects, invoked callbacks and implicit checks. Pure total work and operations with verified linear contracts qualify. Reject residual abortive effects, `Diverge`, possible language panics and unresolved general effects. Only established facts may exclude a path or discharge a check. A locally handled computation qualifies only when its whole evaluation is proved to return normally without capturing or suspending control. Row subtraction alone proves neither property.

Use instantiated rows and verified summaries at calls. An unknown callback or open row needs evidence sufficient for this guarantee. A latent effect of a returned function counts when invoked. Creating the function still obeys the continuation-capture restriction. Compute recursive summaries conservatively, with independent termination evidence. Failure to establish the guarantee for a required clause is `E083`. The usual language assumptions about trusted declarations and the host apply.

**Rule E3.5.c (Inference and scope).** Infer the same direct tail-resume property for ordinary clauses and for `affine` or `multishot` clauses wherever the evidence permits, including known handler installations and specialized callbacks. Failure to infer it leaves the clause general and carries no diagnostic (unless a declared linear contract requires it). The inferred fact applies only to the implementation and evidence checked. A caller that cannot see the handler may rely on a declared contract across package boundaries (Rule CM7.1). An inferred fact never strengthens an operation's or effect's public contract. An operation is lowered as linear at its call sites only if every clause for it in the program is verified, or if it is declared linear; a package knows every clause only of an effect that it declares and does not export. Handler classification alone (Rule MM14.1) is insufficient.

Verified invocations use direct-style lowering (Rule PR9.2). They retain the effect's observable ordering and handler selection. A resumption contract grants no permission to erase, duplicate, reorder, fuse or parallelize an effectful operation. Resource ownership and clause invocation counts are independent (Rule Q7.4); a `multishot` operation additionally imposes the resource barrier of Rule Q7.6.d.

### 3.6 Arithmetic effects (Rule E3.6)

Decided by the owner (`docs/decisions/P6-resolution-round-2026-11-20.md`, fourth round, "Integer overflow and division"): integer overflow and division by zero are effects; the prover or a refinement removes the effect; the standard library ships handlers to an optional value, to a result and a form that raises the integer size. Nothing wraps silently and nothing is undefined behaviour. The owner confirmed the author's choices of that record; every other choice below is marked.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, items 22 and 30–32 (the code of an undeclared effect: item 31).

Code examples in the specs written before this section omit the arithmetic effects from their rows; where they do integer arithmetic on ranges nothing proves, read them with `with Overflow` (or `with Arithmetic`) added.

**Rule E3.6 (The three effects).** The prelude declares (`spec/stdlib.md` §4.13):

```fixed
pub effect Overflow:
    fn overflow -> !

pub effect DivideByZero:
    fn divideByZero -> !

pub effect Rounding

pub type Arithmetic = Overflow + DivideByZero + Rounding
```

`Overflow` means that an integer value does not fit the type it must have. `DivideByZero` means that a divisor is zero. `Rounding` means that a value is the nearest one that its type has to the exact result, and may be another number (Rule E3.6.k). The first two are operations that abort; the third is a mark. The alias `Arithmetic` names the three, and a row that is written with it admits any of them (Rule E4.5.f) *(author's choice)*.

**Rule E3.6.a (Abortive).** The operations of `Overflow` and `DivideByZero` are abortive (Rule E3.3): a handler clause for them cannot `resume`. Reasons:

- The handlers of Rule E3.6.h replace the whole computation by a value of another type; none resumes.
- A resumable `Overflow` would let a handler supply the result of `a + b`. The value of an arithmetic expression would then depend on the handler installed where it runs, and every arithmetic operation would be a point where a continuation may be captured (Rule E7.4). An abortive operation is never resumed (Rule E6.2, step 4), so its continuation is never kept (Rule E7.4): the operation is a check and a branch, and only the failing path reaches the handler.
- A program that wants a value where a result does not fit says which one, with the explicit members of `Numeric` (`wrappingAdd`, `saturatingAdd`, Rule E3.6.i).

The operations take no argument, so a handler learns which effect occurred, not the operands *(author's choice)*.

**Rule E3.6.b (Which operations perform them).** On a bounded integer type (`i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`):

| Operation | Performs | When |
|---|---|---|
| `a + b`, `a - b`, `a * b` (`add`, `sub`, `mul`) | `Overflow` | the mathematical result is outside the range of the type |
| `-a` (`negate`) | `Overflow` | `a` is the most negative value of a signed type, or a nonzero value of an unsigned type |
| `a / b`, `a % b` (`div`, `rem`) | `DivideByZero` | `b` is zero |
| `a / b`, `a % b` | `Overflow` | `a` is the most negative value of a signed type and `b` is `-1` |
| a narrowing conversion: `fromI64` at a type other than `i64`, and every conversion of `ToInteger` (`spec/stdlib.md` Rule S4.9.l) from an integer type to one whose range does not contain the source's range | `Overflow` | the value is outside the range of the target type |

`f32` and `f64` perform neither of these two: their arithmetic follows IEEE 754, which gives infinities, NaN and signed zeros instead. It rounds, so it performs `Rounding`, as Rule E3.6.k says. No other primitive type has arithmetic.

The type that decides is the operands' type once types are solved, not the type known where the operation is typed (owner's decision of 2026-11-25, `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24 and 25). An operation, or a call of a member of `Numeric`, typed while its type is still a unification variable (a numeric literal's, or that of a lambda's parameter without annotation) performs `Rounding` alone if that type is later solved or defaulted to `f32` or `f64`: `let h = (x, y) -> x * y - 7 / x` applied as `h(1.5, 2.5)` has the row `Rounding`, and so has `let a = if b: 1 else: 2` followed by `a * a` and `a + y` with `y: f64`. If the variable is solved or defaulted to an integer type (an integer literal's defaults to `i64`), the operation performs what the table says. A type parameter is not such a variable (Rule E3.6.c, item 2). As built, the type of such an operation is the one that the round before solved (Rule E3.6.e, "When the prover runs").

**Rule E3.6.c (Rows through `Numeric`).** The requirements of `Numeric` declare the effects (`spec/stdlib.md` §4.9): `fromI64`, `add`, `sub` and `mul` are `with Overflow + Rounding`, `div` is `with Arithmetic`, `rem` is `with Overflow + DivideByZero`, and `negate` is `with Overflow`. A satisfaction's member may perform fewer effects than its requirement declares (Rule E4.4): the built-in satisfactions of `f32` and `f64` perform `Rounding` alone (Rule E3.6.k), those of the integer types perform what Rule E3.6.b says, and a satisfaction written in Fixed, the program's or one the prelude writes for its own data type, performs what its body performs: a call of the member on the type, by its name (`x.negate()` with `x: Decimal64`, `BigDecimal.fromI64(n)`), by an operator (`-x`, `a + b`) or by a literal (its `fromI64`, `fromDecimal` or `fromText`), has the requirement's row less what the body's effect summary table removes (Rule E3.6.e.4): an effect the body never performs, and one whose entries the call proves. `fromI64` is the member of `FromInteger`, which `Numeric` and `Decimal` extend (`spec/stdlib.md` §4.9), `with Overflow + Rounding`; `BigDecimal.fromI64(n)` performs nothing, since its body does not (it holds every integer), and `Decimal64.fromI64(n)` performs `Rounding` alone, while a call through a bound (`D.fromI64(n)`) has the requirement's row. An operator or a literal whose type is known only once the unit's types are solved has the member's row too, from the round that knows the type (Rule E3.6.e, "When the prover runs"). The same holds of `ToInteger`, whose eight members are `with Overflow`.

1. **Known type.** An operation on a value whose type is known at the site (a primitive type, a data type) has the row of that type's member: `x + y` performs `Rounding` for `x: f64` and `Overflow` for `x: u8`.
2. **Type parameter or choice point.** An operation on a value of a type parameter or of a choice point (`x: T is Numeric`) has the row of the requirement, whatever type is supplied later. A generic function that adds declares `with Overflow + Rounding` (`with Arithmetic` admits both), even if every caller supplies `f64`, or `u64`. A literal there reaches its type through `fromI64` or `fromDecimal` (`spec/type_system.md` §5.7) and performs `Overflow` and `Rounding` like it, since a satisfaction other than the primitive types may have a narrow range or few digits. A literal that is a value argument of a type (an `of` value parameter or its default, `spec/type_system.md` §7.3: `data Bounded of (N is Numeric + Ord, lo: N = 16, …)`) is not such an operation: it is evaluated where the type is instantiated, where it is `T023` or fits, and performs nothing.

This is the simplest sound rule: the row of a generic body does not depend on its instantiation, so a package compiled once gives each signature one row, and a row is part of the ABI (`spec/compilation_model.md` Rule CM6.7). Its cost: a caller that instantiates a generic numeric function at a float type handles or declares an `Overflow` that never happens there, one that instantiates it at an integer type declares a `Rounding` that never happens, and a callback that carries `Overflow` keeps a fork site sequential (Rule E7.8, lanes; `Rounding` does not). Code that must perform no `Overflow` over floats is written at `f32` or `f64`, or over a capability whose members do not declare it. The alternative, a row that depends on the type argument ("`Overflow` if `T` is a bounded integer type"), is a form that effect rows do not have (§4).

**Rule E3.6.d (Where the effect is absent).** An operation on a bounded integer type does not perform `Overflow`, or `DivideByZero`, and that effect is absent from its type, in these cases and no other:

1. **Constant operands.** Every operand is a compile-time constant: a literal, a binding that the v0 rule of `spec/type_system.md` Rule 6.3.3 admits as a cap-generator value argument, or such an operation on constants. The v1 relaxation of that rule does not apply here: a call is never a constant operand. The compiler evaluates the operation. A result that does not fit, or a constant division by zero, is `error[T025]: constant arithmetic does not fit <type>` (`division by zero` for the second) at the operation; a remainder whose quotient does not fit (`(-127 - 1) % -1` at `i8`) does not fit either, as at run time: like `T023`, it is a fact about the source text (`spec/type_system.md` §5.7).
2. **Proved range.** The static prover (`spec/properties.md` Rule P7.1) proves that the mathematical result lies in the range of the type; for `/` and `%`, that the divisor is not zero (for `DivideByZero`) and that the operands are not the most negative value and `-1` (for `Overflow`). Its premises are the conditions of the enclosing `if` branches and `match` guards, and that of a `match` on a condition (`match i < n: true => …; false => …` states in each case what an `if` states in each branch), those of an earlier `if` with a branch that does not return (**Early abort**, below), the guards of the earlier cases of an enclosing `match` (below), the refinements of the operands' types (item 3), what the equality of two data values among these conditions states of their fields (`spec/properties.md` Rule P3.2.b), the data invariants (`spec/properties.md` Rule P3.2) of the values the operands were read from, and the props of the operands' bounds, each with its status. The static members `min` and `max` of an integer type (`u64.max`, `spec/stdlib.md` Rule S4.9.a) are their values there. **A callback of the derived `fold` or `para`** (`spec/type_system.md` Rule 7.4.a; owner's decision of 2026-12-27): a lambda written as the callback for a variant takes the fields of a value of that variant, so its parameters are read as that value's fields, and the value's invariants are premises in its body, as in a case of a `match`. A parameter that stands for what a recursive field was folded to, or for the function that folds it, is not that field, and has no premise. **Early abort** (owner's request of 2026-12-30). After a statement or a `let` of a block whose expression is an `if` with one branch of type `!`, the rest of the block holds the condition that led to the other branch: after `let _ = if i < n: 0 else: Fail.fail(1)`, `i + 1` performs nothing. Where the other branch is itself such an `if`, its condition is held too. An abort in a function that is called states nothing here (the refinement of its result does), nor does one in a case of a `match`, and neither does an operation that ran: after `let s = i + n`, that `i + n` fits is no premise, since a lane need not wait for that check (`spec/quantities.md` Rule Q5.13) *(author's choice)*. **An earlier case's guard** (owner's decision of 2026-11-30, item 8): a later case of a `match` holds that each earlier guarded case's pattern did not match or its guard was false, the earlier case's binders read as paths of the scrutinee: `match d: E(v) if v == 0 => 0; E(v) => 10 / v` performs no `DivideByZero`. As built, the premise is written where it is sound and the compiler can state it: the earlier pattern is a wildcard or a binder (the binder is the scrutinee), a literal (`scrutinee != lit || !guard`), or a variant whose fields are binders or wildcards, and the later pattern is that variant or the type has one variant (each field binder is that variant's field of the scrutinee, one variable for every case that binds it and, for a type of one variant, for the field read `d.k`). The binders are paths only where the scrutinee is a binding (a parameter, a `let`, a `forall` binder, a lambda parameter or an enclosing case's binder) or a field of one; on a binding typed only by bounds (`let r = u8.parse(s)`), each variant pattern is read as the data type it names (`Parsed.Ok(v)`), whatever type represents the value (`spec/stdlib.md` Rule S4.9.d), and a later pattern is the earlier one's variant only if it names the same variant of the same type (patterns of two data types at one place are `E097`, `spec/pattern_matching.md` Rule M6.1); a literal case's guard joins the literal it excludes, and any scrutinee may have one; a guard's other names keep the bindings they had at the guard, so a binder that shadows a name is not the name. An earlier pattern of any other form (nested, a tuple, an or-pattern, a struct pattern) gives no premise *(author's choice)*. A guard that calls a function or reads a value the prover does not know constrains only that call's term; a guard that performs an effect that aborts leaves no later case to run. **Data invariants, as built** (`spec/properties.md` Rule P3.2.a). Where a goal names a field of a value of a data type, a field read `d.k` of a binding or a binder read as a path of the scrutinee (above; that of a tuple, a nested or a struct pattern too, and that of the pattern of a `let`), each invariant of the type is a premise over the value's fields of integer types and `bool`, of the variant the path names (`d/V.k` in a case of `V`, the type's one variant for `d.k`), its `of` parameters substituted. The value may be a parameter, a `let` (a function's result bound by `let` too), a `match` binding, or a value without a name: in `mk().k` and `(if b: p else: q).k` the value read has the invariants of its type, with what the call states of its result. A constructor call gives its arguments, read directly (`Pos.Pos(3).k`) or through the `let` that binds it. Each evaluation of such an expression is a value of its own, so `mk().k` written twice is two values. A field of type `bool` is read in a condition as a binding is: `if p.ok: n / p.n else: 0` performs nothing where the invariant is `self.ok implies self.n > 0`. An invariant outside the reading of Rule P3.2.a or with a further binder gives none *(author's choice)*. The premise holds because every site that builds a value is checked (Rule P3.2.a), and an `assume prop` is the program's own word: `fn f(d: Pos) -> u8 = 10 / d.k` performs nothing where `data Pos` has `prop pos: self.k > 0`. **Products of variables, as built.** The prover decides linear arithmetic. In a goal or a premise that multiplies two variables, each product is one unknown integer, products of equal factors being the same one, and what multiplication makes true of the products named is added, as instances of the prelude's props `signed`, `squares`, `ordered` and `nonNegative` (`spec/stdlib.md` Rule S4.9.k.1): for `a * c` and `b * c` with `c >= 0`, `a < b` gives `a * c + c <= b * c`, `a == b` gives equal products, and the same with `0` for `b`. So `a < n && b < n` gives `a * n + b < n * n`. For a square, `a < 2` or `2 * a <= a * a`, so where `n * n` fits its type and `a < n`, `a + n` fits it too. A variable that a premise equates with a constant is a factor as any other, and its product is also known to be that constant times the other factor: so `z == 2 && z < depth && y < height` gives `z * height + y < depth * height`, as it does without `z == 2`. A constant written in the product itself (`2 * height`) is no such factor *(state of the implementation)*. A constant that a premise compares a factor with bounds the product, by the prop `ordered` with that constant for `b`, and for `c` the other factor, or its opposite where that may be negative: under `-1000 < a && a < 1000 && -1000 < b && b < 1000` the product is from -998001 to 998001. So do the bounds of a type of at most 32 bits, and a constant compared with `n` bounds `q` too where `n` is `3 * q`, as under `n % 3 == 0`; at most four constants for a factor *(author's choice)*. At most 8 products of two variables have such premises, and one goal has at most 24 of them; products of three or more variables have at most 24 more, in which a factor may stand for a product that the goal or a premise names (`w * h` in `w * h * d`) *(author's choice)*. A prop at the top level can say more: where a goal stays unproved, it is tried again with the instances of the props in scope that match its operations (`spec/properties.md` Rule P7.2.c). An unknown need not be a product, so a counterexample of this goal is not one of the program's, and the goal is then open. **Division by a variable.** `x / y` and `x % y` that ran have `y != 0`, `x == (x / y) * y + x % y`, and a remainder nearer zero than `y` and of the sign of `x`, as the laws of division of `Integral` say (`spec/stdlib.md` Rule S4.9.k); so `i < n * m` gives `i / n < m`, and `a / b * b` performs no `Overflow`. The same holds of a quotient or a remainder that a premise writes, as an invariant does (`spec/stdlib.md` Rule S4.16.f): where its divisor is not zero, it is related to its operands so, and where the divisor is zero nothing is known of it. By a constant above zero it holds also where the operation did not run, and `x / 8` and `x % 8` are of one division: `n < a.size() / 8 && a.size() % 8 == 0` gives `n * 8 + 8 <= a.size()`, whether a condition says it or a refinement.
3. **Refinement.** A refinement capability on an operand's type (`spec/type_system.md` §6.3: `u64 is between(0, 1000000)`, `N is boundedPositive(1, 10)`) is a premise of item 2. A divisor whose type is refined to exclude zero (`u64 is positive()`) does not perform `DivideByZero`. What the refinement of a parameter in scope states, or that of the result of a call that a `let` in scope binds, is a premise whether the goal names that value or not: `i: u64 is below(n)` says that `n` is not 0.
4. **Element premise** *(author's choice, confirmed by the owner on 2026-11-24: `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 6, which adds that across packages the facts come from the exported table of item 9)*. Where the compiler sees how a `List` or an array is built, the element parameter of a lambda passed as its `map` function (`xs.map((x) -> …)`) or its left fold's step (the `x` of `xs.fold(init, (acc, x) -> …)`, `spec/stdlib.md` §4.7) is a premise of item 2: `x` is a value of the expression that made the element, where the premises of that expression held. The compiler sees the elements of: `List.unfold(seed, step)` with a lambda `step` whose results are `List.Nil`, expressions of type `!`, `build(s)` alone, and `List.Cons(h, build(s))` written once (the element is `h`, under the conditions of the `if` branches and `match` arms around it); `Updating.tabulate(n, f)` of the built-in array with a lambda `f` (the element is `f`'s body, at a position below `n`); `xs.map(f)` with a lambda `f` (the element is `f`'s body, with `f`'s own element premise); a `let` binding of such a list or array, and one written with its type; and a call `b(args)` of a `fn` whose body ends in such a list or array (a builder, Rule 7.4.b.1), whose parameters then equal `args`. The bindings of the expression that made an element are the element's own, distinct for each element and each call of a builder; only the bindings in scope at the lambda are shared with it. A call of a builder that calls, directly or through other calls, the function the call is in, is within a cycle, and gives no premise; its members' own elements are seen as before (round of 2026-11-24, item 7, as built: the facts of a builder come from the round before, Rule E3.6.e, and a cycle would feed them forever). So, with `fn upto(n: u64) -> List of u64 = List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))`, `upto(n).map((x) -> x + 1)` performs nothing (`x < n`), and `upto(n).map((x) -> x * 3)` performs `Overflow` unless a condition around it bounds `n` (`if n > 18446744073709551615 / 3: Overflow.overflow() else: …`). `FoldingSequence.indices(n)` (`spec/stdlib.md` Rule S4.14.e) is such a builder on `List` and on `Array`: its elements are below `n`. Where its type is left to the compiler this holds unless a data type other than those two satisfies `FoldingSequence`, as its `indices` may give other numbers; `List.indices(n)` has the premise in every program. The value of `a.at(i)` is an element of the array `a` in the same way. The elements of a parameter, a field, or any other list or array are not seen: a `map` over a parameter keeps the effect, unless the type of an array states what its elements are (Rule E3.6.e.11). These facts are the "facts of the result" of the effect summary table (Rule E3.6.e.4).
5. **What an `unfold` keeps of its seed** (`UnfoldBounds`; owner's decision of 2026-12-28). In the step of an `unfold` or `unfoldN`, a bound of each integer in the seed is a premise of item 2: the seed itself, an element of a tuple, or a field of a data type of one variant, at any depth. The bound is proved by induction on the depth from what each next seed has in its place. This changes neither the checks nor their order.
   - **Moves.** The next value is a sum: a constant `c >= 0` times the integer, plus a constant. It is read through `let`s, names of patterns and calls of functions that return one expression, and it is exact, since an operation that does not fit aborts. The remainder `e % k` by a constant `k > 0`, of any `e`, is a value from `0` (on a signed type from `1 - k`) to `k - 1`; that is not built in but proved from the props `remainsBelow` and `remainsPositive` of the prelude's `Integral` (`spec/stdlib.md` Rule S4.9.k).
   - **The bound.** The integer is at most the greatest of its start and of the constants that a next seed sets it to, plus the most that a move adds times `limit - 1`, and at least the least of them plus the least that a move adds times `limit - 1`. Where moves add in that direction the limit is needed, so there is no such bound for `unfold`. Where a next seed sets the integer to a constant, its start has to be a constant too. A multiple by `c > 1` gives no upper bound, and the lower one where no move subtracts and the integer is 0 or more.
   - **Any other next value.** The integer is at most its start where no next seed makes it greater, and at least its start where none makes it less. The static prover shows of each next seed which way it goes, as it shows a measure (`spec/type_system.md` Rule 7.4.h, case 1): from its form (`c / 2`, `x % c`), or from a condition on the way that compares it with the integer.

   So `List.unfoldN(n, 17 is u32, List.Nil, (x, build) -> let next = (x * 25173 + 13849) % 65521; List.Cons(next, build(next)))` performs no `Overflow` and fuses with a `fold`, and a mask that starts at 1 and doubles is no divisor 0. In `Path.unfold(i, (c, build) -> let p = parent.at(c); if p < c: Path.Up(build(p)) else: Path.First(c))` it holds that `c <= i`, whatever `parent` has in it, and with `i: u64 is within(parent)` each read is in range.

```fixed
fn mean(xs: is Folding of u64, n: u64) -> u64 with Arithmetic =
    xs.fold(0, (acc, x) -> acc + x) / n          // the lambda's Overflow joins the row (Rule E5.5.a)

fn percent(part: u64 is between(0, 1000000), whole: u64 is positive()) -> u64 =
    part * 100 / whole                            // pure: part * 100 <= 100000000, whole > 0
```

**Rule E3.6.e (A facts-lane decision).** Removing the effect is wrong if the claim is false, since the operation then runs without a check. It is therefore a facts-lane decision (`spec/properties.md` Rule P7.8.a): it takes only `proved` and `assumed` statuses, and the removal has the weakest status of everything the proof rests on (Rule P7.7).

- **When the prover runs** (owner's decision of 2026-11-24, `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, items 1, 2 and 7; as built). Typing and proving repeat in rounds. A round types every body, and the static prover decides each range goal the round meets; a goal is decided once per compile, whichever round meets it first, or taken from `props.lock`, which records the range goals as `goal` records of their own kind (`spec/properties.md` Rule P7.1.b). A round reads what the round before learnt: for each builder that a body calls, the facts of its elements stated over its parameters (Rule E3.6.d, item 4; the facts of a result of the effect summary table, item 9 of the same round), for each function that a body calls, its effect summary table (Rule E3.6.e.4) without the entries of an effect that the round before removed, the effects removed by Rule E3.6.e.3, and each type that the round before solved and that is not known where the typer needs it, such as that of the `0` in `xs.fold(0, (acc, x) -> acc + x)`; an operation whose type is not known yet waits for the next round, and one whose type no round solves keeps its effects; a call of a function that the round has already typed takes the facts and the table the round found for it. The rounds end with the first in which every call took the facts and the table the round found for its callee, no effect was removed, and no type was solved that the round before had not: typing again would change nothing. An error that is no failed proof ends them too. What is not proved in that round is reported, but for a place whose types or calls the next round would know more of. The prelude calls no program's code, so its bodies are typed once, before any program's, and `props.lock` records no goal of theirs *(author's choice, an economy that changes no row)*. Their results come with the compiler, in the form of a lock (`stdlib/prelude.goals`), by the same key and the same prover's version, so a result whose goal has changed is not taken and the goal is decided again (owner's decision of 2026-12-28); the compiler's tests prove every one of them afresh and compare. The diagnostics are those of the last round alone: an undeclared effect (`E080`) that a later round removes is never reported. The facts of a builder depend only on those of the builders it calls outside a cycle (item 4), never on a proof, and the removed effects only grow, and the types are known after one round (no row changes how a type is solved); the table of a function depends on those and on the tables of the functions it calls outside a cycle, so between two removals the tables are stable after one round more than there are functions. A round removes an effect by Rule E3.6.e.3 only if every call took the table the round found, and it solved no type that the round before had not. The number of rounds is therefore at most (functions + 2) × (declared effects + 2) + 1, and two more for each prop of a capability, for each prop at the top level, and for the calls of local functions (Rule E3.6.e.14); the compiler checks this bound. A function whose body performs no arithmetic effect has no table, so only a call of one that does, before its declaration, can add a round. A row therefore does not depend on the order of declarations. A range goal is an obligation of the function body, not of a prop: its premises are those of Rule E3.6.d, item 2, which go beyond what Rule P7.2 gives a prop. Its budget is the package's, the one of the props (Rule P7.1.a): a deterministic count of the prover's steps, not a time, so a row never depends on the machine; a goal that exceeds it is open and the effect stays. Where the lock recorded a larger budget than the one used, the undeclared effect says so: `hint: the range goal was not proved within the budget of <N> steps; props.lock recorded a budget of <M>`. The goals of the prelude's own bodies have the default budget, so that the prelude's rows do not depend on a package's budget (confirmed by the owner, 2026-11-25). (State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 30.)
- **An open premise removes nothing.** The operation keeps the effect in its type, and the function declares or handles it. The compiler adds a note that names the prop whose status was too weak *(author's choice)*; the programmer may prove it, strengthen it, or write `assume prop`.
- **Rows are fixed at the package compile.** The decision uses the statuses the package compile can see (Rule P7.8.c): `proved` from its own static prover (finite enumeration included, `spec/properties.md` Rule P7.3), `assumed` as written in its own source, and the statuses in the interfaces of dependencies. A run of `fixed falsify`, `fixed test` or `fixed bench`, the verification cache and a profile never change a row of a package already compiled: a row is part of a signature.
- **Capability props.** In baseline code a premise taken from a capability's prop counts only where the satisfaction is known, or where every satisfaction there can be upholds it (Rules P3.1.a, P7.8.c).
- **Where a refinement is established** *(confirmed by the owner, P6 fourth round)*. Inside a function a refinement on a parameter is a premise, because later code takes a refinement as true of its value (Rule P7.7.c). The refinement is an obligation where a value meets the refined type: an argument passed to a refined parameter, a value returned or stored at a refined type, a constructor's result (`spec/type_system.md` §8.5.1, stage C). A body is compiled once for every caller, and a caller, possibly in another package, cannot see whether the body removed an effect by the refinement. So every refinement on a bounded integer type is established in the facts lane: an obligation that the static prover does not prove, and that no `assume prop` covers, is `error[E107]: refinement <name> on <type> is not proved here`, with a help line that suggests a test of the value (an `if` whose condition the prover uses, item 2 of Rule E3.6.d) or `assume`. The obligation is never left to testing. (The alternative, a run-time check that performs `Overflow` where the refinement is not proved, would put prop bodies into the compiled artifact, against Rule P4.1 of `spec/properties.md`.) **As built** (`docs/plans/implementation-plan.md`, Phase 4.2, item 22): the refinements of a parameter of a top-level `fn` whose type is a bounded integer type, `n: u64 is between(0, 1000)`, are premises of the body's range goals, so `fn triple(n: u64 is between(0, 1000)) -> u64 = n * 3` performs nothing. A refinement claims its generator's props of the value, if they are built from `Self`, the generator's parameters, the size of one (`c.size()`, of the built-in array or of a value whose bound has `Sized`), integer literals, comparisons, `&&`, `||`, `!` and `implies`, or fields of `Self` and of its parameters (`Self.width == v.width`), and its arguments are integer literals or parameters (`spec/type_system.md` Rule 6.3.3); any other is neither a premise nor provable. Each call by name is the obligation, proved from what the caller knows (conditions, its own parameters' refinements, literals, element premises) under the package's budget and recorded in `props.lock` with the range goals; else `E107` at the argument, with a counterexample (`counterexample: the argument may be 2998`), `not proved within the budget of <N> steps`, or why the claim is outside the fragment, and a hint that lists what was known and suggests a test in an `if`. An `assume prop` in a refinement-cap body is `assumed` (`spec/properties.md` Rule P7.7), but it is no premise and does not cover `E107` yet. *(Author's choices, to stay sound where the calls are not seen.)* Such a `fn` named other than as the function of a call (`let q = triple`, `m |> triple`, `xs.map(triple)`) is `E107`; so is a refinement by generator calls written anywhere but in the places below (a field, a bound `N is u64 + …`, a parameter of a nested `fn`, of a lambda or of a static member, the result of a member, one with a default); a `type` alias may name a refined integer type, whose uses are not integers yet (`T002`). `E107` does not stop the rounds (Rule E3.6.e, "When the prover runs"): the bodies are typed whole, and a later round's element premise may prove the call.
- **The result of a `fold` of an `unfold`** *(owner's decision of 2026-12-30)*. Where the value is `D.unfold(…).fold(…)` or `D.unfoldN(…).fold(…)`, with the derived members, lambdas for the step and for each variant, and a constructor (or `build(…)` alone) in each branch of the step, and in the `end` value, the refinement is proved by induction on the value that the `unfold` builds. A field of the type of the result has the refinement where each constructor call for its variant gives it a value that the prover shows to have it, under the conditions there and what the step keeps of its seed (item 5 of Rule E3.6.d). A recursive field is folded to a value that has it. With these as premises, each value that a function of the `fold` returns has to have it; one that is not shown to is `E107` there. So `root` in `bench/programs/arrays/components.fixed` returns a position: `Path.First(i)` holds one, and both functions of its `fold` are `(i) -> i`. A branch that returns a value it did not build, `else: other`, says nothing of the fields of `other`, so the refinement is not proved so. Only the refinement that is asked of the result is tried.
- **The places a refinement is established, as built** (`docs/decisions/P9-algebraic-props.md`, stage 3, 2026-12-23). The first four are of a top-level `fn`, and the last two of a capability's method; the type refined is an integer type, a data type of the program or a type parameter (Rule E3.6.e.12).

  | Refinement on | Proved | Premise |
  |---|---|---|
  | a parameter, `i: u64 is below(n)` | at each call by name, of the argument, with the call's own argument for `n` | in the body |
  | a parameter of a function type, `f: (u64 is below(n)) -> f64` | in the body, at each call of `f` | in a lambda written as the argument for `f`, of its parameter |
  | the same in a member of a capability, `Self.fn tabulate(size: I, f: (I is indexBelow(size)) -> A)` | in the body of each satisfaction and in a default body, at each call of `f` | in a lambda written as the argument for `f` at a call of the member |
  | the same, by a name of the function type, `f: (k: u64, i: u64 is below(k)) -> f64` | in the body, at each call of `f`, with that call's own argument for `k` | in the lambda, of its second parameter, with its first for `k` |
  | the result, `-> Volume is sized(w, h, d)` | in the body, of each value it returns (each branch of an `if` or a `match`; not one of type `!`) | at a call by name, of its value, also through a `let` bound to the call |
  | a parameter of a capability's method, `index: I is within(self)` | at each call of the member, of the argument, with the receiver for `self` | in the body of each satisfaction; one that names `self`, unless the type has an `at` of its own |
  | the result of a capability's method, `-> u64 is above(i)`, or of a static member, `-> Self is ofSides(w, h)` | in the body of each satisfaction and in a default body, of each value it returns | at each call of the member, of its value, on a known type and through a bound |

  **A parameter of a capability's method** (2026-12-24; `spec/stdlib.md` Rule S4.16.c). Its type may be a type parameter of the capability; each call says what integer type that is. An argument of the refinement is a literal, an earlier parameter, or `self`. The obligation is there however the member is called: on a known type, through a bound, by the capability's name (`Updating.set(a, i, v)`), and in a prop body too, since a satisfaction may rest memory safety on it, as the built-in array's `set` does. The member named as a value (`a.set`) is `E107`.

  **A parameter of a function that a member takes** (2026-12-30, owner's decision). A satisfaction writes the function's type without the refinement, `f: u64 -> u64`, and has it from the member. A constructor cannot stand for such a member (`Kept as make` is `E107`): it keeps the function, and a call of the field would prove nothing. A static member has refinements there and on a result `Self`; on a parameter of its own or on another result they are `E107`.

  **A function passed on** (2026-12-30). A function with refined parameters, a `fn` or a parameter, may be the argument for a parameter whose function type is refined too: what that type states of each parameter has to prove what the function asks of it, as at a call `(i) -> f(i)`. So `Updating.tabulate(n, f)` in the body of a `tabulate` is accepted, and `Updating.tabulate(n + 1, f)` is `E107` at `f`.

  **The result of a capability's method** (2026-12-27, owner's decision). `fn mk(i: u64) -> u64 is above(i)` asks each satisfaction for a body whose value is above its parameter, whatever name the body gives that parameter; one that is not proved is `E107` at the value. A caller then has the fact without knowing the type, `x: is Mk`. A static member may refine a result `Self`: `Self.fn make(n: u64) -> Self is long(n)`. As any refinement of a result, it speaks of a call that returns, so the member may perform `Overflow`, which a prop could not name (`E103`). A constructor cannot stand for such a member (`Own as make` is `E107`), since it has no body that proves it; there is no `assume` for a refinement, so a body that the prover does not read tests the value instead. A prop of the capability states what a refinement cannot, two calls for example, and an open one is a warning (`spec/properties.md` Rule P3.1.a).

  **A member that restates one of a parent** (`spec/type_system.md` Rule 6.2.c) is that member, with its refinements. One of its own is `E107`: a call through the parent would not prove that of a parameter, and a body written for the parent would not prove that of a result.

  Where the refinement names `self`, two more things prove it. Each `a.at(i)` that ran before the call, or in its receiver or arguments, had `0 <= i && i < a.size()`, for the receiver `a` or a value that the receiver was made of by `set`: an `at` past the end does not return. One in a lambda, in a branch, or after `&&` or `||` may not have run and says nothing. And the size of the receiver is what its `tabulate` was given, with no type `Array of …` written: a law of `Updating` states it of every type (`spec/stdlib.md` Rule S4.16.i). The first is true of a type whose `at` is the default one, by the law `ended`. A type that writes its own `at` may break it. So the body that satisfies the member for such a type takes no premise from a refinement that names `self`, and tests or proves again what it passes on; the body for any other type takes it. *(Author's choice.)*

  A `let` that names a value or a field of one, `let u = v` or `let c = v.cells`, is that value: what is known of `v`, by a refinement, an invariant, a condition or a call, is known of `u`, and the other way round. It holds through any number of such `let`s, and of the parts of `let (t, k) = (s, 2)`.

  A premise about a result has those about the call's arguments with it: where they are not established, nothing follows. So a prop body, in which no call establishes anything, takes nothing from either, and the operations in it that need them stay `E103` (`spec/properties.md` Rule P4.2). A function parameter with a refinement is called, or passed on as above: named as another value, it is `E107`, as a `fn` with a refined parameter is.

  A proof takes what a proof of a read may (Rule E3.6.e.6): the branches of an `if`, the size of what `tabulate` builds, the positions it passes to its lambda, and the size of what a `fold` passes on (Rule E3.6.e.9). The sizes hold of every type by its laws, and the sides and the positions by the signature of the member. The limit of 2^63 of a count holds of the built-in types alone, so where the type of that `tabulate` turns out to be another's, or stays open, the refinement is `E107` with the hint to write the type `Array of …`.

  **Across packages.** The interface of a package has a signature's types without their refinements, so a caller in another package would not prove one. A refined parameter of a `pub fn`, and a refined parameter or result of a member of a `pub cap`, or a refined parameter of a function that such a member takes, in a package is therefore `E107`: a satisfaction in another package would not prove the last two. A refined result of a `pub fn` and a refined parameter of its function types are admitted, since the body proves those; what they say stays in the package. *(Author's choice, until interfaces carry refinements.)*

**Rule E3.6.e.1 (The prover removes effects at a call).** The removal is not limited to the operators. Where a function's row declares an arithmetic effect and the static prover shows, at a call site, that no operation of the effect can be performed by that call, the effect is absent from the row of that call. The same two statuses decide (`proved`, `assumed`), and the removal is recorded in the report. The callee keeps the effect in its declaration. The rule covers the three arithmetic effects only, for now; the owner expects the set to grow as the prover does (OQ-E11). (Owner's decision, fourth round of P6: "Declare it. This then points us \[to\] the prover being able to eliminate effects as well.") The effect summary table decided on 2026-11-24 makes this rule one instance of it (`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 9): as built, a call of a `fn` by name is decided by the callee's table (Rule E3.6.e.4). A call through a capability table (a requirement of an abstract receiver) has no table: its satisfaction is not known at the call. State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 32.

**Rule E3.6.e.4 (The effect summary table)** (owner's decision of 2026-11-24, `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 9; answers OQ-E11). The compiler derives, for each `fn` with a body and each arithmetic effect its body performs, a table of entries, one per site that performs the effect, each a condition over the variables of the `fn`, its parameters among them, whose proof shows that the site performs nothing:

1. **An arithmetic operation**: its range goal of Rule E3.6.d, item 2 that the prover did not prove in the body, with the premises it had there (the conditions of the enclosing branches, the ranges of the operations evaluated before it, the elements of item 4).
2. **An operation performed by name** (`Overflow.overflow()`, `DivideByZero.divideByZero()`): the negation of the premises that lead to it, so that a guard (`if n > u64.max / 3: Overflow.overflow() else: n * 3`) has the entry `!(n > u64.max / 3)`. A site under no condition of an `if` or a `match` has none: what else is known there, such as what a parameter is refined to, is true at every call.
3. **A call of a `fn` by name, or of a member whose body is known** (below), whose table has entries for the effect: those of its entries that the caller does not prove there, each with the callee's variables renamed apart and its parameters equal to the arguments, the fields of a data parameter, its size and its sides to those of its argument; the caller's premises at the call are premises of each.
4. **A call of a `fn` whose effect is never removable** (below), or that has no body, outside a cycle: the same entry as an operation performed by name. It performs the effect wherever it is reached, so `if exact: x else: rounded(x)` has the entry `exact`.
5. **A conversion that may round** (Rule E3.6.k): that the integer is one of those the target type has without a gap.

The premises of an entry, as of any range goal of Rule E3.6.d, item 2, include two facts that hold wherever control reaches the site *(author's rule, after the coordinator's probe of 2026-11-25)*:

- **A `let` binding** `let m = e` of an integer type: `m` equals the term of `e` wherever `m` is in scope, with the ranges of the operations of `e` (they ran, and an operation that fails does not continue). Only what is exactly true is a term: `+`, `-`, `*`, unary `-`, `/` and `%`, a constant, a binding, a field read; `wrappingAdd`, `wrappingSub` and `wrappingMul` where the exact value is in the type's range; and an `if` or a `match`, which has, for the branch taken, that branch's term under that branch's conditions, whether a `let` binds it or it is an operand itself: `9 / (if i == 0: 1 else: i)` performs nothing. A saturating member and any other call but those of the next item give a value known only by its type's range. A binding shadowed by another is another variable; one bound in one branch is in scope only there. In `let (x, y) = (e, f)`, each name equals its component's term.
- **The result of a call** of a `fn` by name, outside a cycle with the caller, whose body is one integer expression over its parameters after `let` bindings: the call's value equals that term, the callee's variables renamed apart and its parameters equal to the arguments, with the premises true where the callee returns (`shadow(x) + 1`). Where the body is an `if` or a `match` of such expressions, the value is, for the branch taken, that branch's term, under that branch's conditions; a branch of type `!` did not return. So with `fn clamp(x: u8, n: u8) -> u8 = if x < n: x else if n == 0: 0 else: n - 1`, `if n <= 200: clamp(x, n) + 56 else: 0` performs nothing. At most 8 branches are read for one value and 16 values with branches for one goal, and a result of more than 200 comparisons is not stated *(author's choice)*. The table records the result with its entries; a generic body with a type parameter whose bound does not reach `Integral`, and more than 32 premises, give none. A call that may not have run (the right operand of `&&` or `||`) gives none.

So `fn shadow(n: u8) -> u8 with Overflow = (let m = n + 100; m + 100)` called as `if x <= 55: shadow(x) else: 0` performs nothing, and so does `if x <= 54: shadow(x) + 1 else: 0`; with `x <= 56`, or `55` and `+ 1`, the call performs `Overflow`.

Every other site that performs the effect has no entry, and the effect is then **never removable** for the `fn`: a call of a closure or a parameter of function type, a call through a capability table or of a requirement, a call of a `fn` that calls the caller, directly or through other calls (a recursive function or a mutually recursive group: the rounds start without a table, and a call within a cycle takes none), an operation on a type parameter (Rule E3.6.c), an operation or a call inside a lambda (the lambda's row joins the body where it is passed, not at the site), and a row variable in the body's row. So is an effect that the `release` of some data type of the program may perform (its row names the effect, or has a row variable), for every `fn` and member: the body does not show where a value is released, so no entry stands for it. More than 32 entries for one effect also make it never removable *(author's choice: entries compose at each call, and the cap keeps a table's size bounded)*.

**A member whose body is known** (owner's decision of 2026-12-27, `docs/decisions/P11-metaprogramming.md`). The body that a satisfaction writes for a member, and a default body of a capability, has a table of its own, with `self` as its first parameter. A call `x.m(args)` or `T.m(args)` takes it where the type of the receiver is known, and exactly one body of the program may run there: the one the type writes, or the default it inherits. It takes everything a call of a `fn` takes: the entries, the result, the size of the result and the elements of a list. The row at such a call is that of the member's signature; an effect of that row that the body does not perform has no entry to prove, so the call does not perform it, unless the body has a row variable. A call takes no table through a bound (`x: is Step`), where any satisfaction may run; what it may use there is what the capability states. Nor does it where two bodies give the member, at two instances of the capability or as equivalent ones, where the body is of another package, or, in a prop body, where a parameter of the member is refined. An entry for a read (Rule E3.6.e.5) of a member is reported and not used: only a `fn` has a version without the test.

**An effect declared and not performed.** Where a `fn` that is not public, other than `main`, declares an arithmetic effect that its body does not perform, the table has the effect with no entry to prove, so a call of it does not perform the effect; Rule E3.6.e.3 then removes it from the row. A caller declared after its callee learns this in the round that finds it, so a chain of such functions is settled in one round, not in one for each.

At a call of a `fn` by name, outside a cycle, the prover tries each entry of the callee's table under what the caller knows at the call: its branch conditions, the ranges of its operations, the elements of item 4 of Rule E3.6.d, and each argument as the callee's parameter. Where it proves every entry of an effect, the effect is absent from the row of that call: `fn triple(n: u64) -> u64 with Overflow = n * 3` called as `if n < 1000: triple(n) else: 0` performs nothing, and so does `triple(5)`, while `triple(n)` and `if n <= 6148914691236517206: triple(n)` perform `Overflow`. Each such goal is a range goal of Rule E3.6.e: decided once, within the package's budget, and recorded in `props.lock`. Typing reads the tables only; a callee may have a version without the checks that a call proves (Rule E3.6.e.6). The removal can leave a declared effect of the caller unused, which Rule E3.6.e.3 then removes from the caller's row. The tables cover `Overflow`, `DivideByZero` and `Rounding`, the effects of Rule E3.6.e.1; a resumable effect would need its evidence at the call, which a removed effect does not pass.

`fixed compile <file> --explain-effects` prints the table of each function of the file, in source order: for each effect `never removable`, or its entries at their sites *(author's choice: a mode of `compile` beside `--explain-memory`, since no report holds a result of the typer yet; the format is in `docs/plans/implementation-plan.md`)*.

**Tables in the interface** (decided; not built: package interfaces carry function rows but not these removal tables yet). For a `pub` function the table is part of its interface, as its row is (`spec/compilation_model.md` Rule CM6.7): each effect with its entries stated over the parameters, the variables of the body other than the parameters bound by a universal quantifier, the premises and the goal in the prover's fragment, so that an importer proves them without the body; or `never removable`. A table is weaker than another when some call removes an effect under the second and not under the first: an effect becomes never removable, or an entry is added, or an entry is not implied by the entries of the earlier table under the same parameters. A weaker table is a breaking change for semantic versioning; a stronger one, or the same entries written differently, is not. The interface records the prover's version and budget of each entry's proof attempt, as `props.lock` does, so that an importer decides each entry the same on every machine.

**Rule E3.6.e.5 (Entries for reads).** (`docs/plans/phase-5.1-numeric-arrays.md`, slice S5b.) The table of a `fn` of the unit has entries for reads too. An entry is the obligation `0 <= i && i < a.size()` of a read `a.at(i)` that the body does not prove (`spec/stdlib.md` Rule S4.16.e), or an entry of the callee's table that a call in the body leaves, where it speaks of a parameter or of the size of a parameter that is an array. A call of the `fn` by name, outside a cycle, proves each entry from what the caller knows, its integer parameters equal to the arguments and the sizes of its array parameters to the arguments' sizes. Where an argument is a binding or a field read on one, what the entry names of the parameter's fields equals the same field of the argument: also a field that the callee does not read but an invariant of the type names, since the caller's premises speak of the argument's. So with `data Volume` whose invariants give `rows` from `height` and `depth`, and `cells.size()` from `width` and `rows`, `if x < p.width && y < p.height && z < p.depth: voxel(p, x, y, z) else: 0.0` proves the read of `voxel(v, x, y, z)` at `(z * v.height + y) * v.width + x`, its first product and sum bound by a `let`. An entry that the call does not prove is an entry of the caller. A read in a lambda or a fold's step is one of the `fn` around it; a read in a `fn` declared inside another has no entry. The table also states the size of the array the `fn` returns, where its last expression is `tabulate`, `set`, a binding of one, a parameter or a call of such a `fn`, all of the result's own type: `fn ramp(n) = Updating.tabulate(n * n, f)` gives `ramp(n).size() == n * n`. A read `g.at(x, y)` of a `Grid` is one entry for both coordinates, `0 <= x && x < g.width && 0 <= y && y < g.height`; the sides of a parameter equal the argument's, and the table states the width and the height of a grid the `fn` returns, as it states the size of an array. A proof records each call it takes for one of the built-in array, in the body and at the call. At most 32 entries of at most 400 comparisons, and a result or a size of at most 200 *(author's choice)*; what is longer is not stated, and the read keeps its test. An entry removes no effect: the row keeps `OutOfBounds`.

**Rule E3.6.e.6 (A check that a proof makes redundant).** (The same plan, slice S7.) Where the range goal of a `+`, `-` or `*` of the unit is not proved for `Overflow` (Rule E3.6.d, item 2), it is asked again with the premises that the goal of a read has (`spec/stdlib.md` Rule S4.16.e): the sizes of arrays, the positions a `tabulate` passes and the limit of 2^63 of its count or sides, and positions in rows. Like every range goal, it takes as facts only the operations evaluated before this one, and never that this one does not overflow. Where it is proved, the operation compiles to the unchecked machine operation. Where it is not, it is an entry of the table, as a read is in Rule E3.6.e.5, within the same bounds, and a call that proves it runs a version of the callee without the check (`spec/stdlib.md` Rule S4.16.g). A `fn` that calls itself has no such entry for its own operations, since the version would serve one step of the recursion *(author's choice)*. The proof removes the check and not the effect: the row keeps `Overflow`, so no row and no diagnostic depends on this rule. The check of a zero divisor and the operations of the prelude stay as they are. With

```fixed
fn near(x: u64, d: u64, n: u64) -> u64 with Overflow =
    if x + d < 2: 0
    else if x + d - 2 >= n: n - 1
    else: x + d - 2
```

both subtractions of 2 are proved in the body; `x + d` and `n - 1` are proved at a call that knows `x < n`, `d < 5` and that `n * n` fits, and that call runs a version without a check.

**Rule E3.6.e.7 (A truncation that conditions bound).** (The same plan, slice S8.) `u.truncateToU64()`, `u.truncateToI64()` and `u.truncateToU8()` (`spec/stdlib.md` Rule S4.9.j), with `u` a binding or a field read on one, of type `f32` or `f64`, compile without the check of their range where the conditions known there (Rule E3.6.d, item 2) bound `u` on both sides. A condition bounds `u` where it is `a.ieeeLt(b)` or `a.ieeeLe(b)` with `u` as one operand and, as the other, a float literal or the conversion `e.toF64()` or `e.toF32()` of an integer `e`, written there or bound by a `let`. The bounds that suffice for a target type `T`:

- **below:** a literal that is at least `T`'s least value, or, for `u64`, above `-1`; or a conversion of an `e` whose type has no value below `T`'s least one;
- **above, by `ieeeLt`:** a literal that is at most `T`'s greatest value plus one, or a conversion of an `e` whose type has no value above `T`'s greatest one;
- **above, by `ieeeLe`:** the same with half of `T`'s greatest value plus one, since `u <= e.toF64()` allows a `u` that rounding put above `e` *(author's choice: half is enough for every smaller type)*.

Only a condition known to be true counts. One known to be false does not state its opposite, since each comparison with NaN is false: after `if u.ieeeLt(0.0): … else: …`, the `else` branch may have a NaN, and its truncation keeps the check.

The goals of Rule E3.6.e.6 and of reads (`spec/stdlib.md` Rules S4.16.e and S4.16.f) take `u.truncateToU64()`, `u.truncateToI64()` and `u.truncateToU8()` as one integer `d` wherever they are written, with these premises:

- `d < e` where `u.ieeeLt(e.toF64())` and `u` is not negative: known to be at least a literal that is not negative, or the conversion of an unsigned integer;
- `d <= e` where `u.ieeeLt(e.toF64())` and `u` may be negative;
- `e <= d` where `e.toF64().ieeeLt(u)`;
- the same for a whole literal in place of `e.toF64()`; `ieeeLe` gives `d <= e` and `e <= d` for one of at most 2^24, which both float types have exactly.

They hold for every `e`, also one that a float does not have exactly. A conversion rounds to the nearest value, so it keeps order: were `u >= e`, then `e.toF64()` would be at most `u`. So `u < e.toF64()` gives `u < e`, and truncation moves a value that is not negative down. As in Rule E3.6.e.6, the row keeps `Overflow`. A truncation is not an entry of the table: a condition of the caller does not reach it.

```fixed
fn between(a: RandomAccess of (f64, u64), u: f64) -> f64 with Arithmetic + OutOfBounds =
    let last = (a.size() - 1).toF64()
    if (0.0).ieeeLe(u) && u.ieeeLt(last):
        let i = u.truncateToU64()       // no check
        a.at(i) + a.at(i + 1)           // no check, no test
    else: 0.0
```

**Rule E3.6.e.2 (Other effects: a refined second function).** For an effect outside Rule E3.6.e.1, the way to call without it is a library matter and needs no rule of the language: the library offers a second function whose parameter carries a refinement and whose row lacks the effect, beside the general one. (Owner's decision, fourth round of P6: "Let's start with Z.") One effect of the prelude is an exception (owner's decision of 2026-12-28): the prover removes the `Decode` of `String.fromUtf8` at a call whose bytes it shows to be `ascii()`, or which are the bytes of a `String` (`spec/stdlib.md` Rule S3.7.c), so that function has no companion. State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 22.

**Rule E3.6.e.3 (A declared effect the body cannot perform).** Where a function with a body declares an effect in its `with` clause and the body cannot perform it — it performs no operation of the effect, and every call in it has a row without the effect, after handlers and after Rules E3.6.e and E3.6.e.1 and `spec/stdlib.md` Rule S4.16.e — the compiler gives the warning of Rule E5.2, `warning[W081]: unused declared effect <E>`, at the `with` clause, with the note that the compiler removes it, and removes the effect from the row of the function: callers neither handle nor declare it. The check reads the function's own body and the rows of the functions it calls, nothing deeper. It does not apply to a requirement of a capability, which has no body to read, to a default body or a `satisfies` body, whose row is fixed by the requirement, to a function type, or to a row variable. A `pub` function gets the warning, and its exported row keeps the declared effect, so that a later body that performs the effect does not break the packages that depend on it; the declared row is then a statement of the interface, of use to semantic versioning (confirmed by the owner). (Owner's decision, fourth round of P6: "a limited form of X where we can also warn the user the effect is not actually observable in the code and the compiler will remove it anyway.") Two more exceptions (owner's decision of 2026-11-24, `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 3, as built): `main` keeps its declared row and gets the warning, as a `pub` function does; and no effect is removed in a unit that has errors other than undeclared effects, unproved refinements (`E107`) and arithmetic of a prop body not shown free of the arithmetic effects (`E103`), which leave the bodies typed whole and may disappear in a later round, as a callee's table grows (*author's choice*).

**Rule E3.6.f (Rows in signatures).** The arithmetic effects are ordinary effects, and Rules E5.1–E5.3 apply to them unchanged. Every `fn`, public or private, top-level or nested, declares the effects its body performs, or `E080` is reported (Rule E5.2); only the row of a lambda is inferred (Rule E5.5). The alias writes the three effects at once: `with Arithmetic`. A declared arithmetic effect that the prover removed from every operation of the body is `warning[W081]`; under the alias it is not, as long as the body performs one of the others (Rule E4.5.f).

**Rule E3.6.g (Derived members, satisfactions and prop bodies).**

- **Derived and generated members** (`spec/type_system.md` §7.4: `fold`, `unfold`, `map`, `show`, `eq`, `compare`, `clone`, and the `size` of a `List`) perform no arithmetic effect of their own. They compute nothing on the program's integers, and the count `size` keeps cannot leave `u64`, because every cell occupies at least 8 bytes of a 64-bit address space *(author's choice)*. The requirement `Sized.size` declares nothing, for the same reason (`spec/stdlib.md` Rule S4.14.a).
- **A callback that overflows** (`xs.fold(0, (acc, x) -> acc + x)`) performs the effect in the row variable of the derived member (Rules E5.5.a, E8.5). So the effect joins the row of the function that passes the callback, and the abort passes through the member to the handler.
- **A satisfaction's body** that performs an arithmetic effect its requirement does not declare (a `show` that computes digits with `/`) is `E080`. It handles the effect inside, or uses the members of Rule E3.6.i.
- **Prop bodies** (owner's decisions of 2026-11-26, evening, and 2026-11-27, `docs/decisions/P6-resolution-round-2026-11-20.md`, "Prop arithmetic" and "Division in a prop"; they revise point 8 of 2026-11-25). A prop body has quantity 0 and never runs in the compiled program (`spec/properties.md` Rule P4.2, `spec/quantities.md` Rule Q5.5). An integer operation in it is written as anywhere else, has its operand type's meaning and performs nothing; instead each one must be shown free of `Overflow` and `DivideByZero` by Rules E3.6.b and E3.6.d, its range goals decided and recorded as a body's are (Rule E3.6.e), with the conditions under which the prop body evaluates it among the premises (the left side of an `implies`, a `suchThat`, the left operand of `&&` and `||`). One that is not so shown is `error[E103]` at the operation (`spec/reports.md` Rule RP5.5, class `10`), and a constant one that does not fit is `T025` (item 1 of Rule E3.6.d). Typing the body performs no arithmetic effect and gives no entry of an effect summary table. A call in it takes its callee's table (Rule E3.6.e.4), and a builder's elements (Rule E3.6.d, item 4), and enters the rounds (Rule E3.6.e) as a call in a body does, and a call of a member of `Numeric` that stands for an operator has the operator's range goals; an arithmetic effect the call keeps is `E103` at the call, since nothing in a prop may abort (owner's decision of 2026-11-30, item 6), and any other effect is `E100`.

**Rule E3.6.h (Handlers and the widening form).** The prelude ships two handlers and one form (`spec/stdlib.md` §4.13):

- `arithmeticOrNone(body)` runs `body` and returns `Optional.none` if it performs `Overflow` or `DivideByZero`, `Optional.some(v)` otherwise. A `Rounding` that `body` performs passes to the row of the caller, since the value in the optional has the mark; so it does through `arithmeticOrError`.
- `arithmeticOrError(body)` returns `Result.err(e)` with `e` an `ArithmeticError` (`Overflowed` or `DividedByZero`), `Result.ok(v)` otherwise.
- `widen(body)` raises the integer size (not built, with `T026`: `docs/plans/implementation-plan.md` row 22). It is not a handler, because it changes the type of the arithmetic inside `body`; the compiler types and compiles it *(author's choice: a prelude function known to the compiler, like `inspect`, so the grammar does not change)*:
  1. Inside `body`, an arithmetic operation whose result type is a bounded integer type `A` of at most 32 bits is computed at the next wider type `W` of the same signedness (`i8` to `i16`, `i16` to `i32`, `i32` to `i64`, and likewise from `u8` up to `u64`). Its operands of type `A` are widened, which is exact, and literals take `W`. An intermediate result has type `W` and performs `Overflow` only if it does not fit `W`; one `+`, `-` or `*` of two widened operands always fits.
  2. The result of `body`, of type `A`, is narrowed from `W` once, at the end, and performs `Overflow` if it does not fit `A`.
  3. A call inside `body` keeps its callee's signature: an argument computed at `W` and passed where `A` is expected is narrowed there, which may perform `Overflow`.
  4. The result type of `body` must be a bounded integer type; any other type is a type mismatch (`T002`). For `i64` and `u64` the wider type would need 128-bit integers, which the language does not have (`spec/stdlib.md` §4.9); `widen` at those types is `error[T026]: widen at <type> needs a 128-bit integer type`, a limit of the compiler.

```fixed
fn scale(a: u32, b: u32, c: u32) -> u32 with Arithmetic =
    widen(() -> a * b / c)       // a * b at u64 cannot overflow; one narrowing at the end
```

**Rule E3.6.i (Members without effects).** The explicit members of `Numeric` perform no `Overflow` (`spec/stdlib.md` §4.9): `wrapping…` gives the result modulo 2^n (`MIN / -1` is `MIN`), `saturating…` gives the nearest value of the range, and `checked…` gives `is Optional of Self`. `wrappingDiv`, `wrappingRem` and `saturatingDiv` still perform `DivideByZero`. On `f32` and `f64` the wrapping and saturating members are the IEEE 754 operations. They perform no `Rounding` either: each says, by its name, which value stands where the exact one does not fit *(author's choice)*. `checkedAdd`, `checkedSub`, `checkedMul` and `checkedDiv` give the operator's value where they give one, so they are `with Rounding`, which the integer types do not perform. A hash function or a checksum says what it means by calling them.

**Rule E3.6.k (`Rounding`).** (Owner's decisions of 2026-12-31.) `Rounding` marks that a value may be other than the exact result, because its type has no such value and the operation gave the nearest one. The effect has no operation. So nothing aborts, no handler clause names it, no evidence is passed for it (`spec/compilation_model.md` §4) and it costs nothing at run time: no instruction of a program stands for it. It says in the type of a function what IEEE 754 says of its operations: `(a + b) + c` and `a + (b + c)` may differ, and a sum depends on its order.

It is performed by:

| Operation | On | Not performed where |
|---|---|---|
| `+`, `-`, `*`, `/` and `add`, `sub`, `mul`, `div` | `f32`, `f64`, `Decimal64` | the prover shows that the type has the exact result (below) |
| `checkedAdd`, `checkedSub`, `checkedMul`, `checkedDiv` | the same | |
| `sqrt`, `sin`, `cos`, `exp`, `log` | `f32`, `f64` | |
| `roundTo` (`spec/stdlib.md` Rule S4.9.o) | `f32`, `f64`, `Decimal64` | |
| `toF64`, `toF32` (`ToFloat`) | every type | each value of the source type is one of the target: `i8` to `u32` to `f64`, `i8`, `i16`, `u8` and `u16` to `f32`, `f32` to both, `f64` to `f64`; the prover shows that this one is (below) |
| `fromI64`, `fromU64`, `fromF64`, `fromDecimal`, `parse` | `f32`, `f64`, `Decimal64` | `fromI64`, and at `Decimal64` `fromU64` and `fromDecimal`: the prover shows that the value is exact (below) |
| each of these, and a literal (a `fromI64` or a `fromDecimal`), through a bound | a type parameter, a choice point | |

Nothing else performs it *(author's choices)*: `%` and `-a`, which are exact; comparisons, `abs`, `floor` and the truncations to an integer, whose results are what they say; `show`, `fixed` and `scientific`, which give text; a literal at a known type and `pi`, which the program wrote; and the explicit members of Rule E3.6.i. No operation of an integer type performs it.

1. **Declaring it.** It is an ordinary effect of a row: a `fn` whose body performs it declares it, alone or by `Arithmetic` (Rule E4.5.f), or `E080` is reported; a lambda's row holds it (Rule E5.5); a requirement of a capability that is without it admits no body that rounds.
2. **Marking a value.** A program's own type marks what it rounds with `rounded(x)`, which gives `x` and performs `Rounding`: `fn mul(other: Cents) -> Cents = rounded(…)`.
3. **Answering for it.** `nearest(body)` gives the value of `body` without the mark. The program states there that the nearest value is what the caller wants: a pixel drawn, a text shown, a `show` whose requirement declares no effect. Both are functions of the prelude (`spec/stdlib.md` §4.13).
4. **Where it counts for nothing.** The mark says something of a value that a caller gets, so it is not checked where no caller gets one: a prop body, the predicate of a data invariant and an equivalence of a `merge` may round, and are read with the values they give (`spec/properties.md` Rule P4.2). It does not keep a callback or a fork site out of the lanes of a parallel run (Rule E7.8), a `fold` from being fused, or a constant from being evaluated once: only effects that can be observed do. As an outcome of a function it counts zero (`spec/reports.md` Rule RP4.1).
5. **What it decides.** A capability that has several candidates, one of which rounds, has candidates that give different results: the program chooses (`spec/type_system.md` Rule 6.5.5.a).

**Proved exact** (user's request of 2027-01-01). The prover removes `Rounding` from an operation or a call as it removes the other two (Rules E3.6.e.1 and E3.6.e.4), where one of these follows from what is known there:

- An integer `n` that becomes an `f64` (`n.toF64()`, `f64.fromI64(n)`) is from -2^53 to 2^53; one that becomes an `f32` is from -2^24 to 2^24. Between these bounds the type has every integer.
- `Decimal64.fromI64(n)` and `fromU64(n)`: `n` is from -10^16 to 10^16. `Decimal64.fromDecimal(digits, exponent)`: `digits` is, and `exponent` is at least -398. The bodies in the prelude say so with `if … : d else: rounded(d)`, and nothing in the compiler knows these numbers.
- Any `fn` or member of a program that calls `rounded` under a condition: a call performs `Rounding` unless the caller shows that the condition does not hold there.

- `+`, `-`, `*` or `/` on a type that satisfies `Precision` (`spec/stdlib.md` Rule S4.9.p), which states its radix, its `whole` and its `places`: the exact result is one of the type's numbers, and then the operation gives it. Two ways show it *(author's choices)*:
  1. **Both operands are values the prover reads:** a literal (at a float type, the float it gives), an integer that became a value of the type (`toF64`, `toF32`, `fromI64`, `fromU64`, `fromDecimal` with a constant exponent), a `let` of one of these, a negation of one, its `roundTo`, or such an operation on two of them. Each is an integer, its digits, times a power of the radix: with `n: u32`, `n.toF64() * 0.5 + 1.0` is `(n + 2) * 2^-1`. The goal is that the digits of each result in it are from `-whole` to `whole`, with at most `places` of them after the point. The types of the integers settle most goals, and the prover the rest, from what is known there. A divisor is a constant. By one whose prime factors are those of the radix nothing more is asked: `/ 4.0` at any of the three types, `/ 100.0` at `Decimal64` alone. Of another the rest divides the digits, which is a goal too: `/ 3.0` and `/ 12.0` where `n % 3 == 0`, and `9.0 / 3.0`.
  2. **One operand is a float that the prover does not read, the other a constant power of the radix:** `x * 2.0`, `x / 4.0`. That keeps the digits of `x`, so the goal is that the result is neither too great nor too small. Where it makes `x` greater, conditions bound `x` on both sides (Rule E3.6.e.7), its distance from zero times the power below `whole`; where it makes it smaller, they show that `x` is at least 1 or at most -1. By 1 or -1 it needs no condition.
- A conversion to a float type from a type with `Precision` whose numbers are all among those of the target: `f32` to `f64`.
- `x.roundTo(p)`, with `x` a value that the prover reads and a radix of 2, 5 or 10: `x` has no more than `p` places, by its digits where `p` is a constant (`(n.toF64() / 4.0).roundTo(2)`), else by `p` alone.
- `f64.parse("0.5")`, and `parse` of `f32` and `Decimal64`: the text is a literal, or a `let` of one, and its number is one of the type's.

So `n.toF64()` with `n: u64 is below(1000)` performs nothing, and `(n % 1000).toF64()` with any `n`, and `cents / 100.0` with `cents = Decimal64.fromI64(c.toI64())` and `c: i32`. What integers decide and the prover does not show is an entry of the effect summary table, which the callers may prove.

`x * 2.0` with an `x: f64` of which nothing is known performs `Rounding`, and not for want of a proof: twice 10^308 is beyond `f64`, which gives an infinity, and half of the least `f64` above zero is zero. Nothing shows that `parse` of an unknown text, `roundTo` of an unknown float or an operation on two of them is exact. Nor does the prover show it where the operation is in a lambda whose element it knows nothing of, or of a product of three or more integers that conditions bound and not their types.

What is proved exact performs no `Overflow` and no `DivideByZero` either, since the type has the result: `Decimal64.fromU64(n.toU64()) * 1.05` with `n: u32` performs nothing. The callee keeps its checks. So where a type's `Precision` is wrong, an operation that should not abort does, as one that no row names: the handler of `Overflow` that is installed takes it, and without one the program ends with the message of the check. Nothing in it is undefined.

```fixed
data Cents:
    Cents(value: i64)

fn half(c: Cents) -> Cents with Rounding =
    if c.value % 2 == 0: Cents.Cents(c.value / 2) else: rounded(Cents.Cents(c.value / 2))

fn even(c: Cents) -> Cents = if c.value % 2 == 0: half(c) else: c     // performs nothing
```

```fixed
fn mean(a: f64, b: f64) -> f64 with Rounding = (a + b) / 2.0

data Celsius:
    Celsius(value: f64)

Celsius satisfies Show:
    fn show -> String = nearest(() -> self.value * 1.8 + 32.0).show().concat(" F")
```

**Rule E3.6.j (Unhandled at `main`).** `Overflow` and `DivideByZero` belong to the effects the runtime handles for `main` (Rule E5.4). Its handler prints `fixed: panic: arithmetic overflow at <file>:<line>:<column>`, or `fixed: panic: integer division by zero at <file>:<line>:<column>`, to the standard error, and ends the program with exit status `101`, the status of the runtime's panics today *(author's choice: the text and the status)*. The position is that of the operation, also of `Overflow.overflow()` or `DivideByZero.divideByZero()` performed by name (owner's decision of 2026-11-24, item 8). It travels as a hidden argument of the operation that a handler clause in the program does not see, so no value of the program depends on a source position, as for the diagnostic sinks (Rule E4.6) *(author's choice)*; through a capability table, as a hidden last argument of the entry, never a global the caller sets (owner's decision of 2026-11-25; the convention is `spec/compilation_model.md` Rule CM4.6). In generic code the position is that of the generic operation as written (`x + x` in a function, its lambda or a `satisfies` body), not that of a call of the generic function: a generic function that calls another reports the callee's operation where that fails *(author's choice)*. This is the exit status of the program that `fixed ship` built, not an exit code of the compiler: a run-time abort has no class in `spec/reports.md` Rule RP5.5, which covers the compiler's commands only.

**Rule E3.6.e.8 (A proved operation cannot overflow).** (The same plan, slice S9.) A `+`, `-` or `*` on an integer type whose check a proof removed (Rules E3.6.d, E3.6.e.6) compiles to the machine operation that the optimiser may take not to overflow (LLVM's `nuw` on an unsigned type, `nsw` on a signed one), and so do the compiler's own counters. The optimiser can then simplify indices as it does those of a C program. Nothing is claimed of an operation that keeps its check, or of the `wrapping…` members (Rule E3.6.i), which leave the range by design: they compile to the plain operation. A proof may rest on an `assumed` claim (Rule E3.6.e). Where that claim is false and the operation does overflow, the behaviour of the program is undefined, as it is for a read whose test the same claim removed (`spec/properties.md` Rule P7.8.a).

**Rule E3.6.e.9 (What a `fold` passes on keeps its size).** (Owner's request of 2026-12-24.) In `x.fold(init, (acc, e) -> body)` and `x.foldRight(init, (e, acc) -> body)` with a lambda written as the argument, `acc` has the size of `init` in every step, and so has the result, where the prover shows that the value of `body` has the size of `init` if `acc` has it. So a step may also build its value anew, `(a, _) -> Updating.tabulate(n, f)` from an `init` of size `n`. For a type that satisfies `Grid` it is both sides. It follows by induction over the steps, and for the `fold` of every type: the type of `acc` is a parameter of the member, so the member has no value of it but `init` and what a step returns.

```fixed
fn ones(a: Own) -> Own = FoldingSequence.indices(a.size()).fold(a, (b, i) -> b.set(i, 1))      // i < a.size(), and b.size() == a.size()
```

The value of `body` has the size of `acc` as a proof of a read sees it (Rule E3.6.e): through `set`, `let`s, calls of functions by name that keep it, inner `fold`s, and every branch of an `if` or a `match`. A step that returns a value of another size, or one whose size nothing states, leaves the size of `acc` unknown, and a `set` in it needs a test. An array inside a tuple that is passed on is not covered *(state of the implementation)*. A `fold` inside a step may need what the outer one passes on to have the size of its `init`; it is shown as part of the outer induction. The compiler types the bodies again when it finds such a `fold`, as it does for a table (Rule E3.6.e.4); the proof for one `fold` never takes the claim it proves.

A data value of one variant that is passed on keeps the sizes and sides of its fields in the same way, those of the data in its fields included (owner's decision of 2026-12-30):

```fixed
data Wave:
    Wave(re: Image, im: Image)

fn apart(n: u64, w: Wave is square(n), i: u64 is indexBelow(n)) -> Wave is square(n) =
    FoldingSequence.indices(n).fold(w, (t, x) -> match t:
        Wave.Wave(re, im) => Wave.Wave(re.set(x, i, 0.0), im.set(x, i, 1.0))      // t.re.width == w.re.width, and so on
    )
```

Each step has to keep all of them: where one field changes its size, nothing is known of the others *(state of the implementation)*. The integers among the fields may change. A field whose type is a program's own `Grid` type is not covered, nor is a data type of several variants.

**Rule E3.6.e.10 (A `u64` below 2^63 converts as a signed integer).** (`docs/plans/phase-5.1-numeric-arrays.md`, slice S13; owner's request of 2026-12-26.) For `n.toF64()` and `n.toF32()` with `n` a `u64`, and for `u.truncateToU64()` without its range check (Rule E3.6.e.7), the prover is asked whether the `u64` is below 2^63, with the premises of Rule E3.6.e.6. Where it is proved, the conversion compiles to that of a signed integer, which gives the same value and is one instruction on every processor. Where it is not, it is an entry of the table, as an operation is in Rule E3.6.e.6, also for a `fn` that calls itself; the entries of reads and operations come first within the bounds of Rule E3.6.e.5, and a call that proves one runs a version with the signed conversion (`spec/stdlib.md` Rule S4.16.g). Else the conversion is the one of `spec/stdlib.md` Rule S4.9.j. A goal with no constant from 2 to 2^63, in its premises or in the value, and no variable of a type narrower than `u64` is not asked, since nothing in it gives a bound but, at most, a product that does not overflow. The goals of Rule E3.6.k for an integer that becomes a float are left out in the same way, with the bound of the float type in place of 2^63.

**Rule E3.6.e.11 (A refinement of the elements of an array).** (Owner's decisions of 2026-12-28.) `Array of u8 is ascii()` refines the elements (`spec/type_system.md` Rule 6.3.0, "What may stand before `is`"). It may be the type of a parameter or the result of a top-level `fn` or of a capability's method, with any integer type and any generators for it. Elsewhere it is `E107`, as a refinement of an integer is. It is established where an array meets the type, on each value that may become one of its elements:

- for `Updating.tabulate(n, f)`, each value that the lambda `f` returns, by what is known there, the position below `n` among it; or the refinement of the result of the `fn` that `f` names, if its arguments are constants;
- for `a.set(i, v)`, the value `v`, and the elements of `a`;
- for a parameter, a call or a `let` of one, what its own type says of its elements, and what the compiler sees of them (Rule E3.6.d, item 4);
- for an `if`, a `match` or a block, each branch that returns.

Of any other array nothing is known but the range of its element type. What is not shown is `E107` at the element or the array. In return the refinement is a premise about `a.at(i)` wherever `a` has it, and about the element that the lambda of `a.map(f)` and of `a.fold(init, f)` takes. The proof takes `tabulate` and `set` for those of the built-in array. Where the type of such a call is another one, or a program declares a type of its own that satisfies `Updating` and the type is left to the compiler, a refinement is `E107` and `String.fromUtf8` keeps its `Decode` (`spec/stdlib.md` Rule S3.7.c).

```fixed
fn centre(i: u64, n: u64) -> f64 with Rounding = (i.toF64() + 0.5) / n.toF64()
fn line(n: u64) -> Array of f64 with Rounding = Updating.tabulate(n, (i) -> centre(i, n))       // i < n, and n < 2^63: an array has n elements
```

The rule changes no value, no row and no diagnostic. A proof may rest on an `assumed` claim, with the consequence that Rule E3.6.e.8 gives.

**Rule E3.6.e.12 (A refinement of a type parameter).** A type parameter may have refinement calls among its bounds: `age: N is Numeric + between(0, 150)`, `distance: Distance is between(0, 1000)`, `a: is Show + between(0, 9)`. In the places of the table above, that is a refinement as one of a known type is: an obligation on the argument at each call by name, and on each value the body returns, proved or `E107`.

```fixed
fn validateAge(age: N is Numeric + between(0, 150)) -> N = age
let a: u64 = validateAge(29)
let b: u64 = validateAge(2999)       // E107: refinement between(0, 150) on N is not proved here:
                                     // counterexample: the argument may be 2999
```

1. **The type of the argument** has to be one whose order the prover knows: an integer type, or a data type read by its fields. An integer literal of a data type that satisfies `Numeric` is no number for the prover, since such a type has an order of its own; nor is one of a type parameter, whatever laws its bound has, since a caller may pass such a type. A float, a `String` or a value of another type parameter is `E107`.
2. **A generic caller** has nothing to compute with. It passes on a parameter of its own that has the same refinement (`spec/type_system.md` Rule 6.3.1), with its own arguments for the parameters that the refinement names. A narrower refinement, or a condition in the caller's body, does not prove it yet.
3. **A literal without a type yet** is proved as an `i64`, the type it gets by itself. Where the program gives the argument another type later, a constant keeps its proof if that is an integer type, and any other value is `E107` with the hint to write its type.
4. **Another value of the type `N`** has no refinement: in `fn f(a: N is Show + between(0, 9), b: N)`, nothing is known of `b`, and nothing asked.
5. **Elsewhere it is `E107`**, where it is written: in the type of an element (`is Folding of (N is Numeric + between(0, 100))`), on a parameter with a default, of a nested `fn`, a lambda, a static member, an effect's operation or a function type, in an `of` clause or an `extends`, on the binder of a `forall`, and through a `type` alias.

(State of the implementation: `typer/TypeParamRefinements.scala`, `Ranges.established`.)

**Rule E3.6.e.13 (A bound removes no effect)** (owner's decision of 2026-12-30). What a type parameter's bound says of its operations are laws (`spec/stdlib.md` Rule S4.9.k), and laws are algebra: they say what a result is where there is one, not that there is one. `Integral` says that `N` is no float and no decimal. It does not say which integers `N` has, nor what a conversion of `N` gives. So an operation, a literal and a conversion at `N` have the row of the requirement (Rule E3.6.c), whatever condition stands around them; a read by an index of type `N`, or by one converted from it, keeps its test; and a recursion that counts in `N` is not seen to end (`spec/type_system.md` Rule 7.4.h).

```fixed
fn next(i: N is Integral, n: N) -> N with Overflow + Rounding = if i < n: i + 1 else: i
fn next8(i: u8, n: u8) -> u8 = if i < n: i + 1 else: i          // performs nothing: the range of `u8` is known
```

An effect leaves the row where the type is known, by its range and what the program proves of the value (Rule E3.6.d). The laws of `Integral` serve there too, as premises about exact results. A call of `next` at `u8` still performs what the row of `next` says: the entries of a generic function (Rule E3.6.e.4) are not read at the type of the call.

(Tests: `matrix/prover-generics.matrix`; `modes/integral`, with a program's type whose conversion is wrong.)

**Rule E3.6.e.14 (A local function knows what its calls know)** (owner's request of 2026-12-30). A **local function** is a nested `fn`, or a lambda that a `let` binds to a name. If every use of its name is a call of it, its code runs only from those calls. So what holds at each of them holds in its code.

```fixed
fn shift(a: Array of u64, i: u64, n: u64) -> u64 with OutOfBounds =
    let next = (k: u64) -> a.at(k + 1)          // performs no Overflow, and the read has no test
    if i < n && n < a.size(): next(i) else: 0

fn kept(a: Array of u64, i: u64) -> u64 =
    fn go(k: u64) -> u64 = k.wrappingAdd(i + 1) // `i` is the caller's: performs nothing
    if i < a.size(): go(7) else: 0
```

1. **What is asked.** A goal in the code of a local function (an effect to remove, a refinement or an invariant to show, a test of a read) is first asked with what its own place knows (Rule E3.6.d). Where that does not prove it, it is asked once for each call of the function, with what holds at the call too: the conditions there, each integer parameter equal to its argument, and the sizes and fields of any other parameter those of the argument, where that is a binding or a field read. It is proved if every call proves it. Where a call does not and is itself in a local function, that function's calls are asked in turn.
2. **What is around the declaration** holds in the body of a nested `fn` as in a lambda, whatever its uses are.
3. **Where nothing is learnt.** A function that is used in any other way (passed on, returned, bound to another name, after `|>`), one with no call, and one with more than 16 calls keep what their own place knows, and so does a goal that would be asked at more than 64 calls, those of the functions around it counted *(limits of the implementation)*. A call inside the function itself (`rec fn`) must prove the goal as any other, for the arguments it passes; what its own run knows is that run's, so nothing is assumed of the run it starts.
4. **The row.** An effect removed so leaves the row of the function, and `W081` says so where the row was written. A goal that one call does not prove stays: the effect is then in the function's row, and Rule E3.6.e.4 removes it at the calls that prove it, for a nested `fn`. A binding of the function around it has the same value in both.
5. **A function at the top level** is not one of these: its row and its refinements are its contract, which its body meets alone.

(State of the implementation: `typer/LocalCalls.scala`; the calls are those the round of typing before found, and the last round uses exactly what it finds. `matrix/fact-positions.matrix`, `modes/forks_known`.)

**Compilation.** An operation that performs an arithmetic effect compiles to the checked machine operation (`llvm.sadd.with.overflow` and its kin, a compare for the divisor) and a branch to the operation's call (Rule E7.2) on the failing path. Where a clone knows the handler (§7.6), the branch goes to the handler's code directly. An operation from which Rule E3.6.d removed the effect, or whose check Rule E3.6.e.6 or E3.6.e.7 removed, compiles to the unchecked machine operation (Rule E3.6.e.8).

*As built*, in a program compiled as one in which no code that `main` reaches handles an arithmetic effect, the failing path ends the program at once, with the message and the status of Rule E3.6.j. A package does not see whether another one handles the effect, so its failing path always aborts, and the runtime gives that message at the end of `main` if nothing took the failure. The failing path then goes straight to the way out of its function, which drops what is live and returns; where the check holds, nothing is tested.

## 4. Effect rows

An **effect row** is an unordered, duplicate-free **set** of `EffectBound`s, written `with E1 + E2 + ...`.

**Rule E3.6.e.15 (A refinement of a value known by a bound).** (Owner's decision of 2026-12-30, `docs/plans/proved-reads.md`.) Where a generator constrains a bound with a size or sides, `Self.size()`, or `Self.width` and `Self.height`, in its props are those of the value:

```fixed
type Line = RandomAccess of (f64, u64)

fn sameSizeAs(a: Line) -> cap of Line =
    prop long: Self.size() == a.size()

fn dot(a: Line, b: is Line + sameSizeAs(a)) -> f64 with Rounding =
    FoldingSequence.indices(a.size()).fold(0.0, (s, i) -> s + a.at(i) * b.at(i))        // no `OutOfBounds`

fn both(a: Line, b: Line) -> f64 with Rounding = if a.size() == b.size(): dot(a, b) else: 0.0
fn wrong(a: Line, b: Line) -> f64 with Rounding = dot(a, b)          // E107
```

1. **What the prover knows of the argument** is what it knows for a read (`spec/stdlib.md` Rules S4.16.e and S4.16.f): the size or sides of what `tabulate` builds and of what `set` gives, on every type, by the laws of Rule S4.16.i and the signature of `Grid.tabulate`. What the signature of another `fn` or member states of its result is known where a `let` names the call and where the call stands as an argument or is read: `dot(a, made(n))`, `made(n).at(0)`.
2. **It is written** after the capabilities of the bound, `b: is Line + sameSizeAs(a)`, or on a named parameter, `b: L is RandomAccess of (f64, u64) + sameSizeAs(a)`. `b: Line is sameSizeAs(a)` declares a type parameter named `Line`, which is `T004`.
3. **The type that the generator constrains** says what `Self.width` is. In a `cap of Image`, with `Image` a bound of `Grid`, it is the member; in a `cap of Volume`, with `Volume` a data type, it is the field. So a value whose type has a field named `width` that is not its side is refined by its side.
4. **A field known by a bound** is read too: in a `cap of Wave`, with `data Wave: Wave(re: Image, im: Image)`, `Self.re.width` is the width of the field. It is known of a parameter with the refinement, of a call whose result states it, and of a constructor call by its arguments. An invariant of the data type (`spec/properties.md` Rule P3.2) does not read such a field yet.

**Rule E3.6.e.16 (A requirement that an effect stands for).** (Owner's decision of 2026-12-30, `docs/plans/proved-reads.md`, stage 3.) A refined parameter of a top-level `fn` may end in `else` and an effect:

```fixed
fn dot(a: Line, b: is Line + sameSizeAs(a) else OutOfBounds) -> f64 with Rounding =
    FoldingSequence.indices(a.size()).fold(0.0, (s, i) -> s + a.at(i) * b.at(i))

fn norm(a: Line) -> f64 with Rounding = dot(a, a)                          // proved: no `OutOfBounds`
fn both(a: Line, b: Line) -> f64 with Rounding + OutOfBounds = dot(a, b)   // not proved: tested
fn wrong(a: Line, b: Line) -> f64 with Rounding = dot(a, b)                // E080
```

1. **The body** takes the requirement as true, as without `else`. The effect is not in the row of `dot`.
2. **A call that proves the requirement** is the call without `else`: no test and no effect.
3. **A call that does not** evaluates the arguments, tests the requirements with an `else` that it does not prove, from the left, and then calls the function. A requirement that is proved adds neither a test nor an effect. Where a test fails the call performs the effect, before any work of the body, also where the body would not have needed the requirement. The effect is in the row of the caller, and `E080` there names the requirement that is not proved. A requirement without `else` is still `E107` where it is not proved.
4. **The test** is the props of the generator, of the value of the argument. So each prop consists of comparisons, `&&`, `||`, `!`, `implies`, `if`, arithmetic and calls. A `forall` is no test, and neither is a prop that uses a top-level name which a parameter of the function hides. The test performs nothing: arithmetic in a prop cannot overflow (`spec/properties.md` Rule P4.2, `E103`). Arithmetic in an argument of the generator may: of `a: is Line + ofSize(n + 1) else OutOfBounds` the test computes `n + 1`, so the function has to declare `Overflow`, or the requirement is `E115`.
5. **The effect** has one operation, without parameters, of type `!`: `OutOfBounds`, `DivideByZero`, `Overflow`, or one that the program declares so.
6. **`E115`** is an `else` that breaks point 4 or 5, or that is in another place: on a parameter of a member, of a local `fn` or without a refinement of its own.
7. **Only a call by name** may test. `x |> f(y)`, and `f` used as a value, are `E107` where a function type does not state the requirement; write the lambda. A `pub fn` of a package may not have a requirement, with or without `else`.

As built (`typer/Requirements.scala`): the call calls a function `dot$tested$b`, which tests and calls `dot`. The prover shows the requirement in it from the test, so the test is the requirement. The reports of the compiler name that function.

### 4.1 Composition with `+` (Rule E4.1)

`+` on effect rows is set union: associative, commutative, idempotent.

```text
with Console + Fail of String                    ≡  with Fail of String + Console
with Console + Console                            ≡  with Console
with Console + (Fail of String + Console)         ≡  with Console + Fail of String
```

### 4.2 Effect identity (Rule E4.2)

Two effect bounds `E of (X1, ..., Xn)` and `E of (Y1, ..., Yn)` are the **same effect** iff:

1. They share the same effect-name symbol (resolved per `use` imports).
2. Their `of` arguments are equal as types (per type_system.md's type equality, which is structural for primitives and nominal for declared `effect`/`cap`/`data`).

`Fail of String` and `Fail of i64` are distinct. A `Fail` declared in package `a` and a `Fail` declared separately in package `b` give two distinct `Fail of String` effects — effect identity is nominal, not structural.

This identity must survive separate compilation, linking and suppression. For example, the prelude's `Fail` applied to `H` from package `a` differs from the same `Fail` applied to `H` from package `b`, even when the two types have identical layouts. Every importer of the same declaration must agree on its identity regardless of declaration or encounter order. If a runtime encoding assigns one identifier to distinct instances, the compiler or linker must reject the conflict before execution.

### 4.3 The empty row

The empty row `with `(written by omitting the `with` clause entirely) is the identity for `+`. A function with no `with` clause is **pure** — it cannot call any effect operation directly. A function *type* written without the clause is pure too, except in a parameter, where the omitted row is the caller's to choose (Rule E8.5).

### 4.4 Effect-row subtyping (Rule E4.4)

`E_1 ≤ E_2` (E_1 is a sub-row of E_2) iff `E_1 ⊆ E_2` as sets of effect bounds. A function expected to perform `with E_2` may be supplied a function with `with E_1` if `E_1 ≤ E_2` — the caller "promises more than is delivered," which is safe. The rule applies wherever two function types meet, inside other types too (Rule E8.6).

Combined with §3.3: `with !` (a row containing `!` alone, conceptually) is a sub-row of every other row, since `!` indicates the function does not return.

### 4.5 Effect aliasing (Rule E4.5)

The `type` syntax (per `spec/syntax_grammar.ebnf` §7) extends to effect rows. The typer determines whether a given `type X = R` is a **cap alias** or an **effect-row alias** by inspecting `R`:

- If every `+` chain element resolves to an `effect` declaration → effect-row alias, usable in `with` clauses.
- If every element resolves to a `cap` → cap alias, usable in `is` bounds.
- Mixed kinds are a compile error: `error[E084]: type alias mixes capabilities and effects`. Not built: the compiler accepts such an alias (`docs/plans/implementation-plan.md` row 41).

**Rule E4.5.a (Effect-alias expansion).** An effect alias `type X = E1 + E2 + ...` is expanded at every use site to its constituent effects:

```fixed
effect Console:
    fn printLine(msg: String) -> ()
effect FileSystem:
    fn readFile(path: String) -> is Result of (String, String)
effect Clock:
    fn now -> u64

type IO = Console + FileSystem + Clock

fn run() -> () with IO = ...
// equivalent to:
// fn run() -> () with Console + FileSystem + Clock = ...
```

**Rule E4.5.b (No parameterised effect aliases).** An effect alias takes no type parameter. The grammar's `TypeAliasParams` are value parameters: `type AppEffect(E) = …` parses, but `E` is a value, not a type. An `EffectBound` in a row takes arguments only through `of`, so the use `with AppEffect(String)` does not parse. A row with a parameterised effect is written out:

```fixed
type AppEffect = Console + Log

fn run() -> () with AppEffect + Fail of String = ...
// expands to: with Console + Log + Fail of String
```

Whether effect aliases should take type parameters (for example `type AppEffect of E = Console + Fail of E + Log`, used as `with AppEffect of String`) is open (OQ-E9).

**Rule E4.5.c (Aliases in handlers).** When a `handle` block subtracts effects from a row containing an alias, the alias is first expanded and then individual effects are subtracted per Rule E5.3:

```fixed
type IO = Console + FileSystem

fn run() -> () with IO = ...

handle run():
    Console.printLine(s) => ...
    FileSystem.readFile(p) => ...
    return(v) => v
// SUBJECT row expands to Console + FileSystem; clauses cover both → outer row is empty
```

**Rule E4.5.c.1 (An alias as the name of a clause's effect).** A handler clause may name an alias that expands to exactly one effect, and then handles that effect (owner's decision, fourth round of P6; it settles OQ-E12):

```fixed
type ParseFail = Fail of String

fn parse(s: String) -> u64 with ParseFail + Fail of i64 = ...

handle parse(input):
    ParseFail.fail(e) => 0          // the instance Fail of String
    Fail.fail(code: i64) => 1       // the other one, by the type (Rule E6.1.a)
```

The alias is a name and nothing more: `ParseFail` and `Fail of String` are the same effect in every row, and two aliases of one instance name the same effect. An alias that expands to several effects (`type IO = Console + FileSystem`) names no clause: `error[E086]: IO is an alias of 2 effects; name one of them`. This is also the way to pick an instance whose operation has no parameter that mentions the `of` argument (`State of S` with `fn get -> S`), which Rule E6.1.a cannot tell apart.

**Rule E4.5.d (Composition).** Aliases compose freely:

```fixed
type IO = Console + FileSystem
type RuntimeEffects = IO + Clock + Log
// expanded RuntimeEffects: Console + FileSystem + Clock + Log
```

Expanding an alias preserves each constituent effect’s declaration (Rule E3.5). A linear constituent confers no guarantee on the others.

**Rule E4.5.e (No `extends` in effect aliases) — resolves X4.** Effect aliases are **pure aliases** — textual expansion to a `+`-combined row of effects. The `extends` keyword is **not** valid in an `EffectAliasDecl`; an alias declaration of the form

```fixed
type X extends Y = E1 + E2     // ❌ compile error
```

is rejected by the parser (and would have no useful semantics since aliases are not nominal types). Composition of effect rows is achieved by the `+` operator inside the RHS, not by inheritance:

```fixed
type X = Y + E1 + E2           // ✅ correct — Y is expanded, then E1 + E2 added
```

The corresponding question for `effect` declarations (whether `effect MyConsole extends Console: ...` is allowed) remains deferred per OQ-E3.

**Rule E4.5.f (An alias of several effects is a group).** (Owner's request of 2026-12-31: "a hierarchy of these marker effects, so code doesn't get too verbose"; the form is the author's choice.) An alias in a `with` clause says that the body may perform the effects it expands to, any part of them. So it is unused, `W081` (Rule E5.2), only where the body performs none of them, and the warning then names the alias; an effect that is written by its own name is unused where the body does not perform it, as before. Where a part of a group is not performed, the compiler removes that part from the row of the function (Rule E3.6.e.3), so a caller of `fn half(x: f64) -> f64 with Arithmetic = x / 2.0` performs `Rounding` alone.

Groups are the hierarchy of the effects. An alias may name others (Rule E4.5.d), so a program may put `Arithmetic` in a wider group of its own:

```fixed
type Arithmetic = Overflow + DivideByZero + Rounding     // the prelude's
type Kernel = Arithmetic + OutOfBounds                   // a program's

fn dot(a: Array of f64, b: Array of f64) -> f64 with Kernel = …
```

A handler clause still names one effect (Rule E4.5.c.1), and a function type in a parameter states what the caller's function may perform. A nominal form, `effect Rounding extends Arithmetic`, would say no more in a row, and stays deferred (OQ-E3).

### 4.6 Diagnostic sinks are not effects (Rule E4.6)

`inspect(x)` and `trace("…")` write to the diagnostic channel (`spec/diagnostics.md`). They are not effects: they do not appear in any row, a pure function may call them, and no `handle` can intercept them. The text they produce never becomes a value the program holds, so a program's result cannot depend on them; that is what lets them stay out of rows without breaking parametricity or the independence of results from selection. A release build strips them unless a flag keeps them.

### 4.7 Results that depend on timing (Rule E4.7)

*Specified in outline, not built. The operations come with async I/O, which they need.* A program whose result may depend on which of two computations ends first performs the effect `Concurrent`. `race(l, r)`, which ends as the side that ends first does, performs it. Evaluation in lanes does not: its result is that of sequential evaluation (`spec/quantities.md` Rule Q5.13.c), so `par` and `parMap` have the rows of their arguments and no more.

1. A program without `Concurrent` in its row has one result. With it, it has a set of possible results, and no prop may state what it equals.
2. `Concurrent` never enters a lane (`spec/quantities.md` Rule Q5.13.a.1).
3. It can be handled. A handler that runs the left side only is sound: its result is one that the program may have. That gives a run on one thread and a test that repeats.

These are theorems of the model `formal/Fixed/Concurrent.lean` (`quiet_unique`, `race_differs`, `leftFirst_ends`). `race` cancels the side that did not end first *(owner's decision of 2026-12-30)*. Open: how that side sees it, for which an effect, an interruption, is the first proposal, and when its resources are released (`docs/plans/parallel-lanes.md`).

## 5. Effect inference

### 5.1 Inference algorithm (Rule E5.1)

For each function definition `fn f(args) -> T with R = body`, the typer computes the **inferred effect row** `R_inferred` of `body` as follows:

1. Start with the empty row.
2. Walk the body's typed AST. For each:
   - Direct effect-operation call `E.op(args)`: add `E` (with its `of` args resolved at this call site) to the row.
   - Function call `g(args)` where `g`'s declared signature has `with R_g`: add `R_g` to the row.
   - `handle SUBJECT: clauses` block: let `R_S` be SUBJECT's evaluation row, `H` the effect instances the clauses handle (Rule E5.3), `R_op` the union of the operation-clause bodies' evaluation rows, and `R_ret` the explicit `return` clause body's evaluation row, or the empty row if there is no `return` clause. Add `(R_S − H) ∪ R_op ∪ R_ret` to the row (Rule E6.6). Omitting the `return` clause behaves as the identity `return(v) => v`, which performs no effect. Returning a function with an explicit latent row does not invoke it, so that row is not part of the evaluation row; invoking the returned value adds its type's row at the call site (Rule E5.5).
   - Lambda body: the lambda's body has its own row; if the lambda is invoked at this position, its row is added.
3. The result is `R_inferred`.

### 5.2 `with` clause check (Rule E5.2)

The typer verifies `R_inferred ≤ R` (per Rule E4.4). Concretely, every effect performed in the body must be declared in the function's `with` clause.

Error:

- `error[E080]: undeclared effect <E>`: an effect appears in `R_inferred` but not in `R`.

Warning:

- `warning[W081]: unused declared effect <E>`: an effect is declared in `R` but does not appear in `R_inferred`. It is a warning because an unused declaration may be intentional, for forward compatibility. (The code, confirmed by the owner as `E081`, is `W081` since the owner's decision of 2026-11-25 that every warning has a `W` code, Rule RP5.5. The compiler removes the effect from the row, Rule E3.6.e.3.) The effect is then removed from the row callers see inside the package, and kept in the exported row of a `pub` function (Rule E3.6.e.3). An alias of several effects is unused only where the body performs none of them (Rule E4.5.f).

### 5.3 Handler clause coverage and subtraction (Rule E5.3)

Handler-clause coverage — that every operation of every handled effect appears in the handler's clause list — is one instance of the unified constructor-coverage obligation defined in `spec/pattern_matching.md` Rule M6.4. The discriminator is the set of handled effects, the constructors are operation names (plus optional `return`), and the algorithm reuses the pattern-matrix machinery from `pattern_matching.md` §6.

A handler block with missing clauses emits `error[E093]: handler does not cover operations <list>` with a copy-pasteable suggestion adding the missing clauses, one per line, each `Eff.op(p1, …) => ...` with the operation's parameters named as declared (`spec/pattern_matching.md` Rule M6.4.c).

A `handle SUBJECT: clauses` block subtracts effects from SUBJECT's inferred row. The subtraction set is the union of the effects mentioned by the clauses:

- A clause `E.op(args) => body` handles `E`.
- A clause `return(v) => body` handles no effect (it intercepts normal completion).

If SUBJECT's row contains `E1 + E2 + E3` and the clauses handle `E1` and `E2`, the row outside the `handle` block is `E3`.

Multiple clauses for the same effect are permitted (one per operation of that effect); they all together "handle" the effect. A second clause of the same operation and effect instance, and a second `return(…)` clause, are unreachable: `warning[W092]`, as for a `match` arm, and the first clause wins (decided 2026-11-24, `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 10). Clauses that pick different instances by the type of a parameter (Rule E6.1.a) are not duplicates. State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 33.

**Coverage:** a handler must provide a clause for every operation of each effect it claims to handle. Coverage is the unified constructor-coverage obligation per Rule M6.4 in `spec/pattern_matching.md`; missing clauses emit `error[E093]: handler does not cover operations <list>` with a copy-pasteable suggestion (Rule E6.5 wildcard clauses were removed per OQ-E2 in v0.2).

### 5.4 Top-level handling (Rule E5.4)

`fn main()` may declare any `with` clause. The compiler-installed runtime provides handlers for the **stdlib effect set**: `Console`, `FileSystem`, `Clock`, `Random`, `Async`, the arithmetic effects `Overflow` and `DivideByZero`, whose handler ends the program with the position of the operation (Rule E3.6.j), `Decode` (`spec/stdlib.md` Rule S3.7.a) and `OutOfBounds` (`spec/stdlib.md` Rule S4.16.b), which end the program in the same way, and `Diverge` and `Rounding`, which have no operation and need no handler (`spec/type_system.md` Rule 7.4.h, Rule E3.6.k) — exact set defined by stdlib. Effects in `main`'s row that are not in the stdlib set are compile errors.

Other top-level entry points (test mains, library entry points) may declare different sets, configurable at the runtime.

### 5.5 Effect inference and lambdas (Rule E5.5)

A lambda's body has its own inferred effect row. The lambda's *type* is `(args) -> T with R_lambda`. When the lambda is *invoked*, its row is added to the invoking function's inferred row at that call site (per Rule E5.1).

This means a lambda passed as a callback can carry effects. Whether the parameter it is passed to allows them, and who accounts for them, is in the type of that parameter (Rule E5.5.a).

**Rule E5.5.a (A function value meets a type).** A function value with row `R_v` meets an expected function type with row `R_e`:

- **The value's row must fit:** `R_v ≤ R_e` (Rule E4.4). Passing the value performs nothing by itself. Whoever calls it through the expected type performs `R_e`.
- **A row variable in `R_e` takes the rest.** The effects of `R_v` that `R_e` does not name join the solution of its row variable (Rule E8.1.a). The row of the called function names that variable, so the call performs them: they join the row of the body that passes the value.

A parameter `f: A -> B`, written without a `with` clause, has such a variable, which has no name (Rule E8.5). This is how the higher-order members of the standard library accept callbacks with effects, and how a function without row variables in its text is polymorphic over effects:

```fixed
fn inner(input: String) -> u64 with Fail of String =
    parseU64(input).fold((v) -> v, (e) -> Fail.fail(e))   // the call of fold performs Fail
```

An expected type that is not a function type, such as a type variable, takes the function type as it is, with its row: `Maybe.Just(() -> Ask.ask())` is a `Maybe of (() -> u64 with Ask)`.

A row never leaves a type. A function that is kept, returned or stored after the handler of its effect has ended still has the effect in its type, so it cannot be called without another handler:

```fixed
fn make() -> (() -> u64 with Ask) = () -> Ask.ask()

fn main() -> () with Console =
    let g = make()                       // performs nothing
    let r = handle g():                  // `g()` performs `Ask`, which is handled here
        Ask.ask() => resume(42)
    Console.printLine(r.show())
```

*(Rule E5.5.b, the confinement of a closure to its handler, is removed with v0.3.51.)*

## 6. Handler semantics

### 6.1 Syntactic form (recap)

```fixed
handle SUBJECT:
    E.op(args) => body
    F.op(args) => body
    return(v) => body          // optional
```

Per the grammar (`HandleExpr`), `SUBJECT` is a single `Expr`. For multi-line subject bodies, extract a local helper `fn` (`handle inner(): clauses`) or wrap the handler in a combinator function taking a thunk (`withX(() -> …)`), as `arithmeticOrNone` and `boundsOrNone` do.

**Rule E6.1.a (One effect at two `of` arguments).** `Fail of String` and `Fail of i64` are distinct effects (Rule E4.2), and one `handle` may handle both. A clause says which instance it handles by the type of a parameter (grammar `HandlerParam`):

```fixed
handle parse(input):
    Fail.fail(e: String) => 0
    Fail.fail(code: i64) => code.toU64()
```

Where the subject's row holds one instance of the effect, a clause needs no type, as before. Where it holds several, a clause whose parameters, with the types written on them, fit exactly one instance handles that one; a clause that fits several is `error[E096]: Fail.fail matches Fail of String and Fail of i64; write the type of a parameter`. Coverage (`E093`) is per instance: a `handle` may handle one instance and leave the other in the row. An operation whose parameters do not mention the `of` argument cannot be told apart this way; for it, and for readability in general, the clause names an alias of the instance (Rule E4.5.c.1). (Owner's decision, fourth round of P6; it settles OQ-E10.)

**Rule E6.1.b (Performing one of two instances).** The same two means pick the instance at the place where an operation is performed, in a function whose row holds one effect at several `of` arguments (owner's decision, fourth round of P6):

```fixed
type ParseFail = Fail of String

fn parse(s: String) -> u64 with ParseFail + Fail of i64 =
    if s.isEmpty(): Fail.fail("empty")      // Fail of String, by the argument's type
    else if s == "?": ParseFail.fail("?")   // the same instance, by its alias
    else: Fail.fail(404 is i64)             // Fail of i64
```

1. The types of the arguments decide where they fit exactly one instance of the row. For an operation whose parameters do not mention the `of` argument (`State of S` with `fn get -> S`), the type the context expects of the result decides in the same way.
2. An alias of exactly one effect (Rule E4.5.c.1) names the instance, is always allowed, and is required where the types do not decide.
3. A call that fits several instances and names no alias is `error[E096]`, as for a clause; the diagnostic lists the instances and suggests an ascription (`spec/type_system.md` Rule 5.11) or an alias. An integer literal alone does not decide between two integer instances.

With one instance of the effect in the row nothing changes.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 41 (in part: clauses and calls pick an instance by type, and `E096`; not by alias).

### 6.2 Operational semantics (Rule E6.2)

Evaluating `handle SUBJECT: clauses` proceeds:

1. Evaluate SUBJECT.
2. While SUBJECT runs, every `E.op(args)` call (where `E` is handled here) is **intercepted**:
   - The continuation up to this `handle` is available to the clause. Verified linear calls implement it by ordinary return (§7.5).
   - Control transfers to the matching clause `E.op(p1, ..., pn) => body` with `p_i = args[i]`.
   - The clause body executes.
   - Inside the clause body, `resume(v)` resumes the captured continuation with value `v`. The operation's call site receives `v` as its result.
3. If SUBJECT completes normally with value `v`:
   - If a `return(v) => body` clause is present, evaluate the body with `v` bound; the body's value is the result of the `handle` block.
   - Otherwise, `v` is the result.
4. If SUBJECT calls an abortive operation (op with return `!`) and the matching clause runs to completion, the clause body's value is the result of the `handle` block. (No `resume` is called.)

### 6.3 The `return` clause (Rule E6.3)

An optional `return(v) => body` clause transforms the normal-completion value:

```fixed
handle compute(input):
    Fail.fail(e) => Result.err(e)         // abortive: no resume
    return(v) => Result.ok(v)              // normal completion: wrap in Ok
```

Without a `return` clause, normal completion passes through unchanged.

### 6.4 Resume (Rule E6.4)

`resume(v)` resumes the captured continuation with value `v`, where `v: T` and `T` is the declared return type of the matching operation. What the clause may do with the continuation follows the operation's declared resumption contract (§3.5, `spec/quantities.md` Rule Q5.11):

- **`linear`**: on every feasible path the clause must reach a direct tail `resume(v)` targeting this invocation (Rule E3.5.a–c); returning without resuming, resuming twice on a path, resuming before the tail, or capturing the continuation is `E083`.
- **`affine`** (the default for an unmarked resumable operation): Rule Q5.11 permits zero or one resumption per path. A closure capturing it is allowed only where the compiler establishes at most one local invocation (Rule Q5.11.a). Escape or a second use is `E072`.
- **`multishot`**: `resume` runs at quantity ω (Rule Q5.11): zero, one or many times on a path, and a capturing closure may be invoked repeatedly or escape. The captured continuation is a chain of shared Perceus cells (`spec/memory_management.md` §14.3–§14.4); each resumed shot starts from the same immutable chain. Lexical resource safety still applies: an owned resource cannot be live across a multishot operation (Rule Q7.6.d), and an escaping continuation that captures a borrowed resource is `E085`.

**Rule E6.4.a (Row of `resume`).** `resume(v)` runs the rest of the code that the `handle` handles, and then its clauses and its `return` clause. So it performs the evaluation row of its `handle` (Rule E6.6). In the clause itself this adds nothing, since that row is the row of the clause's surroundings. It counts where `resume` stands in a function that the clause makes, or in the subject of a `handle` inside the clause: there it is a part of the row of that function or subject.

```fixed
handle work():                          // work: () -> String with Gen + Ask
    Gen.gen(s) =>
        let again = () -> resume(s)     // again: () -> String with Ask
        again()
```

A function with such a `resume` cannot go where a function without effects is expected (`E080`). An effect whose arguments are still unknown when the clause is typed is not counted.

**Rule E6.4.b (Handlers of resumed code).** The resumed code runs where `resume` is called. An operation that it performs, and that no handler inside the `handle` takes, goes to the nearest handler around that `resume`. This is the rule of every other call. It holds also where the handlers there are not those around the `handle`:

```fixed
handle work():
    Gen.gen(s) =>
        handle resume(s):               // the `Ask` that `work` performs from here on
            Ask.ask() => resume(1)
```

The handlers inside the `handle` belong to the continuation, and each shot gets them back.

For abortive operations (`-> !`), `resume` is never present in the clause — the typer rejects it as a compile error.

A locally verified direct tail resume of an `affine` or `multishot` operation is lowered direct-style, and creates no continuation cell; that is an implementation fact and does not change the operation's declared contract (§3.5, Rule E3.5.c).

### 6.5 Nested handlers (Rule E6.5)

`handle` blocks nest. Inner handlers run first; an effect bubbles outward until a handler claims it. Clauses in an inner handler do not see outer handlers' clauses — each `handle` has its own clause scope.

```fixed
handle outerSubject:
    OuterEff.op() => ...
```

If `outerSubject` is itself `handle innerSubject: InnerEff.op() => ...`, then `InnerEff` is removed inside the inner handle and the outer handle sees only what `outerSubject` produces externally.

### 6.6 Handler types and rows (Rule E6.6)

**Result type.** The result type of a `handle` block is the join of:

- The `return` clause's body type (if present), or SUBJECT's value type (if absent).
- Each non-abortive clause's body type (after `resume`'s flow through the captured continuation).
- Each abortive clause's body type (which becomes a direct `handle` result).

All of these must be the same type (or unifiable).

**Result effect row.** The **evaluation row** of a `handle` block is the union of three sources, parallel to the type rule:

- SUBJECT's evaluation row **minus the effect instances handled here** (Rules E5.3 and E6.1.a) — SUBJECT's unhandled effects that pass through to the outer scope.
- Each operation-clause body's evaluation row — effects performed by clause bodies running in the outer scope.
- The explicit `return` clause body's evaluation row, or the empty row if there is no `return` clause. Omitting the clause behaves as the identity `return(v) => v`, which performs no effect.

SUBJECT's value type is not a source. Returning a function with an explicit latent row does not invoke it: the latent row stays in the function's type and is not added to the handle's evaluation row; invoking the returned value adds its type's row at the call site (Rule E5.5). Operation-clause and return-clause bodies evaluate in the outer scope, so their own effects join the handle's evaluation row rather than being intercepted by its clauses; nested handlers follow the same rule recursively.

## 7. Evidence-passing compilation

Fixed compiles handlers via the **evidence-passing** strategy of Leijen 2017 / Xie–Leijen 2021 (the Koka model). High-level summary:

### 7.1 Evidence entries

Each operation is dispatched through the **current handlers**, a persistent singly linked list of standard 6-slot `fx_header` heap cells shared by the Native, WASI and GPU runtimes (`fixed_rt_continuation.h`). A cell holds `effect` (slot 0), `op` (slot 1), `clause` (slot 2, counted), `next` (slot 3, counted: the head it replaced), `rest` (slot 4, counted: the handlers of the row variable beside the effect) and `seq` (slot 5: its creation order, or, where it is negative, the kind of a view: a cell that stands for handlers outside of a border, Rule E7.8, item 5). The list head is a thread-local (GPU work-item-local) register `evidence_now`. A snapshot is one counted reference to the head cell: `fx_ev_snapshot` is one `fx_dup`, and `fx_ev_restore` reinstalls the saved head with `fx_ev_enter`, so both are O(1) and preserve narrowed or outer links exactly.

There is no stack handler frame and no prompt field in evidence entries. Evidence slots for a signature follow the canonical order of its effect row; nothing about argument or result types is stored: values travel as 64-bit slots, an immediate in the slot and anything wider behind a pointer (`spec/compilation_model.md` Rules CM3.3, CM3.9). Where handler evidence is statically unused or a fused loop can take its clauses as direct parameters, the compiler gates and strips the plumbing (`DirectEvidence`, `stripUnusedEvidence`).

### 7.2 Operation dispatch (Rule E7.2)

A call `E.op(args)` compiles to:

1. Look up the current entry for the effect instance and operation from the caller's evidence vector (hidden parameters, `spec/compilation_model.md` Rule CM4.3) or, inside the body of a function value, in the current handlers (`fx_ev_get`; `fx_ev_rest` for the handlers of a row variable beside the effect, Rule E7.8; from outside of a border, at each call of the clause).
2. Call the operation's clause: directly where the handler is known (a specialised clone or a direct parameter promoted by `DirectEvidence`, for a loop that fusion made of a list or of codata), or indirectly through the evidence slot in baseline code. No handler frame pointer is passed; the clause closure holds its captures and, for a capturing clause, the prompt id.
3. Receive a result value (for non-abortive ops) or transfer control (for abortive ops).

### 7.3 Handler installation (Rule E7.3)

`handle SUBJECT: clauses` compiles to:

1. Obtain a unique prompt id from `fx_prompt_next` for a capturing handler, push one persistent evidence cell per handled operation with `fx_ev_put` (effect, operation, clause, rest; the cell shares the previous head by reference count), and invoke SUBJECT.
2. On normal completion, restore the saved head with `fx_ev_leave(saved)` (dropping the handlers now installed) and run the `return` clause (if present). A handler that is a border (Rule E7.8, item 5) enters a level of its own with `fx_ev_outside` instead, and goes back with `fx_ev_back`. An abort skips the leave; the handler that ends the abort restores the chain.
3. On operation interception: an abortive operation passes its instance and payload to the matching handler; a verified direct tail resume or linear clause runs in place; a capturing or multi-shot clause yields (Rule E7.4). A clause that evaluates its resume value and calls `resume` in tail position is lowered direct-style (Rule E7.5).

### 7.4 Continuation capture (Rule E7.4)

For non-abortive operations whose clause is not a verified direct tail resume, the continuation up to the matching handler is captured by **lazy yield-bubbling** into Perceus continuation cells:

1. Each `handle` install with a capturing clause obtains a unique nonzero prompt id from `fx_prompt_next`; the capturing clause closure captures that prompt id. Nested handlers have distinct, prompt-scoped ids. Evidence entries carry no prompt field (§7.1).
2. At a resumable operation that must capture, the performer starts a yield: `fx_yield_start_op(prompt, op, arg)` for a 0- or 1-argument scalar operation (direct scalar operation dispatch, zero heap allocation and no runner closure) or `fx_yield_start(prompt, runner)` for a general payload. `Yields` splits yielding functions into continuation frames, dispatched by a per-site monomorphic `fx.resume.<site>` in whole-program code or by link-tagged closures (`ClosureLink`) in package mode. Frames from the operation up to the matching prompt unwind; each takes the continuation chain with `fx_yield_take`, allocates a standard `fx_header` continuation cell whose reference bitmask covers the live references of the suspended frame, and puts the new head back with `fx_yield_put`. An unrelated inner handler whose prompt differs wraps a prompt frame instead of catching the yield. Where the capturing handler is local (`HandlerKind.CapturingLocal`), whole-program and its live values are scalars, its continuation frames live in the thread-local LIFO `fx_kframe` area instead of the heap (`spec/memory_management.md` §14.3).
3. The matching handler tests `fx_yield_catch(prompt)`, takes the clause with `fx_yield_clause` (or `fx_yield_op`/`fx_yield_arg` for a direct scalar operation), and runs it. `resume(v)` calls the monomorphic per-site dispatcher (or the link-tagged closure in a package), not a closure allocated per capture; it reinstalls the captured chain and resumes from the suspended point. The captured chain is immutable: each shot starts from the same chain, an additional shot `fx_dup`s only the head cell, and a final or unique shot consumes it with `fx_drop_moved`. What the suspended code was filling in place is part of its state: where the function that gives the elements of an array suspends, each shot goes on with an array of its own.
4. The handler chain active at a yield point is preserved lazily for Rule E7.8: `fx_ev_snapshot` is an O(1) `fx_dup` of the current head, taken only when a yield actually reaches a frame with installed evidence; `fx_ev_restore` reinstalls the saved head with `fx_ev_enter`. What is saved are the handlers inside the `handle` whose clause resumes; those outside are the ones around `resume` (Rule E6.4.b), which a border finds (Rule E7.8, item 5). No snapshot is allocated on a path that does not yield, and evidence plumbing with no live handler is stripped (`stripUnusedEvidence`).

A clause that recurses through an `affine` or `multishot` operation may see more than one continuation cell or a shared chain; a `linear` clause always uses the direct-style call of Rule E7.5 and allocates neither cells nor a snapshot. Continuation cells are ordinary counted heap cells, so a chain that is resumed or dropped releases exactly its references (Rule MM14.3, Rule PR9.1). The mechanism is target-portable: it uses no stack switching or address-space trick and runs unchanged on native, WASI and AMD GPU targets (each thread or GPU work item has its own yield state and `fx_kframe` area). A function whose instantiated row has no operation that can yield carries no yield test and no snapshot: zero overhead in non-yielding functions.

### 7.5 Tail resume optimization (Rule E7.5)

Verified linear operations must use direct-style calls under Rule PR9.2. For any other resumable operation — `affine` or `multishot`, including a clause of a mixed effect — when a clause body's only use of `resume` is a direct tail call (`resume(expr)` as the final expression of the body, with safe evaluation before it and no capture), the compiler emits a *tail-resume* that runs the operation in place with no continuation cell, no snapshot and no yield bubbling. This is also the locally inferred direct tail resume of Rule E3.5.c; it does not change the declared contract:

```fixed
handle f():
    Channel.send(value) =>
        logSend(value)
        resume(())              // tail position → no continuation roundtrip
```

This is the common case in I/O handlers and is the primary performance optimization. Non-tail resume incurs the full continuation roundtrip.

### 7.6 Evidence threading

A function that is called by name receives the evidence of its row as hidden parameters (`spec/compilation_model.md` Rule CM4.3). This is the function's baseline version: it performs an operation by a lookup and an indirect call. A row variable, named or not, adds no parameter: the effects it stands for are performed by function values, which find their handlers by Rule E7.8.

Where a call site knows the handler, the specialiser may build a clone of the callee for that handler, in which the lookup and the indirect call become a direct call or inline code. A known handler is one component of a clone key, charged to the same budget and chosen by the same score as any other (`spec/compilation_model.md` Rules CM5.1, CM5.3, CM5.4). With `--no-specialise` no such clone is built.

When a yield crosses a function call, the frame that returns control carries the live references of its suspension point in its continuation cell and leaves its installed evidence in place for the matching prompt. If the call had installed handler entries (Rule E7.8), it takes a lazy `fx_ev_snapshot` of the current handlers at the yield point; on resume `fx_ev_restore` reinstalls that exact entry chain before the suspended computation continues. Where the resuming handler is a border, that chain ends at the border, and evidence from outside of it is looked up when it is used (Rule E7.8, items 5 and 6). A function that cannot yield in the row it is instantiated with does neither and carries no yield check.

### 7.7 What an operation call hands over (Rule E7.7)

- **Arguments.** The performer cannot see the clause, so it cannot know the clause's demands. It passes every argument under demand `own`. (A call through a capability table does not: it follows the convention of `spec/compilation_model.md` Rule CM4.6.) A clone for a known handler uses the clause's inferred demands.
- **Captured state.** For an operation that yields, each frame between the call and the matching prompt moves the references it keeps live around the yield point into its continuation cell (with the cell's `refs` bitmask) and lets `resume` reinstate them. A temporary strictly before or after the yield need not be captured. A `multishot` operation also carries the shared continuation chain; the handler entries inside of the handler are restored from a lazy `fx_ev_snapshot` (Rule E7.4), and those outside are found where the code is resumed (Rule E7.8, item 5).
- **Evidence is not a witness.** Both are hidden parameters that hold code pointers. Evidence is dynamically scoped: each `handle` pushes a persistent 6-slot `fx_header` cell (`effect`, `op`, `clause`, `next`, `rest`, `seq`) and may shadow an outer one (Rule E6.5); there is no stack handler frame pointer, and a capturing clause closure holds its prompt id. A witness is static and the same throughout a link unit.
- **Order.** The entries of an evidence vector for a signature follow the canonical order of its effect row, so that a caller and a callee in different packages agree. How row variables and the library entry points of Rule E5.4 are laid out is open (`spec/compilation_model.md` OQ-CM9).
- **Cost.** The cost of performing an operation is that of the clause, which the performer cannot see; in a cost bound it is a symbolic term until a `handle` supplies the clause (`spec/cost.md` Rule CT5.3).

### 7.8 Handlers of a function value (Rule E7.8)

A function value is called in one way whatever its row. Where its type has fewer effects than the type it meets, or a row variable in place of them, it is the same value: it is not wrapped, and it keeps no handler. It finds the handlers of its effects when it is called.

**The current handlers.** Each thread (each GPU work item included) has one register (`evidence_now`) that refers to a persistent linked list of 6-slot `fx_header` cells. A cell holds the effect instance, the operation, the counted clause reference, the counted next cell it replaced (`next`), the counted handlers of the row variable beside the effect (`rest`), and its creation sequence (`seq`). It has no prompt field and no stack handler frame.

1. **Who sets it.** A call sets the register where the row of what it calls has an operation that resumes, and what it calls is a function value, or a function or member with a row variable that stands for the effect. The effects of a `Cleanup of X` that the variable stands for (Rule E8.4.b) are among them. It pushes a persistent cell for each such operation before the chain, and restores the register when the call returns. An abort skips the restoration, and the handler that ends the abort makes it. Every other call leaves the register alone, and so do the generated members (`fold`, `map` and their kin): a callback finds what the caller of `fold` set.
2. **Who reads it.** A function value whose own row has an operation that resumes looks its entries up when it starts, by effect instance and operation, and holds the clauses for the rest of its body. A function value without such an effect does not read the register.
3. **A handler never serves an effect of a row variable by accident.** `fn f(g: () -> u64) -> u64` that handles `Ask` around `g()` does not handle the `Ask` of its caller's `g`, which its type does not name. To call `g`, or to pass it on, `f` sets the register to the chain it had when it started, without its own entry. Where a row names `Ask` and has a row variable besides (`with Ask + E`), the value finds its `Ask` in the first entries, and the handlers of `E` are the chain after them.
4. **Life of an entry.** A cell is an ordinary counted `fx_header` heap cell (its `refs` mask covers `clause`, `next` and `rest`). It lives while any live chain or snapshot references it; a snapshot is one counted reference to the head cell, so `fx_ev_snapshot`/`fx_ev_restore` are O(1) and copy nothing. A suspended chain remains valid across shots. Where a program has no live handler lookup, the evidence plumbing is stripped (`stripUnusedEvidence`), and where a fused loop takes its clauses as direct parameters, `DirectEvidence` removes the bracket. A package keeps its plumbing, because the code of another package may look a handler up.
5. **A border.** A clause may resume under other handlers than those its `handle` was installed under (Rule E6.4.b). It can do so only where `resume` stands in a function, or in the subject of a `handle` inside the clause that handles an operation which resumes. Such a `handle` is a *border*, if its code may look up a handler outside. Inside a border the register starts anew. A lookup that finds nothing there goes on in the *level* of the border: a cell that holds the register as it was where the code was entered or resumed, the clauses that are passed by name there, and the level below. Each entry, the first one and each `resume`, sets the level (`fx_ev_outside`, `fx_ev_again`), and `fx_ev_back` ends it. The code inside refers to the level only by its prompt, so what a continuation saves is right wherever it is resumed (`formal/Fixed/Handlers.lean`, `finds_nearest`). A register that is saved whole and restored is not (`whole_is_wrong`).
6. **A clause from outside of a border.** Code inside a border does not hold a clause of a handler outside, because the next `resume` may bring another. It gets a closure that looks the handler up at each call (`fx_ev_find`), and that runs the clause at the handler's own level (`fx_ev_go`, `fx_ev_back`). A function value learns from `fx_ev_crosses` whether what it finds is outside of a border. The clause that cleans up (`Cleanup of T`) is no handler and stays as it is.

**Yield-bubbling and prompt-indexed handlers (Rule E7.4, Rule E7.8).** A `handle` install with a capturing clause assigns its prompt from `fx_prompt_next`; the capturing clause closure captures the prompt id and starts a yield with `fx_yield_start_op` (direct scalar operation dispatch, zero heap allocation for 0/1 scalar arguments) or `fx_yield_start` (general payload). `Yields` splits yielding functions into continuation frames dispatched by a per-site monomorphic `fx.resume.<site>` (whole-program) or link-tagged closures (`ClosureLink`, package mode). An inner handler with another prompt wraps a `prompt` frame in the continuation chain, so it is reinstalled under its own prompt when the chain resumes; the matching handler catches the yield at its prompt with `fx_yield_catch` and runs the clause. The current handler chain is snapshotted lazily with `fx_ev_snapshot` (an O(1) `dup` of the head cell) only if a yield actually reaches a frame with installed evidence and restored with `fx_ev_restore`, preserving narrowed links and links to a border exactly; a call that cannot yield pays no snapshot. Functions whose instantiated row has no yielding operation have no yield check, so the mechanism adds zero overhead to non-yielding functions.

A function value whose own row is a row variable, given where the expected row names a resumable effect besides (`both(f)` with `fn both(g: (u64) -> u64 with Log + E)`, and `f` a parameter of the enclosing function), cannot tell which entry of `Log` is its own. The compiler gives a closure that sets the register for it. That is the one case in which a value is wrapped; it is possible only where the value itself is at hand, and Rule E8.7 refuses the rest.

**Aborts.** An abortive operation needs no entry: the failure passes from call to call, with its instance, to a handler. *(State of the implementation: it is taken by the nearest installed handler of its instance, also where item 3 asks for an outer one. A function that handles `Fail of String` and calls a parameter that performs the caller's `Fail of String` handles that failure too.)*

**Lanes.** The register, the yield state, the prompt sequence and the local `fx_kframe` area belong to one thread (one GPU work item), and a lane starts with none. A lane may install and handle its own local capturing or multi-shot handlers (`tabulate`, `par`), because the yield and `fx_kframe` state are thread-local (`LANE`) and `lane_try` resets them on lane abort; an effect the lane handles itself is not in its lane row (`spec/quantities.md` Rule Q5.13.a.1). Only an unhandled resuming effect escaping a lane is `E113`. Where the row of a lane has a row variable, the functions that reach the lane decide, once they are known; one that performs an unhandled operation that resumes is `E113`.

**Cost.** A program whose function values have no operation that resumes is compiled as if the register did not exist. *(Measured when it was built: the machine code of each of the 31 programs in `bench/` is the same, byte by byte.)*

**Alternatives considered.** Koka passes the evidence vector as a hidden argument of each call of a function value. That is one argument more on each call in each generated member and each call from the runtime. Until v0.3.50 a function value captured the evidence of the effects that the type it met did not name (P6 D14). Two types that the typer took as equal were then called in two ways, and a closure had to stay inside its handler (Rule E5.5.b).

## 8. Effect polymorphism

### 8.1 Effect-row variables (Rule E8.1)

A function may be polymorphic over an effect row, written with a row variable:

```fixed
fn map<E>(list: is List of A, f: A -> B with E) -> is List of B with E
```

Here `E` is a row variable: any concrete row may be supplied. The function's row is exactly the row of the supplied callback.

Row variables are bound by the function and follow the same scoping as type variables (Rule 4.1 in `spec/type_system.md`). Like type variables, row variables are introduced at first use: an upper-case name in a `with` row that names no effect is a row variable. A row variable takes no `of` arguments.

**Rule E8.1.a (Solving row variables).** Inside the function's own body a row variable is rigid. It is an effect of its own, performed by calling anything whose row names it, and the body's `with` clause must name it too. At a call site each row variable is instantiated afresh. A callback whose row meets an expected row containing the variable adds the effects that the rest of the expected row does not name to the variable's solution. For a variable constrained solely by callbacks, the solution is the union of those additions, empty when there are none. A capability bound can also determine the row (Rule E8.4.a).

### 8.2 Concrete-plus-row composition (Rule E8.2)

A function may have a concrete effect row plus a row variable:

```fixed
fn mapConsole<E>(list: is List of A, f: A -> B with Console + E) -> is List of B with Console + E
```

Calls to this function may supply a callback whose row is a sub-row of `Console + E` (Rule E5.5.a); it need not perform `Console`. The row variable `E` captures any additional effects (Rule E8.1.a).

### 8.3 Higher-order effect composition

Generic combinators like `map`, `filter` and `fold` accept callbacks with effects without a row variable in their text (Rule E8.5). A variable needs a name where the program speaks of it: in the type of a result or of a stored function (`fn compose(f: A -> B with E, g: B -> C with E) -> (A -> C with E)`), or where one parameter's effects are told from another's.

```fixed
fn each<E>(list: is List of A, f: A -> () with E) -> () with E =
    list.fold((), (_, x) -> f(x))
```

`each` itself performs no direct effects but inherits whatever the caller's `f` does. `fn each(list: is List of A, f: A -> ()) -> ()` is the same function.

### 8.4 Rows as `of` arguments and `Cleanup of T` (Rule E8.4)

For a capability bound with one unknown row remainder, the supplied row must contain every fixed effect instance. Match instances by Rule E4.2 and bind the remainder to the set difference before checking the call's effects. The same rule applies through `extends` and through a forwarding parameter with its own rigid row variable.

For example, `T is Resource of (Console + E)` accepts `Resource of Console` with `E = ()`. Given `Resource of (Log + Console + Fail of String)`, it determines `E = Log + Fail of String`. A satisfaction providing only `Log` lacks the required `Console` and gives `T010`. This differs from a callback's sub-row check under Rule E8.2, where the callback may omit a named effect.

**Rule E8.4.a (A row as an argument).** A capability's `of` parameter may stand for an effect row, as `E` does in `cap Resource of E` whose member declares `with E` (`spec/stdlib.md` §4.17). The argument is one effect (`Resource of Console`), several joined by `+` inside the parentheses of the `of` list (`Resource of (Console + Log)`), or `()` for the empty row. A member body of the satisfaction is checked against the row with the argument substituted, and a call of the member performs that row: `Handle satisfies Resource of Console` makes `Handle.Handle(1).release()` perform `Console`. A row argument that is a row variable of the enclosing function (`T is Resource of E` in `fn close(consume x: T is Resource of E) -> () with E`) is that variable, so `x.release()` performs the function's own `E`. An effect alias names its effects (`type IOs = Console + Log` makes `Resource of IOs` the row `Console + Log`), and an effect may carry its own arguments (`Resource of (State of u64)`). Any other argument at such a parameter, in a satisfaction or in a bound, is `T010` (`Handle satisfies Resource of u64`, `Resource of (Console + Handle)`, an alias of a non-effect type); a name that is neither an effect nor a type parameter in scope is `T001` (`Resource of Consol`), in a satisfaction a row variable being one of the satisfying type's parameters (`G of E satisfies Resource of E`). The parameters that stand for rows are those a member's `with` clause names as a row variable, and those a capability passes at such a position of a capability it extends.

**Rule E8.4.b (`Cleanup of T`).** The prelude's `effect Cleanup of T` has no operations. A row entry `Cleanup of X` stands for the effects of cleaning up a value of type `X`. Performed with `X` known, it is the structural cleanup row of `X`: for a type satisfying `Resource of E`, the entries of `E` (its `release` accounts for its fields); for a data type or tuple without such a satisfaction, the cleanup rows of its fields, with the data type's parameters substituted; for a type parameter `T`, `Cleanup of T`; for anything else, nothing. Recursion is followed to a fixpoint over the data types involved, each summarized once over its own parameters, so nested, recursive, swapped (`S(a: A, rest: S of (B, A))`) and growing (`G(next: G of (Box of A))`) shapes lose no effect: `Box of Box of Handle` is `Handle`'s row. A row that does not settle, which only a release row whose effect arguments grow with the recursion gives, stays `Cleanup of X` as written, declared only by a written `Cleanup of X`. Those effects are then checked like any other (`E080`). A `Cleanup of T` for a type parameter that the body's row does not name is not `E080` in the typer: ownership analysis infers it (`docs/plans/resource-ownership.md`, "Generic code and abstraction"). A written `Cleanup of T` is a requirement on callers and is never `W081`.

A function type that owns a type parameter `T` (`spec/type_system.md` Rule 5.1.4) performs `Cleanup of T`, written or not: a value of the type may be called with a resource, and its body is not known there. A call performs it at the type the call picks, so `f(handle)` performs the row of the handle's `release` and `f(1)` nothing. The function that makes such a value performs nothing by it.

### 8.5 The unnamed row variable (Rule E8.5)

**A function type without a `with` clause in a parameter has an unnamed row variable, which the row of the function includes.** `fn twice(g: (u64) -> u64) -> u64` is `fn twice(g: (u64) -> u64 with E) -> u64 with E`, as `x: is Show` in a parameter is an unnamed type parameter (`spec/type_system.md` Rule 5.1.1).

1. **One for each function.** Every such function type in the parameters of one `fn` or one member has the same variable, inside other types too: `fn all(gs: List of (() -> u64), h: () -> u64)` performs what any of them performs.
2. **What takes such a function performs its effects.** In `fn plain(step: ((u64) -> u64) -> u64) -> u64` both function types have the variable.
3. **A field, a result and an operation have no caller that could give the row.** There a function type without `with` has no effects: `data Task: Task(run: () -> ())` holds a function that performs nothing, and a function with `Overflow` given for it is `E080`. The row is written where one is meant: `Task(run: () -> () with Async)`. So it is for each function type inside a field's type. A function that is the *result* and takes a function (`-> ((u64) -> u64) -> u64`) has the variable of the enclosing function in both.
4. **It has no name.** The body cannot write it, so a parameter `f: A -> B` can be called and passed on, and cannot be returned, stored in a field or given for a type whose row is written: the row of `f` is not known to fit. The diagnostic (`E080`, or `T002` inside another type) has the help line "a function type without `with` in a parameter may perform any effect of the function it is given: write its row". No clause says that a parameter must be a function *without* effects (OQ-E13).
5. **A function that makes a capability** (`-> cap`, `spec/type_system.md` §6.3) runs only when the program is compiled, so no caller gives a row: its plain parameters have no effects.
6. **A type written where no caller gives the row**, on a `let` or on a parameter of a lambda, has a row that its use decides, as its other open parts have.

### 8.6 Rows inside other types (Rule E8.6)

Two function types that are compared have their rows compared, wherever they stand: `List of (() -> u64 with Ask)` is not `List of (() -> u64)`. A type with fewer effects fits where more are allowed, by the direction in which the function is used:

- **Given.** A function that is a result, a field, or an argument of a data type that only gives its values (`List of _`, `Maybe of _`): fewer effects fit where more are allowed.
- **Taken.** A function that is a parameter of the function: the reverse. A function that accepts a callback with `Ask` can be used where one that accepts a pure callback is expected.
- **Both.** An argument of a data type that both gives and takes it (`data Cell of A: Cell(get: () -> A, set: (A) -> ())`), and an argument of a capability: the rows must be equal.

A parameter of a data type that stands in a row, such as `E` in `codata Stream of (E, A)` with `step: Step of (E, A) with E`, takes a row: `Stream of (Console, u64)`, and `Stream of ((), u64)` for the empty one. Two such arguments are compared as rows, so one with an open row variable takes the effects it lacks.

A data type's direction for each of its parameters is found from its fields. A value that is given for a capability with a function type as argument (`plain()` for `T is Slot of (() -> u64 with Ask)`) takes the row of the argument in its own type, so what comes back as `T` has it too. A row that does not fit is `T002` where the types differ and `E080` where one known effect is not allowed.

A list literal that is expected to be a `List of T` has each element checked against `T`, so its functions meet the type one by one, as arguments do.

### 8.7 One effect for two handlers (Rule E8.7)

A function inside another type, whose row is a row variable of the enclosing function, cannot be given where a row that names a resumable effect besides is expected: `T002`, "a function in this type performs what a row variable stands for, which may be another `Ask` than the one expected here".

```fixed
fn all(gs: List of (() -> u64), g: () -> u64) -> u64 = gs.fold(g(), (a, f) -> a.wrappingAdd(f()))

fn f(gs: List of (() -> u64)) -> u64 =
    handle all(gs, () -> Ask.ask()):         // ERROR T002
        Ask.ask() => resume(1)
```

The functions in `gs` may perform the `Ask` of the caller of `f`, and the second argument performs the `Ask` that `f` handles. In a call of a function of the list nothing tells which one is meant. A function that is at hand itself is told apart by Rule E7.8, so `all([g], () -> Ask.ask())` with a parameter `g: () -> u64` is accepted. The other way out is to say that the two are one: `gs: List of (() -> u64 with Ask)`. An effect that aborts causes no such error, since it has no entry.

### 8.8 Reading a resource (Rule E8.8)

A function that reads a resource bound outside it has that variable in its row, beside its effects: where `h` is an owner (`spec/quantities.md` Rule Q7.6), `() -> h.n` has the type `() -> u64 with h`. The entry is the variable and not its type, so a closure that reads another owner of the same type has another row. All rules of this chapter hold for it: it joins a row variable (Rule E8.5) and is compared where rows are (Rule E8.6). It differs from an effect in this:

- No program can write it. It is inferred from the body, and shown in errors only.
- It performs nothing. A function that only reads is pure, `handle` cannot take the entry away, and it takes no evidence.
- It ends with the scope of the variable. A type that names a variable which is not in scope there is `E085`, and a call of a function that reads an owner uses that owner (`E072` where it moved).

A variable whose type is, or holds, a type parameter has an entry too, as it may be a resource at some calls. A row that has no place for it is no mismatch: the entry is dropped, and the function takes no resource for that value (`spec/quantities.md` Rule Q7.6).

## 9. Open questions

**Resolved in v0.2:**

- **OQ-E6 — Effect aliasing.** Resolved → §4.5. `type X = E1 + E2 + ...` introduces an effect-row alias; the typer detects effect-vs-cap kind from RHS contents.

**Resolved in v0.3.53:**

- **OQ-E1 — Multi-shot handlers.** Resolved 2026-12-28 together with `spec/quantities.md` OQ-Q1: per-operation and uniform resumption contracts `linear`, `affine` and `multishot` (§3.5, Rule E6.4); `multishot` gives `resume` quantity ω (Rule Q5.11), and continuations use immutable shared Perceus cells built by lazy yield-bubbling with lazy handler snapshots (§7.4, `spec/memory_management.md` §14). The resource barrier of Rule Q7.6.d and the Lean models in `formal/Fixed/Continuation.lean` and `formal/Fixed/Memory/Runtime/Continuation.lean` accompany it.

**Deferred decisions (revisit when motivated by examples):**

- **OQ-E5 — Resolved 2026-12-18.** Rule E3.5 guarantees exactly one tail resumption per invocation. OQ-Q5 is closed.
- **OQ-E3 — Effect inheritance (deferred).** No `extends` for effects in v0.4.4. The need for a hierarchy that shortens rows (2026-12-31) is met by aliases, each a group (Rule E4.5.f). Adding `effect MyConsole extends Console: ...` is straightforward if stdlib needs it.
- **OQ-E8 — Row-polymorphic data (deferred).** A data type cannot take a row variable, so a structure that stores callbacks (a task queue) fixes their row: `List of (() -> () with Async)` (or a concrete row such as `Console + Channel of ChatMessage`, as `examples/08_effects_handlers.fixed` now uses). A callback with an extra rigid row variable cannot be stored in it until row-polymorphic data is added.
- **OQ-E9 — Parameterised effect aliases.** Rule E4.5.b: the grammar gives aliases value parameters only. An alias over an effect's `of` argument needs a type parameter on `TypeAlias` and a use form (`with AppEffect of String` would parse as an `EffectBound`).
- **OQ-E11 — Removing effects by proof, in general.** The owner's direction (fourth round of P6): the compiler removes more effects as the system improves, in the end also a resumable effect such as `Console` that a body declares and does not use. The start is narrow: arithmetic effects by proof (Rule E3.6.e.1), a refined second function for the others (Rule E3.6.e.2), and the removal of a declared effect that the body cannot perform, with the warning `W081` (Rule E3.6.e.3). Open: removal of any other effect by proof at a call, a condition on an effect stated in the callee's signature ("performs `Decode` only if …"), which ties to dependent types (`spec/type_system.md` OQ-T3), and how a removal shows in the interface. Answered by the owner's effect summary table (decided 2026-11-24, see `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 9): a table per function of the conditions under which each effect site cannot be reached or cannot fail, checked by the prover at a call, recorded in the interface for a `pub` function. Built for the arithmetic effects within one compilation unit (Rule E3.6.e.4); the interface waits for packages. State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 32.
- **OQ-E10 — Handler clauses for one effect at two `of` arguments.** Settled by the owner (fourth round of P6): the type written on a clause parameter picks the instance (Rule E6.1.a).
- **OQ-E12 — A name for an instance of an effect.** Settled by the owner (fourth round of P6): an alias of exactly one effect may name a clause's effect (Rule E4.5.c.1). A new effect made from an old one, distinct in rows, was not adopted; a program that needs one declares its own effect.
- **OQ-E13 — A parameter without effects.** Rule E8.5 leaves no way to say that a callback must be pure, so a plain parameter cannot be stored in a plain field, and an API cannot ask for a pure function in its type. An explicit empty row would say it. To be discussed with the owner; no syntax is proposed.
- **OQ-E4 — Higher-rank effect polymorphism (deferred).** A function whose argument is itself effect-polymorphic (`fn higher(g: forall E. (A -> B with E) -> ...)`) is not in v0.4.4. Defer until benchmark code reveals the need.

**Closed (decided not to add):**

- **OQ-E2 — Wildcard handler clauses.** v0.4 specs no `_ => body` clause in `HandlerClause`. Decision: explicit per-op coverage is required; sandboxes/proxies that need wildcard catch-all should be expressed via effect aliasing (§4.5) or by an explicit list of clauses. Closed in v0.2.
- **OQ-E7 — Superseded 2026-12-18.** The declaration covers all operations. Each invocation is checked separately. No operation or effect has a usage budget.

## 10. Worked examples

### 10.1 `examples/03_option_result.fixed` — `compute`

```fixed
fn compute(input: String) -> is Result of (String, u64) with Overflow =
    fn inner(input: String) -> u64 with Fail of String + Overflow =
        let n = parseU64(input).fold((v) -> v, (e) -> Fail.fail(e))
        let doubled = n * 2
        let result = divide(doubled, 3).fold((v) -> v, (e) -> Fail.fail(e))
        result

    handle inner(input):
        Fail.fail(e) => Result.err(e)
        return(v) => Result.ok(v)
```

Inference walk:

- `parseU64`'s callback `(e) -> Fail.fail(e)` — the lambda's body calls abortive op `Fail.fail`, so its row is `Fail of String`.
- `inner`'s body passes these lambdas to `fold`, whose parameters have function types without `with`. By Rule E8.5 these have a row variable, which is `Fail of String` at this call, and the call of `fold` performs it. So the lambdas give `inner`'s `R_inferred` the effect `Fail of String`.
- `n * 2` performs `Overflow` (§3.6): `n` is any `u64`, and nothing proves the product in range (Rule E3.6.d). So `inner`'s `R_inferred = Fail of String + Overflow`, which its declared row matches.
- `compute`'s body wraps `inner(input)` in a `handle` whose clauses cover `Fail` (abortive — `Result.err(e)`) and `return` (transforms to `Result.ok(v)`). After subtraction, the row outside is `Overflow`. `compute` declares `with Overflow`, which matches; it could instead handle it (with `arithmeticOrError`, or a clause). ✓
- The `handle` block's result type joins:
  - `return` clause's body: `Result.ok(v): is Result of (String, u64)`.
  - `Fail.fail` clause's body: `Result.err(e): is Result of (String, u64)`.
- Both unify to `is Result of (String, u64)`, matching `compute`'s declared return type.

### 10.2 `examples/08_effects_handlers.fixed` — main with nested handlers

The nested handler combinators (`withConsole`, `withLog`, `withFatal`) in `main` remove one effect per nesting level: `Fail`, then `Log`, then `Console`. Each level subtracts its handled effect from the row that the next outer level sees. The outermost `handle` for `Console` leaves `FileSystem`, which `readConfig` performs and no clause handles. `main` declares `with FileSystem`, consistent with §5.4's rule that `main`'s row must be a subset of the runtime-installed stdlib effects: the runtime handles `FileSystem`.

### 10.3 `examples/06_functor_monad.fixed` — algebraic effects replacing `Monad` and `do`-notation

```fixed
fn allPresent(opts: List of (is Optional of A)) -> is Optional of (List of A) =
    handle opts.map((o) -> o.fold((v) -> v, () -> Fail.fail(()))):
        Fail.fail(_) => Optional.none
        return(xs) => Optional.some(xs)
```

Fixed has no `do`-notation and uses algebraic effects in place of `Monad`: ordinary `let` bindings sequence effectful operations directly, and ordinary higher-order functions such as `List.map` and `List.fold` are already effect-polymorphic (`with E`), eliminating the need for `mapM`, `foldM`, and monadic bind syntax. Here `opts.map(...)` propagates `Fail of ()` from its callback, and the enclosing `handle` converts the first failure back into `Optional.none`.

## 11. Cross-references

| Document | Relationship |
|---|---|
| [`spec/syntax_grammar.ebnf`](syntax_grammar.ebnf) | All effect-related syntax |
| [`spec/type_system.md`](type_system.md) | Effect declarations as type-level constructs (§9 forwards here); `!` typing (§5.6) |
| [`spec/stdlib.md`](stdlib.md) | §4.9: the rows of `Numeric`'s requirements and the members without effects; §4.13: `Overflow`, `DivideByZero`, `Arithmetic`, the handlers and `widen` (Rule E3.6) |
| [`spec/compilation_model.md`](compilation_model.md) | Evidence as a hidden parameter (Rule CM4.3), and the handlers of a function value (Rule E7.8); a known handler as a clone key component (Rule CM5.1); the convention of Rule E7.7 |
| [`spec/quantities.md`](quantities.md) | Rule Q5.11 (`resume` quantity by resumption contract: 1 for `affine`/`linear`, ω for `multishot`); Rule Q7.6.d (multi-shot resource barrier); Rule Q9.2 fixes the order in which argument effects are performed (left to right); fork sites need lane rows (Rule Q5.13.a.1), which `Concurrent` (Rule E4.7) is never in |
| [`spec/memory_management.md`](memory_management.md) | §14: handler kinds, abort resets, Perceus continuation cells for capturing handlers, lazy handler snapshots, continuation memory and yield-point barriers |
| [`spec/diagnostics.md`](diagnostics.md) | `inspect` and `trace`, which are not effects (Rule E4.6) |
| [`spec/properties.md`](properties.md) | Effects in `prop` bodies are forbidden, except the arithmetic effects (Rule E3.6.g); removing an arithmetic effect is a facts-lane decision (Rules E3.6.e, P7.8.a). Prop bodies are quantity 0 and excluded from the compiled artifact (`spec/quantities.md` Rule Q5.5) |
| [`spec/pattern_matching.md`](pattern_matching.md) | Handler clauses reuse pattern syntax; coverage is Rule M6.4 |
| [`docs/references/scala3-compiler-reference.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/references/scala3-compiler-reference.md) | Recheck pattern; effect inference is a Recheck pass like quantity inference |
| [`docs/plans/implementation-plan.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md) | Phase 3 deliverable: `effects/EffectChecker.scala` (effect inference); Phase 4: `effects/EvidencePasser.scala` (evidence-passing compilation) |
