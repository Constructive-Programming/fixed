# Fixed Properties

> Part of the [Fixed specification guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/specification.md) · [documentation guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/README.md).

**Status:** Draft v0.4.69
**Specifies:** `prop` declarations, `forall` / `implies` / `suchThat` constructs, the two compile-time verifiers (the static prover, with finite enumeration, and the cost checker), verification statuses and the two lanes they feed, the falsifier `fixed falsify` (derived and composed generators, `suchThat` hints, shrinking) and the runners `fixed test` and `fixed bench`, and how verified properties feed compiler decisions for Fixed v0.4.17 source.
**Last revised:** 2026-12-31

**Changes from v0.4.68.** New Rule P7.6.a: `W121` says of each open prop at the top level what the prover did, and under `--require-proved` `E106` has it as its hint. Rule P7.1.b: a `prop` record of an open prop may hold it as `explanation`.

**Changes from v0.4.67.** Rule P4.2.d is removed (owner's decision of 2026-12-30): the prelude's `Grid` has no law `built`, since the signature of `tabulate` states the sides (`spec/stdlib.md` Rule S4.16.f). Nothing in a prop may abort, in the prelude too.

**Changes from v0.4.66.** New Rule P3.4.a (owner's decision of 2026-12-30): a prop of a cap-generating function that names `Self` is a condition, with no verdict of its own.

**Changes from v0.4.65.** §4.1: the test of a requirement with an `else` (`spec/effects.md` Rule E3.6.e.16) is code made from the props of its generator.

**Changes from v0.4.64.** New Rule P4.2.d: the law `built` of the prelude's `Grid` speaks of a `tabulate` that returns.

**Changes from v0.4.63.** Rule P3.1.a (owner's decision of 2026-12-30): a prop that names a value parameter of its capability is shown for the value that each satisfaction gives it, `One satisfies Fix of (3, u8)`. Before, it always stayed open.

**Changes from v0.4.62.** Rule P3.1.a (owner's decision of 2026-12-30): `assume prop <name>` in a satisfaction trusts a prop of a capability of its own package for that type only, as it does for one of the prelude or of another package. Before, it was `T001`.

**Changes from v0.4.61.** Rule P3.1.b (owner's decision of 2026-12-30): `DenseIndexed`'s `validIndex` is a law that code relies on, so it is `E112` where it stays open.

**Changes from v0.4.60.** Rule P3.1.a (owner's decision of 2026-12-30): a satisfaction that breaks a prop of a capability of its own package is `E102` with the counterexample, as it is for a capability of the prelude or of another package. Before, it was `W116`, as one that the prover leaves open still is.

**Changes from v0.4.59.** Rules P3.1.b and P7.7.a, as built: the props of a capability of another package are obligations of a satisfaction, as those of the prelude are. Before, a satisfaction that broke one compiled without a report.

**Changes from v0.4.58.** Rule P3.1.b (new; owner's decision of 2026-12-29): the laws of every capability of the prelude are obligations of a program's type that satisfies it, and one that stays open is `W116`.

**Changes from v0.4.57.** Rule P3.2.a: an invariant is a premise of a prop at each list of arguments that the prop gives the data type, `forall (b: Box of u64) -> …`, where it was one at the type's own parameters only. An argument of a constructor that is an `if` or a `match` has the values of its branches, and one that is a field of `bool` or a field of a value without a name is read. Before, each of these was any value of its type, so the call was `E111`. Rule P7.2: a premise is taken at a field of a variant only where the value is of that variant. Before, the invariant of a type that has no value was taken at the head of a list that may be empty, so a false prop could be `proved`. The prover's version is `+33`.

**Changes from v0.4.56.** Rule P3.2.a: an invariant that names an `of` value, `w.lo <= w.i`, is checked and used with the value that the type of the value has. Before, it was outside the fragment, so no site could show it.

**Changes from v0.4.55.** Rule P3.4 (owner's decision of 2026-12-30): the body of a cap-generating function may end in a call of another one, or in a sum of such calls, `fn percent() -> cap of u64 = from(1) + upto(100)`. Before, such a body was accepted and stated nothing. One that is made from itself, or from a function that makes no capability, is `T002`.

**Changes from v0.4.54.** Rule P4.2.a no longer names Rule E3.6.e.13 of `spec/effects.md` as a place where a check may go: a bound removes none (owner's decision of 2026-12-30). Rule P3.2.a: a literal whose type is a type parameter, or a data type of the program, is no number for the prover, so an invariant that needs its value is `E111`.

**Changes from v0.4.53.** Rule P4.2.a names `spec/effects.md` Rule E3.6.e.13, which decides the arithmetic of generic code over `Integral`.

**Changes from v0.4.52.** OQ-P11 is decided (owner, 2026-12-29): a call in a prop is shown to return, as before. Rule P4.2.c: `size` of a `List` is in the fragment. Rule P4.2: a call whose result is a type parameter of the callee's capability, as `size` is, has the range of the type at the call.

**Changes from v0.4.51.** Rule P7.1.b (owner's decision of 2026-12-28, `docs/plans/incremental-compilation.md`, step 1): a range goal is recorded by the obligation as the typer states it, with its variables named by their order, so an edit elsewhere in the file leaves its record valid. A compile reads the lock once, keeps the lines of other files as they are, and writes no lock that says the same already. The prover's version is `+32`.

**Changes from v0.4.50.** Rule P4.2.c (new; owner's decision of 2026-12-29): a function that takes a function and calls itself is in the fragment, with the function that the call gives it. So are the derived `fold`, `para` and `map`, and the members that the prelude writes. Rule P5.2: `forall` may bind a function that has no effects. Rule P7.2.d: a prop of any function is a lemma for the functions that the calls are given. OQ-P11 is new. The prover's version is `+31`.

**Changes from v0.4.49.** Rule P7.2.d: the goal is not used at values that only rearrange its variables, so an undecided law of three values is given up sooner. The prover's version is `+30`.

**Changes from v0.4.48.** Rule P7.2.d (owner's request of 2026-12-28): a proof by induction takes the variables in an order, so that the goal may be used where the first stays and the next gets smaller. A lemma or the goal is found at a call of a function that does not call itself, too. The prover's version is `+29`.

**Changes from v0.4.47.** Rules P4.2.b, P7.2.a and P7.2.d (owner's decision of 2026-12-28): a call that returns a data value by a body that calls itself, such as the append of a list, is in the fragment. A proof by induction reads it, and the search for a counterexample runs it. A proof by induction may use the props at the top level for a law of a satisfaction too, and an equation from either side. The prover's version is `+28`.

**Changes from v0.4.46.** Rule P7.2.d (new; owner's decision of 2026-12-28): a prop with a call of a function that calls itself is tried by induction on each of its variables. Rule P4.2.b: `<` and `<=` of a type that writes `compare` are read as what that `compare` gives. The prover's version is `+27`.

**Changes from v0.4.45.** Rule P4.2.b: an argument that is one of several data values, in a call that returns an integer or a `bool`, is in the fragment: the call is that of each value under its tests. The prover's version is `+26`.

**Changes from v0.4.44.** Rules P4.2.b and P7.2.a: a value of the prelude's `Order` is read by its variants. `Ordering.fold` of any such value, not only of a `compare`, is in the fragment, and gives a `bool`, an integer or a data value. `a.compare(b)` is a value of `Order` in an argument. A `compare` written through a function is read by the function's body, so its laws are proved or refuted where they were `E112`. The prover's version is `+25`.

**Changes from v0.4.43.** Rules P7.1.b and P7.6: `--no-prop-cache` does not concern the results of the prelude's goals, which come with the compiler.

**Changes from v0.4.42.** Rule P3.2.c: an answer of a predicate at one type is none at another, a member in a predicate's body is read only where it is the prelude's, an argument that may not have been evaluated is no premise, and bodies are read four levels deep. Each of the first three let the prover show what does not hold. The message names the predicate that the prover could not read. Rule P3.2.a: the invariants of an imported data type are checked where the importer builds a value (they were not).

**Changes from v0.4.41.** Rule P7.1.a: a goal that is among its own hypotheses, by its form, is proved in no step. The prover's version is `+24`.

**Changes from v0.4.40.** Rule P3.2.c (new; `docs/plans/runtime-into-fixed.md`, step 4): an invariant may call a predicate, a `fn` of the top level that gives a `bool` and performs nothing. It is read as its body, or, where that is outside the fragment, as one answer for each list of arguments, so an `if` on the same call proves the invariant.

**Changes from v0.4.39.** Rule P4.2.b (owner's decision of 2026-12-28, `docs/decisions/P11-metaprogramming.md`, §7): the prover reads the bodies of the functions of the file, and of members whatever their result, not only of members that return a data value. A function that is passed is read where it is called. Rule P3.1.a: a prop of a capability that no range goal shows is tried as a prop over the bodies of each type. Two `bool` calls are compared as truth values. A prop of a capability is a fact of a bound only where some type satisfies the capability. The prover's version is `+23`.

**Changes from v0.4.38.** Rule P4.2.b: the body of a member is found by identity, so a member that a capability renames is not read by the body of another one of that name (it was, and a false law could be proved). The rule stands after the whole of Rule P4.2.a. Rule P7.2.a: a field of an opaque type is in the fragment. The prover's version is `+22`.

**Changes from v0.4.37.** Rule P4.2.b (new; owner's request of 2026-12-27): a call that returns a data value is read by the body the program writes for it, so the laws of a monoid are proved or refuted. The prover's version is `+21`.

**Changes from v0.4.36.** Rule P3.2.b (new; the same decision): what the derived `==` of a data type states of the fields of two equal values, and what a prop of the program states of one it writes. The report of the props lists the former, marked as derived.

**Changes from v0.4.35.** Rule P3.1.a (new; owner's decision of 2026-12-27, `docs/decisions/P11-metaprogramming.md`, level 0): a prop of a capability about its members is shown for each satisfaction from the bodies that run there, is a fact of the calls of those members, and is `W116` where a satisfaction leaves it open. Rule P7.8.c follows.

**Changes from v0.4.34.** Rule P4.2: a conversion between integer types (`spec/stdlib.md` Rule S4.9.l) is in the fragment, as the integer it converts.

**Changes from v0.4.33.** Rule P7.2, as built: the laws of a size are `proved` where the typer shows them from the bodies of a satisfaction (`spec/stdlib.md` Rule S4.16.i).

**Changes from v0.4.32.** Rules P7.2 and P7.2.a: three ways to a false `proved` are closed. A call of a generic function is a function of its own at each type; the sort of an anonymous bound is that bound and not `Self`; and a premise takes no instance at a constructor of a type with an invariant. The prover's version is `+20`.

**Changes from v0.4.31.** Rules P4.2.a and P7.2.c (`docs/decisions/P9-algebraic-props.md`, stage 5): `/` and `%` at a bound that reaches `Integral` have the meaning its laws give them, and a prop with them is a premise of range goals. The prover's version is `+19`.

**Changes from v0.4.30.** Rule P7.2 (`docs/decisions/P9-algebraic-props.md`, stage 4): the lemmas for products are props of the prelude (`spec/stdlib.md` Rule S4.9.k.1). The prover's version is `+18`.

**Changes from v0.4.29.** Rule P7.2.c (`docs/decisions/P9-algebraic-props.md`, stage 3): a condition counts as stated also through a definition, whatever the order of its sums and products, and where it says that an unsigned value is not negative; an instance that says nothing is left out; and where the instances of all props together do not prove a goal, those of each prop alone are tried. §3.4: a generator's body may read the fields of `Self`.

**Changes from v0.4.28.** Rule P7.2.c (new; `docs/decisions/P9-algebraic-props.md`, stage 2): a prop at the top level that is `proved` or `assumed` is a premise of the range goals of its file and of its other props, by the instances that match their operations. Rules P4.3.b and P7.8.a follow.

**Changes from v0.4.27.** Rules P4.2.a and P4.3.b (new; `docs/decisions/P9-algebraic-props.md`, stage 1, accepted by the owner on 2026-12-23): `+`, `-` and `*` at a bound that reaches `Integral` have the meaning its laws give them, and a prop may stand at the top level. Rule P7.2: a prop with products of variables is tried with the lemmas of range goals. The prover's version is `+17`.

**Changes from v0.4.26.** Rule P3.2.a: an invariant may speak of the size of an array field, and the hint for a prelude type names the members the prelude provides (`docs/plans/phase-5.1-numeric-arrays.md` §4.5).

**Changes from v0.4.25.** Rule P7.1.b: an open range goal whose search ended, within the budget, is taken from the lock (`docs/plans/phase-5.1-numeric-arrays.md`, slice S5b).

**Changes from v0.4.24.** Rule P3.5: cost props are deferred to a future release (owner's decision of 2026-12-22).

**Changes from v0.4.23.** Rules P7.1.b and P7.6: `--no-prop-cache` is built and covers range goals as well as props; each record of `props.lock`, now format version 2, ends with `check`, a hash of its other fields, and one whose `check` does not fit is not taken; a `counterexample` record that does not fit blocks its prop until it is restored (owner's decision of 2026-12-22, "`props.lock`: proving without it, and a hash per record").

**Changes from v0.4.22.** Rules P7.1, P7.1.b and P8.3.a (new): `fixed falsify` records each counterexample, with its inputs, in a `counterexample` record of `props.lock`; while the package's code is the code it was found on, every compile fails with `E102`; afterwards the inputs stay, and the falsifier tries them first (owner's decision of 2026-12-22). This replaces the `failed` line of 2026-11-27, which the next compile, whose prover cannot find the input again, overwrote with `assumed`.

**Changes from v0.4.21.** Rules P7.1.a and P7.1.b: `props.lock` is versioned deterministic JSON Lines, version 1, with separate JSON strings for `file` and `name`, `dependencies` arrays and `reason` fields, sorted `prop`, `goal` and `budget` records, exact file matching, migration of valid older text-format records, rejection of malformed and duplicate records, serialized read-modify-write under a stable sibling `props.lock.lock` and atomic replacement with temporary cleanup; the budget recorded for each file is reused without a flag. Rule E3.6.e records range goals as `goal` records of that format.

**Changes from v0.4.20.** Rule P7.2.a: a `match` that misses a case is `E091`, the number the compiler now gives it (it was `T020`) (owner's decision of 2026-12-16, "point 3: A"; the coordinator's queue, item 55).

**Changes from v0.4.19, tenth part.** Rule P7.2: the definitions of what the operators run on a data type (`T.eq#body`, `T.lt#body`, `T.le#body`, `T.compareLess#body`, `T.compareEqual#body`) are found by the member's identity in a block of any capability, a program's capability's default included (`spec/stdlib.md` Rule S4.8.a). The prover's version is `+16`.

**Changes from v0.4.19, ninth part.** Rule P4.2: a comparison of floats is outside the fragment, a call's float result included (it was read as an integer term, so `nan() == nan()` was proved). The prover's version is `+15`.

**Changes from v0.4.19, eighth part.** Rule P7.2.a: `a.compare(b).fold(() -> x, () -> y, () -> z)` is in the fragment: on an integer type by its order, on any other sort by two uninterpreted predicates, `compare` giving `Less` and giving `Equal`, defined by a written `compare` as `T.compareLess#body` and `T.compareEqual#body` (`spec/stdlib.md` §4.8, the law `consistent`). The prover's version is `+14`.

**Changes from v0.4.19, seventh part.** Rule P7.2: the laws offered at a bound are those of `StrictPartialOrd`, `PartialOrd` and `Ord` (`spec/stdlib.md` §4.8, three tiers); the search for a counterexample of data values evaluates a call only through a definition by a body the program runs, never through a law of the same shape (`nonStrict`).

**Changes from v0.4.19, sixth part.** Rule P3.2.a: an invariant written with `self` (`prop pos: self.k > 0`) is a premise of the program's props as its `forall` form is, quantified over `self`. The prover's version is `+12`.

**Changes from v0.4.19, fifth part.** Rule P7.2 (item 6 of the same decision): `Substitutive[N]` at a bound is offered at every type, but in a unit where a declared one has arguments or a derived member taking a function, the readers' check covering the derived ones (`spec/stdlib.md` §4.7.a).

**Changes from v0.4.19, fourth part.** Rule P7.2 (item 7 of the same decision): the laws of a type whose order the runtime provides (`BigDecimal`) are candidates where a prop names it, `assumed` with the runtime as reason, and its values are an opaque sort (`spec/stdlib.md` Rule S4.15.d). The prover's version is `+11`.

**Changes from v0.4.19, third part.** Rule P7.2: a written `lt` or `le` in a `satisfies Ord` block is read as the definition of `<` or `<=`, as the running code calls it. The prover's version is `+10`.

**Changes from v0.4.19, second part.** Rule P7.2 (item 3 of the same decision): the laws of `Eq` are candidates like those of `PartialOrd`, at a bound, at a derived `Eq`, and as props of their own at a type that declares its `eq`. Rule P7.2.a: the search for a counterexample of data values runs before the solver, its cases counted in the budget. The prover's version is `+9`.

**Changes from v0.4.19.** Rule P7.2 (owner's decision of 2026-12-01, evening, "the open choices of the equality work", item 1): a law of a declared order has as hypotheses the definitions of what `==`, `<` and `<=` run on its type, `T.lt#body` and `T.le#body` beside `T.eq#body`, and is decided by the prover; it is `assumed` only where the program writes `assume prop <law>` (`spec/stdlib.md` Rule S4.8.a); the premise `Substitutive[T]` at a data type holds both ways. Rule P7.2.a: a counterexample of data values is confirmed by evaluating the program's own definitions. The prover's version is `+8`.

**Changes from v0.4.18.** Rule P3.2.a (owner's decision of 2026-12-01, "the invariants of a data type are checked where a value is built", "A"): a prop of a `data` body that speaks of a value of the type is checked at every site that builds one, a constructor call and a `Variant as ctor` mapping; a site where the prover refutes it, or, unless it is written with `assume`, does not show it, is `error[E111]` (class `11`). Such a prop is `proved` (or `assumed`) once the package compiles, a premise as before (Rule P7.2), and a premise of the range goals that read a field of a value of the type (`spec/effects.md` Rule E3.6.d, item 2). The prover's version is `+7`.

**Changes from v0.4.17.** Rule P7.2: the laws of `PartialOrd` and `Ord` (`spec/stdlib.md` Rule S4.8.a) are premises where a prop's `Self` or binder has a type that satisfies them; a satisfaction that declares its order discharges them as props of its own. `!=`, `>` and `>=` on an opaque or data value are read through `==`, `<` and `<=`.

**Changes from v0.4.16.** Rule P10.3 is retired (owner's decision of 2026-11-30, item 2): a child's prop with the name of a parent's is a prop of its own, and nothing checks that it implies the parent's, which holds for every satisfaction anyway. `E105`, the override that does not imply its parent, is retired with it (the compiler never emitted it); neither number is reused. Rule P7.7.a loses its sentence about overrides.

**Changes from v0.4.15.** Rule P4.2 (owner's decision of 2026-11-30, item 8): an earlier `match` case's guard is a premise of a later case's range goals in a prop, as in code (`spec/effects.md` Rule E3.6.d, item 2). The prover's reading of a `match` (a chain of tests in case order) already held it.

**Changes from v0.4.14.** Rule P4.2 (owner's decision of 2026-11-30, item 7): an integer literal at a type parameter in a prop is a condition of the prop, which speaks of the types in which its literals fit. It is checked where the type is known: at each instantiation the program writes of the capability or data type whose prop it is, a satisfaction's included, and at each refinement of an integer type by a generator whose prop it is; one that does not fit is `T023` there. Its conversion by `fromI64` performs nothing in the prop, and a negated literal there is a literal with its sign, not a negation.

**Changes from v0.4.13.** Rule P4.2 (owner's decision of 2026-11-30, item 6): a call in a prop must have an empty row once the prover has removed the arithmetic effects it shows absent at the call (`spec/effects.md` Rules E3.6.e.4, E3.6.g); a call that keeps `Overflow` or `DivideByZero` is `error[E103]` at the call, as an operator is. A call of a member of `Numeric` that stands for an operator (`x.add(y)`, `x.div(n)`, `x.wrappingRem(n)`) has that operator's range goals. Nothing in a prop may abort; an integer literal at a type parameter performs nothing there.

**Changes from v0.4.12.** Rule P4.3.a and §7.2 (owner's decision of 2026-11-26, evening, "The sum of capabilities", item 5; `spec/type_system.md` Rule 6.2.h): a satisfaction may state that two of its type's bodies are equivalent, by the short form `prop size == Sized.size` (named `size==Sized.size`) or by the prop written out in the exact shape. Its status and its `props.lock` line are those of any prop; to the prover its calls name the bodies, and the definitions of those bodies that the satisfactions write are premises.

**Changes from v0.4.11.** Rule P10.2 (owner's decision of 2026-11-26, evening, "The sum of capabilities", item 8): props never conflict. A prop is identified by its capability and its name, and a sum means every prop of every summand, each usable as a premise; diagnostics and `props.lock` print `Sorted.ordered`. `E104`, the ambiguous prop inherited from two parents, is retired, and its number is never reused. Two satisfactions of one capability at two instantiations name their props with the arguments (`Both.Holder[u8].p`). Rule P10.3: a redeclaration in a child is a prop of its own.

**Changes from v0.4.10.** Rule P4.2 (owner's decisions of 2026-11-26, evening, and 2026-11-27, "Prop arithmetic" and "Division in a prop"): arithmetic in a prop has its operand type's meaning; every operation must be shown free of `Overflow` and `DivideByZero` by Rules E3.6.b and E3.6.d of `spec/effects.md`, under the conditions in which it is evaluated, or the prop is `error[E103]` and reaches no verdict; constant arithmetic that does not fit is `T025`. The mathematical integers of v0.3.7 and the author's choice "a prop that divides by zero is false" are retired, and OQ-P10 is closed. Rule P7.1.b (owner's decision of 2026-11-27, "The lock"): a counterexample to an `assume prop`, whoever finds it, writes a `failed` line, as the static prover's already did. The prover's version is `+6`.

**Changes from v0.4.9.** Rule P7.1.b: a file with a `failed` line reads no line of the record; a reason is reported with its white space as one space, and one that would read as `rests on` or begins with `\` is escaped.

**Changes from v0.4.8.** Rule P7.2: a candidate whose proof rests on the prop is not offered to it, and a round tries its props one after another, so that no prop rests on itself (as the rule already said; the rounds did not ensure it).

**Changes from v0.4.7.** Rule P4.2 (owner's decision of 2026-11-26, "A"): a call's result has the range of the integer type its callee declares, wherever the call stands; Rule P7.2: premises' instances included. It replaces the author's choice of no range.

**Changes from v0.4.6.** Rule P4.3.a: a prop in a nested `fn -> cap` stays `E100`, and a duplicate prop name `T003`, by the owner's decision of 2026-11-26 (no longer author's choices).

**Changes from v0.4.5.** Rule P7.1.b (owner's decision of 2026-11-26, "B"): every line but a `failed` one is read back where its key matches, `assumed` and `rests on` lines included, and is final; a prop's key covers every prop of its file, with whether each is written with `assume`, and the lines are read only where every prop of the file has one. Rule P7.4: the content hash covers the `assume` flags.

**Changes from v0.4.4.** Rule P7.2 (owner's decision of 2026-11-26, "C"): a proof's status and its `rests on` list come from the premises the proof used: first the `proved` premises alone, then all usable ones; then each premise is dropped in turn, in the candidates' order, where the proof holds without it, all within the prop's one budget; if the budget runs out, the smallest set proved so far is kept *(author's choice)*. Rule P7.1.b: `rests on` names the premises the proof kept.

**Changes from v0.4.3.** Rule P4.2: arithmetic over the results of calls is in the fragment with no typed binder (`g(d) + 0 == g(d)`), and a call's result has no range; a field read is the type's selector wherever it stands (Rule P7.2.a), in arithmetic too.

**Changes from v0.4.2.** Rule P7.1, step 4, and §8 (owner's decision of 2026-11-26, "Both are error"): a counterexample to an `assume prop`, from the static prover or the falsifier, is `E102`, as for any prop; `W109` is retired. Rule P7.1.b: a refuted assumption is a `failed` line, and an `assumed` line no longer records a counterexample. §7.7: an `assumed` prop is one no verifier proved or refuted.

**Changes from v0.4.1.** Rule P7.2: which props are premises, how they are given to the prover (in rounds, only `proved` or `assumed` ones, instantiated at the goal's ground terms), and that a status rests on the premises a proof was given. Rule P7.2.a (new): data values in the prover. Rule P7.1.b: a line `rests on` premises. From the other session's commit `38dec3d`, adapted.

**Changes from v0.4.0.** Rule P4.3.a (new): where a `prop` may be declared, and `E100` elsewhere, a prop inside another prop's body included. Rule P7.1.b: what an `assumed` line of `props.lock` holds, and that it is never taken from the lock.

**Changes from v0.3.7.** Applies decision P8 (`docs/decisions/P8-pbt-repositioning.md`) as the owner amended it on 2026-11-25 (`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-25, evening, "Property-based testing stays compiler-owned"). The status `tested` is retired: the statuses are `proved` and `assumed`, and a prop no verifier decided is open (Rule P7.7). Property-based testing stays compiler-owned as the falsifier, `fixed falsify` (§8): it keeps the derived generators and shrinkers (Rules P5.3, P8.1, P8.2), takes `suchThat` as a hint for generation (Rule P5.4.c), and never gives a status. Finite enumeration moves into the static prover and counts against its step budget (Rule P7.3, formerly Rule P8.5). Measurement moves to `fixed bench`, `fixed test` and instrumented runs (Rule P7.9). `fixed verify`, the PBT flags of the builds, `W103` and `W107` are retired. A retired rule number is never reused, and a moved rule keeps its old number as an alias. Rule P4.2 (owner's point 8): a prop body has quantity 0 and never runs, so it gives no range goals, no effects and no lock lines, and its integers are mathematical; OQ-P10 asks what the falsifier does on overflow.

## 1. Scope

This document specifies Fixed's `prop` system end-to-end: where invariants can be declared, how their bodies are typed, the strategy by which the compiler verifies them, what falls out as compiler optimization, and how `prop` interacts with `extends` inheritance. Concretely:

- The three contexts in which `prop` appears (§3): cap members, data members, and `fn -> cap` (refinement-cap) returns. Function-result postconditions are deferred to a future release (see §3.3).
- The expression sublanguage allowed inside a prop body (§4): quantity 0, no effects, `forall` and `implies` reachable here only.
- The `forall` quantifier (§5) and the `implies` connective (§6).
- The two compile-time verifiers, the statuses they give, `props.lock`, and the two lanes that consume them (§7); the falsifier `fixed falsify` with its generators, shrinking and counterexample reporting, and the runners `fixed test` and `fixed bench` (§8).
- How props in the facts lane drive optimisation (§9), including `unreachable` discharge.
- How props compose through `extends` (§10).

OQ7 from `spec/type_system.md` (the implicit `result` postcondition binder) was provisionally resolved in v0.2 of this document and is **re-deferred in v0.2.1** along with the broader fn-result postcondition feature; see §3.3.

It does **not** specify:

- The choice of SMT solver, its integration interface, or its proof-format details. The static prover is treated abstractly; concrete tooling is implementation-defined (see OQ-P1).
- The falsifier's full generator API. This document specifies the generators the compiler derives and the failure-reporting protocol; the surface by which programs compose generators is open (OQ-P2).
- Quantity inference for prop bodies — already specified in `spec/quantities.md` Rule Q5.5.

## 2. Dependencies and theoretical basis

- `spec/syntax_grammar.ebnf` v0.4.3 — `PropDecl`, `PropExpr`, `ForallExpr`, `ImpliesExpr`, `Binder`.
- `spec/type_system.md` v0.4.1 — Rule 4.1 (typevar introduction), Rule 6.1 (default cap method bodies), §6.4 (Marker class — refinement caps), §7.4.a (auto-derived `fold` referenced in invariant bodies), Rule 8.4 (satisfactions and `using`), §11 OQ7 (deferred here, §3.3).
- `spec/quantities.md` v0.1 — Rule Q5.5 (prop bodies at quantity 0), Rule Q5.9/Q5.10 (semiring usage in expressions).
- `spec/effects.md` v0.2 — effects forbidden in prop bodies (§4.2 here).
- `spec/pattern_matching.md` v0.2 — match expressions are allowed inside prop bodies; refinement-aided exhaustiveness (Rule M6.2) and prop verification share the refinement-cap evidence machinery.
- `spec/compilation_model.md` — the interface tier and content hash (Rule CM7.1), choice points (Rule CM8.1), selection at link (Rule CM8.4), the profile file (Rule CM8.6), clones at link (Rule CM8.7).
- `spec/cost.md` — cost props, Rule CT6.2 (their statuses), Rule CT6.5 (their lane).
- `spec/reports.md` — counters (Rule RP3.3), the lock file and the profile file (Rule RP5.3).
- `spec/diagnostics.md` — Rule DG3.2 (sinks), Rule DG3.4 (the printed form).

Theoretical basis:

- Hoare, *"An Axiomatic Basis for Computer Programming"*, CACM 1969 — preconditions/postconditions; the deferred `result` binder (§3.3) is the standard postcondition pattern, retained for future reintroduction.
- Floyd, *"Assigning Meanings to Programs"*, AMS 1967 — verification conditions.
- Claessen & Hughes, *"QuickCheck: A Lightweight Tool for Random Testing of Haskell Programs"*, ICFP 2000 — the PBT model of Fixed's falsifier (§8).
- MacIver et al., Hypothesis (Python) — the shrinker model used in §8.2.
- Filliâtre & Paskevich, *Why3* — the static-prover-driven model Fixed's verification pipeline broadly resembles.

## 3. Where `prop` declarations appear

A `PropDecl` per the grammar has the form:

```fixed
prop NAME: BODY
```

where `BODY` is a `PropExpr` (extends `Expr` with `forall` and `implies`, per §5–§6). `prop` declarations are valid in **four** syntactic positions, each with slightly different semantics: the three below and the top level (Rule P4.3.b). (Another context — fn-result postconditions — is deferred to a future release; see §3.3.)

### 3.1 Cap members (Rule P3.1)

A `prop` declared inside a `cap` body is an **interface invariant**: every type that satisfies the cap must uphold the property. The typer adds the prop to the cap's obligation set; verification runs for every satisfaction `T satisfies C`, named or not (`spec/type_system.md` Rule 8.4).

```fixed
cap Sorted of (Part is Ord) extends Sequencing:
    prop sorted: fold(true, (acc, prev, curr) -> acc && prev <= curr)
```

Implicit bindings inside the body:

- `Self` — the satisfying type (any `T` with `T satisfies Sorted`).
- `Part` — the cap's first non-phantom type parameter (per type_system.md §5.3).
- Cap members declared above the prop — the prop body may call them.

**Rule P3.1.a (A prop about the members of a capability, at a call).** *(Owner's decision of 2026-12-27.)*

```fixed
cap Mk:
    fn mk(i: u64) -> u64

    prop big: forall (x: Self, i: u64) -> 0 < x.mk(i)

One satisfies Mk:
    fn mk(i: u64) -> u64 = if i < 5: 5 else: i

fn share(x: is Mk, i: u64, n: u64) -> u64 = n / x.mk(i)
```

The prover alone says nothing of `big`: for it, `mk` is a function it does not know. So the compiler also tries the prop for each satisfaction of the program, with `Self` as its type, and a call of a member there has the value that the body it runs returns (`spec/effects.md` Rule E3.6.e.4). Where that does not show it, the prop is tried as one that the satisfaction states, with the definitions of the bodies (Rule P4.2.b): so `forall (a: Self, b: Self) -> a.same(b) == b.same(a)` is shown of a record whose `same` compares its fields.

- **Value parameters** *(owner's decision of 2026-12-30)*. In a prop of `cap Fix of (n: u64, A)`, `n` is what the satisfaction gives for it: `One satisfies Fix of (3, u8)` is asked for `c.count() == 3` where the prop says `c.count() == n`, and a counterexample names `n = 3`. The value may come through `extends` (`cap Three extends Fix of (3, u8)`). As built, it is an integer or a `bool`; a prop that names another stays open. Such a prop is checked for each satisfaction and is no fact of a call, because two values of one bound's capability may have different `n`.
- **Status.** The prop is `proved` where every satisfaction upholds it, and there is one. `assume prop` in the capability trusts the prop for every type, and no satisfaction is then asked for it. Else a satisfaction for which the prover does not show the prop is reported there, once for each prop:
  - **Refuted** *(owner's decision of 2026-12-30)*: `error[E102]: prop failed: Mk.big for Two; counterexample: x = Two, i = 0`, and the prop is `failed`. The satisfaction breaks what its capability states, as under Rule P3.1.b.
  - **Open** is `warning[W116]`, and the prop stays open. It is not an error: the program says more than the compiler can show.
  - **Assumed** *(owner's decision of 2026-12-30)*: `assume prop big` in the satisfaction, or `assume prop Mk.big` where two capabilities state a prop of that name, trusts an open prop for that type only. The others are still checked. The prop is `assumed` where each satisfaction upholds or assumes it, and one at least assumes it. As everywhere, `assume` covers only what the prover leaves undecided: a refuted prop is `E102`, at the `assume`, and one that the prover shows for the type is `warning[W108]`. A prop that the capability itself assumes asks nothing of a satisfaction, so naming it there is `T001`.
- **Use.** A range goal that reads a call of a member takes the instances of the props that name the call: `share` performs nothing. On a value of a known type, a prop counts where that type upholds or assumes it, whatever the others do. On a value known only by a bound, it counts where the program has a satisfaction, every one of them upholds or assumes it, and the capability is not `pub`, since another package could satisfy it with other bodies. A capability that no type satisfies has no such fact: a false prop of it would else hide the `E103` of its other props. As at the top level (Rule P7.2.c), nothing is named where the prop is used.
- **No circle.** What a body of the member may run takes nothing from the prop, by the names that the bodies mention: the proof for a satisfaction would else rest on itself. *(Author's choice.)*
- **Limits, as built.** The binders are of `Self`, of integer types, or of types that the prop only passes on or asks the size of. A prop that reads a field, compares two values with `==`, or calls another function is no fact of a call.

**Rule P3.1.b (A program's satisfaction of a capability of the prelude).** *(Owner's decision of 2026-12-29.)* Each prop that a capability of the prelude states is an obligation of every satisfaction in the program that reaches the capability, directly or through `extends`. It is read with `Self` as the type, takes the definitions of the bodies the satisfaction gives (Rule P4.2.b), and has a status of its own, under the name `T.Cap.prop`:

- **Refuted** is `error[E102]` with the counterexample, at the satisfaction.
- **Open** is `warning[W116]` at the satisfaction, one for each law. `assume prop <name>` in the satisfaction trusts it; the status is then `assumed`. A type with two satisfactions that reach the capability owes the law at each.
- **Open is refused** for the laws that code relies on: those of `Integral` (`spec/stdlib.md` Rule S4.9.k), `Monoid` (Rule S4.18.b), `DenseIndexed`, `Updating` and `Grid` (Rule S4.16.i), and of `Eq` and the orders (Rules S4.7 and S4.8.a). They are `error[E112]` until proved or, where their rules allow it, assumed.

The satisfactions that the prelude itself writes are the prelude's to keep, and report nothing in a program that uses them.

The props of a capability of another package are obligations in the same way (Rule P7.7.a), and one that stays open is never refused. A prop that the capability writes with `assume` is trusted for every type, and no obligation. A prop that names what its package does not export cannot be read by the importer, so it is open. As built, such a prop is no fact of a call in the importer (Rule P3.1.a), whatever its status.

### 3.2 Data members (Rule P3.2)

A `prop` declared inside a `data` body is a **data invariant**: every value of the data type must uphold the property. The static prover verifies the invariant at every constructor call site, right after the typer (Rule P7.1); a runtime check is elided where the invariant is in the facts lane (Rule P7.8).

```fixed
data Bounded of (N is Numeric + Ord, lo: N = 16, hi: N = 24):
    Bounded(value: N)
    prop inRange: forall (b: Self) -> b.lo <= b.value && b.value <= b.hi
```

Implicit bindings inside the body:

- `Self` — the data type itself (with all `of` arguments fixed).
- The data's `of` parameters (e.g., `lo`, `hi` above) — accessible as compile-time constants per Rule Q6.2, by name or as `b.lo`.
- Constructor variants and their fields (via `forall` quantification: `forall (b: Self) -> ...`).

**Rule P3.2.a (The check where a value is built).** Owner's decision of 2026-12-01 ("A", `docs/decisions/P6-resolution-round-2026-11-20.md`, last section). A prop of a `data` body that speaks of a value of the type, through `self` or a `forall` binder of type `Self` or of the data type, is an **invariant**; any other prop of a `data` body is an ordinary prop, proved or refuted alone, and no site checks it *(author's choice)*. Each invariant is an obligation at every **site** that builds a value of the type, proved there from what the site knows, the premises of a range goal (`spec/effects.md` Rule E3.6.d, item 2: the conditions of the enclosing branches and guards, the refinements of the parameters, `let` bindings, the ranges of earlier operations, the elements of a list), within the package's budget, and recorded in `props.lock` as a range goal is (Rule P7.1.b). The invariant is read of the built value: each field is the call's argument, a missing one (a field with a default) any value of its type, and a further binder of the `forall` any value of its type, so the obligation stays quantified over it. A variant the prop does not speak of holds it at once (`match d: … _ => true`). Of a field that is a built-in array, `field.size()` is read too: at a site it is the size of the argument, known as at a read (`spec/stdlib.md` Rule S4.16.e), so `Raster.full` relates two fields to the size of the third (Rule S4.16.f there).

- **Proved:** nothing is reported.
- **Refuted:** `error[E111]: prop Pos.pos does not hold for this value: counterexample: k = 0` at the site, the fields as the prover's countermodel gives them.
- **Neither** (owner's "A"): ``error[E111]: the prover does not show that `Pos.pos` holds for this value: <reason>``, with ``hint: known here: …; state the condition in an enclosing `if` or `match` guard, refine the parameter the value comes from, or write `assume prop pos` on the data type``. For a data type of the prelude or of another package, whose props a program cannot assume, the hint is `build the value with what its library provides (the prelude's `parse`, `Grid.tabulate`, the conversions), or state the invariant in an enclosing `if`` (`spec/stdlib.md` Rule S4.15.a).

An integer literal is a number for the prover only at an integer type. At a type parameter, and at a data type of the program that satisfies `Numeric`, it is what the type makes of it, so in generic code `Pos.Pos(3)` with `prop pos: self.v > 0` is `E111`, whatever laws the bound has (owner's decision of 2026-12-30, `spec/effects.md` Rule E3.6.e.13).

An `of` value that the invariant names is, at a site, the one of the type being built (`spec/type_system.md` Rule 7.3.c), and where a field is read, the one of the type of the value: `Low.Low(1)` is `E111` where a `Low of (2, 9)` is expected, and with `w: Low of (2, 9)` the division `n / w.i` performs nothing. In code that is compiled for all values, a member that `Low satisfies …` gives, it is any value of its type, so a call that builds a `Low` there must uphold the invariant for each. What is said above of a literal holds for an `of` value too: at a type parameter it is no number. In an ordinary prop, `b.lo` is the value where the type of `b` has it; an invariant of a data type with parameters is a premise (Rule P7.2) at each list of arguments that the types in the prop give it, with the integers among them in the place of its `of` values: `forall (b: Box of u64) -> b.n > 0` is `proved` where `data Box of T` has `prop pos: self.n > 0`, since every site upholds the invariant at the arguments it builds. The premise is one for each list, so `forall (a: Low of (3, 9), b: Low of (2, 9)) -> b.i > 2` stays open.

The Refuted and Neither cases do not apply to a prop written with `assume` (owner's decision of 2026-12-01, as corrected by the coordinator on the same day):

- **`assume prop`:** a site is an error only where the invariant holds for no value of the site's variables under its premises, that is, where the prover refutes it, so that the site's premises have a model, and proves its negation (a site no value reaches, under premises that contradict each other, is no error; a site whose fields are all constants is judged without the premises, as at every site, so `Pos.Pos(0)` is an error even in such a branch *(author's choice)*): `Pos.Pos(0)`, or `Pos.Pos(n)` inside `if n == 0`, is `error[E111]: prop Pos.pos does not hold for this value: no value built here can satisfy it`. Every other site passes, `Pos.Pos(n)` with an unknown `n` among them: a counterexample over the site's own variables shows only that the prover does not know what the callers pass, which is the trust `assume` states, and the invariant rests on `assumed` there. A further binder of the prop is negated with the rest, so the site is an error only where the prop fails for every value of it *(author's choice: the stronger condition, which errs toward accepting)*.

Each invariant is then a fact of every value of the type: a premise of the props that name the type (Rule P7.2), in either form (`prop pos: self.k > 0` is quantified over `self` as `forall (d: Self) -> d.k > 0` is over `d`, and speaks of values of its type only), and of the range goals that read a field of a value (`spec/effects.md` Rule E3.6.d, item 2, as built there). `E111` is class `11` (`spec/reports.md` Rule RP5.5); like `E107` it does not stop the rounds of typing (`spec/effects.md` Rule E3.6.e). So the program proves the invariant with a branch (`if n > 0: Optional.some(Pos.Pos(n)) else: Optional.none`), a refinement of a parameter, or states its trust with `assume prop`; an invariant is then a fact of every value of the type in every package, without knowledge of the whole program, and the static prover records it `proved` (`assumed` where written with `assume`) once the package compiles: one that the prover neither proves nor refutes alone is `proved` at its sites, since a site not proved is an error (Rule P7.1). A refutation of the invariant alone is still `E102`.

**As built** (`docs/plans/implementation-plan.md`, Phase 4.2, item 49; `compiler/src/main/scala/fixed/typer/Invariants.scala`). The sites are:

1. a constructor call `T.V(args)` or `T.V`, in a body or in a prop body: a prop that names `Pos.Pos(0)` would otherwise take `Pos.pos` of it as a premise (Rule P7.2) and prove anything, so the call must uphold the invariant there too, under the prop's own conditions (a `suchThat`, the left side of an `implies`);
2. a mapping `V as ctor` in a `satisfies` block: a call of the capability's constructor (`Cap.ctor(args)`, resolved by the typer or chosen later, or through a type parameter's table) builds the variant from any arguments, so the invariant must hold of every value of the fields there *(author's choice: the mapping is the site, which covers every such call)*.

3. a `satisfies` of a prelude capability with constructor requirements (`Optional`, `Result`, `Decimal`, …): the compiler's own code (a generated `find`, `parse`, a conversion) builds values through them at no site of the program. A requirement mapped to a variant is checked at the mapping (site 2); one mapped otherwise (`impossible as ok`) leaves those values unchecked, so the satisfaction is `error[E111]: prop Out.good is not shown of the values the compiler builds through Result's `ok`` for each invariant not written with `assume` (coordinator's correction of 2026-12-01). Without it, `match o: Out.Good(_, k) => 10 / k` would rest on a false premise.

The package that imports a data type upholds its invariants in the same way at each of these sites, and may rely on them. A predicate (Rule P3.2.c) of the declaring package has no body there: an `if` on the call shows the invariant that calls it, where the package exports it. One that calls a `fn` the package does not export can be shown only inside the package, so its values are built by the package's functions.

A prelude data type's invariant is a fact of the range goals of a program (`spec/effects.md` Rule E3.6.d) but not a premise of a program's props: Rule P7.2's candidates are the props of the program's own declarations (owner's decision of 2026-12-01: left as it is).

A struct literal (`Pos { k: 0 }`) is not typed yet (`T005`) and builds nothing; Fixed has no record update or copy form. A constructor in the step of a derived `unfold` is a constructor call (site 1); a field that `build` gives is taken as unknown. A derived `clone` of a prelude's type is trusted: it copies a value that upholds the type's invariants, and no site checks it. The prelude's own code, `BigDecimal`'s `parse` and conversions included, is checked at each construction like a program's (`spec/stdlib.md` Rule S4.15.a). Those it builds of a program's type go through the program's mappings (sites 2 and 3). The reading of an invariant *(author's choice)*: integer literals, `+`, `-`, `*`, `/`, `%`, unary `-`, comparisons, `&&`, `||`, `!`, `implies`, `if`, `suchThat`, a field read of the value, and a `match` on the value or on a field, whose patterns are variants with binder, wildcard or literal fields, binders, wildcards or literals, with guards; a further `forall` binder of an integer type or `bool`. A call of a predicate is read by Rule P3.2.c. Anything else (another call, an `of` value parameter such as `b.lo`, a field of a data type) is outside, and every site of such an invariant is `E111` unless it is written with `assume`.

**Rule P3.2.c (A predicate in an invariant).** A **predicate** is a `fn` of the top level whose result is `bool` and whose row is empty *(author's choice)*. Two calls of it with equal arguments give one answer, so an invariant may call it, and so may any condition a range goal reads (`spec/effects.md` Rule E3.6.d):

```fixed
fn canonical(ds: List of u8, e: i64) -> bool = ds.fold((d, rest) -> d <= 9 && rest, () -> true) && e >= 0

data Large:
    Large(digits: List of u8, exponent: i64)
    prop canonical: forall (d: Self) -> match d:
        Large.Large(ds, e) => canonical(ds, e)

fn large(ds: List of u8, e: i64) -> is Optional of Large =
    if canonical(ds, e): Optional.some(Large.Large(ds, e)) else: Optional.none
```

1. Where the body is in the fragment of Rule P3.2.a, the call is that body with the arguments in the place of the parameters. A call in the body is read the same way, four levels deep *(author's choice)*; a deeper one, and one of a predicate whose body is being read, is taken by item 2. `size` is the size of an array, and `toI8` to `toU64` keep the value, only where the call is the member of the prelude's `Sized` or `ToInteger`: a call that resolved to a member of the program's, or that is not resolved yet and may be one, is outside.
2. Any other call is a truth value without a meaning, one for each predicate and each list of arguments: two calls are the same value where their arguments are the same terms, or the same binding or field path for an argument of another type. An integer argument counts only where the parameter's type is written as an integer type: at a type parameter the call may run another body for each type (`small(c)` of a `u8` says nothing of `small(c.toU64())`). A call with any other argument is outside.

So the test and the invariant need not be proved to agree: they are one expression, and what the prover cannot read it does not have to. A condition states what its arguments' evaluation shows (`odd(x - 10)` performs no `Overflow` and returns, so `x >= 10`) only where they were evaluated: not on the right of an `||` that is true or of an `&&` that is false. Where a site rests on a call of item 2 that no condition states, the result is not *refuted* but *not shown*: ``error[E111]: the prover does not show that `Large.canonical` holds for this value: nothing known here says what `canonical` gives for its fields``. Not shown either, as built: the fields that a pattern binds, put together again (they are other names than the fields of the value they came from), and an argument that is an array.

**Rule P3.2.b (What `==` states of two values).** *(Owner's decision of 2026-12-27, `docs/decisions/P11-metaprogramming.md`, level 0.)*

- **Derived.** The `==` that the compiler derives for a data type (`spec/type_system.md` §7.4) comes with its prop: `a == b` implies that `a` and `b` are of one variant and that each field of `a` is equal to the same field of `b`, by the `==` of the field's type. It holds by construction, so nothing proves it, and the program does not write it.
- **Written.** An `eq` that the program writes comes with none, since it may leave out a field. The program states what it wants used, as a prop at the top level: `prop same: forall (a: Key, b: Key) -> a == b implies a.i == b.i`, proved from the body of `eq` or written with `assume`.

Both are facts of the range goals (`spec/effects.md` Rule E3.6.d, item 2) where a condition that is known to hold is the equality: `k == j`, `k.eq(j)`, `!(k != j)`, alone or under `&&`. So `if 0 < i && k == Key.Key(i): n / k.i` does not perform `DivideByZero`. They are not used where the equality is only one side of an `||`, or for the converse: that the fields are equal does not show `k == j`.

As built *(author's choice)*: a side of the equality is a constructor call, a binding or a field read on one; of the derived `==` the fields of integer types and `bool`, the size of an array and the fields of a field of a one-variant type whose `==` is derived too, three levels deep; of a written `==` a prop of exactly the form above, over a data type of one variant and without type parameters, whose right side the reading of Rule P3.2.a takes. A body that the `eq` itself may run does not use the prop, whose proof rests on that body. A `f32` or `f64` has no `==`, so a data type with such a field derives none.

The JSON report of the props lists what each derived `==` states under `derived`, apart from the props and their counts (`docs/json-reports.md`).

### 3.3 Function-result postconditions — **deferred (was Rule P3.3)**

> **Status: deferred.** Function-result postconditions — `prop` declarations at the top of a fn body that use the implicit `result` binder for the return value — are not part of v0.4.5. They are reserved for a future release if user demand emerges.
>
> **Rationale.** The feature requires committing to (a) an implicit reserved-in-context identifier (`result`), (b) per-fn-call discharge of postcondition obligations at every call site, and (c) integration with the static prover for fn-call summaries. Each is independently a sizable spec + implementation surface. Without concrete user demand we prefer to ship invariants on caps and data (§3.1, §3.2) and refinement caps (§3.4), which already cover the common verification use cases via type-level obligations rather than fn-result postconditions.
>
> **Typer behaviour.** A `prop` declaration appearing at the top of a non-cap-returning fn body is a compile error: `error[E???]: function-result postconditions are deferred. Express the property as an invariant on a result type (e.g. `is Sorted`, `cap of A`) instead.`
>
> **Reintroduction path.** When this is re-enabled, the v0.2 specification is the starting point: the `result` identifier becomes contextually reserved inside fn-body prop declarations; a multi-prop fn body lists postconditions as separate `prop` declarations; static-prover discharge proceeds against the fn body's symbolic execution. See `docs/decisions/X6-result-binder.md` for the design space considered.

### 3.4 `fn -> cap` returns — refinement caps (Rule P3.4)

A function whose return type is `cap of T` (or `cap extends C`) — a **cap-generating function** per type_system.md §6.3 — has a body composed of `prop` declarations, and may end in a sum of calls of other such functions. The body defines the refinement cap's invariants:

```fixed
fn between(min: N is Ord, max: N) -> cap of N =
    prop inRange: min <= Self && Self <= max

fn positive() -> cap of (N is Numeric + Ord) =
    prop positive: Self > 0
```

Implicit bindings inside the body:

- `Self` — the value being constrained (an `N` that satisfies the generated cap). Where the cap constrains a data type, `Self.width` is that value's field: `fn wide(w: u64) -> cap of Side = prop same: Self.width == w`. The parameters of the generator may be data values too, whose fields are read the same way (`v.width`).
- The cap-generating function's parameters (`min`, `max` above) — accessed at quantity 0 per Rule Q5.3.

**A generator made of others** (owner's decision of 2026-12-30). The last item of the body may be a call of a cap-generating function, or several joined with `+`, as after `is` (`spec/type_system.md` Rule 6.3.0). The function then claims what each of them claims, and its own props. An argument of such a call is what Rule 6.3.3 of `spec/type_system.md` admits, a parameter of the function among it:

```fixed
fn from(low: u64) -> cap of u64 =
    prop above: low <= Self

fn percent() -> cap of u64 =
    prop under: Self <= 100
    from(1)

fn chance(least: u64) -> cap of u64 = percent() + from(least)
```

A function that is made from itself, directly or through others, states nothing, and is `error[T002]`; so is a call of a function that makes no capability. The identity of the capability is that of the function called (`spec/type_system.md` Rule 6.3.1): `percent()` and `from(1)` with the same prop written out are two capabilities.

The body of a `fn -> cap` is the *only* fn body that holds `prop` declarations — a refinement cap's body is, in effect, a list of obligations, and it produces no value. Every other fn body ends in a value-producing expression per Rule M9.1's logic and may not contain a `prop` (§3.3).

**Rule P3.4.a (A condition is no claim).** A prop of a cap-generating function that names `Self` says which values the refinement has. It is proved where a refinement is established (`spec/effects.md` Rule E3.6.e), and is neither true nor false by itself. So it has no verdict: it is not in the counts of Rule P7.7.b, in the JSON records or in `props.lock`, and `--require-proved` does not ask for it. A prop there that does not name `Self` is a claim as any other.

### 3.5 Cost props (Rule P3.5) — deferred

> **Status: deferred to a future release** (owner's decision of 2026-12-22). The compiler rejects a cost prop, and the cost checker that this document names beside the static prover does not exist yet. What the rules here say of cost props describes that release (`spec/cost.md` §1).

A prop in a `cap`, `data` or `satisfies` block whose body has the form `c is O(e)` or a numerical comparison such as `c <= e` or `c == e` is a **cost prop** when `c` is a cost term (`steps(m)`, `constructs(m)`, `releases(m)`, or `constructs(m) - releases(m)`, for a member `m` of the declaration). It states a cost contract, defined in `spec/cost.md` §4.

A cost prop is a prop in every other respect: it is excluded from the compiled artifact (§4.1), inherited through `extends` (§10), verified per satisfaction, and given a status (Rule P7.7). Two things differ:

- Its body is not evaluated as an expression. `steps`, `constructs`, `releases`, `size`, `O`, `log` and `max` denote the cost vocabulary of `spec/cost.md` Rules CT4.1 and CT4.2, and the bound is compared with the member's inferred cost (`spec/cost.md` §6).
- A cost prop is `proved`, rejected (`E120`), `assumed` (if written with `assume prop`), or open (`spec/cost.md` Rule CT6.2). The falsifier may find a counterexample to an exact bound by counting the member's steps and constructions; a bound written with `O(…)` cannot be refuted by a finite sample. Every cost prop, whatever its status, is used only in the measurement lane (Rule P7.8.b; `spec/cost.md` Rule CT6.5).

## 4. Prop body expressions

### 4.1 Prop bodies are excluded from the compiled artifact (recap)

Per `spec/quantities.md` Rule Q5.5 (v0.2), prop bodies are **not included in the compiled artifact** (the program binary). References to bindings inside a prop body therefore do not contribute to the binding's runtime quantity in the artifact — if a binding is used only inside props, it has quantity 0 in the artifact and is erased. The test of a requirement with an `else` (`spec/effects.md` Rule E3.6.e.16) is no exception: it is code of its own, with the text of the props, at a call that does not prove them.

A prop body has quantity 0 and never runs in the compiled program. The falsifier (`fixed falsify`, §8), which runs it, compiles the body separately into a **falsifier build** — a distinct compilation context from the program binary. Inside the falsifier build, bindings have their normal quantities determined by all uses (the body genuinely runs there). The falsifier build is not part of the production binary, and nothing of its runs enters `props.lock` but the `failed` record of a counterexample to an `assume prop` (Rule P7.1, step 4). It is a link unit of its own: its link step binds the choice points the prop bodies reach (`spec/compilation_model.md` Rule CM8.4), and may bind them differently from an application.

**Excluded from the binary, present in the interface.** A package's prop bodies are part of its interface tier, stored as typed expressions (`spec/compilation_model.md` Rule CM7.2). A package that declares a satisfaction for an imported capability needs them to verify the capability's props for its own type (Rule P7.7.a), and the falsifier of an importer reads them too. The code a prop body calls is reached by linking against the declaring package; its bodies are not needed.

**What the falsifier build compiles.** The falsifier build compiles the same baseline versions as the program and, unless `--no-specialise` is given, the same clones (`spec/compilation_model.md` §5), each with region counters (`spec/reports.md` Rule RP3.3).

### 4.2 No effects (Rule P4.2)

A prop body's effect row must be **empty**. Calls to effect operations (`Console.printLine`, `Fail.fail`, etc.) are forbidden inside prop bodies: `error[E100]: effect performed in prop body`. Nothing in a prop may abort (owner's decision of 2026-11-30, item 6): a call of a function whose row has the arithmetic effects `Overflow` or `DivideByZero` is accepted only where the prover removes them at that call, by the callee's effect summary table (`spec/effects.md` Rule E3.6.e.4) under the conditions in which the prop body evaluates the call; an effect left is `error[E103]` at the call, one per call, naming the callee and the effects: `error[E103]: the call of `double` in a prop may perform Overflow: the prover does not show that it cannot, and nothing in a prop may abort`, with the hint to state with `implies` the bounds under which the callee performs nothing. So, with `fn double(x: u8) -> u8 with Overflow = x + x`, `forall (x: u8) -> double(x) >= x` is `E103` and `forall (x: u8) -> x < 128 implies double(x) >= x` is accepted. A call of a member of `Numeric` that stands for an operator has that operator's range goals, decided as below: `add`, `sub`, `mul`, `div`, `rem` and `negate` for `+`, `-`, `*`, `/`, `%` and unary `-`, and `wrappingDiv`, `wrappingRem` and `saturatingDiv` for the `DivideByZero` of `/` and `%`; `forall (x: u8, y: u8) -> x.add(y) >= x` is `E103` with the operator's hint, and `x < 100 && y < 100 implies x.add(y) >= x` is accepted. Any other call that keeps an arithmetic effect (a member through a capability table, a function in a cycle, a member on a type parameter) is `E103`. *(Author's choice: an effect other than an arithmetic one stays `E100`, so that one site has one diagnostic.)*

Integer arithmetic in a prop body is written as anywhere else and has its operand type's meaning, as in code (owner's decisions of 2026-11-26, evening, and 2026-11-27, `docs/decisions/P6-resolution-round-2026-11-20.md`, "Prop arithmetic" and "Division in a prop"; they revise point 8 of 2026-11-25). A prop body has quantity 0 and never runs in the compiled program (§4.1), so an operation in it performs nothing; instead every operation `+`, `-`, `*`, unary `-`, `/` and `%` in it must be shown free of `Overflow` and of `DivideByZero` by the rule that code has: `spec/effects.md` Rule E3.6.b says where each effect arises (overflow of the result, the negation of the most negative value or of a nonzero unsigned one, a zero divisor, the most negative value divided by `-1`) and Rule E3.6.d where it is absent. An operation for which this is not shown makes the prop a compile error at the operation, one per operation, naming the effects, the operand type and the way out: `error[E103]: `+` on u8 in a prop may perform Overflow: the prover does not show that it cannot`, with the hint to state the operands' bounds with `implies` or to write the operation as `Numeric`'s `wrappingAdd` or `saturatingAdd` (for `DivideByZero`: to state that the divisor is not zero). *(Author's choice, as the owner allowed: an error with a new number, class `10`, not a status.)* The unit stops at the typer, so the prop never reaches the static prover and has no status, and no prop of the unit has one (Rule P7.1.b). A constant operation whose result does not fit, or a constant division by zero, is `T025`, as in code (Rule E3.6.d, item 1): `255 + 255` at `u8` is `T025`. An integer literal must fit its operand's type (`T023`, owner's decision of 2026-11-26: "B"). An integer literal at a type parameter is a condition of the prop: the prop speaks of the types in which its literals fit (owner's decision of 2026-11-30, item 7). It reaches the type through `fromI64`, which performs `Overflow` in code, but for 0 to 127 at a bound that reaches `Integral` (`spec/effects.md` Rules E3.6.c, item 2, and E3.6.e.13); in a prop body it performs nothing, and the rule above, that a call must keep no arithmetic effect, does not apply to it, since it is not a call the body writes. A negated literal there (`-200` at `N`) is a literal with its sign, as for `T023` (`spec/type_system.md` §5.7), not a negation that would be `E103`. Instead the literal is checked where the type is known: at each instantiation the program writes of the capability or data type whose prop it is (`x: is Sum of i8`, `Box satisfies Sum of u8`, `Pair of i8`, also through an alias), each satisfaction being one by the capability arguments it writes (Rule P7.7.a), and at each refinement of an integer type by the generator whose prop it is (`n: u8 is small()` for `fn small() -> cap of (N is Numeric) = prop s: Self != 1000`); where it does not fit that type it is `error[T023]` at the instantiation: `` error[T023]: 300 is out of the range of u8 (0 to 255): a literal of prop Sum.z, at u8 here; a prop speaks of the types its literals fit ``. An instantiation that inference makes and the program does not write (a generic function called at `u8`) is not checked *(author's choice, as built: such an instantiation has no written place to report at; the prover reads the literal as an integer constant in an uninterpreted term of the parameter's sort, so a verdict does not depend on the type it is instantiated at)*. Typing the body gives no `E107` at a call of a function with a refined parameter, performs no arithmetic effect, and gives no entry of an effect summary table; a call in it takes its callee's table, and a builder's elements, as a call in a body does and enters the rounds of `spec/effects.md` Rule E3.6.e with it, and `E103` does not end the rounds, so that a callee typed later is decided with its final table; its range goals are decided within the package's budget and recorded in the range section of `props.lock`, as a function body's are (Rule P7.1.b).

The premises of an operation's range goal are those of `spec/effects.md` Rule E3.6.d, item 2, with the conditions under which the prop body evaluates the operation (Rules P5.4.b, P6.2): the left side of an `implies` for its right side, a `forall`'s `suchThat` for its body, the left operand of `&&` for its right one and the negation of the left operand of `||` for its right one, an `if`'s condition and its negation for its branches, a `match` case's literal or binder pattern and its guard for its body; and the ranges of binders, of fields, and of call results, a call of a `fn` whose body is one integer expression being that expression (Rule E3.6.e.4). A call by name or of a capability's member whose arguments are binders, field reads, integer literals or such calls is one value wherever the prop body writes it at one type, since no effect reaches a prop body *(author's choice)*: `forall (s: Self) -> s.size > 0 implies s.pop().size == s.size - 1` is accepted. As in code, a later case holds that each earlier guarded case's pattern did not match or its guard was false (`spec/effects.md` Rule E3.6.d, item 2, owner's decision of 2026-11-30, item 8): in a prop over `d: E`, `match d: E(v) if v == 0 => 0; E(v) => 10 / v` is accepted. So, with `fn g(d: E) -> u8` whose body the range goals do not read (a body of two branches), in a prop over `d: E` (owner's examples of 2026-11-26 and 2026-11-27): `g(d) + g(d) <= 255` is `E103` (`+` can overflow `u8`); `g(d) / 2 + g(d) / 2 <= 254` is proved (127 + 127 is in range); `g(d) % 0 == 0` is `E103` (the divisor is zero); `forall (n: u8) -> g(d) % n < 255` is `E103` (the divisor may be zero); `forall (n: u8) -> n > 0 implies g(d) % n < n` is accepted, its divisor proved non-zero under the hypothesis. `forall (x: u8) -> x + 1 > x` is `E103`, and `forall (x: u8) -> x < 255 implies x + 1 > x` is proved. On a signed type, `forall (x: i8) -> -x != 5` is `E103` (`-(-128)`), and so is `forall (x: i8, y: i8) -> y != 0 implies x / y <= 127` (`-128 / -1`); `x != -128 implies -x != 5 || x == -5` is accepted. An operation on a value of a type parameter or a choice point (`a + b` with `a: N` and `N is Numeric`) has no range the prover knows (Rule E3.6.c, item 2) and is `E103` (`` `+` on N in a prop may perform Overflow: N has no range the prover knows ``); such a prop is stated with the members of `Numeric` that perform no `Overflow` (Rule E3.6.i): `a.wrappingAdd(b) == b.wrappingAdd(a)` is accepted, as calls the prover does not look into. The `checked…` members are not in the prelude yet (`spec/stdlib.md` §4.9).

**Rule P4.2.a (Arithmetic at a bound that reaches `Integral`).** At a type parameter or a capability's `Self` whose bound reaches `Integral` (`spec/stdlib.md` Rule S4.9.k), `+`, `-`, `*`, `/` and `%` in a prop are the operations the laws of `Integral` describe, and are no `E103` (owner's decision of 2026-12-23: a law is algebraic, and overflow is a separate question). Such a prop speaks of an operation where it has a value. It does not say that it has one, so it is never evidence that a check may go: Rule E3.6.d of `spec/effects.md` decides that at the type that runs. No law speaks of a division by zero, so a prop that needs one stays open: `x / y * y + x % y == x` is proved only under `y != 0`. All operators at a bound that reaches `Numeric` only stay `E103`.

The prover reads a value of such a type as an integer without limits, with `==` and the order those of the integers. The integers are a model of the laws, so what fails for the integers is false: `forall (x: N is Integral, y: N) -> x + y > x` is `E102` with `x = 0, y = 0`. What the prover shows follows from the laws: they are those of a commutative ring with a discrete order, linear statements that hold of the integers hold in each such ring, and the lemmas for products (Rule P7.2) are derived from them *(author's choice of argument)*. Outside the fragment, which leaves the prop open:

- a literal other than 0 and 1, whose value the laws do not fix (a program writes `x + x` for `2 * x`), and unary `-`, for which `0 - x` is written;
- a call or a constructor with an argument or a receiver of such a type, and a data value with a field of one, since equal values of a program's type need not give equal results (`spec/stdlib.md` §4.7.a);
- a law read at a type with limits (`u64`), where its operations may have no value: such a prop is no premise there until stage 2 of `docs/decisions/P9-algebraic-props.md`.

For the prover, then, every operation of a prop over a bounded integer type that compiles stays in its type's range, and the prover reads `+`, `-`, `*`, `/` and `%` (truncated toward zero) as integer arithmetic, which agrees with the machine's there. A conversion of `ToInteger` on an integer type is the integer it converts, and must be shown free of `Overflow` as an operation must (`E103`). A prop is never false because it divides by zero: the author's choice that made it so is retired with the mathematical integers it went with (owner's decision of 2026-11-27). A comparison with a value of an opaque type (`Self`) is an uninterpreted predicate, since that type's `==` and `<` are its own. A comparison of floats (`f32`, `f64`) by any operator is outside the fragment, the prop staying `open`: what runs is IEEE or a program's own member (`spec/stdlib.md` Rule S4.9.f), neither of which the prover models, so a call's float result is not an integer term (`nan() == nan()` is not proved). A call the prover does not look into (`g(d)`, `s.size`) is an integer term, whether or not a binder of the comparison fixes the type, with the range of the integer type its callee declares (owner's decision of 2026-11-26, "A"): of a top-level `fn` or a capability's member, `u8`…`u64` or `i8`…`i64`. Where a member declares a type parameter of its capability, as `size -> Size` of `Sized` does, the type is the one it is at the call: `xs.size() >= 0` is proved of a `List`. For `fn g(d: E) -> u8`, `g(d) <= 255`, `g(d) >= 0` and `g(d) / 2 + g(d) / 2 <= 254` are proved, `g(d) < 255` and `g(d) / 2 + g(d) / 2 <= 253` are not; for `fn h(d: E) -> i8`, `h(d) >= 0` is not. The range holds wherever the call stands, in a `let`, a `match` scrutinee, an argument of another call or a constructor, and in each instance of a premise (Rule P7.2). A refined result type has its base type's range only, a `bool` result is a truth value, a result of a type parameter or an opaque type has no range, and a call with a data result is outside the fragment (Rule P7.2.a). The declared type counts only where it is the type the typer gave the call, so a parameter or a member that hides a top-level `fn` of the same name lends that `fn`'s range to nothing; a call of any other callee (a prelude function, a member not resolved to a capability's) has no range, and where calls of one function name are given different ranges none is kept *(author's choice)*. `g(d) + 0 == g(d)` and `g(d) < 255 implies g(d) + 1 > g(d)` are proved. A field read keeps its field's range in arithmetic as in a comparison (Rule P7.2.a): `forall (d: E, z: u8) -> d.k < 100 && z < 100 implies d.k + z >= z` is proved.

A prop body is a statement about values, and its truth must not depend on a handler: the static prover sees no handler, and the program binary does not contain the body at all (§4.1), so an effect in it would have no meaning in either place. The typer enforces effect-row emptiness as a separate check for clearer error messages.

`inspect` and `trace` are not effects (`spec/diagnostics.md` Rule DG3.3) and are allowed in a prop body. The static prover reads `inspect(e)` as `e` and `trace(…)` as `()`; the falsifier build keeps them (`spec/diagnostics.md` Rule DG3.5).

**Rule P4.2.b (The bodies of calls).** The prover knows what a call in a prop runs where only one body can run: that of a function of the file, or the one that a satisfaction in the file or in the prelude writes for that member on that type *(author's choice)*. The type may have parameters: `List of A satisfies …` gives the body at a `List of u64`. With `fn top(a: u64, b: u64) -> u64 = if a < b: b else: a`, the prop `forall (a: u64, b: u64) -> a <= top(a, b)` is `proved`.

- **A call that returns an integer or a `bool`** is an uninterpreted function whose definition, `forall (a: u64, b: u64) -> top(a, b) == (if a < b: b else: a)`, is a premise named `top#body`. The definitions of what the bodies call are premises too. Each is given at the calls that the prop names, and at those that these bring in, up to four calls deep. A function that calls itself has a definition too, which is true since the call ends; what holds of every list by its tail is shown by induction (Rule P7.2.d).
- **A function has no such definition** where its row is not empty or a parameter is refined: for some arguments it has no value. It has none where a type with an invariant occurs in it, or where its body is outside the fragment. Its calls then stay unknown.
- **A call that returns a data value** is its body with the arguments in place of the parameters: `a.combine(b)` at a `Sum` is `Sum.Sum(a.n.wrappingAdd(b.n))`. So is a call that takes a function, whatever it returns, and a call of the function that was passed: with `fn step(x: u64, y: u64, rest: () -> bool) -> bool = if x == y: rest() else: false`, the prop `forall (x: u64, y: u64, b: bool) -> step(x, y, () -> b) == step(y, x, () -> b)` speaks of an unknown truth value `b`. The function that is passed is a lambda at the call or a name of one. Where the body calls itself, directly or through another, the call stays a call, and its definition `forall (self: L, o: L) -> self.combine(o) == <the body>` is a premise named after it, `L.Monoid.combine#body`. The solver has no such calls: only induction (Rule P7.2.d) and the search for a counterexample (Rule P7.2.a) read them, so a prop that neither decides stays open with "`L.Monoid.combine` calls itself". A function that takes a function and calls itself follows Rule P4.2.c.
- A body may be a chain of `if`, `match`, `let`, constructors, parameters, arithmetic and further calls. A data value is then one of several, each under the tests that lead to it, and a comparison or a field read of it is that of each value under its tests. A call that returns an integer or a `bool` is, where an argument is such a value, the call of each value under its tests: with `fn sign(o: Order) -> i64` and `fn back(o: Order) -> Order`, `sign(back(o))` is `sign` of each `Order` that `back(o)` may be. A value, a comparison or a call's arguments of more than 256 cases are outside the fragment.
- A call of a member at a type parameter stays unknown, since its body is not known.
- The derived `==` of two constructor applications is read as "the same variant, and equal fields". A declared `==` stays an uninterpreted predicate that its own laws describe.
- A field whose type is a type parameter is an unknown value; two such fields are compared by that type's `==`.
- `wrappingAdd`, `wrappingSub`, `wrappingMul` and their like are uninterpreted functions with results in the type's range. At an integer type the laws of `Integral` that speak of them (`spec/stdlib.md` Rule S4.9.k) are premises.
- A member's body is read only where the file and the prelude write exactly one for that member and type. The member is found by identity, whatever name an `extends` block gives it (`spec/type_system.md` Rule 6.2.f). A member with a default body, one of another file, and one that several satisfactions write stay outside the fragment, so a `proved` result does not depend on what is bound at link.

**Rule P4.2.c (Functions that are passed).** A call of a function that calls itself and takes functions is read as a call of a function that takes none (owner's decision of 2026-12-29). With

```fixed
rec fn each(a: L, f: u64 -> u64) -> L = match a:
    L.N => L.N
    L.C(h, t) => L.C(f(h), each(t, f))
```

`each(a, (x) -> least(x, n))` is the call of one function of `a` and `n`, whose definition is the body of `each` with `least(x, n)` in place of `f(x)`. It is a premise as the definitions of Rule P4.2.b are, and induction (Rule P7.2.d) reads it. `formal/Fixed/Induction.lean` proves the step (`passed`).

- **One function for equal code.** What the function computes tells two such calls apart, not how it is written: `each(a, inc)` with `fn inc(x: u64) -> u64 = x.wrappingAdd(1)` and `each(a, (y) -> y.wrappingAdd(1))` are the same call. What the passed function reads of its scope becomes a further argument.
- **Which functions.** A lambda, the name of a function, a `let` or a parameter that holds one, and the result of a call that gives one. The function that is passed, and the one that takes it, must have no effects of their own: the body of a prop has none (Rule P4.2).
- **The members that the compiler derives.** `fold`, `para` and `map` of a `data` type have the body that a program would write for them (`spec/type_system.md` Rule 7.4): `flip(flip(t)) == t` is `proved` of a `fn flip(t: T) -> T = t.fold(() -> T.Leaf, (l, k, r) -> T.Node(r, k, l))`.
- **The prelude's members.** Their bodies are read as those of the file are, so `a.map(f).map(g) == a.map((x) -> g(f(x)))` is `proved` of a `List of u64`. A body that calls a function of the prelude that is no member is outside the fragment.
- **A function that a `forall` binds** (Rule P5.2) is any function: equal arguments give equal results, and no more is known of it. `forall (a: L, f: u64 -> u64, g: u64 -> u64) -> each(each(a, f), g) == each(a, (x) -> g(f(x)))` is `proved`.
- **What stays open.** A function that gives another function to its own call at each step, `go(t, (r) -> k(h + r))`: each step is a further function, and no more than 32 are read. A false prop whose counterexample needs a function: the search has none to try. A comparison of values of a type parameter's type by `==`, which need not be identity. A call that may perform an effect (OQ-P11).

### 4.3 `forall` and `implies` are reachable only inside prop bodies (Rule P4.3)

The grammar's `PropExpr` extends `Expr` with `ForallExpr` and `ImpliesExpr`, and only `PropDecl` reaches `PropExpr`. A bare `forall` in an ordinary expression (`if forall (x: T) -> …:`) is a parse error. A `prop` declaration does parse in any block, because the grammar admits `PropDecl` as a block item for refinement-cap bodies (§3.4); the typer confines it (Rule P4.3.a).

**Rule P4.3.a (Where a prop is declared).** A `prop` or `assume prop` may be declared directly in a `cap` body (§3.1), a `data` body (§3.2), a `satisfies` block, and as a statement of a top-level refinement-cap body (`fn -> cap`, §3.4), and at the top level (Rule P4.3.b). Anywhere else it is `error[E100]: prop outside the top level and a capability, data, satisfies or refinement-cap body` (class `10`, malformed prop), with the hint to state the property as an invariant on a result type: in an ordinary `fn` body (the deferred postconditions of §3.3), in a nested `fn`, a nested refinement-cap `fn -> cap` included (owner's decision of 2026-11-26), below a statement of a refinement-cap body (inside an `if` or a lambda), and inside the body of another prop. Two props of one name in one declaration are `error[T003]: duplicate definition: prop <name>` (owner's decision of 2026-11-26), since a status, a premise and a line of `props.lock` name a prop. A prop the typer rejects never reaches the prover.

**Rule P4.3.b (A prop at the top level).** A `prop` or `assume prop` at the top level belongs to no declaration (owner's decision of 2026-12-23):

```fixed
prop rowFits: forall (y: N is Integral, h: N, z: N, d: N) ->
    y < h && z < d && 0 <= h implies z * h + y < d * h
```

- Its binders bring its type parameters into scope, as a `fn`'s parameters do. It has no `Self` and no `self`.
- Its name is its own, without a qualifier, in the verdict line and in `props.lock`. Two of one name in a package's file are `T003`; a prop shares no name with a `fn`.
- It has a status as any prop has (Rule P7.7). Its premises are the laws of its binders' bounds, the invariants of the data types it names (Rule P7.2) and the props at the top level written before it. It is itself a premise of the goals of its file (Rule P7.2.c).
- It is private. `pub prop` is `P002` until a package's props can be premises of another.

The confinement of `prop` is by design: `forall` and `implies` carry compile-time-verification semantics that have no runtime meaning. Restricting them to props makes their semantic role unambiguous.

### 4.4 `Self` and `Part` references

Inside a prop body, the keywords `Self` and `Part` follow the same scoping rules as elsewhere in the type system (per `spec/type_system.md` §5.3, §5.4):

- Inside `cap C` props: `Self` is the satisfying type; `Part` is the cap's first non-phantom type parameter.
- Inside `data D` props: `Self` is the data type itself.
- Inside `fn -> cap` bodies: `Self` is the value being constrained.

### 4.5 `match` and `if` inside prop bodies

Pattern matching and conditional expressions are allowed inside prop bodies. They follow Rule Q5.9 (branching uses `⊔`) at quantity 0:

```fixed
cap Sorted extends Sequencing:
    prop sortedOrEmpty: match Self.head:
        Optional.none => true
        Optional.some(_) => fold(true, (acc, prev, curr) -> acc && prev <= curr)
```

Match cases inside prop bodies are checked at quantity 0, but the same exhaustiveness rules (Rule M6.1, Rule M6.2) apply — props must be total expressions producing a `bool`.

The static prover reads a `match` over a data value or an integer as Rule P7.2.a says.

## 5. The `forall` quantifier

### 5.1 Syntax recap

```ebnf
ForallExpr = "forall" "(" Binder ( "," Binder )* ","? ")" "->" PropExpr
Binder     = LOWER_IDENT ":" TypeExpr
```

Each binder introduces a universally quantified variable.

### 5.2 Type rule (Rule P5.2)

`forall (x1: T1, ..., xn: Tn) -> body` is well-typed iff `body` has type `bool` under the extended environment in which each `xi` has type `Ti` at quantity 0. The whole expression has type `bool` and asserts that `body` is true for every combination of values in `T1 × ... × Tn`.

A `Ti` may be a function type with an empty row, `f: u64 -> u64` or `p: (u64, bool) -> bool`. One with effects is `E100`: a prop body performs none (Rule P4.2), so nothing in it could call the function. The message is "the function `f` that `forall` binds has effects, and nothing in a prop may perform one", with the hint to write the type without a `with` clause. A function with effects may be bound once another prop can show that they do not happen (OQ-P11); no prop can state that yet.

### 5.3 Generators for the falsifier (Rule P5.3)

The falsifier (§8) can search a `forall` for counterexamples iff every binder's type has a **generator** in scope. The compiler derives generators and shrinkers (Rules P8.1, P8.2), and a program may compose its own (OQ-P2). The static prover needs no generator. The compiler derives a generator for a type if at least one of the following holds:

1. It is a primitive type with a built-in generator (`bool`, `i8`..`i64`, `u8`..`u64`, `f32`, `f64`, `String`, `char`).
2. It is a `data` type whose every field type has a generator (recursive — depth-bounded for the recursion case).
3. It is a tuple of types each with a generator.
4. It is a capability bound `is C` such that at least one satisfaction of `C` in the falsifier build's link unit is for a type that has a generator.

Refinement caps (Marker class) restrict an underlying generator. `between(0, 10)` constrains an integer generator to `{0..10}`.

**Rule P5.3.a (Refinement-narrowed binders) — resolves X2.** When a `forall` binder's type combines a base capability with one or more refinement caps (e.g., `forall (n: u64 + between(0, 10))` or `forall (xs: is Sequencing of (N is Numeric))` where the base is `Sequencing of N` and `N is Numeric` further refines `N`), the generator is constructed compositionally:

1. Generate inhabitants from the **base**: the base type's generator under (1)–(4) above.
2. **Filter** by the refinement caps' prop bodies, using the same `suchThat`-style filter semantics as Rule P5.4.c. Each refinement cap's prop body becomes a generator-side filter; values failing the prop are discarded toward the discard-rate guard (Rule P5.4.d).

A refinement-only binder type (a `forall` binder whose type is *only* refinement caps with no base) stops the falsifier on that prop: `error[E101a]: cannot falsify <prop> — refinement-only binder type has no underlying generator`. The user must add a base capability or primitive type to the binder's bound set.

**Rule P5.3.b (Polymorphic binders — sampling across satisfactions) — resolves L3.** When a `forall` binder's type is `is C of (...)` and the falsifier build's link unit holds several satisfactions of `C` (case 4 above with N > 1), the falsifier **samples** across the satisfactions rather than enumerating their cross-product. The binder ranges over **satisfactions, not types**: a link unit may hold several satisfactions of one (type, capability) (`spec/type_system.md` Rule 8.4), they can differ in results, and each is a separate sample point. The default sampling strategy is *uniform* across the satisfactions: each iteration picks one at random with equal probability, then generates a value of its type, operated on through that satisfaction.

For nested polymorphic binders (e.g., `is Sequencing of (N is Numeric)` with N satisfactions for `Sequencing` and M satisfactions for `Numeric`), the cross-product is `N × M` combinations of satisfactions; uniform sampling picks one such combination per iteration. The falsifier's iteration count (Rule P8.3) is applied to *iterations*, not to satisfaction-pairs — so increasing the satisfaction count thins the per-pair coverage.

Users seeking deterministic per-pair coverage can name one satisfaction with `using` on the binder type (`spec/type_system.md` Rule 8.4), or provide a custom generator when OQ-P2 is resolved. The falsifier's report shows how many iterations each combination received.

**Rule P5.3.c (Baseline against clone).** A clone of a function must behave as its baseline version (`spec/compilation_model.md` Rule CM5.2). Where the code a prop body calls has clones, the falsifier build may evaluate the prop body twice per generated input — once calling baseline versions only, once calling the clones the program would call — and compare the two results. A difference is a compiler fault, reported as an internal error with the input, not a failed prop. This is a comparison of two results on one input, not a second sampling dimension: it does not divide the iteration budget.

A future weighting hint (`@sampling(weights = ...)` or similar attribute) is anticipated for cases where one satisfaction matters more than others — deferred until use cases motivate it.

**Rule P5.3.d (Generator availability).** If a `forall` binder's type has no generator and the static prover left the prop open, `fixed falsify` stops on that prop: `error[E101]: cannot falsify <prop> — no generator for <type>`; the prop stays open. The user resolves by providing a custom generator (mechanism deferred — see OQ-P2) or by restricting the binder's domain via a refinement cap. A function type (Rule P5.2) has no generator.

### 5.4 `suchThat` (Rule P5.4)

A `forall` quantifier may carry an optional `suchThat` clause, a condition on its binders that the prover reads as an antecedent and the falsifier as a hint for generation:

```ebnf
ForallExpr     = "forall" "(" Binder ( "," Binder )* ","? ")" SuchThatClause? "->" PropExpr
SuchThatClause = "suchThat" Expr
```

```fixed
prop popDecrements: forall (s: Self) suchThat s.size > 0 ->
    s.pop().size == s.size - 1
```

**Rule P5.4.a (Type and scope).** A `suchThat` expression must be a `bool`-typed expression in the binders' scope. It is checked under the same rules as the prop body: artifact-excluded per §4.1, no effects per §4.2.

**Rule P5.4.b (Static-proof semantics).** `suchThat` guards the body for the prover and for the falsifier (owner's decisions, fourth round of P6 and 2026-11-25): the body is not evaluated for a value where `C` is false, so `C` is a premise of the range goals of the body's operations (Rule P4.2). In static proof, `forall (xs) suchThat C -> body` is **logically equivalent** to `forall (xs) -> C implies body`, with the short-circuit of Rule P6.2; the static prover sees the same proof obligation either way. `prop grows: forall (x: u8) suchThat x < 255 -> x + 1 <= 255` is proved: `x + 1` exceeds 255 only where `x = 255`, which the guard excludes.

**Rule P5.4.c (Falsifier semantics).** For the falsifier, `suchThat` is a **hint for generation**: the falsifier generates values that satisfy it, narrowing a generator where it can (a comparison of a binder with a constant narrows an integer generator). Otherwise it filters: it generates a value, evaluates the `suchThat` expression, and:

- If the expression is `true`: the value is used to test `body`. The case counts toward the iteration count.
- If the expression is `false`: the value is **discarded** and a fresh value is generated. The case does *not* count toward the iteration count.

This makes `suchThat` a precise tool for narrowing the search to inputs that actually exercise the property's interesting case. Compare with `implies` (§6.2), which counts every generated case.

**Rule P5.4.d (Discard-rate guard).** If the falsifier discards more than 90% of generated values (default; configurable via `fixed falsify --prop-discard-threshold`), it stops on that prop with a warning: `warning[W106]: prop <name> — high discard rate (<rate>%); consider widening generators or relaxing suchThat`. This catches `suchThat` clauses too restrictive for the falsifier to make progress; the user typically responds by tightening the generator (via a more specific refinement cap on the binder type, or a composed generator). The prop stays open.

## 6. The `implies` connective

### 6.1 Syntax recap

```ebnf
ImpliesExpr = OrExpr "implies" PropExpr
```

`implies` is **right-associative**: `A implies B implies C` ≡ `A implies (B implies C)`. It is a `bool`-valued binary connective.

### 6.2 Eager semantics (Rule P6.2)

`A implies B` is `(not A) or B` and short-circuits as `||` does (owner's decision, fourth round of P6): `B` is not evaluated when `A` is false, so an effect `B` would perform there is no counterexample, and `A` is a premise of the range goals of `B`'s operations (Rule P4.2). It is **eager** in one sense only: there is no automatic vacuous-truth discard, for the prover or for the falsifier. (Earlier versions evaluated both sides.)

In **static proof**, this is standard propositional implication.

For the **falsifier**, every generated input contributes one case to the iteration counter — there is no implicit input filtering by `implies`. If most generated inputs satisfy `A` only rarely, the falsifier is testing the implication on mostly-vacuous cases. To filter at the generator level (and spend the iterations on inputs that actually exercise the property's interesting case), use `suchThat` (§5.4) instead.

### 6.3 When to use `implies` vs `suchThat`

| Goal | Use |
|---|---|
| State a logical relationship between two propositions, without filtering inputs | `implies` |
| Generate only inputs that satisfy a predicate, focusing the falsifier's iterations | `suchThat` (in `forall`) |

Example contrasting the two:

```fixed
// `implies` — every generated stack tested; empty stacks pass vacuously
//             (they make the antecedent false, but the falsifier counts the case).
prop popDecrementsImplies: forall (s: Self) ->
    s.size > 0 implies s.pop().size == s.size - 1

// `suchThat` — only non-empty stacks generated; the falsifier spends iterations on
//              the interesting case.
prop popDecrementsFilter: forall (s: Self) suchThat s.size > 0 ->
    s.pop().size == s.size - 1
```

Static proof of either form is equivalent — the prover sees `s.size > 0 → s.pop().size == s.size - 1` in both cases. The difference is purely in the falsifier's accounting.

## 7. Verification strategy

Property verification is two compile-time checks, each placed where its input exists. The static prover reads the typed tree and the cost checker reads Core. Both are deterministic and run during the package compile. Property-based testing stays compiler-owned as the falsifier, `fixed falsify` (§8): it runs code, so it needs a build of its own (§4.1), and it searches for counterexamples without giving a status.

### 7.1 Two compile-time verifiers (Rule P7.1)

| Verifier | Input | Runs in | Results |
|---|---|---|---|
| **Static prover** | the typed tree | the package compile, right after the typer and before quantity inference | props other than cost props: `proved` (by proof or finite enumeration, Rule P7.3); refuted (`E102`); open |
| **Cost checker** | the Core of baseline versions | the package compile, after demand and memory inference (`spec/cost.md` Rule CT6.2) | cost props only: `proved`; failed (`E120`); open |

For each prop:

1. **Static proof.** The static prover (a Scala library inside the compiler, OQ-P1) gets every prop that is not a cost prop, with a bounded budget of prover steps (default 100 000 per prop, `--prover-steps=N`; Rule P7.1.a), and may decide a prop over a small finite domain by enumeration (Rule P7.3). `proved` gives the status `proved`. A counterexample is `error[E102]: prop failed: <name>`, reported by Rule P8.4.
2. **Cost check.** A cost prop skips the static prover. The cost checker decides it on Core and makes its own solver call (`spec/cost.md` Rule CT6.2, step 1).
3. **Open.** A prop that steps 1 and 2 leave undecided is **open** when the package compile ends (a data invariant is `proved` at its sites instead, Rule P3.2.a). Open is not a status: an open prop is not a fact (Rule P7.8), and `fixed compile` reports the counts of proved, assumed, open and failed props (Rule P7.7.b). `fixed falsify` (§8) may search open props for counterexamples; without one, an open prop stays open.
4. **Assumption.** `assume` states that the program wishes to treat the prop as if it were proved. A prop written with `assume` (Rule P7.7) is never open: its status is `assumed` unless a verifier decides it: `assume` covers only what no verifier decided *(author's reading of the owner's decision of 2026-11-26)*. The verifiers still run on it, and `fixed falsify` searches it wherever a generator exists. A proof makes it `proved`, with `warning[W108]: prop <name> is proved; `assume` is unnecessary`. A counterexample, from the static prover or the falsifier, is an error, as for a prop written without `assume` (owner's decision of 2026-11-26: "Both are error"): `error[E102]: prop failed: <name>; counterexample: <inputs>`, class `11`, reported by Rule P8.4. The static prover's refuted assumption is `failed`: it is counted under `failed` in the verdict line, recorded `failed` in `props.lock`, never offered as a premise (Rule P7.2) and never in the facts lane *(author's choice: the same treatment as a plain refuted prop, in every place)*. A search without a counterexample gives no status (§8). A counterexample the falsifier finds, to an open or an `assumed` prop, fails `fixed falsify` with `E102`, and so `fixed falsify + ship`, and is recorded with its inputs in `props.lock`; while the code is the one it was found on, every compile takes the prop as refuted, with the same `E102` (Rule P7.1.b). An `assumed` prop that is false and that no verifier refutes still makes the code built on it undefined in its behaviour, as for any false fact of the facts lane (Rule P7.8.a). (`W109`, the warning a refuted assumption used to give, is retired; its number is never reused.)

**Rule P7.1.a (The budget counts steps).** The static prover's budget is a number of its own steps, not a time (owner's decision, fourth round of P6). A step is one call of the prover's check point; a goal whose every part is, by its form, one of its hypotheses takes none, such as the predicate of an invariant under a test of the same predicate; the count for a given obligation, prover version and budget is the same on every machine, so the status `proved`, which changes generated code (Rule P7.8), does not depend on the speed of the machine that compiled. A prop whose proof needs more steps than the budget is open, and the report gives the steps used. A probe on 2026-11-22 with the candidate library (OQ-P1) counted 91 551 steps for one unsatisfiable obligation in three runs and two processes, with run times from 0.9 s to 1.9 s, and stopped at a limit of 1 000 steps as asked. The count is taken on the prover's lower interface, run on the compiler's own thread; the library's convenience interface proves on another thread, where the count does not reach. The default of 100 000 steps is confirmed by the owner, to be set again once real obligations are measured. The budget used for a source file is recorded for that exact filename in `props.lock` and reused when the flag is absent (Rule P7.1.b).

**Rule P7.1.b (The record of statuses).** The package compile writes the status of every prop to a file in the package, `props.lock`, which is kept under version control: for each prop, a failed one included (owner's decision), its name, its content hash (Rule P7.4), its status, the steps used, the prover's version and the budget (owner's decision: "we record result in both cases"). A later compile whose key for a prop matches the record takes the status from it without calling the prover; since the budget counts steps, the recorded status is the one the prover would give, so reading it changes no generated code. A status that changes (`proved` to open after an edit, or after a new prover version) shows as a change of the file, for the reviewer. Nothing of a run of the falsifier enters the file (owner's decision of 2026-11-25, `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-25, evening), except a counterexample it finds (owner's decisions of 2026-11-27 and 2026-12-22; *Counterexamples*, below). The file's name, and one file per package, are confirmed by the owner. A `failed` record is never taken from the lock, and neither is any other record of its file: every prop of the file is proved again on every compile, so the error is reported each time. A prop written with `assume` that the prover neither proves nor refutes is recorded as `assumed`, with the reason it is open; one the prover refutes is a `failed` line like any other (step 4). A counterexample the static prover finds, by its finite enumeration of Rule P7.3 too, writes a `failed` line; the counterexample itself is in the `E102` diagnostic, not in the line, since the next compile finds it again. A unit with an error before the prover, an `E103` among them (Rule P4.2), writes no line: the lock keeps the lines it had, and a later compile reads them only under the keys of that compile, which hash every prop of the file. Every other record, `proved`, `assumed`, open or carrying `dependencies`, is taken from the lock where its key, the prover's version and the budget match, under the condition on the whole file below (owner's decision of 2026-11-26, "B"), and is final: no round of premises (Rule P7.2) tries it again. The records of a source file are taken only where every prop of the file in the fragment has a record under its key and none of them is `failed`; otherwise none is, since a prop proved again beside records taken as final, a failed one included, would see its premises in an earlier round than a compile without the lock *(author's choice)*. A reason is recorded as one JSON string, its runs of white space as one space, and the compiler reports it so with or without the lock; it is a separate field from `dependencies`, so no escape convention is needed. The record is trusted input: the compiler does not prove a `proved` record again, a range goal's included, so a forged one removes a check from the program. An edit that leaves the record's `check` as it was is found (*Checks*, below); a forger can compute the `check` too, and against that there are the review of the file's changes and `--no-prop-cache` (Rule P7.6), which code from elsewhere should be compiled with (owner's decision of 2026-12-22, which replaces that of 2026-11-25). Decided 2026-11-24 (`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 2), as built:

- *Counterexamples* (owner's decision of 2026-12-22; the compiler's side is built, `fixed falsify` is not). An input the falsifier finds is one the prover did not, so proving again would not find it. It is a record of its own, of which the falsifier leaves one per prop: `{"kind":"counterexample","file":"a.fixed","name":"Bad.wrong","inputs":{"n":"7"},"code":"<hash>","check":"<hash>"}`, with each binder's value as Fixed source. `code` is the hash of the tokens of every source file of the package, since the props' keys cover no function's body: any change of the code changes it, a comment or the spacing inside a line does not, and neither does a change of a dependency. While `code` matches, the prop is `failed`, written with `assume` or not: `E102` with the recorded inputs, never a premise, and no record of the file is taken as final. When it no longer matches, the record blocks nothing and the prop has the status the prover and `assume` give it, until the falsifier runs again (Rule P8.3.a). A record whose `check` does not fit blocks its prop whatever `code` says, with a hint to restore it. A compile keeps the records of its file's props, stale ones included, adds none, and drops one only when its prop is gone; where a merge leaves two for one prop, both stay and each blocks the code it was found on. A record that cannot be read at all, or that names no prop of the file, blocks nothing.
- *Checks* (owner's decision of 2026-12-22). `check`, the last field of every record but the header, is the hash of the record's other fields in canonical form. A `prop`, `goal` or `budget` record whose `check` is missing or does not fit is as if absent: its obligation is proved again, or the budget is the default, and the next compile of its file drops it. A compile of another file keeps the line as it is, `check` included, and so vouches for nothing. A `counterexample` record in that state still blocks, and keeps the `check` it has, so that no compile vouches for it. The hash is per record, so that branches which add records merge. It covers no source: a record's key is already the hash of what was proved, and a hash of the source would only prove again after an edit that changes no obligation. It has no secret, so it finds an accident and not a forgery.
- *Premises.* A prop proved from premises (Rule P7.2) has `dependencies` and the names of the premises its proof kept in place of a reason, whatever its status after weakening. The key is the hash of everything the prop's result and status are a function of besides the budget and the prover's version, which the record holds beside it. A prop's result depends on its candidates' statuses and on the round in which each was reached, which depend on the props those rest on in turn; so the key hashes the prop's name with every prop of its file: each one's name, whether it is written with `assume`, and its obligation with every candidate premise, or the reason it is outside the fragment. A record whose key matches therefore holds the result the prover would give, and changing any prop of the file, a premise from `prop` to `assume prop` included, changes every key of the file *(author's choice: the file's text and `assume` flags rather than the candidates' statuses, so that the key is known before any prop is proved; the cost is that an edit proves the file's props again)*.
- *Range goals.* The range goals of `spec/effects.md` Rule E3.6.d (Rule P7.2) are recorded as `goal` records of `props.lock`, one per goal of the source file, by its key (*Keys of range goals*, below): its status (`proved`, `refuted` or `open`), the steps used, the prover's version, and the reason of an open goal. A record whose key and prover's version match is taken without calling the prover where it is a proof, a refutation, or an open goal whose search ended with a countermodel that is no counterexample (Rule E3.6.d, item 2, products), whose steps are within the budget, or an obligation outside the prover's fragment; so the rows are those the prover would give, and the same source with the same lock gives the same rows on every run. Any other open goal, one whose budget ran out above all, has failed: it is recorded, never taken from the record, and proved again *(author's choice: a refutation, and an obligation outside the fragment, are as fixed as a proof and are taken too; the owner's "failed" is read as "not decided within the budget")*.
- *Keys of range goals* (owner's decision of 2026-12-28). The key is the hash of the obligation as the typer states it, before the forms for products and the instances of props that the prover is given, with its variables named by their order; the prover is given those names too, and a counterexample has the program's. A result is then found without building what the prover reads, and a goal keeps its key when other functions of the file are added, removed or renumbered. What else a result rests on is in the key with it: for a goal with products of variables, the prelude's laws of `Integral` and its props at the top level. A goal that is not proved so is asked again with the props at the top level of the file (Rule P7.2.c), and with the laws of the members it reads. Each of these is a record of its own, the first with those props in its key, so an edit of a prop leaves the records of the goals that need none. A goal may ask the prover more than once. Its record has the result, or, where it stays open, the reason that keeps it from being taken, if one of the answers has such a reason.
- *The budget.* The budget belongs to the package and serves props and range goals alike. The order of precedence is the flag `--prover-steps=N`, the package's manifest (key `prover-steps`), the value in the lock, the default of 100 000. `budget` records of `props.lock` give, for each source file, the budget its last compile used, so the flag rewrites it; another budget than a prop record's re-proves that prop. The lock is written by a compile that reaches the prover, as for props.

**Format as built.** `props.lock` is UTF-8 JSON Lines, version 2. The first line is the header `{"kind":"header","format":"fixed-props-lock","version":2}`; then come sorted `prop` records (`kind`, `file`, `name`, `status`, `steps`, `key`, `prover`, `budget`, and either `dependencies` as an array of premise names or, for an open or assumed result without dependencies, `reason`; an open prop may have `explanation`, what Rule P7.6.a says of it, and a record of another status that has it is malformed), sorted `goal` records (`kind`, `file`, `key`, `status`, `steps`, `prover`, and `reason` when open), sorted `budget` records (`kind`, `file`, `budget`), and sorted `counterexample` records (`kind`, `file`, `name`, `inputs`, `code`), each with `check` as its last field. `file` and `name` are separate JSON strings, so filenames containing spaces, colons, quotes, backslashes, tabs or newlines and qualified names with delimiters round-trip losslessly; matching is by exact `file` and `name`, never by a prefix. The field order and the order of records are deterministic, and a compile replaces only the records whose `file` matches its source exactly, and keeps the `counterexample` records of its props. A malformed record, an invalid field or value, a duplicate identity or an unsupported format version is never used for reuse; of a version 1 lock and of the older text format, whose records have no `check`, only the budgets are taken, and the next write is version 2 without their other records. The lock is read once for a compile, and only the lines that may be records of its file are parsed; the others are kept as they are, in their place (owner's decision of 2026-12-28). A lock that would stay the same is not written. The read-modify-write is serialized under the stable sibling lock file `props.lock.lock` (an OS file lock under an in-JVM mutex), and the new content is written to a temporary sibling and atomically moved into place, with the temporary removed on failure. Signing is not part of this format (`docs/plans/implementation-plan.md` item 50).

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, items 29 and 30.

The prover runs before quantity inference because quantity inference and the memory passes make facts-lane decisions (a fork site, `spec/quantities.md` Rule Q5.13.a; reuse justified by a prop) that need `proved` statuses as input.

### 7.2 Static proof obligations (Rule P7.2)

The static prover sees:

- The prop body, with `inspect(e)` read as `e` and `trace(…)` as `()` (`spec/diagnostics.md` Rule DG3.3).
- Free bindings: `Self`, `Part`, fn parameters, data-`of`-params (per §3.2). (`result` is reserved for the deferred postcondition feature; see §3.3.)
- Type information for every binding.
- The props of inherited caps (per `extends`, §10) and of the caps that bound its binders, as **premises**, each with its status.

**As built** (`docs/plans/implementation-plan.md`, Phase 4.2, item 29). A prop's candidate premises are the other props of its declaration, the props of the capabilities that bound its `Self` and their `extends` closure, and the invariants of the data types its `Self` or its binders name, each with `Self` read as the prop's own; a candidate is kept only when its body names a call, a constructor or a data value and lies in the fragment, and a prop whose own body names none of these has no premises. The prover first tries the prop alone. If that leaves it open, and its result was not read from `props.lock` (Rule P7.1.b), it tries again, in the rest of the prop's budget, with the candidates whose status is `proved` or `assumed` so far, and again whenever that set grows, until no status changes *(author's choice)*. A status and its `rests on` list come from the premises the proof used (owner's decision of 2026-11-26, "C"). Each such attempt first offers the `proved` candidates alone, and only when they leave the prop open all the usable ones; the first attempt counts against the same budget, so where it spends the budget the prop stays open. A proof found is then minimised: its premises are dropped one at a time, in the candidates' order (the props of the capabilities and data types named, then the declaration's own, each in source order), each tried once and kept where the prop was not proved without it; the last premise left is never dropped, since the prop alone was open. The order makes the set, and the steps, the same on every run. Every attempt counts against the prop's one budget (Rule P7.1.a); where the budget runs out during the minimisation, the smallest set proved so far is kept, which is sound since that set proved the prop *(author's choice)*. A candidate whose proof rests on the prop, through the premises of its premises, is not offered, and the props of a round are tried one after another in their order (the order of their declarations' homes, then of the props in each), so that each sees what the earlier ones now rest on. So a proof rests only on premises whose status came first, no prop rests on itself or on a prop that rests on it, and a prop that is its own proof rests on nothing; its status is the weakest of its own result and of the premises its proof kept (Rule P7.7), and `rests on` in `props.lock` (Rule P7.1.b) names those premises only. The laws of the bounds are candidates too (`spec/stdlib.md` §4.7, Rule S4.8.a): where the prop's `Self` or a binder is of a type that satisfies `Eq`, `StrictPartialOrd`, `PartialOrd` or `Ord` and has no `eq`, `lt`, `le` or `compare` written by the program (a type parameter, the prop's own `Self`, a data type whose order is derived and rests on no declared one), each law of those capabilities read at that type, named `StrictPartialOrd.transitive[N]`, with the status `proved`, since every satisfaction discharges it; they are offered even to a prop whose own body names no call, constructor or data value. A data type with a declared order discharges the laws as props of its own, `T.StrictPartialOrd.irreflexive` and the rest, whose obligations have as hypotheses the definitions of its `eq`, `lt` and `le` below (or its derived `==` as identity); they are decided like any prop, and one neither proved nor refuted is `error[E112]`; it is `assumed` only where the program writes `assume prop <law>` (`spec/stdlib.md` Rule S4.8.a), with `W108` where a law so written is proved. Its laws are candidates too where a prop's `Self` or binder has that type, named as its props (`T.StrictPartialOrd.transitive`) and offered, like the laws of a bound, even to a prop whose own body names no call, with the statuses they reach, so that a proof resting on an `assumed` one is `assumed` (`spec/stdlib.md` Rule S4.8.a). The substitution of a `Substitutive` type is a candidate too (`spec/stdlib.md` §4.7.a), `Substitutive[N]`: `forall (a: N, b: N) -> a == b implies` `a` and `b` are one value, at a data type whose `Substitutive` is derived and rests on no declared `Eq`, and at a type parameter or bound that has it, but in a unit where a declared one has arguments or a derived member taking a function (`spec/stdlib.md` §4.7.a), `proved` like a law; at a data type it holds both ways, `(a == b) == (a is b)`, since a derived `==` compares fields alike. So are the props of a `satisfies` block of a data type a binder has (the substitution of a function, `spec/stdlib.md` Rule S4.7.c), and the definition of that type's written `eq`, `T.eq#body`: `forall (self: T, other: T) -> (self == other) == <the body>`, `proved`, for a type whose one written `eq` is in a `satisfies Eq` block (true: that body is what `==` runs), and likewise `T.lt#body` and `T.le#body` from its one written `lt` and `le` in a `satisfies StrictPartialOrd` (`lt` only), `satisfies PartialOrd` or `satisfies Ord` block, or, for a member it does not write, from its one written `compare` in a `satisfies Ord` block, read as `Less` and as not `Greater` (`spec/stdlib.md` §4.8). A premise is a universal statement; the prover instantiates each of its binders at every value of the binder's sort that the goal and the other hypotheses name (a binder, a field of a value, or a constructor applied to values that fit its fields, but not one of a type with an invariant, which may hold only under a condition the constructor stands under; at most 64 instances), which is implied by the premise and keeps the obligation free of quantifiers; each instance carries the ranges of the calls its body names (Rule P4.2), so that the search ends *(author's choice: a quantified premise made the countermodel search slower at every step, and ran out of memory before the budget)*.

A premise that quantifies over a type is given to the prover as its instances at the values that the goal and the other premises name, at most 64 of them *(author's choice)*. An instance at a field of a variant, such as the head of `xs`, has the condition that the value is of that variant, that `xs` is a `Cons`. A type may have no value, as one whose invariant nothing satisfies, and a statement about all its values then says nothing of a list of them that is empty. So `forall (xs: List of Never, x: u64) -> match xs: List.Nil => x > 5 …` stays open. The instances of a capability's props at the calls of its members have the same condition. The definition of a type's `==` or `<` needs none.

The laws `built`, `kept` and `ended` of `Updating` and `kept` of `Grid` speak of a function parameter and of arrays, which are outside the fragment. The typer shows them from the bodies of a satisfaction, as range goals (`spec/stdlib.md` Rule S4.16.i): each one shown is `proved`, with no steps of its own, and any other goes to the prover.

A prop that multiplies or divides variables, and that this leaves open, is tried again in the rest of its budget with the instances of the prelude's props on products that range goals have (`spec/effects.md` Rule E3.6.d, item 2; `spec/stdlib.md` Rule S4.9.k.1): `forall (a: N is Integral, b: N, c: N) -> a <= b && 0 <= c implies a * c <= b * c` is proved. A counterexample found with the lemmas counts only where it falsifies the prop itself; otherwise the prop stays open.

**Rule P7.2.c (A prop at the top level as a premise).** A prop at the top level (Rule P4.3.b) that is `proved` or `assumed` is a premise of every range goal of its file (`spec/effects.md` Rule E3.6.d, item 2; a read's and an invariant's at a constructor among them) and of every other prop of the file, one at the top level only after it. The code names none of them (owner's decision of 2026-12-23). So with `rowFits` in scope, `(z * v.height + y) * v.width + x` needs no check of an operation and none of the read, where `x < v.width && y < v.height && z < v.depth` is known and the invariants of `v` tie the number of its cells to its sides.

- **Which props.** One whose binders are all of integer types, or of type parameters bounded by capabilities of the prelude that reach `Integral`, and whose body has only `+`, `-`, `*`, `/`, `%`, comparisons and connectives. The integers are a model of `Integral` (Rule P4.2.a), and a range goal speaks of exact results, which are integers. A prop over a program's own capability is none: that capability may have props that the integers break. For a binder of a bounded integer type an instance holds only where the value is in the range of the type, and for `/` and `%` only where the divisor is not zero.
- **Instances.** The operations of the body that together name every binder are its patterns, those of its conclusion first: `z * h + y` and `d * h`. A prop without them (`a <= b implies b >= a`) has no instance. The patterns are matched against the operations of the goal and of its premises, up to the order of `+` and `*`; `x / y` matches a quotient only, `x % y` a remainder. A division of the code by a literal is no such operation: the prover reads it by itself. A binder stands for any part of a sum or of a product, and a summand may be `0`. The operations of the instances found are matched once more.
- **Bound** *(author's choice)*. Each of the two rounds gives at most 12 instances: first those with the fewest conditions that no premise states, then in the order of the props, of the goal and of its premises. A premise states a condition also where the two differ in the order of `+` and `*`, or in a variable that a premise defines (`q == i / w`); and that an unsigned value, or a sum or a product of such, is not negative needs no premise. An instance whose conclusion compares a term with itself is left out. A product of more than five factors is not matched. A further prop can so displace an instance that a proof needs.
- **Order.** A goal is tried without these props first, and with their instances, in a budget of its own, only where it stays unproved. A prop added to a file never loses a proof that did not need one. Where the instances of all props together leave the goal unproved, the goal is tried with those of each prop alone, in the order of the props, so that a prop seldom costs a proof that needs only another *(author's choice)*. A counterexample found with instances says nothing, and the goal is open.
- **The record.** The key of a goal in `props.lock` covers its instances, so a goal that no prop matches keeps its key. A prop's `dependencies` name the props at the top level its proof used, and its status is no stronger than theirs (Rule P7.7).
- **State of the implementation.** The goals of the prelude's own bodies, an invariant at a `Variant as ctor` mapping, and `unreachable` take none. The props of another package or file take no part: `pub prop` is refused. Nothing reports which props a range goal used.

**Rule P7.2.d (Induction).** Where the goal of a prop has a call of a function or a member that calls itself, and the prop is still open without premises, the prover tries it by induction (owner's decision of 2026-12-28). The program asks for nothing and names nothing: `forall (a: L, b: L) -> le(a, b) || le(b, a)` is `proved` of an `le` that walks two lists, and so are the laws of a `compare` that does.

- **The rule.** The variables are taken in an order. The goal is shown of each constructor of the data variables, and may use itself at smaller values: the first variable gets smaller, or it stays and the next gets smaller, and so on. The variables after the one that gets smaller may have any values. Smaller is a part of a data value: a field of the constructor, or a part of one. For an integer it is one of its type that is nearer to an end: below it in one attempt, above it in another. Such an order ends for any number of variables, since a data value is finite. `formal/Fixed/Induction.lean` proves the rule. The measures of `spec/type_system.md` Rule 7.4.h are such orders, so a function that is accepted for them has its props shown the same way: `merge(t, ys)` and `merge(xs, u)` of two sorted lists, or `scan(0, y + 1)` and `scan(x + 1, y)`.
- **What it rests on.** The definitions of Rule P4.2.b, which are true since a function whose row is empty returns. The laws of the top level that a range goal may use are proved without them (Rule P7.2.c), and so without induction.
- **Evaluation.** The calls of the goal are evaluated on the constructors before the prover sees them, so `le(L.C(h, t), L.C(k, u))` is `h < k || h == k && le(t, u)`. A call of a function that calls itself is its body only where an argument is a constructor of a recursive type and the body then tests no variant that is not known; any other gives its definition once, as a premise. A value of a type of one variant without a field of that type is read as its fields, also inside a constructor, at most four in one another: the order of `Opq(n: u8)` is shown by `n`, and a `Rose(k: u8, kids: Kids)` in a list of them by its `kids`. A type is recursive where it holds itself, directly or through another. A call on a constructor that holds another call, such as `sorted(L.C(h, merge(t, b)))`, has its definition as a premise as well.
- **Calls that return a data value.** What is left of them after the evaluation is any value: each such call is a variable of its type in the case, the same variable for the same call, and two calls of one function are equal where their arguments are. So `a.combine(b).combine(c) == a.combine(b.combine(c))` is shown by the tail of `a`.
- **Lemmas.** Beside the premises of Rule P7.2, the proof may use the other props at the top level and the other laws that the type of the satisfaction, or a type of a binder, discharges, each only where it is `proved` or `assumed` and does not rest on this prop. So the order of two trees is transitive by the law `congruent`. A lemma is found at the calls as the bodies write them, also where the function called does not call itself and its body is read in its place. A lemma that states an equation is given where either side is found, and the prop itself also at the calls that the lemmas bring in. So with `prop over: forall (a: L, b: L) -> back(a.combine(b)) == back(b).combine(back(a))`, which rests on the laws of `combine`, the prop `back(back(a)) == a` is `proved`; without it, it is open. A lemma that a proof needs and that is no law can be written as a prop. A lemma that binds functions is given for those of its types that the calls of the goal and of its definitions are given (Rule P4.2.c), at most 16 choices of them *(author's choice)*: `forall (a: L, b: L, f: u64 -> u64) -> each(onto(a, b), f) == onto(each(a, f), each(b, f))` serves a prop about `each(a, (x) -> x.wrappingAdd(k))`.
- **Bound** *(author's choice)*. At most 24 orders are tried, of the variables that the calls of the cases change, in equal shares of half the budget that the attempts before left. Orders that give the same cases are one. The goal is not used where its variables only have the values of one another, as at `b, c` for a goal of `a, b`: no call has made a value smaller there. An integer that the calls only raise by a constant is tried upwards only, and one that they only lower, downwards only. The constructors of all variables together make at most 64 cases. A hypothesis or a lemma is given at most 24 times in a case, at the calls that its patterns name (Rule P7.2.c).
- **What stays open.** A goal whose variables change places as they get smaller, `f(a, b)` by `f(b, t)`, which no function that is accepted without `Diverge` needs for itself. A goal that needs another statement than its own and has no lemma for it. A failed attempt says nothing against a prop: only a counterexample refutes it (Rule P7.2.a).

**Rule P7.2.b (The prop of an equivalence).** In the prop that states an equivalence of two bodies (`spec/type_system.md` Rule 6.2.h), short or written out, each qualified call `C.m(self, …)` is an uninterpreted function of its own, the body `C` labels on the type, apart from the member `C.m` that other props call: a type may give one member two bodies (Rule 6.2.c), and the prop compares them. Its premises are those above, and the definition of each of the two bodies that a satisfaction of the type writes, `forall (self: T, …) -> C.m#body(self, …) == <body>`, where the body is in the fragment. A definition is true, since the member's row is empty (the prop is refused otherwise). So `fn size = self.n` in both satisfactions proves the prop; a body outside the fragment leaves it open. The prop is otherwise a prop like any other: its status, `proved`, `assumed`, open or `failed`, is counted in the verdict line and recorded in `props.lock`; only `proved` and `assumed` let a merge or a second body compile (Rule P7.8.a).

**Rule P7.2.a (Data values in the prover).** A binder of a `data` type is a value of an algebraic data type of the prover, built from the type's variants and fields (the type's `of` parameters substituted): a constructor `T.V(args)` is that type's constructor, a field read `x.f` its selector, and a field of an integer type read from a value (a binder, or a field of one) is in that type's range; a field of a constructor applied in the prop (`R.R(a / 2)`) has no range in the prover *(author's choice, kept from when a prop's integers were mathematical; sound, since the typer's range goals keep every operation in its type, Rule P4.2)*. A `match` (§4.5) is a chain of variant tests in case order, its patterns a variant with nested field patterns, a binder, a wildcard, an integer or `bool` literal, or an or-pattern that binds nothing; a guard joins its case's test, and a guard or body is evaluated only where its case is reached (Rule P6.2.a). A value of an anonymous bound has a sort of its own for each bound, `is Tagged`, apart from the `Self` of another capability, so that the laws of one say nothing of the other. A call is an uninterpreted function named by its callee, with the types of its arguments and of its result where the callee's signature leaves them open: `w(a)` at `u8` and `w(b)` at `u16` are two functions. A comparison of data values, like one of `Self` values, is an uninterpreted predicate, since a data type's `==` is its `Eq` satisfaction, derived or declared (`spec/type_system.md` Rule 4.3) *(author's choice)*; `a != b` is `!(a == b)`, `a > b` is `b < a` and `a >= b` is `b <= a`, as the language defines them (`spec/stdlib.md` §4.8). `a.compare(b).fold(() -> x, () -> y, () -> z)`, the prelude's `compare` folded by `Ordering.fold` into cases without parameters, is `x` where `compare` gives `Less`, `y` where it gives `Equal`, `z` otherwise: on an integer type by `<` and `==`, on any other sort by the uninterpreted predicates of `compare` giving `Less` and giving `Equal`, which a written `compare` defines (`T.compareLess#body`, `T.compareEqual#body`) and the law `consistent` ties to `<` and `==` (`spec/stdlib.md` §4.8). The same fold of any other value of the prelude's `Order` is the case of its variant; the cases may give a `bool`, an integer or a data value. As an argument, `a.compare(b)` is `Order.Less`, `Order.Equal` or `Order.Greater` under the same tests. A call whose result is a data value and that Rule P4.2.b does not read, and an or-pattern that binds a name are outside the fragment. A counterexample that holds data values, which the solver's countermodel cannot show, is searched for and confirmed by evaluation: each variable takes a few values fixed by the obligation (the three least values and the greatest of each integer range, the obligation's constants and their neighbours, each variant with such fields, two levels deep, at most 4096 cases, one step each, a case confirmed or not counted alike), and a call is unfolded through definitions at most 64 deep, and a case is a counterexample where its hypotheses other than premises hold and its goal is false, a call being evaluated only through a definition among the hypotheses (`forall (x…) -> f(x…) == <body>`, a body the program runs, one that returns a data value and calls itself among them) and having no value otherwise. It is tried before the solver, whose search may spend the whole budget, and its cases count against the budget whether one confirms or not. It is tried only for a prop's obligation (not a range goal's) where neither the prop nor any data type it or a candidate names is a data invariant, since a value of such a type is not any value of its shape *(author's choice)*. The search proves nothing. A `match` that misses a case is `E091` before the prover runs.

Besides props, the prover decides the range goals of integer operations in function bodies, and in prop bodies (Rule P4.2), with the premises of `spec/effects.md` Rule E3.6.d (branch conditions, guards, refinements, data invariants) within the one step budget (Rule P7.1.a; `spec/effects.md` Rule E3.6.e). The owner decided on 2026-11-24 that one step budget serves props and range goals, and that typing and proving repeat until no row changes (`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, items 1, 2 and 7). For props, the prover does **not** see effect operations, or runtime values, and it sees the bodies of calls only as Rule P4.2.b says. A prop body that calls a function without a readable body typically stays open; the falsifier may find a counterexample to it (§8), and explicit quantity-0 proofs are proposed in `docs/decisions/P7-stratified-verification.md` (OQ-P4). Because it reads a body only where no other can run, a `proved` result does not depend on which satisfaction a choice point is bound to at link.

### 7.3 Finite enumeration (Rule P7.3; formerly Rule P8.5)

When every binder of an obligation (a prop or a range goal) has a finite number of values and the product of those numbers (`spec/reports.md` Rule RP4.1) is at most the **cutoff** of 1 024 cases, the largest domain tried, the static prover may evaluate the obligation for **every** combination at the package compile, skipping the evaluations that `suchThat` (Rule P5.4.b) and the short-circuit of `implies`, `&&` and `||` (Rule P6.2) exclude. Each case counts one step against the one budget of Rule P7.1.a, a case that `suchThat` or a hypothesis excludes included; where the cases would exceed what is left of the budget, the obligation is open, as any proof over the budget is, so a status stays a function of the source, the lock and the budget (owner's decision of 2026-11-25, point 4). If no combination fails, the prop holds for every value of its binders and is `proved` at once, available to the facts lane of the package's own compile (Rule P7.8.c). A failing combination is a counterexample: `E102` for a prop (Rule P8.4); for a range goal the effect stays in the row, or `E107` where a refinement is established (`spec/effects.md` Rule E3.6.e).

### 7.4 Verification caching (Rule P7.4 — implementation guidance)

Static verification results are recorded in `props.lock` (Rule P7.1.b) and may additionally be cached per project (e.g., `.fixed/cache/props/`). The cache key for each prop is the tuple of:

- The **content hash** of the prop obligation (`spec/compilation_model.md` Rule CM7.1): a canonical hash of the prop body's typed expression and the premises it depends on (binder types, refinement caps applied to binder types, and inherited props via `extends`), with whether the prop and each of them is written with `assume`; as built, the key covers every prop of the file (Rule P7.1.b).
- The prover version and step budget (`--prover-steps=N`).

Because `proved` results do not depend on link-time choice-point bindings (Rule P7.2), the key is deterministic across machines and build orders.

This rule is **implementation guidance**, not a normative requirement: a conformant compiler may run verification fresh every time.

### 7.5 Interaction with `unreachable`

A prop in the facts lane (Rule P7.8) may discharge `unreachable` calls in code paths that the prop excludes. See §9.

### 7.6 Compiler flags (Rule P7.6)

The user controls static verification via the following flags on the check, `fixed compile` (of a file or a package), `fixed ship`, `fixed link` where it compiles a source, and `fixed release` (not built):

| Flag | Effect |
|---|---|
| `--prover-steps=N` | Override the deterministic static-prover step budget per prop (default: `100000`, Rule P7.1.a). |
| `--no-prop-cache` | Take no result from `props.lock`: the static prover runs on every prop and every range goal, and the lock is rewritten with what it finds. The recorded budget still applies, since another budget only changes what is left open, and so do `counterexample` records, which only refuse a prop. A dependency compiled earlier is not proved again: compile it with the flag too. The results of the prelude's own goals come with the compiler, whose tests prove them afresh (`spec/effects.md` Rule E3.6.e); the flag does not concern them. For CI, and for code from elsewhere. |
| `--require-proved` | Treat every prop whose status is `assumed` (Rule P7.7) and every open prop as `error[E106]: prop <name> is not proved (status: <status>)`. |

*(`--no-pbt` and `--strict-pbt` are retired with `W107` and `W103`, and `--no-measure` with measurement during testing, by decision P8. `--prop-iterations`, `--prop-timeout` and `--prop-discard-threshold` are flags of `fixed falsify`, Rules P8.3 and P5.4.d.)*

**Rule P7.6.a (What is said of an open prop).** A prop at the top level that is open has a `warning[W121]` at its declaration. A prop of a capability or of a data type has none: it is a law, open until a type shows it, and `E112` and `W116` report it where one does not. Under `--require-proved` an open prop has `E106` and no `W121`, and the hint of `E106` is what `W121` would say, for a prop of a capability as well. The warning says what the prover did, and not what would prove the prop:

- **The message** says whether the budget ran out (`the budget ran out (N of M steps)`) or the search ended first (`the search ended without a proof (N of M steps)`), or that the prop is outside the fragment, with the reason. A larger `--prover-steps` can only help in the first case.
- **Without induction**: the reason the prover gave for the prop alone.
- **No induction**, where none was tried: the prop has no call of a function that calls itself, or its data variables have more cases together than an induction takes (64, *author's choice*), with the number of constructors of each.
- **The induction** that showed the most cases, among those tried (Rule P7.2.d): its variables in their order, how many of its cases were shown, and its share of the budget. Then **the first case that was not shown**: the constructor of each data variable, the goal as evaluated, how many instances of each lemma and of the hypothesis it was given, and the prover's reason. A variable `x'f` is the field `f` of `x`.
- **The calls that nothing is given of**: each call in that goal of a function that calls itself, on more than variables, that has no body as a premise and is the call of no instance of a lemma or of the hypothesis. The prover knows nothing of such a call but that equal arguments give equal results, so it is where a lemma is missing. With each, the lemmas that state something of a call of the same form and still have no instance for it.
- **Lemmas with no instance anywhere**: a lemma with a binder that none of its calls and operations names is never given (Rule P7.2.d).

```text
imp.fixed:190:1: warning[W121]: prop correctC is open: the search ended without a proof (7694 of 1000000 steps)
  hint: without induction: `run` calls itself
        induction on f, c, m: 0 of 7 cases shown; the best of 6 inductions, with 82870 steps for it
        open case: c = Assign(c'x, c'a), m = Run(m'stack, m'st)
          goal: Run(m'stack, Bind(c'x, aval(c'a, m'st), m'st)) == exec(f, Set(c'x), exec(f, compA(c'a), Run(m'stack, m'st)))
          given: Eq.symmetric[State] ×1, Eq.transitive[State] ×1, correctA ×2
          nothing is given of: exec(f, Set(c'x), exec(f, compA(c'a), Run(m'stack, m'st)))
          the prover: countermodel has uninterpreted symbols after 207 steps
```

The text is for a reader and may change; a tool reads the code and the statuses (Rule P7.7.b). The explanation is of the last round of attempts that tried an induction, with the lemmas that were `proved` or `assumed` then. `props.lock` keeps it with the result (Rule P7.1.b), so a compile that proves nothing again says the same; a record written before this rule has none, and its prop is then said to be open with its reason and steps alone.

### 7.7 Verification status (Rule P7.7)

Every accepted prop has one of two **verification statuses**, or is **open**:

| Status | How a prop gets it | What it guarantees |
|---|---|---|
| `proved` | The static prover reported `proved` (by SMT or compile-time finite enumeration, Rule P7.3), or the cost checker proved the cost bound; and everything it rests on is `proved`. | The prop holds for every value of its binders. |
| `assumed` | The programmer wrote the prop with `assume` (`assume prop sortedOut: …`), and no verifier proved or refuted it. Nothing else gives this status. | Nothing. The programmer vouches for it in the source, where a reviewer sees it. |

A prop that fails (Rule P7.1) is an error (`E102` or `E120`) and has no status. A prop left undecided by the compile-time verifiers is **open** (Rule P7.1, step 3): open is not a status, and an open prop steers no compiler decision.

A status answers two separate questions. **May the compiler rely on the prop?** Yes for `proved` and `assumed`; no for an open prop (Rule P7.8). **What evidence is there?** A proof, or none (a refuted prop, written with `assume` or not, is `failed` and has no status, Rule P7.1, step 4). **The status of a prop is the weakest of everything it rests on**: its own check, and every premise the prover used (Rule P7.2). The order is open < `assumed` < `proved`: a proof whose premises are `proved` and `assumed` gives `assumed`; a proof resting on an open premise leaves the prop open. A proof never makes a prop stronger than its premises.

**Rule P7.7.a (inheritance and satisfactions).** A prop inherited through `extends` (§10) is verified per satisfaction (`spec/type_system.md` Rule 8.4), so its status is recorded per `(prop, satisfaction)` pair. A link unit may hold several satisfactions of one `(type, capability)`; each is its own pair. A child's prop with the name of a parent's is a prop of its own (§10.2) and has its own status; the parent's prop is verified for the same satisfaction as any other.

The pair is verified in the package that declares the satisfaction, which may not be the package that declares the capability. The status is recorded in that package's interface (`spec/compilation_model.md` Rule CM7.1). An importer takes a recorded status as it stands and does not verify the prop again. A prop that is refuted or open is reported by that package's compile (Rule P3.1.b).

`--require-proved` applies to the props verified in the package being built; the verdict line of Rule P7.7.b counts the statuses recorded by dependencies separately.

**Implementation status for Rules P7.1.a and P7.7.** The [current CLI](https://github.com/Constructive-Programming/fixed/blob/main/README.md#available-commands-and-reports) reports per-file totals in text and [per-property JSON verdicts](https://github.com/Constructive-Programming/fixed/blob/main/docs/json-reports.md). Package builds honor manifest budgets under Rule P7.1.a. Dependency totals remain planned. The JSON Lines records in `props.lock` serve the proof cache.

**Rule P7.7.b (verdict).** `fixed compile` reports one verdict line giving the count of each status and of open/failed props:

```text
props: 41 proved, 1 assumed, 3 open, 0 failed
```

With `--format json` the same counts appear together with one record per prop: name, location, status, and prover steps. The exit code follows the table of `spec/reports.md` Rule RP5.5: a failed prop is class `11`, a missing generator under `fixed falsify` `19`, and a prop that is not proved under `--require-proved` `20`.

**Rule P7.7.c (what a status licenses).** A status decides which lane a prop may enter (Rule P7.8): `proved` and `assumed` props enter the facts lane; open props do not. Every accepted prop, whatever its status, is still an obligation on every satisfaction. A refinement relies on its props, since later code takes them as true of the value; so a refinement-cap candidate is viable only by `proved` and `assumed` props (`spec/type_system.md` §6.5.3), a facts-lane decision (Rule P7.8.a).

### 7.8 Two lanes (Rule P7.8)

A decision the compiler makes from a prop belongs to one of two lanes.

**Rule P7.8.a (facts lane).** A decision that is **wrong if the claim is false** takes only `proved` and `assumed` props. Open props never enter. The decisions in this lane are:

- reuse or in-place update justified by a prop;
- discharge of `unreachable` (Rule P9.2) and every other optimisation of §9.1;
- a parallel fork site that relies on a prop (`spec/quantities.md` Rule Q5.13.a);
- the viability of a candidate by refinement caps (`spec/type_system.md` §6.5.3);
- the removal of `Overflow` or `DivideByZero` from the type of an integer operation whose range is proved, and the establishment of every refinement on a bounded integer type, which such a removal may rest on (`spec/effects.md` Rules E3.6.d, E3.6.e; `E107` where it is not proved). With an open premise, the effect stays in the row. The props at the top level that such a proof takes are of this lane too (Rule P7.2.c).

An `assumed` prop is admitted because it is an explicit, visible act of trust: the programmer wrote `assume` in the source (Rule P7.7). It is the only way a property that the prover cannot reach yet (OQ-P4) can drive an optimisation; the verdict line counts it; the link report lists the decisions that rest on it; and `--require-proved` rejects it. No flag and no build mode produces an `assumed` prop.

**Rule P7.8.b (measurement lane).** A decision **among alternatives that are all correct** takes cost contracts and measurements collected outside the build (`fixed bench`, `fixed test`, or instrumented PGO runs; Rule P7.9, §8.6). The decisions in this lane are candidate selection (`spec/cost.md` §8), clone weights (`spec/compilation_model.md` Rule CM5.4), the clone budget (Rule CM5.3), fork granularity, and the viability of a candidate by cost contracts. A wrong input makes the program slower, not wrong. Cost props are used only here (`spec/cost.md` Rule CT6.5).

**Rule P7.8.c (which statuses a decision can see).** A facts-lane decision uses the statuses known where it is made:

- In the **package compile**: `proved` from this compile's static prover (including compile-time finite enumeration, Rule P7.3), `assumed` for the props its own source writes with `assume`, and the statuses recorded in the interfaces of dependencies. Never results from `fixed falsify`, `fixed test`, `fixed bench`, or a profile; the compiled code would otherwise depend on whether they had run. (A recorded counterexample of Rule P7.1.b makes the compile fail; it changes no compiled code.)
- **Premises across a satisfaction.** A prop of a capability holds for a value with the status of the value's satisfaction, which can differ per satisfaction. Where the satisfaction is not known at the decision (a value of a type parameter or of a choice point in baseline code), a facts-lane decision must not rest on that capability's props, because the code must be correct for every satisfaction, including ones added later. It may in a clone for a known type, and in a clone built at link (`spec/compilation_model.md` Rule CM8.7), using the status the chosen satisfaction's package recorded.

One case more, for the range goals of `spec/effects.md` Rule E3.6.e *(owner's decision of 2026-12-27)*: where a capability is not `pub`, its satisfactions are those of the program, so a prop that each of them upholds is a fact in baseline code too, on a value known by a bound (Rule P3.1.a).

### 7.9 Measurement and PGO (Rule P7.9)

Measurement is decoupled from property verification (`docs/decisions/P8-pbt-repositioning.md`). Two dedicated mechanisms populate the target **profile file** (`spec/compilation_model.md` Rule CM8.6):

**Rule P7.9.a (supply side — `fixed bench`).** `fixed bench` runs controlled power-of-two size sweeps per `(capability method, satisfaction, size class, target)` and records `steps`, `constructs`, `releases`, cycles, cache misses and branch misses. Where available it also records elapsed time and energy per call with units, measurement scope and matching observation windows (Rule CT8.2.a). It records these together with **machine facts** of the target (cache sizes, cache line size, page size, allocator granularity). A **size class** is the size of the receiver (`spec/cost.md` Rule CT5.1) rounded down to a power of two. `fixed bench` also checks open or `assumed` asymptotic cost props at doubling sizes and warns `W120` when observed growth contradicts the declared class (`spec/cost.md` Rule CT6.2).

**Rule P7.9.b (demand side — PGO and `fixed test`).** An instrumented application binary run on production or representative workloads (and optionally `fixed bench` or `fixed test` runs) records the region, request and usage counters of `spec/reports.md` Rule RP3.3.

**Rule P7.9.c (where the data goes).** Measurements go to the profile file of the target (`spec/compilation_model.md` Rule CM8.6), each record labelled with its source (`production`, `bench`, or `test`) and its target. A build (`fixed compile`, `fixed link`, `fixed ship`, `fixed release`) reads the profile file and never measures (`spec/reports.md` Rule RP5.3).

**Rule P7.9.d (priority of sources).** For the demand side the selector takes the first source that exists: a **production profile** (counters from an instrumented build run on real inputs), then **benchmark/test usage**, then the **static weights** of the summaries (`spec/compilation_model.md` Rule CM8.3). For the supply side a package may ship a **reference cost table** in its interface, measured by its author with `fixed bench` and labelled with the target; the application may **re-measure** on its own target, and its own measurement takes precedence. Continuous integration builds from the lock file and does not re-measure.

**Rule P7.9.e (known weaknesses).** The data is used only in the measurement lane (Rule P7.8.b) because of these:

- Measurements are noisy: cycles and cache misses vary between runs and with machine load. The lock file's hysteresis (`spec/type_system.md` Rule 6.5.5) keeps noise from flipping a choice.
- Benchmark and test inputs are not production inputs, so a production profile outranks them.
- Cross-compilation: a profile measured on one target says little about another. A profile carries its target label; a build whose target differs ignores it and uses static data (`spec/cost.md` Rule CT8.2).

## 8. The falsifier and the runners

Property-based testing stays compiler-owned (owner's decision of 2026-11-25): it is the **falsifier**, `fixed falsify`, a best-effort search for counterexamples, never a verifier. The compiler derives its generators and shrinkers (Rules P5.3, P8.1, P8.2), and programs compose and reuse generators to build their own (OQ-P2). It runs the open and `assumed` props of the package in the falsifier build (§4.1), with `suchThat` as a hint for generation (Rule P5.4.c).

- A counterexample fails `fixed falsify` with `E102` (class `11`), printed by Rule P8.4, for an `assumed` prop like any other (Rule P7.1, step 4; owner's decision of 2026-11-26); it also writes a `counterexample` record with its inputs to `props.lock`, which fails every compile of the same code (Rule P7.1.b; owner's decision of 2026-12-22; `fixed falsify` is not built).
- Without a counterexample the falsifier reports `no counterexample in N tries` with the seed of the run, and the prop keeps its state, open or `assumed`. Nothing of such a run enters `props.lock` or the interface, and no compiler decision takes it (Rules P7.1.b, P7.8.c).
- A cost prop with an exact bound is searched by counting the member's steps and constructions around a call at the sizes of the generated inputs (`spec/cost.md` Rule CT6.2); a bound written with `O(…)` is not searched.

### 8.1 Generator derivation (Rule P8.1)
For each binder type `Ti` in a `forall`, derive a generator:

| Type | Generator |
|---|---|
| `bool` | uniform random in `{true, false}` |
| `iNN`, `uNN` | uniform random over the type's range; or refinement-cap-narrowed range when applicable |
| `f32`, `f64` | a mix of small integers, special values (0.0, ±∞, NaN), and uniform random |
| `String` | random-length sequences of random chars; refinement-cap-narrowed length when applicable |
| `char` | uniform random Unicode code point (BMP biased) |
| `data T` | choose a variant with weighted probability (more recursive variants down-weighted at greater depths); recursively generate fields |
| Tuple | generate each component independently |
| `is C` | pick a satisfaction in the falsifier build's link unit whose type has a generator (Rule P5.3.b); defer to that |

Recursive `data` types use a depth-bounded generator (default depth 5; configurable).

### 8.2 Shrinking (Rule P8.2)

When a counterexample is found, the engine **shrinks** the input toward a minimal failing case:

- For numeric types: try smaller magnitude, then zero, then sign-flip.
- For strings: try shorter prefixes.
- For data: try variants in declaration order; recursively shrink each field.
- For tuples: shrink each component independently.

Shrinking continues until no smaller failing input is found (within a step budget). The reported counterexample is the shrunken minimum.

### 8.3 Iteration count and timeout (Rule P8.3)

Default iteration count: 100 non-discarded cases per prop. Default total time budget: 30 seconds per prop.

Both are configurable via:

- A flag of `fixed falsify` (`--prop-iterations=N`, `--prop-timeout=Ts`; `--seed=S` repeats a run, *(author's choice)*).
- A per-prop annotation (mechanism deferred — see OQ-P3).

If the time budget elapses before `N` non-discarded cases, the falsifier reports the cases it ran, `no counterexample in N′ tries`, and the prop stays open. (`W103`, which accepted a prop on fewer iterations, is retired with `tested`.)

**Rule P8.3.a (Recorded counterexamples first).** Before it generates any value, the falsifier runs each prop on the inputs its `counterexample` record in `props.lock` holds (Rule P7.1.b), whether or not the code has changed since (owner's decision of 2026-12-22). If the prop is still false there, the run fails with `E102` at once and the record takes the hash of the present code; the search for others is skipped. If it holds there, the record stays as it was, so that a later change that breaks the prop again on that input is found by the first case, and the search goes on. Inputs that no longer fit the prop's binders are dropped with their record *(author's choice)*. The recorded case is not counted in Rule P8.3's iterations.

### 8.4 Counterexample reporting (Rule P8.4)

When the static prover or the falsifier finds a counterexample, the error message includes:

- The prop name and source location.
- The counterexample input, shrunk by the falsifier (Rule P8.2) — concrete values for every binder, and for a polymorphic binder the satisfaction it ran under. The failure report is not a string literal: the falsifier prints it with the diagnostic printer, values as represented by `spec/diagnostics.md` Rule DG3.4, so a value whose type is an unbounded parameter needs no `Show`, and a choice-point value shows its chosen type.
- From the falsifier, a copy-pasteable snippet that the user can place in a test file to reproduce the failure deterministically, and the seed of the run.
- A suggestion to either fix the prop or fix the implementation that violated it.

The format of this error message follows the project-wide "Agent-Friendly CLI and Compiler Output" guidelines from `docs/plans/implementation-plan.md` — structured (parseable as JSON via `--format json`), with explicit error codes.

### 8.5 Enumeration (Rule P8.5, moved)

Moved to Rule P7.3: finite enumeration is part of the static prover, so its proof reaches the facts lane of the package's own compile, not only that of importers.

### 8.6 Integration testing (`fixed test`) and benchmarking (`fixed bench`)

- **`fixed test`** runs ordinary effectful test functions, such as integration tests, which a pure `prop` body cannot express (Rule P4.2), and collects execution coverage (`spec/reports.md` §3).
- **`fixed bench`** executes controlled size-sweep benchmarks to populate supply-side measurements in the profile file (Rule P7.9.a) and check open/assumed asymptotic cost bounds (`W120`).

## 9. Props in the facts lane

A prop with status `proved` or `assumed` (Rule P7.7) is in the **facts lane** (Rule P7.8) and becomes a **compiler assumption**, within the limits of Rule P7.8.c. This unlocks optimisations:

### 9.1 Examples (informational)

| Prop | Optimisation enabled |
|---|---|
| `prop sorted: ...` on a `Sequencing` | `find(x)` lowers to binary search rather than linear scan. |
| A law that `head()` always selects the present branch of its optional fold | The absent branch can be elided at a known satisfaction. The public return type stays `is Optional of Part`. |
| `prop inRange: lo <= value <= hi` (Bounded) | Bounds checks at use sites are elided; arithmetic whose result the invariant keeps in range does not perform `Overflow` and compiles unchecked (`spec/effects.md` Rule E3.6.d). |
| `prop positive: Self > 0` | `0 - n` becomes guaranteed-non-negative; `if n > 0` branches compile to unconditional. |

The mechanism: each prop in the facts lane annotates the symbol's denotation (per `docs/references/scala3-compiler-reference.md` §4.4) with a *fact* the optimiser may consult. A missing fact is simply a missed optimisation.

Every optimisation in the table changes what the program does when the prop is false: binary search over an unsorted sequence returns a wrong answer, and an elided bounds check reads out of range. They are therefore facts-lane decisions, available for `proved` and `assumed` props only. An open prop produces no fact, whatever the falsifier found.

The capability props in the table have a status per satisfaction (Rule P7.7.a). By Rule P7.8.c the fact they give is used only where the satisfaction of the value is known at the decision: in code at a concrete type, in a clone for a known type, or in a clone built at link with the status that the chosen satisfaction's package recorded. In baseline code over a type parameter or a choice point the optimisation is not made. *(Author's ruling, minor 7 of the consistency review.)*

### 9.2 `unreachable` discharge (Rule P9.2)

A prop in the facts lane may discharge `unreachable` calls. If the prop excludes the value-domain that would reach `unreachable`, the optimiser can elide the unreachable branch entirely:

```fixed
fn median(collection: C is SortedNonEmpty of (N is Ord, I is DenseIndex)) -> N with Arithmetic =
    let mid = collection.size() / 2
    collection.get(mid).fold((v) -> v, () -> unreachable)
```

For ordinary integer positions this returns the upper median for an even number of elements. Discharge requires three facts.

1. `NonEmpty.nonEmpty` gives `n = collection.size() > 0`.
2. For the chosen index type, division must give `0 <= n / 2 < n`. This holds for positive built-in integers. `DenseIndex` alone supplies no division law for user-defined arithmetic. The generic function retains `Arithmetic` and the optimiser needs evidence for the inequality.
3. `DenseIndexed.validIndex` (Rule S4.16) guarantees a present lookup at that position. The optimiser must also establish that the actual optional fold selects the present branch there. `SortedIndexed.sorted` justifies the order statistic and plays no role in excluding the absent branch.

For example, a sparse map with one key, 35, has size 1 and can return `none` at 0. Neither `Sized + Indexed` nor a positive size establishes density. Likewise, a claim about `size` alone says nothing about `head` or which branch a sequence fold takes.

Rule P7.8.c permits discharge only at a concrete type or in a clone with the relevant satisfaction known. Each property used must be `proved` or explicitly `assumed` there. Open properties supply no facts. A false assumption can invalidate this optimisation (Rule P7.8.a). The generic baseline keeps the branch.

**As built.** The compiler typechecks this example and records the density obligation. The prover cannot yet translate the callbacks in the lookup law or connect that law to this fold. The fallback stays, including in specialised code.

## 10. Inheritance through `extends`

When `cap A extends B`, every prop of `B` becomes an obligation on every satisfaction of `A` in addition to `A`'s own props. The full obligation set is the union of all transitively inherited props.

### 10.1 Simple inheritance (Rule P10.1)

```fixed
cap NonEmpty of (A, I is DenseIndex) extends Sized of (A, I):
    prop nonEmpty: forall (c: Self) -> c.size() > 0

cap SortedIndexed of (A is Ord, I is DenseIndex) extends Indexed of (I, A):
    prop sorted: forall (c: Self, i: I, j: I) ->
        i < j implies c.get(i).fold((x) -> c.get(j).fold((y) -> x <= y, () -> true), () -> true)

cap SortedNonEmpty of (A is Ord, I is DenseIndex) extends SortedIndexed of (A, I) + NonEmpty of (A, I) + DenseIndexed of (A, I)
```

A satisfaction of `SortedNonEmpty` inherits `SortedIndexed.sorted`, `NonEmpty.nonEmpty` and `DenseIndexed.validIndex`. The two paths to `Indexed of (I, A)` refer to the same `get` member, and the two paths to `Sized of (A, I)` share `size`.

### 10.2 Props never conflict (Rule P10.2)

A prop is identified by the capability (or data type, satisfaction or refinement-cap body) that declares it and its name, as a member is (`spec/type_system.md` Rule 6.2.a). Two parents that declare a prop of one name declare two props, and a sum means every prop of every summand: each is an obligation on every satisfaction and a premise wherever the sum bounds `Self` (Rule P7.2). Diagnostics and the records of `props.lock` name a prop by its home and its name, `Sorted.ordered`, so two props of one name in two capabilities of one file have two records (owner's decision of 2026-11-26, item 8). A satisfaction's props are named by the type and the capability, `Tree.Sorted.ordered`; where one type satisfies one capability at two instantiations (`spec/type_system.md` Rule 6.2.d), by the arguments too, written without spaces, `Both.Holder[u8].p` *(author's choice)*. Two props of one qualified name are `T003`, as before. A prop follows the member it calls, not the name a block gives it (`spec/type_system.md` Rule 6.2.f).

(`E104`, the error a diamond of two same-named props used to be, is retired with the rule that required a redeclaration; its number is never reused.)

### 10.3 Retired (Rule P10.3)

Rule P10.3, which required a child's prop with the name of a parent's to imply the parent's, is retired (owner's decision of 2026-11-30, item 2). Such a prop is a prop of its own (Rule P10.2): `StrictlyEq.eqReflexive` beside `Eq.eqReflexive`, each an obligation on every satisfaction and a premise. No check relates the two: the parent's prop holds for every satisfaction anyway. `E105`, the error of that check, is retired with it; the rule number and the code are never reused.

## 11. Worked examples

### 11.1 `examples/11_properties.fixed` — `Stack` invariants

```fixed
cap Stack extends Sequencing + Sized:
    fn push(value: Part) -> Self
    fn pop -> Self

    prop pushIncrements: forall (s: Self, x: Part) ->
        s.size < 18446744073709551615 implies s.push(x).size == s.size + 1

    prop popDecrements: forall (s: Self) suchThat s.size > 0 ->
        s.pop().size == s.size - 1

    prop pushPopIdentity: forall (s: Self, x: Part) ->
        s.push(x).pop == s
```

Verification walk:

- `pushIncrements` — static prover: with `s` and `x` quantified, `s.push(x)` is a function call whose body is opaque to the prover (Rule P7.2). It stays open at the package compile. `fixed falsify` searches it: pick a `Self` from a satisfying type's generator (e.g., a `List` or `Vec` that provides `push`); pick a `Part`; check the equality.
- `popDecrements` — the prover reads `suchThat s.size > 0` as `s.size > 0 implies …` (Rule P5.4.b). The falsifier generates only non-empty stacks: empty ones are discarded and never counted toward the iterations. Compare to an `implies` formulation, where every generated stack would count but only non-empty ones would actually exercise the property.
- `pushPopIdentity` — the strongest invariant. It stays open unless proved explicitly (OQ-P4) or written `assume prop`; a falsifier run without a counterexample leaves it open. The peephole `s.push(x).pop()` ⇒ `s` (eliminating the round-trip) is a facts-lane decision (Rule P7.8.a), so it is never applied while the prop is open.

### 11.2 `Bounded` data type

```fixed
data Bounded of (N is Numeric + Ord, lo: N = 16, hi: N = 24):
    Bounded(value: N)
    prop inRange: forall (b: Self) -> b.lo <= b.value && b.value <= b.hi
```

Verification walk: each `Bounded.Bounded(v)` constructor call site triggers a verification check that `lo <= v <= hi` for the type's `lo` and `hi`. Per Rule Q5.3, `lo` and `hi` are quantity-0 of-params, so they are statically known at every constructor site. The static prover handles this in the package compile: a single SMT query suffices. No PBT needed.

When verification succeeds, the runtime constructor is a plain assignment with no bounds check.

### 11.3 `fn -> cap` refinement caps

```fixed
fn between(min: N is Ord, max: N) -> cap of N =
    prop inRange: min <= Self && Self <= max

fn parsePort(s: String) -> N is PortRange(1024, 49151) with Fail of String =
    let n = parseU16(s)
    if n < 1024: Fail.fail("port too low")
    else if n > 49151: Fail.fail("port too high")
    else: n
```

`PortRange(1024, 49151)` expands (per parameterised type aliases) to a refinement cap with `prop inRange: 1024 <= Self && Self <= 49151`. The body's branches handle the violating cases by `Fail.fail` (which has type `!` and so satisfies any return type per §5.6 of type_system.md). The remaining `else: n` branch is verified statically: `n >= 1024 && n <= 49151` follows from the negated branch conditions.

## 12. Open questions

**Open (no decision yet):**

- **OQ-P1 — Static prover choice.** Settled by the owner (fourth round of P6): an existing Scala library, not a prover of our own and not an external solver process. The candidate is Princess (`io.github.uuverifiers`, BSD-3-Clause), a prover for linear integer arithmetic with uninterpreted functions, arrays, bit-vectors and algebraic data types, written in Scala and run inside the compiler's JVM. A probe on 2026-11-22 (Scala 3.10.1, the Scala 2.13 artifact of version 2025-06-25 through `CrossVersion.for3Use2_13`) proved `0 <= x <= 150 ⊢ x + 100 <= 255`, refuted `x + 106 <= 255` with the counterexample `x = 150`, and proved a divisor `>= 1` non-zero, in 0.27 s with start-up. Still open: no Scala 3 artifact is published; the jar adds 5.8 MB; and the budget counts steps, which the library allows on its lower interface (Rule P7.1.a). State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 29.
- **OQ-P2 — Composed generators.** The falsifier needs a generator for every `forall` binder type (Rule P5.3). The compiler derives them (Rule P8.1), and the owner decided on 2026-11-25 that programs create their own by composing and reusing generators (a generator for "valid email strings" from those of `String` and `char`). The surface is not specified: a `gen` declaration parallel to `satisfies`, or generators as ordinary values of a prelude capability.
- **OQ-P3 — Per-prop verification annotations.** §8.3 mentions "per-prop annotation" for iteration count and timeout. Concrete syntax not yet specified; candidates include attribute-style markers (`@iterations(1000)`) or a structured `prop` modifier (`prop ... limits { iterations: 1000 }`). Defer until iterations matter in practice.
- **OQ-P4 — User-supplied static proofs.** When the prover leaves a prop open, the user or an agent may supply an explicit quantity-0 proof term. Proposed design in `docs/decisions/P7-stratified-verification.md`.
- **OQ-P5 — `result` in non-postcondition contexts.** Moot in v0.2.1 — fn-body postconditions themselves are deferred (§3.3). When postconditions are re-enabled, the question of `result` in `cap`-method postconditions resurfaces and OQ-P5 will be revisited.
- **OQ-P7 — Generators for types whose constructors are not public.** Rule P8.1 derives a generator for a `data` type from its fields. An importer sees the variants of a `pub data` type (`spec/compilation_model.md` Rule CM6.7). Declarations are private by default (P6, D13), and a private `data` type crosses a package edge only as a choice-point value of a public capability; its package must export a generator for it, or an importer's falsifier cannot search props over it.
- **OQ-P8 — Explicit and implicit `assumed` (closed).** `assumed` arises only from `assume` in the source. A prop that no verifier decided (an asymptotic cost bound the checker could not decide, a prop the falsifier searched in vain) is open and steers nothing (Rules P7.1, P7.7). The word `assume` is provisional (`spec/syntax_grammar.ebnf`, `PropDecl`).
- **OQ-P9 — Facts on capability props in baseline code.** Rule P7.8.c forbids, in baseline code, a facts-lane decision resting on a capability's prop whose satisfaction is unknown there, but for a capability that is not `pub` (Rule P3.1.a). The alternative is to record the props such decisions rest on in the summaries (`spec/compilation_model.md` Rule CM8.3) and have the link step make a satisfaction whose status for one of them is open not viable at that choice point; for a named type parameter the caller would check its type argument. It would keep the optimisations in baseline code at the price of a link-time and call-site check.
- **OQ-P10 — The falsifier and overflow (closed 2026-11-27).** Arithmetic in a prop has its operand type's meaning, and every operation of a prop that compiles is shown in range (Rule P4.2), so the falsifier's machine evaluation of a prop body neither overflows nor divides by zero, and agrees with the prover's reading.
- ~~**OQ-P11 — Effects of the functions in a prop.**~~ Decided (owner, 2026-12-29): the rules stay.
  - Every call in a prop is shown to return. One that may perform `Overflow`, `DivideByZero` or `OutOfBounds` is an error, unless a premise shows that it does not. The alternatives were a prop that holds "if each call returns", and one over ideal values, where `+` has no limit. No compiler flag changes what a prop means.
  - `Diverge` stays out. The body of a function is an equation for the prover, and that of one that does not end, `bad(n) == bad(n).wrappingAdd(1)`, proves everything.
  - `forall` binds functions without effects. One with effects may be bound when another prop shows that the effects do not happen. **Open:** how a prop states that of a function.
  - What asked the question, `a.map(f).size == a.size`, is `proved`: `size` performs nothing (`spec/stdlib.md` Rule S4.14.a).
- **OQ-P6 — Temporal / safety properties.** Properties about traces of operations (e.g., "every `acquire` is eventually followed by `release`") are out of scope for v0.4.3. Linear effects (`spec/effects.md` §3.5) guarantee control flow per invocation and impose no resource lifecycle obligation. Revisit when language matures.

## 13. Cross-references

| Document | Relationship |
|---|---|
| [`spec/syntax_grammar.ebnf`](syntax_grammar.ebnf) | `PropDecl`, `PropExpr`, `ForallExpr`, `ImpliesExpr` syntax |
| [`spec/type_system.md`](type_system.md) | §5.3 (`Part`), §5.4 (`Self`), §6.4 (Marker class — refinement caps), §7.4.a (auto-derived `fold`); Rule 8.4 (satisfactions and `using`) behind Rules P5.3.b and P7.7.a; Rule 6.5.5 (the lock file's hysteresis) behind Rule P7.9.e; OQ7 deferred per §3.3 |
| [`spec/quantities.md`](quantities.md) | Rule Q5.5 (prop bodies at quantity 0), Q5.9 / Q5.10 (semiring usage); fork sites (Rule Q5.13.a) are facts-lane decisions (Rule P7.8.a) |
| [`spec/cost.md`](cost.md) | Cost props (Rule P3.5): the contract language, inference, the statuses an asymptotic bound can have, and their lane (Rule CT6.5); measured costs in selection (Rule CT8.2) |
| [`spec/compilation_model.md`](compilation_model.md) | Prop bodies in the interface tier (Rule CM7.2); the content hash (Rule CM7.1) behind Rule P7.4; Rule CM5.2 behind Rule P5.3.c; choice points and their binding at link (Rules CM8.1, CM8.4) behind Rule P7.4; summaries (Rule CM8.3); the profile file (Rule CM8.6) behind Rule P7.9; clones at link (Rule CM8.7) behind Rule P7.8.c |
| [`spec/reports.md`](reports.md) | Coverage statuses built on Rule P7.7; finite enumeration (Rule P7.3) uses the cardinality count; counters (Rule RP3.3) are the demand side of Rule P7.9; the lock file and the profile file (Rule RP5.3); the link report (Rule RP5.4) |
| [`spec/diagnostics.md`](diagnostics.md) | The failure report of a prop is a diagnostic sink (Rule DG3.2) and prints by Rule DG3.4; the prover ignores diagnostics (Rule DG3.3) |
| [`spec/effects.md`](effects.md) | Effects forbidden in props (§4.2 here); linear resumption (§3.5 there) is independent of OQ-P6 |
| [`spec/pattern_matching.md`](pattern_matching.md) | Rule M6.2 (refinement-aided exhaustiveness) shares prop-evidence machinery |
| [`spec/memory_management.md`](memory_management.md) | Props in the facts lane (Rule P7.8) inform reuse decisions and bounds-check elision |
| [`docs/decisions/P8-pbt-repositioning.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/decisions/P8-pbt-repositioning.md) | The repositioning of PBT as the owner amended it: `tested` retired, the falsifier `fixed falsify`, enumeration in the prover, the split commands |
| [`docs/decisions/P7-stratified-verification.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/decisions/P7-stratified-verification.md) | Proposed quantity-0 proofs (OQ-P4) |
| [`docs/references/scala3-compiler-reference.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/references/scala3-compiler-reference.md) | Phase-indexed denotations (§4.4) — verified props annotate symbols |
| [`docs/plans/implementation-plan.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md) | Phase 3 deliverable: `caps/PropVerifier.scala`; structured error reporting per the project-wide CLI guidelines |
