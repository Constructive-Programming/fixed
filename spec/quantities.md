# Fixed Quantities (QTT)

> Part of the [Fixed specification guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/specification.md) · [documentation guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/README.md).

**Status:** Draft v0.6.56
**Specifies:** quantity and demand inference for Fixed v0.4.4 source.
**Last revised:** 2027-01-01

**Changes from v0.6.55.** The loops of streams are fork sites (owner's decisions of 2027-01-01, `docs/plans/streams.md`). Rule Q5.13.a, site 3: a fused stream is cut where its elements have positions. Rule Q5.13.a.1: a function with `Diverge` in its row may run in a lane where its code shows that it ends. New Rule Q5.13.e.3: `par` before a `fold` asks for lanes for its rounds. It was `P020`, or made lanes of the arguments.

**Changes from v0.6.54.** New Rule Q7.6.e: a value that only a bound names is an owner where the data type that stands for it is. Before, `let a = Optional.some(h)` and a field `it: is Optional of A` never released `h`, and two uses of `a` released it twice. Rule Q7.6.c, item 1: a default body that drops a value of type `Self`, one that it takes (`consume`) or makes, takes no resource (`E072`). Before, the value was not released. The same holds of a static member, called on a type.

**Changes from v0.6.53.** Rules Q7.6 and Q7.6.c, item 1: `self` in a default body of a capability, and every other value of type `Self` there, is followed as a value of a type parameter is. Before, a default body could return `self`, or a closure that reads it, for a resource too. Item 1: a member called on a value of a type parameter is checked where the type is given, also for the members of the prelude and of other packages (`E072`). Before, `xs.tail()` in a generic function gave a part of a `List of H` a second owner, and it was released twice.

**Changes from v0.6.52.** Rule Q7.6 (owner's decision of 2027-01-01, `docs/decisions/P15-reading-an-owner.md` §5): a closure names the values of a type parameter that it reads, too. New: a generic function that gives such a closure to an operation that resumes, puts it in a field whose function type has no row variable, or returns one that reads the parameter of a lambda, takes no resource there.

**Changes from v0.6.51.** Rule Q7.6 (owner's decision of 2027-01-01, `docs/decisions/P15-reading-an-owner.md`): the row of a closure names the owners that it reads, so each way out of the scope is one rule on types. New: a closure given to an operation that resumes, whose handler keeps it, is refused (`E085`), and so is one in a field whose function type has no row variable, also where it stays in the function.

**Changes from v0.6.50.** Rule Q7.6: a function that cleans a value of a type that no bound names is `E080`. Before, as built, it was `B002`, and in a nested function or with `--no-specialise` the value was not released. A nested generic function that drops a value of its own type parameter releases it.

**Changes from v0.6.49.** Rule Q5.13.a.1: `Rounding` may stand in a lane row, and asks nothing of the lane (`spec/effects.md` Rule E3.6.k).

**Changes from v0.6.48.** Rule Q7.6: a closure that reads an owner is not used after the owner moved or was released (`E072`), and no abort takes it out of the owner's scope (`E085`). Before, as built, both were accepted and read a released resource.

**Changes from v0.6.47.** Rule Q7.6: a closure that reads an owner made in the function may not leave the owner's scope either, whatever value keeps it (`E085`). Before, as built, only a lambda written as the result of the function was refused, and only where it read a parameter; any other read the resource after its release.

**Changes from v0.6.46.** Rule Q5.10.a: a `prop` in a block is a statement and drops no value. Before, as built, it was `W070`.

**Changes from v0.6.45.** Rule Q5.13.a, site 3: a loop that keeps the first of the highest values by a key, or of the lowest, is cut into runs too, also where the value so far is an element that the loop only borrows, such as the longest string of an array. The last of the highest stays in order.

**Changes from v0.6.44.** Rules Q5.13.a (site 3) and Q5.13.e.1, item 4 (owner's decisions of 2026-12-30): a step or a lane may read a counted part of a value it shares through any function that lends it, and a lane may give such a part back (`spec/memory_management.md` Rule PR8.5). So a sum over an array of strings forks.

**Changes from v0.6.43.** Rule Q5.13.a says where the compiler keeps what the proof of a side needs: in the code, before the operation (owner's decision of 2026-12-30). No rule changes. As built, a few functions get more sides.

**Changes from v0.6.42.** Rule Q5.13.a: an `if` or a `match` between two calls that `f` makes of itself is a side too where it calls a function, or builds a value and may fail, if it depends on no result. Before, as built, it kept them in order: `Node(f(l), if v > 3: g(v) else: 0, f(r))` was built on one thread. What a side relies on is now taken from the proofs of its checks, and not from the values it reads. Before, as built, a lane could read outside an array: by a step that can fail, after a test whose other branch calls a function of type `!`, in a `handle`, in a function whose code takes the place of its call, where a second read of an element lost its test to a first one that a result had proved, and in a run of a counted loop where an earlier round had tested the index.

**Changes from v0.6.41.** Rule Q5.13.a, site 3 (owner's decisions of 2026-12-29): built for counted loops, those over an array included. The operation is any that is known to be associative with an identity, `combine` of a `Monoid` included. The step may fail, and so may a checked unsigned `+`: new Rule Q5.13.c.1. Before, site 3 asked for empty rows and was not built. OQ-Q6 is decided but for a signed checked `+`, which stays in order.

**Changes from v0.6.40.** Rule Q5.13.d: the memory report names what keeps the calls that a function makes of itself in order. It said nothing of them before. Rule Q5.13.a: a side does not wait for the checks of arithmetic on an earlier result, so `sum(l) + v + sum(r)` runs in lanes. Before, as built, only `wrappingAdd` and the like did. An `if` or a `match` that only computes, or fails, is a step between two sides as arithmetic is. Before, as built, it kept them in order: `Node(f(l), if v > 3: v else: 0, f(r))` was built on one thread.

**Changes from v0.6.39.** Rule Q5.13.a: a call of another function between two calls that `f` makes of itself is a side as they are, or belongs to the side that needs its result. Before, as built, it kept them in order: a tree whose node computes its value between its two children, by an `unfold`, a `map` or a recursion, was built on one thread. Rule Q5.13.d says when the `map` of a tree rewrites the tree instead of forking.

**Changes from v0.6.38.** Rule Q7.6.c, item 4 (owner's decision of 2026-12-29): a member takes `Cleanup of T` for each type parameter of its own. Before, a body that had to clean such a value was `E080`, and a result that waited in the body of a member, or in a `map` that the compiler made, was lost at an abort. New Rule Q7.6.c.1: what the members of the prelude, and those that the compiler makes, need and refuse. Before, `xs.tail()` or `m.orElse(d)` on a value that holds a resource released it twice, and so did a `fold` that started from one. Rule Q5.13.e.1, item 5: a lane with a result that a later lane's abort would have to release is `E113`; before, it was lost.

**Changes from v0.6.37.** New Rule Q7.6.0: a finished operand is an owner while it waits for the ones after it. Before, only a named owner was. So a release could run without its effect in the row, or not at all in code shared between types, and a `multishot` operation could release a value twice. Rule Q7.6.d, "Row-variable contracts": the contract names the type parameter of the value that is held, and a plain type there is accepted.

**Changes from v0.6.36.** Rule Q5.13.e: where the compiler makes the members of `Parallel` for a type (`spec/type_system.md` Rule 7.4.m), an error of their lanes stands at the program's call as well.

**Changes from v0.6.35.** Rule Q5.13.e: the members of `Parallel` are built, and their errors stand at the program's call. New Rule Q5.13.e.2: `par` before a `tabulate` asks for lanes for its steps. It was `P020`, or made lanes of the arguments.

**Changes from v0.6.34.** Rule Q4.1.a: a part without references is at most `read`. Rule Q7.6.b: a type parameter whose values a function keeps in an array takes no resource (`E085`), also through calls and across packages; the same now holds through calls for a payload that a generic helper projects.

**Changes from v0.6.33.** Rules Q5.11, Q5.11.a, Q7.1, Q7.4 and Q7.6: three resumption contracts. `resume` has quantity 1 for `affine` (the default) and `linear` operations, and ω for `multishot` operations, which allow repeated and escaping captures. New Rule Q7.6.d: an owned `Resource of E` or `AffineResource` cannot remain live across a multishot operation, a call whose instantiated row contains an effect with a multishot operation, or a row-variable callback instantiated with one (`E072`; `nonMultishotRowVars` in summaries and package interfaces); calling a linear or affine operation of a mixed effect does not trigger it. Closes OQ-Q1.

**Changes from v0.6.32.** Rule Q7.6.c (new; owner's decision of 2026-12-28): the body of every member of a capability has the obligations of a function's. What a call of a member borrows and takes, the place of `consume` in a capability, and the members that hand the parts of their receiver to a function. A resource that such a body acquired was not released before, and nothing reported it.

**Changes from v0.6.31.** Rule Q4.1.b(1): a call's result is judged by what the call gives, so a function that hands back an argument hands back its ownership. Rule Q7.2 covers a write to an array. Rule Q9.3.a: a `Heap` argument requests an exclusive version too, as the compiler has always built it; the rule was provisional and its reason did not hold (`spec/memory_management.md` Rule PR6.3.a).

**Changes from v0.6.30.** Rule Q5.13.e: `parFold` is now `parFoldMap` (owner's decision of 2026-12-27).

**Changes from v0.6.29.** Rule Q5.13.a.1 (owner's decision of 2026-12-27, `docs/decisions/P12-effect-rows.md`): the row of a function type says what a call performs, also for a parameter written without `with`, so a fork site tests no bit of a closure.

**Changes from v0.6.28.** Rule Q5.13, site 2, and §10.1 follow the `unfold` of `spec/type_system.md` Rule 7.4.b. No rule changes.

**Changes from v0.6.27.** Rule Q5.13.e.1(4): a lane of a `par` may pass a counted value made outside it on whole into its result (`spec/memory_management.md` Rule MM17.1.a). Programs that were `E113` for it compile.

**Changes from v0.6.26.** Rule Q5.13.e.1(4): a lane may give a value it shares also to a function that takes it apart to build another; it calls the copy that borrows it (`spec/memory_management.md` Rule PR8.2.a).

**Changes from v0.6.25.** Rule Q5.13.a: a call of a fork depends on each earlier result that its source reads, also where its value does not show it, as built; so a lane does not run without a check that only an earlier side justifies.

**Changes from v0.6.24.** Rule Q5.13.e.1(4): a lane that calls a closure is judged by the closures that can reach the call, not by all of its kinds, and `E113` names the one it refuses.

**Changes from v0.6.23.** Rules Q4.1.e and Q5.7: no closure holds a code pointer; a package chooses between two entries of a closure, and the link writes the call (`spec/compilation_model.md` Rule CM8.8.a).

**Changes from v0.6.22.** Rules Q4.1.e, Q5.7 and Q5.13.e.1: in a program, whose closures are all known, a call of a closure is a call of a function that branches between them (`spec/memory_management.md` Rule PR5.6.a), so its demands are inferred, and a lane of a `par` may call a closure.

**Changes from v0.6.21.** Rule Q5.13.e.1: a lane may use `concat`, `==`, `<` and the other operations of the runtime on a string made outside it, as they borrow their operands (`spec/memory_management.md` Rule PR8.2.b).

**Changes from v0.6.20.** Rule Q5.13.e.1: `par` is built. The rule names its errors, `P020` and `E113`, and says when its lanes run on other threads and what this version refuses.

**Changes from v0.6.19.** Rule Q5.13.e (owner's decision of 2026-12-26): `par` before a call computes its arguments in lanes. It replaces the function `both`, which had two sides only. Not built.

**Changes from v0.6.18.** Rule Q5.13.d: a function that builds its result in its caller's area forks as well, so site 2 is built. The runtime compares the times of short calls with and without other threads.

**Changes from v0.6.17.** Rule Q5.13.d: calls in baseline code fork too. What only a witness tells, whether a lane would change a count and whether a result is a reference, is read from the witness before the fork (Rule Q5.13.b, item 6).

**Changes from v0.6.16.** Rule Q5.13: independent calls are built on the CPU: site 1, site 2 in part, and the program's own functions that call themselves two times or more. Q5.13.a says when such calls are independent; Q5.13.d says what the compiler and the runtime do.

**Changes from v0.6.15.** Rule Q5.13: site 4, the `tabulate` of the built-in array, is built on the CPU, with `--no-parallel`; the sites are found by the shape of the code (Q5.13.a, owner's decision of 2026-12-25), which adds the map of a tree and the program's own functions of that shape to sites 1 and 2; Q5.13.d says what the compiler does in this version.

**Changes from v0.6.14.** Rule Q5.13 (owner's decisions of 2026-12-25; `docs/plans/parallel-lanes.md`; nothing of it is built): `tabulate` of the built-in array is a fork site; a lane may abort, and the lowest abort is the result (Q5.13.a.1, Q5.13.c); lanes only borrow what they share, a folded value included, so in-place reuse inside a lane is for the lane's own cells (Q5.13.b, item 4, which let two lanes own one cell); forking is on by default and `--no-parallel` turns it off (Q5.13.d); a program may ask for lanes with `Parallel` and `both`, and `Concurrent` never enters a lane (Q5.13.e). OQ-Q6: `Integral` carries the props; what is open is `op` with an abort.

**Changes from v0.6.13.** Rule Q4.1.b: a call's result is exclusively owned only where the compiler sees that the callee gives its caller the one reference. The rule said so of every call; the compiler followed it for functions of other packages, whose result may be a part of an argument, and some programs printed wrong results.

**Changes from v0.6.12.** Rule Q9.3 names the copy that a call takes for a value its caller keeps (`spec/memory_management.md` Rule PR8.2.a).

**Changes from v0.6.11.** Rule Q5.10.a (owner's decision of 2026-12-22): a value that a block drops is `W070`.

**Changes from v0.6.10.** Rule Q7.6.b assigns suppressed payloads to the receiving clause’s cleanup scope and permits borrowed inspection.

**Changes from v0.6.9.** Rule Q7.6.a (item 52): an abortive operation takes its payload, and the clause that catches it owns it: cleaned where the clause ends unless moved, moved once (`E072`), its release effects declared around the clause (`E080`).

**Changes from v0.6.8.** Rule Q9.3, **Copying**: a `fip fn` has no shared entry that copies (the owner's ruling on question 70-1, item 71); a call that cannot give it a shared argument exclusively is refused.

**Changes from v0.6.7.** Applies decision P8 (`docs/decisions/P8-pbt-repositioning.md`) as the owner amended it on 2026-11-25: the status `tested` is retired, the test build becomes the falsifier build of `fixed falsify`, and finite enumeration runs in the static prover at the package compile (§4, Rules Q5.5, Q5.13.a, Q5.13.d). Rule Q5.5: the typer reads a prop body as quantity 0 (no range goals, no effects).

## 1. Scope

This document specifies how the compiler assigns **QTT quantities** (0, 1, ω) to every binding in a Fixed program, and what each quantity means for code generation. Concretely:

- What the three quantities are (§3) and how they compose (§9).
- How quantity inference works as a compiler pass (§4).
- What rule applies at every syntactic position where a binding is introduced (§5).
- What follows from them at run time — erasure (§6), exclusivity (§7), shared values (§8).
- How default-bodied cap methods (Rule 6.1 in type_system.md) get their quantities (Rule Q5.12).

It does **not** specify:

- Placement (lifetime classes, regions), the Perceus RC algorithm, its dup/drop placement, and reuse analysis — see `spec/memory_management.md`. Demand inference on Core (§4.1) also computes the escape facts and lifetime classes that document needs (`spec/memory_management.md` §20); their rules live there.
- Effect-handler semantics in detail — see `spec/effects.md`. (Only `resume`'s quantity is specified here.)
- Property-verification mechanics — see `spec/properties.md`. (Only that `prop` bodies are excluded from the compiled artifact is specified here, Rule Q5.5.)
- The baseline version, witnesses, clones and the clone budget — see `spec/compilation_model.md`. Cost contracts — see `spec/cost.md`.
- Pattern-matching desugaring — see `spec/pattern_matching.md`.

## 2. Dependencies and theoretical basis

- `spec/syntax_grammar.ebnf` v0.4.10 — every syntactic form referenced.
- `spec/compilation_model.md` — the baseline version on which demands are inferred, and the clones Rule Q9.3 refers to.
- `spec/type_system.md` v0.4.1 — Rule 4.1 (typevar introduction), §5.9 (phantom inference), Rule 6.1 (default method bodies), §7.3.b (`of` value-params at the type level).
- Atkey, *"Syntax and Semantics of Quantitative Type Theory"*, LICS 2018. The mathematical model.
- Brady, *"Idris 2: Quantitative Type Theory in Practice"*, ECOOP 2021. A production implementation Fixed broadly follows for the inference shape.
- Reinking et al., *"Perceus: Garbage Free Reference Counting with Reuse"*, PLDI 2021. The RC interaction model that quantity ω feeds into.
- Barendsen and Smetsers, *"Uniqueness Typing for Functional Languages with Graph Rewriting Semantics"*, MSCS 1996 (Clean). Uniqueness as a property of the value, which `exclusive` demands are.
- Marshall, Vollmer and Orchard, *"Linearity and Uniqueness: An Entente Cordiale"*, ESOP 2022. Why a binding used once (linearity) is not a value owned once (uniqueness); §4.1 keeps the two apart.
- Ullrich and de Moura, *"Counting Immutable Beans"*, IFL 2019 (Lean 4). Inferred borrowed parameters; the `read` demand.
- Lorenzen, Leijen and Swierstra, *"FP²: Fully in-Place Functional Programming"*, ICFP 2023. The `fip` contract.

## 3. The quantity semiring

Three quantities form a commutative **semiring** over `{0, 1, ω}`:

| Symbol | Name | Runtime meaning |
|---|---|---|
| **0** | Erased | Generates no runtime code; exists only at the type level. |
| **1** | Linear | Used exactly once. This counts occurrences only: in-place reuse and the absence of RC depend on exclusive ownership (§4.1, Rule Q4.1.d), not on quantity 1. |
| **ω** | Unrestricted | Freely shared; reference-counted only if its lifetime class is `Heap` or `Region` (`spec/memory_management.md` §3.2). |

### 3.1 Addition (combining usages)

`+` combines usages across positions where a binding is observed (e.g., across both branches of a sequenced expression):

| `+` | 0 | 1 | ω |
|---|---|---|---|
| **0** | 0 | 1 | ω |
| **1** | 1 | ω | ω |
| **ω** | ω | ω | ω |

Identity: `0`. Monotonic in the lattice `0 < 1 < ω`.

### 3.2 Multiplication (scaling usages)

`·` scales a binding's quantity by a multiplicity context (e.g., a parameter is consumed by a function whose body uses it `q` times):

| `·` | 0 | 1 | ω |
|---|---|---|---|
| **0** | 0 | 0 | 0 |
| **1** | 0 | 1 | ω |
| **ω** | 0 | ω | ω |

Identity: `1`. `0` is annihilator.

### 3.3 Join (combining usages across exclusive branches)

`⊔` (lub) combines usages from mutually exclusive branches (the branches of an `if` or the cases of a `match` — exactly one runs):

| `⊔` | 0 | 1 | ω |
|---|---|---|---|
| **0** | 0 | 1 | ω |
| **1** | 1 | 1 | ω |
| **ω** | ω | ω | ω |

`⊔` is the lattice-theoretic least upper bound on `0 < 1 < ω`. **Note:** `+` and `⊔` differ at `1+1 = ω` versus `1 ⊔ 1 = 1`. The first reflects "both observations happen"; the second reflects "exactly one observation happens, but we don't know which."

## 4. Inference architecture

Two analyses run, with different inputs:

- **Quantities** (§3, §5) count occurrences on the typed tree, after the typer. They give (as designed; built so far: the note after the table below) erasure, closure call counts (Rule Q5.7), the `resume` checks by resumption contract (Rule Q5.11), linear effects and the unused-binding warning, all with source positions. In a build that keeps diagnostics, a use in `inspect` or `trace` is an ordinary use: it counts for quantity, and its demand is `read`. A build that strips diagnostics removes them before this pass (`spec/diagnostics.md` Rule DG3.5).
- **Demands** (§4.1) are data flow over Core, the backend IR, after lowering. Core sees every allocation and every compiler-generated member (derived `fold`, `unfold`, `map`). Each function has one **baseline version** in Core, polymorphic in its type parameters (`spec/compilation_model.md` Rule CM3.1); demands are inferred on it, and inferred again on every clone the specialiser builds, where known types and ownership make them more precise (§9.3). Lowering carries source spans into Core, so demand diagnostics (`E110`) still point at source. Representation selection consumes demands and therefore also runs on Core (`spec/memory_management.md` §20.3).

Property verification is two compile-time passes, placed where their inputs exist (P8 as the owner amended it, amending P6 D6; `spec/memory_management.md` §20.3): the **static prover** on the typed tree, right after the typer and before quantity inference (with finite enumeration, `spec/properties.md` Rule P7.3); and the **cost checker** on Core, after demand inference. Property-based testing is the falsifier, `fixed falsify`, in a build of its own (Rule Q5.5); it gives no status. A decision that is wrong if a claim is false (reuse justified by a prop, a parallel fork site) is in the **facts lane** and takes only `proved` and `assumed` props (`spec/properties.md` Rule P7.8.a). Decisions among alternatives that are all correct (fork granularity, clone weights) are in the measurement lane (Rule P7.8.b).

The rest of this section describes the **quantity** analysis. Quantity inference runs on the typed tree and is a **Recheck-style phase** (see `docs/references/scala3-compiler-reference.md` §5.4). Demand inference is a pass over Core and is not. Quantity inference runs:

| Runs after | Provides input |
|---|---|
| Base typer | Typed AST |
| Capability closure (`spec/type_system.md` §6.2) | Bound sets |
| Static prover (`spec/properties.md` §7) | `proved` props, available to every later pass with the `assumed` props the source writes (fork site 3, Rule Q5.13.a) |

| Runs before | Consumes output |
|---|---|
| Lowering to Core | Erased bindings (quantity 0) excluded; closure call counts (Rule Q5.7) |
| Demand inference on Core (§4.1) | Occurrence counts; the demands, not the quantities, then drive representation selection, reuse and `dup` / `drop` placement (`spec/memory_management.md` §9) |

The quantity phase reports `W021`, `E072` and `E083` and records handler kinds for the memory report. Lowering reads the verification result for each clause to select direct-style calls (Rule PR9.2). Erasure, borrowing and reuse still follow demands (§4.1). See `docs/plans/phase-3.4-qtt.md` §3.1 and implementation-plan item 51.

The pass is **bidirectional**: the typer carries an *expected quantity* (a prototype) down the tree, and synthesises an *actual quantity* up. A binding's quantity is the actual quantity at the point of declaration. Mismatches between expected and actual yield typed errors per §6.1 and, for declared obligations, §7.1.

The pass is **whole-function**: it sees a function's body in its entirety to compute usage counts. Cross-function quantity propagation goes through the function signature: each parameter's inferred quantity is part of it. What a call site must hand over is the parameter's demand, not its quantity (Rule Q5.2).

### 4.1 Demands (Rule Q4.1)

A **demand** states what a function does with a value it receives, and so what its caller must hand over:

| Demand | The callee may | The caller passes |
|---|---|---|
| `0` | ignore the value | nothing; the value is erased (an effectful argument is still evaluated, Rule Q6.1.3) |
| `read` | read it during the call, never keep it | the value itself; no count change (borrowed, `spec/memory_management.md` §13) |
| `own` | keep it, once or several times | a counted reference, moved on the caller's last use |
| `exclusive` | overwrite it in place on some path | an exclusively owned value, or else it calls the shared version (§9.3) |

The demands are ordered `0 < read < own < exclusive`. Keeping a value twice needs nothing more from the caller than keeping it once, so "kept several times" is `own`; the extra reference is the callee's own `dup`.

**Rule Q4.1.a (per part).** A demand applies to a part of a value. A data parameter has one demand per field slot of its type, and a recursive field shares the demand of the slot it recurses to, so the description stays finite. `map` over a list demands `exclusive` on the list cells and `own` on the elements. A part without references is copied out, so whatever happens to the copy, the demand on the part is at most `read`: the elements of a list of numbers are `read`, and a number read out of a cell or an array does not keep that from being reused. `bump` (§9.3) demands `exclusive` on the first cell and `own` on its tail.

**Rule Q4.1.b (exclusive ownership).** A value is **exclusively owned** at a program point iff no other live reference to it can exist there. It is exclusively owned when it is:

1. a fresh constructor application or literal, or the result of a call whose callee, compiled with the caller, returns no value with another reference (a function of another package, a closure or a capability member may return a part of an argument or a value it also stores, so its result counts as shared). What the call gives counts: a function that returns an argument, or a part of it, returns it exclusively owned where the caller gave it so, whichever version of the function runs (Rule Q9.3);
2. a parameter received under an `exclusive` demand (the caller guaranteed it), on the parts that demand covers;
3. a field of an exclusively owned value that the enclosing `match` consumes, on the parts covered by (2) or (1);

and only until the first use that keeps it (`own`) while the binding stays live. After that it is shared.

**Rule Q4.1.c (demand of a parameter).** A parameter's demand is the greatest demand among its uses. A use counts as `exclusive` only where the parameter is still exclusively owned (Rule Q4.1.b): its last use on that path, with no earlier use that kept it. Otherwise the use counts as `own`.

**Rule Q4.1.d (relation to quantities).** Quantity 0 and demand `0` coincide. Otherwise the two are independent: a binding of quantity 1 may demand `read` (one comparison), and a binding of quantity ω may be passed to an `exclusive` parameter at its last use.

**Rule Q4.1.e (members without a body).** A capability method requirement has no body, so no demand can be inferred for it. A call through a capability table follows the convention derived from the requirement's signature (`spec/compilation_model.md` Rule CM4.6, which states it and gives its examples). A satisfier that must keep a `read` argument `dup`s it; one that ignores an `own` argument drops it. A program knows every closure, and a call of one has the demands inferred for the function that branches between them (`spec/memory_management.md` Rule PR5.6.a). In a package, a call through a closure whose identity is unknown passes every argument under `own` to its shared entry, and may use the exclusive entry only when the caller exclusively owns every argument in every part (`spec/memory_management.md` Rule PR5.6). A call of an effect operation goes through the single pointer of its evidence entry and passes every argument under `own` (`spec/effects.md` §7.1, Rule E7.7). A satisfying type's method keeps its own inferred demands for callers that know the type; the table entry adapts it to the convention. The reason for a convention read off the signature: it is the only thing a caller and every satisfier, possibly in different packages, both see.

Demands are inferred, never written. A program states something about ownership only through a contract: `fip` (§7.5), which requires `exclusive` on the parts a function reuses, and the cost props of `spec/cost.md`, whose `releases` term is defined on `exclusive` parts.

## 5. Quantity inference rules

Each rule names the syntactic position it governs and the quantity assigned. `Q5.X.Y` is the citation form.

### 5.1 Local bindings (Rule Q5.1)

A `let x = expr` binding's quantity is the sum (using `+` from §3.1) of its usages in the rest of the enclosing block.

```fixed
let x = compute()      // 1 use of x below
let y = x + 1          // x used once → contributes 1
y * 2                  // y used once → y has quantity 1
```

If `x` is used 0 times: quantity 0, with a "dead binding" warning unless the name begins with `_`. A `consume` parameter (Rule Q7.6) that the body never uses gets no warning: disposing of it is its purpose.

### 5.2 Function parameters (Rule Q5.2)

A function parameter's quantity is the sum of its usages in the body, taken under the body's quantity context.

```fixed
fn double(x: i64) -> i64 with Overflow = x + x   // x used twice → quantity ω
fn identity(x: i64) -> i64 = x            // x used once → quantity 1
fn constZero(x: i64) -> i64 = 0          // x used zero times → quantity 0 (warning unless _x)
```

The inferred quantity is part of the function's signature. What the caller must hand over is the parameter's demand (Rule Q4.1.c), not its quantity: `identity` demands `own` of `x`, and `double` demands `read` of a scalar `x`. For unboxed scalars only `0` and non-`0` produce different code.

### 5.3 `of` value-params (Rule Q5.3)

`of` value-params (e.g., `lo: N = 16` in `data Bounded of (N is Numeric, lo: N = 16, hi: N = 24)`) are **always quantity 0** by default — type-level, erased at runtime. Resolves §7.3.b deferral from `spec/type_system.md`.

The compiler materialises them as compile-time constants at access sites: `b.lo` in arithmetic context becomes the statically known constant for `b`'s type. No runtime field access; no runtime layout cost.

A future extension may allow user-declared quantity-ω `of` value-params for cases where the value must be runtime-materialised; not in v0.4.1.

### 5.4 Inferred-phantom type params (Rule Q5.4)

A type parameter inferred phantom per type_system.md §5.9 is **always quantity 0**. Erasure follows trivially: the typer has already verified the parameter does not appear in any field, method signature, inherited member, or prop expression, so there are no usages at non-type positions to count.

### 5.5 `prop` bodies (Rule Q5.5)

Prop bodies are **checked at quantity 0 and excluded from the compiled artifact** (the program binary). References to bindings inside a prop body do **not contribute to the binding's runtime quantity**. If a binding is used only inside prop bodies, it has quantity 0 and is erased.

The falsifier (`fixed falsify`, `spec/properties.md` §8) compiles prop bodies separately into a **falsifier build**, which runs the body on generated inputs. Inside that build, bindings have their normal quantities determined by all uses (including the prop body itself), under standard quantity arithmetic. The falsifier build is **not** part of the program binary, gives no status, and nothing of it enters the facts lane (`spec/properties.md` Rule P7.8.c).

Operationally: when computing a binding's runtime quantity in the compiled artifact, the typer ignores uses inside prop bodies. The typer reads a prop body as quantity 0: its integer operations decide no range goal and perform no effect (`spec/properties.md` Rule P4.2, `spec/effects.md` Rule E3.6.g), and a `forall` binder is never `W021`. The quantity analysis walks function bodies; it reads a `forall` and an `implies` as using nothing, and does not walk the props of a `cap` or a `data` *(as built)*.

### 5.6 Lambda parameters (Rule Q5.6)

Same as Rule Q5.2: a lambda parameter's quantity is the sum of its usages in the body. Lambda *captures* of outer-scope bindings count toward the outer binding's quantity according to Rule Q5.7 below.

```fixed
let inc = (x: i64) -> x + 1        // x is quantity 1 within inc's body
let byTwo = (x: i64) -> x + x     // x is quantity ω
```

### 5.7 Captures by closures (Rule Q5.7)

A closure captures a binding `y` from the enclosing scope. The closure's body uses `y` with some quantity `q`. The closure value itself is then used at the call site with some quantity `q'` (per Rule Q5.2). The total quantity contributed to `y` by the closure is `q · q'` (multiplication, §3.2).

```fixed
let y = compute()                  // quantity TBD
let g = (x) -> x + y               // closure body uses y once → q = 1
g(1) + g(2)                        // g used twice → q' = ω; so y contributes 1·ω = ω
```

Because closures may be called arbitrarily many times by their own callers (their `q'` is generally `ω`), captured bindings typically end up at quantity ω. A closure called exactly once preserves its captured bindings' quantities.

**Demands of captures.** A capture's demand is the closure body's demand on it. If the body demands `exclusive` but the closure may be called more than once (`q' = ω`), the capture is downgraded to `own`: a second call would find it already overwritten. A closure's code has **two entries**, one compiled for exclusive input and one for shared input; they coincide unless a parameter is `exclusive` (`spec/memory_management.md` Rule PR5.6). In a package, a call through an unknown closure picks the entry statically from what the caller holds, with no runtime test. In a program a call of a closure is a call of a function that branches between the closures (Rule PR5.6.a there); a capture that the body reuses is then taken out of the closure's cell, in place where the closure is held once, as a field of any cell is.

### 5.8 Pattern bindings (Rule Q5.8)

Each binding introduced by a pattern (`let (a, b) = expr`, `match x: List.Cons(h, t) => …`) gets its quantity inferred per Rule Q5.1 from its usages in the scope of the binding.

For match cases specifically: a binding's quantity within the case body follows Q5.1; the binding does not exist outside the case.

### 5.9 Branching: `if`, `match`, `handle` (Rule Q5.9)

For an expression with **mutually exclusive branches** — `if c: A else: B`, or `match e: pat1 => a1 | pat2 => a2 | …` (unguarded cases; Rule Q5.9.a for a guard that fails), or handler clauses in a `handle` — a free binding's contribution is the **join** (`⊔`, §3.3) over all branches, *not* the sum.

```fixed
fn f(x: i64, c: bool) -> i64 with Overflow =
    if c:
        x        // x used once in this branch
    else:
        x + x    // x used twice in this branch
// x's quantity contribution from the if = 1 ⊔ ω = ω
```

Rationale: at runtime exactly one branch executes, so the worst-case usage across branches is the safe over-approximation. Using `+` would over-count.

**Rule Q5.9.a (a false guard falls through).** A guarded `match` case is not exclusive with the cases after it. When its pattern matches but the guard is false, control runs the next case (Rule M5.6.c of `spec/pattern_matching.md`). Count the cases from the last to the first, writing `U` for what the cases after the current one use. The scrutinee is counted once. A miss runs `U` alone. A hit evaluates the guard and then, if the guard is true, the body; if it is false, the suffix. So a case `pat if g => b` contributes `g + (b ⊔ U)` on a hit, and the case and its suffix contribute `g + (b ⊔ U) ⊔ U`; an unguarded case contributes `b ⊔ U`, since its hit runs only the body. The guard is never counted on a miss.

```fixed
fn f(c: bool, x: i64) -> i64 with Overflow =
    match c:
        true if x > 0 => 0    // x used once, in the guard
        _ => x                // the false guard falls through to this case
// x's quantity = 1 + (0 ⊔ 1) = ω, not 1 ⊔ 0 ⊔ 1 = 1
```

The same fold counts the `resume` calls of Rule Q5.11 for an `affine` operation: a guard that resumes and a case after it that resumes are two on one path, so the clause is `E072`. A `linear` operation is checked by Rule E3.5.a (`E083`).

### 5.10 Sequencing (Rule Q5.10)

For a block `e1; e2; …; en` (sequenced expressions in a `Block`), each free binding's quantity is the **sum** (`+`) over its usages across the sequence.

```fixed
fn g(x: i64) -> i64 with Overflow =
    let a = x + 1     // x used once
    let b = x + 2     // x used once
    a + b
// x's quantity = 1 + 1 = ω
```

**Rule Q5.10.a (A dropped value).** An expression of a block that is not its last and whose type is neither `()` nor `!` gives a value that nothing uses. It is `warning[W070]: the value of this expression is dropped` at the expression (owner's decision of 2026-12-22), whether or not evaluating it performs an effect *(author's choice)*. `let _ = e` drops a value without the warning. A `prop` is a statement and has no value to drop.

```fixed
fn f(a: i64) -> i64 with Overflow =
    let g = a * 2
    a + 3             // warning[W070]
    let _ = a + 4     // dropped on purpose
    g
```

### 5.11 `resume` in handlers (Rule Q5.11)

The quantity of `resume(v)` inside a handler clause body is determined by the matching operation's declared resumption contract (`spec/effects.md` §3.5). A locally inferred direct tail resume may lower the invocation direct-style, but it does not change the contract.

| Contract | Quantity of `resume` | What the clause may do |
|---|---|---|
| `affine` (default for an unmarked resumable operation) | **1** (single-shot) | use the continuation zero or one time on every code path; two or more uses reachable on one path, or an escaping capture, is `E072` (Rule Q5.11.a, Rule Q7.1) |
| `linear` | **1** (single-shot), direct tail | resume exactly once in direct tail position on every feasible path; zero resumptions, a non-tail or second resume, or capture is `E083` (`spec/effects.md` Rule E3.5.a) |
| `multishot` | **ω** | use the continuation zero, one or many times on a path; closure capture and escape are allowed |

For an `affine` or unmarked operation, the clause body uses the continuation at most once on every code path, counting a direct `resume` and a call of a capturing closure alike (Rule Q5.11.a); two or more uses reachable on a single path is `E072` (Rule Q7.1). The paths are counted by Rules Q5.9, Q5.9.a and Q5.10, so a false guard falls through to the cases after it. A `linear` operation is additionally checked for an exact direct tail resume by Rule E3.5.a (`E083`). A `multishot` operation has no single-use obligation: the continuation is a shared Perceus cell chain (`spec/memory_management.md` §14), and each shot starts from the same immutable chain.

```fixed
handle action():
    Eff.op(x) =>
        let v = compute(x)
        resume(v)              // one resume → OK for affine and linear (if tail)
    Eff.fail(e) =>
        Result.err(e)          // zero resumes → OK; clause produces a final value
```

```fixed
multishot effect Choice:
    fn choose() -> bool

fn count() -> u64 with Overflow =
    handle Choice.choose():
        Choice.choose() =>
            resume(true) + resume(false)   // two resumes on one path → OK, multishot
```

**Rule Q5.11.a (Continuation capture).** A closure that uses the clause's continuation captures it: a lambda whose body calls `resume`, directly or through another capture, or a local function that calls a capture. For an `affine` or unmarked resumable operation, a capture is allowed only where the compiler establishes **at most one invocation** of it on every path; otherwise the clause is `E072`. For a `linear` operation, capturing the continuation violates the direct tail contract (`E083`). For a `multishot` operation, a capture may be invoked any number of times and may escape; it is still a capture for ownership purposes (Rules Q7.4 and Q7.6.d).

- Creating a capture uses the continuation zero times. Calling it uses it once per call. For an `affine` operation, calls are counted as `resume` is: sequential calls sum (Rule Q5.10), calls in mutually exclusive branches join (Rule Q5.9), and a guarded case's false guard falls through to the cases after it (Rule Q5.9.a). Two calls on one path, or a call plus a direct `resume` on one path, are `E072`. For a `multishot` operation, each call is permitted at quantity ω.
- An alias (`let s = r`) denotes the same capture, so a call through either name counts.
- A capture used in any other way — passed as an argument, returned, stored in a value, or captured by a closure that is itself used so — **escapes** the clause. For an `affine` operation its invocation count cannot be established, so it is `E072`; for a `multishot` operation it is allowed (Rule E3.5.c). A local function that calls a capture is itself a capture.
- A `resume` inside a nested handler's clause belongs to that handler, not to the enclosing continuation. For an `affine` operation, an outer capture used inside a nested clause may run once per operation the nested handler intercepts, so its use is unbounded and it is `E072`. For a `multishot` operation, unbounded use is the contract and it is allowed. For a `linear` operation, any capture is `E083`.

```fixed
handle Ask.ask:
    Ask.ask =>
        let r = () -> resume(true)
        r()                    // one delayed resume → OK (affine)
```

```fixed
handle Ask.ask:
    Ask.ask =>
        let r = () -> resume(true)
        r()
        r()                    // E072: two on one path (affine)
```

```fixed
handle Choice.choose():
    Choice.choose() =>
        let r = () -> resume(true)
        r() + r()              // OK (multishot); r may also escape
```

State of the implementation: the walk resolves the matching operation's effective contract (`ResumptionKind.effective`: uniform effect modifier, then operation modifier, then `affine`; abortive operations have none) and follows captures through `let` aliases, nested closures and local functions, counting their calls under Rules Q5.9, Q5.9.a and Q5.10. For `affine` and unmarked operations it establishes single use only for a capture created, aliased and called in the clause body; every escape is `E072`, including a call through a known function whose parameter is used once, which the walk does not follow into. For a `multishot` operation it accepts repeated calls and escaping captures; the linear checker still verifies declared `linear` operations (`E083`) and preserves `E072` where applicable. The handler kind recorded for the memory report follows Rule MM14.1.

### 5.12 Default-bodied cap methods (Rule Q5.12)

When a cap method carries a default body (Rule 6.1 in type_system.md), the body's quantity inference runs in two passes:

1. **At the cap declaration:** the body is analysed against the cap's abstract `Self`, treating each `Self.fn` constructor *requirement* and abstract method *requirement* as a function with worst-case (quantity-ω) parameter quantities. This produces a *quantity skeleton* for the default body.
2. **Once as a baseline version; again only in a clone:** the default body is compiled once, as a baseline version that calls the capability's requirements through the table of `Self` (`spec/compilation_model.md` Rule CM4.2). Its demands there are those of the convention (Rule Q4.1.e). Only when the specialiser clones the default body for a known satisfying type are the type's concrete method demands substituted and the body analysed again; the clone may then borrow or reuse where the baseline could not.

If a satisfying type provides an explicit `satisfies`-block override (an `InstanceMethodDef`), the default body is not used; quantities are computed entirely from the override.

### 5.13 Parallel composition (Rule Q5.13)

The compiler finds the places for parallelism; a program that wants a promise asks for it, with `par` before a call or with the members of `Parallel` (Rule Q5.13.e). The compiler may evaluate independent sub-computations of a `fold`, an `unfold` or a `tabulate` in parallel **lanes**. Built so far, on the CPU: sites 1, 2 and 4, site 3 for counted loops, a program's own recursions of the same shape, `par` and the members of `Parallel` (`docs/plans/parallel-lanes.md`); the WebAssembly and GPU targets run every site sequentially. Write `e1 ∥ … ∥ en` for such a composition in the lowered IR. The memory side (lane stacks, borrowed inputs, disjoint destinations, non-atomic counts) is `spec/memory_management.md` §17.

**Rule Q5.13.a (fork sites).** A parallel composition may be introduced only at one of these sites:

1. **Tree fold.** An auto-derived `fold` (`spec/type_system.md` Rule 7.4.a) at a variant with two or more recursive fields. The sub-folds of those fields are the lanes. Required: every function argument of the `fold` has a lane row (Rule Q5.13.a.1).
2. **Tree unfold.** An auto-derived `unfold` (Rule 7.4.b) whose step returns a constructor with two or more children `build(…)`, and is of one of the first three forms in the table of that rule. Those calls of `build` are the lanes. Required: the step has a lane row.
3. **A sum over a range or an array.** A counted loop, such as a fused `upto(n).fold(init, step)` or the `fold` of an array, whose step has the form `(acc, x) -> op(acc, g(x))`, with a lane row (Rule Q5.13.a.1) and an `op` that is associative and has an identity. The step may use `op` more than once, or on some paths only, as a count does: `if p(x): acc + 1 else: acc`. It does nothing else with `acc`, so no path depends on it. The range is split into contiguous **runs**. Each run is a lane and starts from the identity; `op` combines `init` and the results in the order of the range. What is known of `op`:
   - `wrappingAdd`, `wrappingMul`, `and`, `or` and `xor` of an integer type are associative, and so is `+` of an unsigned one, which may overflow (Rule Q5.13.c.1). A checked signed `+`, and a checked `*`, stay in order (OQ-Q6).
   - The `combine` of a type that satisfies `Monoid` is, with `zero` for its identity: the laws are `proved` or `assumed` in every program that compiles (`spec/stdlib.md` Rule S4.18.b). They are equations by `==`, so the type must be `Substitutive` as well (`spec/stdlib.md` §4.7.a): then equal values are one value, and the result does not show where the runs were cut. A type with a coarser `==` of its own stays in order, and so does a record of floats.
   - Where the type of `acc` is a type parameter, in baseline code, the loop stays in order for every `op`: the width of the operation is not known there. Where the satisfaction is not known at the site, in such code or at a choice point, its props do not count (`spec/properties.md` Rule P7.8.c). The loop forks where the satisfaction is known: in code at a concrete type, or in a clone. *(Author's ruling, minor 7 of the consistency review.)*

   A step may also **choose**: it keeps `acc` or takes another value, and never makes one of both, as `if key(x) > key(acc): x else: acc` does. The loop gives the first of the highest values by `key`, or of the lowest with `<`. It needs no identity, since each run starts from `init`: the first of two values of equal key stays, so an `init` that no run beats counts once. Required:
   - The comparison is strict, of integers or of strings, and has the same `key` on both sides. With `>=` the loop gives the last of the highest and stays in order: a run that finds nothing better would give back `init`, which would take the place of an equal value found before. Floats stay in order, since NaN has no place in their order.
   - `key` is any function of the value whose row is a lane row, and may use what is the same in each step. A key that depends on the position, or that changes `acc`, keeps the loop in order.
   - A condition that does not depend on `acc` may decide whether `x` is looked at: `if p(x) && key(x) > key(acc): x else: acc`.

   The first match, `match acc: Some(_) => acc, None => find(x)`, stays in order (`docs/plans/parallel-lanes.md`, "A borrowed value so far").

   A list that was built stays in order: to find a place to start a second run is to walk the list.

   The loop of a fused **stream** (`spec/type_system.md` Rule 7.7.d) is such a loop where its elements have positions that are known before one is read: the rounds are counted by one index, and every other value that changes from round to round, but for `acc`, goes up or down by a constant. So `range`, `take`, `drop`, `zipWith` of such streams, `iterate` by a constant step and `repeatEval` before a `take` are cut; the number of rounds is the least that one of the stages leaves. `map` and `filter` change nothing in this. The streams of a `flatMap` are loops inside the steps of the outer one, and those of an `append` are loops one after the other. These stay in order: a `take` after a `filter`, `takeWhile` with a condition that the element decides (one that compares it with a constant may be a bound), `scan`, `iterate` by another function, `emits`, and a stream that does not fuse.
4. **Tabulate.** `Updating.tabulate(n, f)` at the built-in array, and what is built from it (`Grid.tabulate` at `Raster`). The elements are the units of work: a lane takes runs of positions and writes each `f(i)` into its own slot. Required: `f` has a lane row.

**Sites are found by shape** *(owner's decision of 2026-12-25)*. The compiler looks for them in the code it has after fusion and specialisation, and by what that code does, not by the names of the functions in the source. Two shapes cover the four sites:

- **A counted loop** whose steps depend on each other in nothing but the result they build: the loop that fills a new array (site 4), and a loop that combines its steps with an associative `op` (site 3).
- **Independent calls**: a function that calls itself two or more times where no call uses the result of another. A derived `fold` and `unfold` of a tree are such functions (sites 1 and 2); so are the `map` of a tree that stays in use (Rule Q5.13.d) and a two-way recursion the program writes itself.

The calls of a function `f` by itself are its **sides** where, once the first has returned, the others run unless something fails, and none takes a value that depends on the result of another. A step between them that depends on no result and can fail, such as the checked `n - 1` of an argument, belongs to the side after it, so the first failure in sequential order stays the first. An `if` or a `match` that depends on no result, calls no function and builds nothing is such a step too, also where a branch of it ends by an abort: each side that needs its value, and each one after a branch that aborts, takes the same branch again (`repeated_ok` in `formal/Fixed/Facts.lean`). One that decides by a result whether the next call runs keeps the calls in order. A check of arithmetic on a result, such as those of `sum(l) + v + sum(r)`, is one that the side after it does not wait for. `f` makes it after the sides have run, and only then looks at what the later side did: if the check fails, the side has run for nothing, whether it failed or not. Such a side gives only values without a count, since nothing would release others, and it may not rely on the check. No proof does: that a check of arithmetic passed is no fact for what follows it (`ahead_ok`). A call of another function between two sides, such as `g(v)` in `f(l) + g(v) + f(r)`, is a side too if it depends on no result. So is an `if` or a `match` that depends on none, holds no call of `f` itself, and calls a function, or builds a value and may fail: outside a `fip fn` the compiler makes it a function of its own, which takes what it reads and which the memory report names `f:if.…`. If it takes and returns only values without a count and a later side needs what it returns, as `half(n)` in `f(n - 1) + f(half(n))`, it belongs to that side, as such a step does; a side between them then runs as one that does not wait for a check, or, if its result has a count, `half(n)` is a side of its own and the calls that need it follow the fork. Calls in different branches of an `if` or a `match` are no sides of each other, but a branch goes on with the sides before it where every other one ends by an abort. At most eight calls are sides of one fork.

A side also depends on code before it where the *proof* of one of its operations does: where a check in it, or in a step it runs first, is removed by a fact that holds because that code returned, or where such a fact shows that a call of `f` in it ends (`spec/type_system.md` Rule 7.4.h). Such a fact is a refinement of a result, an invariant proved with it, a test whose other branch does not return, a read that passed, or arithmetic that had a value: `n - i` that did not abort says that `i <= n`, and `x / d` that `d` is not 0. The side does not start before that code has returned, unless it runs the code itself first, as it does a test that ends by an abort. Rule Q5.13.c follows for sides that rely only on what holds before the fork, or test it themselves (`formal/Fixed/Facts.lean`, `lanes_same`, `lanes_wrong`). The value of an argument does not show this: `p.i` of a `P.P(i, x)` that is not built (`spec/memory_management.md` Rule MM3.4) is `i`, whatever proved the invariant of `P`. So the proof is asked and not the value: the compiler keeps, for each check that it removes, the calls, the reads and the arithmetic before it without which the prover does not show it, and with these what their own proofs need. It keeps them in the code itself, as a note before the operation that lost its check (`spec/compilation_model.md` Rule CM7.3), so they stay with the operation where the code is copied, moved or put in place of a call. A field of plain data or of a tuple states nothing, so reading it relies on nothing. A call that has to wait is the first side of a fork of its own, with the calls after it. A run of a counted loop (site 3) is a side of the rounds before it in the same way. So the loop stays in order where such a proof, at its call of itself, needs code of the round that calls, or where that call stands in a branch of an `if` or a `match` of which another ends by an abort or by `unreachable`: `if i + 1 >= a.size(): Fail.fail(7) else: turn(i + 1, …)` is what makes the next round's `a.at(i)` safe. The test of the loop's end is not such code, since a run makes it for each of its rounds. *(Author's choice: a branch that aborts counts whatever it tests.)*

Sites 1, 2 and 4 need no props. Each lane computes exactly the sub-result that sequential evaluation computes, and the node function combines the sub-results in the same order. A floating-point sum inside one element of a `tabulate` is computed in one lane, so its result does not change. Site 3 changes the association order, so its result differs from the sequential one unless `op` is associative. That is why it needs an operation of the machine that is, or props of the facts lane, `proved` or `assumed`: an open prop does not qualify (Rule P7.7.c). The props come from the static prover, which runs before this pass (§4). Floating-point addition is the standard case that is rejected: it is not associative, so the fold stays in order, whatever the size of the array. A program that accepts a sum that depends on the grouping asks for it with `parFoldMap` and a `Monoid` whose laws it assumes (`spec/stdlib.md` Rule S4.18).

**Rule Q5.13.a.1 (lane row).** A **lane row** has only effects whose operations are all abortive (`spec/effects.md` Rule E3.3), such as `Overflow`, `DivideByZero`, `OutOfBounds` and `Fail of E`, with their handlers outside the fork, and `Rounding`, which has no operation. An effect the lane handles itself is not in the row. These never enter a lane: `Diverge`, since a lane that does not end would hide the abort of a lower one, unless the code shows that the function ends: it does not come back to itself, or only as a loop that counts to a bound, and the functions that it calls are judged in the same way; an effect with an operation that returns, such as `Console`; `Cleanup` and any row with a resource obligation (Rule Q7.6); `Concurrent` (`spec/effects.md` Rule E4.7).

An effect row is a typing fact (`spec/effects.md` §5), not a prop, so "pure" needs no verification status. The row of a function type is all that a call through it performs: a parameter written without `with` has a row variable (`spec/effects.md` Rule E8.5), not an empty row. A row variable in the row of a lane is judged where the functions that it stands for are known, in the clones of the function: one that performs an unhandled operation that resumes is `E113`. A loop that calls a function not known at compile time stays sequential. A lane starts without current handlers (`spec/effects.md` Rule E7.8), but may install and handle its own local capturing or multi-shot handlers (`tabulate`, `par`), because the yield state, current handlers and `fx_kframe` area are thread-local (`LANE`) and reset on lane abort (`lane_try`); only an unhandled resuming effect escaping a lane is `E113`.


**Rule Q5.13.b (quantities across lanes).** Every lane runs, so a free binding's contribution is the **sum** (`+`, §3.1) of its usages over the lanes, as for sequencing (Rule Q5.10):

1. `e1 ∥ e2` gives every binding the same quantity as `e1; e2`. Whether the compiler forks at an admissible site therefore never changes an inferred quantity or any diagnostic of this document.
2. A quantity-1 binding is used by at most one lane, since `1 + 1 = ω`.
3. A binding used by two or more lanes is quantity ω. It gets the escape fact `lane-shared(fork)` (`spec/memory_management.md` Rule MM20.1), and the lanes borrow it for the duration of the fork.
4. The folded value itself is borrowed by the lanes (`read`), also when the parent owns it exclusively; the parent drops it after the join. Exclusive ownership of a node (Rule Q4.1.b) says nothing of its children: in `Node(t, t)` the node is held once and `t` twice, so lanes that each consumed a field would both own `t` and race on its count. In-place reuse (§7.2) inside a lane is therefore for cells the lane made.
5. Each lane's result is fresh, hence exclusively owned, at the join. It is consumed once, by the node function (sites 1 and 2), by `op` (site 3) or by its slot of the new array (site 4).
6. In baseline code a type parameter is no reason to stay sequential: its value witness is static data (`spec/compilation_model.md` Rule CM4.1), which every lane may read. An immediate has no count, so where a lane would `dup`, `drop` or store a shared value of a parameter's type, the site forks if the witness is an immediate's, tested before the fork, and runs in order if it is `ref`.

The function arguments of a `fold` are closures that run once per node, so the bindings they capture are already scaled by ω under Rule Q5.7. Forking adds nothing to that.

**Rule Q5.13.c (same result).** A forked evaluation must produce the result of sequential evaluation. Lane rows and totality make the order of lanes unobservable. Where lanes abort or panic (`unreachable`, or an `impossible` mapping per `spec/type_system.md` §8.2), the outcome is that of the first one in sequential order: the lowest position of a `tabulate`, the first field of a node.

1. An abort in a lane does not end the program, even where nothing handles it: a lower one may still come, and it may have a handler. The lane records its position and stops.
2. A lane may skip work after the lowest position recorded, and never work before it.
3. The join evaluates the lowest recorded position again, on the parent, which raises its abort there. No abort and no payload crosses from a lane.

Proved for the model (`formal/Fixed/Parallel.lean`, `same_result`): any order of the elements over any lanes ends as the sequential loop does.

**Rule Q5.13.c.1 (a sum that fails).** Cut into runs, a loop may fail where the loop in order does not come to: at a step after the first failure, or in a sum of a run that the loop had left. So where `op` may fail, the lanes give a result only if every run and every combination of runs returned. If one failed, in whatever way, the results are thrown away, and the whole loop runs again in order: the failure that the program sees is the loop's. Steps perform nothing but aborts, so nobody sees them run twice. For a checked `+` of unsigned numbers the second run always fails too, since a sum of some of the terms is at most the sum of all; so a sum that returns is never computed twice. Where `op` cannot fail, the failure of the lowest run is the loop's (Rule Q5.13.c). (`formal/Fixed/Reduce.lean`, `call_same`, `assoc_unsigned`.)

**Rule Q5.13.d (the fork decision).** Whether an admissible site actually forks is a cost decision of the compiler and runtime (granularity), observable only as timing. Forking is on by default; `--no-parallel` builds a program that never forks, with the same results. It is in the measurement lane (`spec/properties.md` Rules P7.8, P7.9): it may use costs measured in a profile (`spec/compilation_model.md` Rule CM8.6), because every choice is correct. The memory report (`spec/memory_management.md` §19) states for every `fold`, `unfold` and `tabulate` whether it is a fork site and, when it is not, the reason: the effect that makes a row non-empty, or the prop that is neither `proved` nor `assumed` and its status, or that the satisfaction of `op` is not known at the site (Rule Q5.13.a, `spec/properties.md` Rule P7.8.c), or the lent value whose count a lane would change (`spec/memory_management.md` Rule MM17.1). It states the same of each function that calls itself twice or more on a path, at the calls that others make of it: where no two of those calls are sides, it names what stands between them and its place in the source.

*What is built, counted loops (site 4).* The compiler decides whether a loop is admissible; the runtime decides, at each run, whether to fork. The parent starts the loop itself and measures it. It wakes other threads only if the rest is worth more than about 100 µs of work, and lanes take runs of positions of about 20 µs each from one counter, so that elements of unequal cost do not leave threads idle. A `tabulate` inside a lane runs in that lane, and one whose bound is a constant of at most 1 is no site. The number of threads is that of the processors the process may use; the environment variable `FIXED_RT_LANES=n` sets it, and 1 means sequential. The test build runs every admissible loop in lanes, one position at a time, whatever it costs.

*What is built, sums (site 3).* The runs are the halves of the range, and their halves again: the sides of a fork, as below. The leaf is the loop itself, which starts from the identity, or from `init` where the step chooses. Before the first fork a test of the number of rounds sends a short range to the loop: about 100,000 operations of the code, counted in the source of the step, or two rounds where the step has a loop or a recursion of its own. The index type has 32 bits or more. A step that calls through a capability table stays in order. So does one that keeps a counted part of what it reads: a step may compare or measure the strings of an array, which counts nothing (`spec/memory_management.md` Rule PR8.5), and may choose one of them, which a run then lends and the parent makes one reference to if it keeps it. Where the value so far holds such parts, as a list of the strings that match does, the loop is not cut (Rule MM17.3). A loop that chooses stays in order too where a branch of its step does work of its own that can fail, and in the shared version of generic code. Proved for the model (`formal/Fixed/Reduce.lean`): `call_pick`, `order_key`, and `last_differs` for `>=`.

*What is built, independent calls (sites 1 and 2, and a program's own functions).* A function `f` whose sides are admissible has a second version, which its callers call. It offers its sides to the runtime, and each side is a call of the second version again. The runtime puts the sides but the first where idle threads find them, and runs the first; then it runs each other side that no thread has taken. A thread that waits for a side takes work itself. Near the root forks go a few levels deeper than one side per thread needs; below that the second version calls `f`, the sequential code. Other threads wake once the call at the root has run for 10 µs. A site whose calls end sooner than 100 µs mostly runs `f` at once. So does one whose calls take less than 1 ms and gain nothing from other threads: the runtime times four calls with them and four without, and tries again after 255. A side that another thread runs builds in an area of its own, which the parent links into the area of the result (`spec/memory_management.md` Rule MM17.1). A failure of a side is discarded, and the parent runs that side again where its call stands, after what comes before it. Only a side that waits for no check, run by the parent itself, fails at once. A `tabulate` inside a side runs in that side, and calls inside a lane of a `tabulate` stay sequential. Limits of this version:

- a function that takes its argument apart to reuse it, or that a `fip fn` runs, which consumes its argument, does not fork (Rule Q5.13.b, item 4). The `map` of a tree that nothing uses afterwards is one: it writes the new values into the cells of the old tree, on one thread, which for a cheap function is faster than several threads that build a new tree. `parMap` (`spec/stdlib.md` §4.18) builds a new tree in lanes;
- nor one that calls a function of a capability table, in baseline code: the compiler does not use the row the capability declares for it yet;
- the test of item 6 of Rule Q5.13.b is built for the witnesses the function gets or computes on entry; a value whose witness only a function it calls computes counts as a reference. A `tabulate` whose lanes would need the test stays sequential;
- a tree far out of balance forks near its root only, so what hangs below one long path stays sequential.

The test build offers the first calls of each site to other threads at once, and waits a little for one to take them.

**Rule Q5.13.e (asking for lanes).** `par` and the members of `Parallel` (`spec/stdlib.md` §4.18) are fork sites the program names. Like `fip`, they are a contract over what the compiler does by itself: where a `par` or a call of `parMap` or `parFoldMap` cannot fork under the rules above, it is an error that gives the reason, where a `map` or a `tabulate` would silently stay sequential. The runtime may still run small work on one thread, and `--no-parallel` applies. The result is that of the sequential call. The members of `Parallel` are Fixed code that uses `par`; where a lane inside the prelude, or inside a member that the compiler makes (`spec/type_system.md` Rule 7.4.m), is refused, the error stands at each call in the program that leads there, and says "a lane of this call". What is judged is the default build, and every build keeps the promise: the clones that lanes need are mandatory (`spec/compilation_model.md` Rule CM5.5, item 5). One case is left. Where a package calls through a capability table on a type it does not know, the library's shared version runs, and its lanes test the witness: they run in order if the type is a reference whose count they would change.

**Rule Q5.13.e.1 (`par`).** `par f(e1, …, en)` computes the arguments in lanes and then calls `f`. Type, row, quantities and result are those of `f(e1, …, en)`.

```text
let row = par Row.Row(parse(header), decode(body), checksum(body))
let (l, r) = par (left(x), right(y))
let s = par ((a: String, b: String, c: String) -> a.concat(b).concat(c))(f(x), g(y), h(z))
```

1. **What it applies to**: the last call of the application after it, whose receiver counts as an argument (`par a(x).join(b(y))` has two); a constructor or a lambda that is called; a tuple, a list or a struct literal, with its elements; or, in parentheses, an operator, with its operands. Not `&&` or `||`, whose right side may not run. Anything else is an error (`P020`). `par` binds tighter than an operator: `par f(x) + g(y)` is `(par f(x)) + g(y)`.
2. **Lanes.** Each argument is a lane, but for a name (that of a constructor without fields included), a literal and a lambda, which cost nothing to compute: the parent takes those. Inside a lane evaluation is sequential, unless it has a `par` of its own or a fork site.
3. **Two to eight lanes.** Fewer or more is an error (`P020`). A row of values of one type is for `parMap`.
4. **Each lane has a lane row** (Rule Q5.13.a.1) and borrows what it shares (Rule Q5.13.b). A lane may read a counted value made outside it, and give it to any function that only reads it, one of the runtime such as `==` or `concat` included, or takes it apart to build another and keeps no counted part of it: such a call goes to a copy that borrows the value (`spec/memory_management.md` Rule PR8.2.a). It may give back a part of such a value, `par (tail(xs), tail(ys))`, where every path that returns gives one, or a constant (`spec/memory_management.md` Rule PR8.5). It may also pass such a value on whole into its result, as often on every path that returns (`spec/memory_management.md` Rule MM17.1.a): `par (List.Cons(1, xs), List.Cons(2, xs))`. A lane that performs another effect, or that keeps a counted part of such a value in what it builds, or copies or drops one in a function it calls, is an error (`E113`), which gives the effect or the value. A lane of a generic function is judged for the types it is called with; a function that `main` does not reach is not judged for the second part. A lane may call a closure where the program knows every closure: it is judged as a call of each closure that can reach the call (`spec/memory_management.md` Rule PR5.6.a), wherever that one is made, and the error names the closure.
5. **Aborts.** The first argument in order that aborts gives the outcome (Rule Q5.13.c), and `f` is not called. The results of the lanes before it are then cleaned (Rule Q7.6.0), and that has effects, which a lane may not have. So where a lane can abort and the result of one before it needs a release, the `par` is `E113` *(author's choice; a fork that releases after its lanes have joined is not built)*. `par Two.Two(open(1), open(3))` is such a call; `par Two.Two(sum(xs), open(3))` is not, since a number needs no release. A generic body with a `par`, those of `parMap` and `parFoldMap` included, is held to this for a function that can abort, whichever a call gives it.

*What is built.* Each lane is a function of its own, and the lanes are the sides of a fork at the place of the `par`, as in Rule Q5.13.d. If a lane may call the function with the `par` again, that function has a second version, as one that calls itself has. If none does, other threads wake at once and not after 10 µs: no later moment to look comes before the first lane ends. The 100 µs below which a site mostly runs on one thread hold here too, and so does the comparison of short calls. On WebAssembly and the GPU the lanes run one after another. `--explain-memory` lists each lane, with the reason if it is refused.

**Rule Q5.13.e.2 (`par` before a `tabulate`).** In `par C.tabulate(n, f)` the steps are what runs in lanes, not the arguments. It is the call of site 4 (Rule Q5.13.a) with a promise: each loop that the call runs to fill an array must be one that may fork, or it is `E113` at the `tabulate` with the reason.

```text
let squares = par Updating.tabulate(n, (i) -> i * i) is Array of u64
let image = par Grid.tabulate(w, h, (x, y) -> shade(x, y)) is Raster of f32
```

1. It applies to a static call of the name `tabulate` on any capability, with any number of arguments. Rule Q5.13.e.1(3) does not apply.
2. The arguments are computed in order, by the parent. They and `f` have a lane row, since the call as a whole stands in the place of a lane: an effect that does not abort in an argument is `E113` too, so a program computes such an argument before.
3. A `tabulate` that fills no array in one loop, as that of a type of the program's own that builds a list, is `E113`.

**Rule Q5.13.e.3 (`par` before a `fold`).** In `par xs.fold(init, f)` the rounds of the fold are what runs in lanes, not the arguments. It is the call as it is without the `par`, with a promise: the loops that go on with the value so far are cut as at site 3 (Rule Q5.13.a), and a function that folds a tree forks as at site 1, or it is `E113` at the `fold` with the reason.

```text
let total = par readings.fold(0, (acc, r) -> acc + r.size)
let sum = range(0, n) |> map(f) |> par fold(0, (acc, x) -> acc.wrappingAdd(x))
```

1. It applies to a call of the name `fold`, of whatever type or library: a function, a member, or a qualified member. After `|>`, as in the second example, the pipe as a whole is the lane. Rule Q5.13.e.1(3) does not apply.
2. What is judged is the code after fusion, so the whole pipeline with the functions given to its stages: `range(0, n) |> filter(p) |> take(k) |> par fold(z, f)` is `E113`, as its elements have no positions. So is the fold of a list.
3. What the lane computes before the fold runs in order in it. It and the functions have a lane row (Rule Q5.13.a.1), but for `Diverge`, which every read of a stream has: whether the loops end is seen in the code.
4. A loop that only counts, such as the one that passes over what a `drop` leaves out, and a loop that is known to be short may stay in order. A `fold` without a loop, such as that of a `Maybe` or of a stream known to be empty, has nothing to share out and is accepted.
5. In a library, as `parFoldMap` of `std.stream` is (`spec/stdlib.md` Rule S4.19.d), the error stands at the program's call (Rule Q5.13.e). The `fold` of a value that no clone knows is `E113`.
6. What is judged is the default build. One with `--no-fusion` or `--no-parallel` gives the same result in order.

Proved for the model: `par_same` in `formal/Fixed/Parallel.lean`, for arguments of any types, and `quiet_unique` in `formal/Fixed/Concurrent.lean`. The arguments may be for different places, one for the result of the caller and one for its own frame: `join_on` and `join_reset` in `formal/Fixed/Memory/Runtime/Splice.lean`.

## 6. Erasure (quantity 0)

A quantity-0 binding generates **no runtime code**. The compiler removes it from the runtime AST before code generation.

### 6.1 Erasure-soundness check (Rule Q6.1)

Before code generation, the typer verifies:

1. Every quantity-0 binding `x` is referenced **only** in:
   - Type expressions (e.g., `is Cap of x`).
   - Prop expressions (Rule Q5.5).
   - Other quantity-0 bindings' definitions (transitively).
   - Phantom positions (§5.4).
2. No quantity-0 binding flows into a quantity-1 or quantity-ω position.
3. Erasing an argument (demand `0`) removes its value, not its evaluation. An argument expression with a non-empty effect row is still evaluated for its effects (`spec/effects.md` §5); only a pure argument is removed entirely.

Violations emit `error[E070]: erased binding used at runtime`, citing the offending position.

### 6.2 Materialisation (Rule Q6.2)

Some quantity-0 bindings carry compile-time-known values (e.g., `of` value-params, Rule Q5.3). When the typer encounters a runtime-position read of such a binding (e.g., `b.lo` in arithmetic context), the read is **materialised** as the compile-time constant — *not* a violation of erasure, because the binding contributes no runtime layout; the constant is inlined directly.

Materialisation is bounded to cases where the value is statically known. A quantity-0 binding without a static value (e.g., a phantom type, which has no value at all) cannot be materialised and remains pure type-level.

## 7. Exclusivity

Quantity 1 says a binding is used once. That does not make the value exclusively owned (Rule Q4.1.d). In-place reuse depends on the value, so the rules of this section are stated for `exclusive` demands and exclusively owned values.

### 7.1 Declared obligations (Rule Q7.1)

Inference alone cannot be violated: a binding used twice simply has quantity ω and demand at most `own`. Errors arise only where something is **declared**:

1. a `fip fn` parameter that the function reuses must be `exclusive` (§7.5, `spec/memory_management.md` Rule MM18.3);
2. for an `affine` or unmarked resumable operation, `resume` runs at most once on every path (Rule Q5.11, `E072`);
3. a declared `linear` operation (or every operation of a `linear effect`) must resume exactly once in direct tail position on every path through its clause (Rule Q7.4, `spec/effects.md` Rule E3.5.a, `E083`);
4. a declared `multishot` operation (or every operation of a `multishot effect`) has `resume` at ω (Rule Q5.11): it carries no single-use obligation, and its continuation cells are shared under Rule PR9.1;
5. an owned `Resource of E` or `AffineResource` is not live across a `multishot` operation, a call whose instantiated row contains an effect with a `multishot` operation, or a row-variable callback instantiated with one (Rule Q7.6.d, `E072`).

Capturing an exclusively owned value in a closure that may run several times is not an error. The capture is downgraded to `own` (Rule Q5.7), and the value is shared from then on.

Violations: `error[E071]: <obligation> not met` for item 1; `error[E072]` for item 2 (two `resume`s reachable on one path or an escaping affine capture) and item 5 (the multi-shot resource barrier); and `error[E083]` for item 3 (`spec/effects.md` Rule E3.5.a, including declaration inconsistencies). An escaping closure or continuation that captures a borrowed resource is `error[E085]` (Rule Q7.6). Each diagnostic names the obligation and the locations involved.

### 7.2 FBIP / in-place reuse (Rule Q7.2)

An exclusively owned value's memory may be **reused in place** at its last use rather than freed and allocated again. This is Functional-But-In-Place (FBIP). Where the value is exclusively owned, reuse is unconditional and needs no count test. A shared `Heap` value may still be reused after a runtime test (`rc == 1`, Koka's technique; `spec/memory_management.md` Rule PR6.3). Fixed is therefore hybrid: static where exclusivity is proved, dynamic for shared heap values.

A write to an array (`Updating.set`) is such a use: it demands `exclusive` of the array. In code that owns the array it stores the element and asks nothing; elsewhere it tests the count, and copies an array that has another holder. A loop that owns the array it is given owns it in every round.

### 7.3 No RC overhead (Rule Q7.3)

An exclusively owned value needs no `dup` or count-aware `drop`. Its last use moves it, and its final owner frees or reuses it without testing a count (`spec/memory_management.md` Rule PR3.5).

### 7.4 Handler clause quantities by resumption contract (Rule Q7.4)

Track three separate quantities. A clause may be invoked repeatedly, for any resumption contract. Each invocation has its own continuation. Each captured outer binding incurs the uses of every invocation. Rule E3.5 constrains the resumption behavior of each invocation only; it imposes no termination or invocation-count requirement on the clause. For a declared `linear` operation, a path with zero resumptions joined with a path with one can have upper bound 1, so the usual single-shot upper bound cannot establish the required lower bound; check all paths and direct tail position separately (`E083`).

Apply Rule Q5.7 to the clause as a closure. Unless an independent analysis bounds its invocations by one, assume ω for repeated use of captured bindings. In particular, two calls to `Tick.tick()` in Rule E3.5 can each reach a clause that reads the same outer value. Its linear declaration never justifies consuming that value exclusively twice. Even when invoked once, exclusivity still requires the ordinary ownership checks (Rule Q4.1.d).

For a `multishot` operation, `resume` itself has quantity ω: the clause may call it repeatedly or let a capturing closure escape, and each shot starts from the same immutable continuation cell chain (`spec/memory_management.md` §14.3–§14.4). A captured outer binding therefore incurs the uses of every shot. Owned `Resource of E` and `AffineResource` values cannot remain live across such an operation or across a call whose row can execute one (Rule Q7.6.d, `E072`); borrowed values may be read by every shot. Calling a `linear fn` or `affine fn` of a mixed effect does not trigger that barrier. A continuation cell is shared, so its references are reference-counted under Rule PR9.1, not moved as a single-shot continuation.

### 7.5 Demanding exclusivity: `fip fn`

Quantities and demands are inferred, so most programs never state one. A function that must run in place states that with the `fip fn` contract (`spec/memory_management.md` §18). The compiler then rejects the function (`error[E110]`) if inference finds an allocation on the heap, a reference-count operation or an unbounded data-stack use. Every parameter such a function reuses must be `exclusive` (Rule MM18.3), which is where Rule Q7.1.1 gets a declared obligation to check. A `fip` function has one body and no shared body; a caller holding a shared value is refused, and copies the value itself where it must keep it (§9.3). This resolves OQ-Q2.

### 7.6 Resource ownership modes (Rule Q7.6)

**Rule Q7.6 (Ownership of resources).** An `AffineResource` may be moved at most once. A `Resource of E` also requires a terminal cleanup attempt unless ownership transfers. An explicit `release` of a value of a type parameter whose `Resource of E` bound has a row variable in `E` infers `Cleanup of T`: the release runs through it, because a row variable takes no evidence (`spec/compilation_model.md`, cleanup evidence). These obligations follow stored fields and type arguments, including an unconstrained `T` that stores a resource. A phantom argument carries no obligation. Each parameter of a function with a body has a mode, inferred from the body: **borrow** when no path moves it (the caller keeps the obligation; no cleanup), **transfer** when every path moves it exactly once (into the result, a container, or another owner), **dispose** when it is `consume` and some path leaves it live, or when only some paths move it (the callee cleans it on the others), and **duplicate** when a path moves it twice. A value moves where it is returned, bound by `let`, stored by a constructor, tuple, list or record, passed to a transfer, dispose or duplicate parameter, passed to a `consume` parameter of an effect operation or to an abortive operation (Rule Q7.6.a), released, or dropped as a statement. A concrete owner used after it moved, or passed to a duplicate parameter, is `error[E072]`. Cleaning a disposed value of type `X` needs `Cleanup of X`, expanded structurally (Rule E8.4.b); `Cleanup of T` for the function's own type parameter is inferred, and a concrete effect of the expansion must be in the function's row or handled around the cleanup, else `error[E080]`. The same holds for a nested function, whose own type parameters and those of the functions around it are inferred. A type that nothing names has no such evidence: where `count(c: C is Folding of A)` cleans elements, `fn via(d: D is Folding) -> u64 = count(d)` is `error[E080]` in a program with a `Resource`, and `d: D is Folding of B` is the way to write it. An owner is also cleaned when an abortive effect (Rule E3.3) leaves its scope after its acquisition and before it moves; once it moves, its receiver alone cleans it, also when the receiver aborts. So a function whose written row has an abortive operation needs the cleanup of each owner it moves, as of one it disposes: `fn forward(consume x: T) -> () with Fail of String`, which can fail before passing `x` on, infers `Cleanup of T`, while `identity` and `exchange`, which cannot abort, need none *(author's choice: for a written abortive row, decided on the row, not on where the abort is)*. Generic code can also abort with no abortive effect written, and there the place decides: an owner of the function (not a borrowed parameter) needs its cleanup when it is live where a call runs whose instantiated row has an abortive effect or a row variable of the function's own signature (`f()` of `f: () -> () with E`), or a `Cleanup of X` (written or inferred) whose expansion can abort, or where the cleanup of a type parameter, or a release with an abortive effect, runs (a cleanup of `U` may abort for some `U`). An abort of a concrete effect that a `handle` entered after the owner's acquisition catches leaves it live, so it needs nothing for that abort. `fn hold(consume x: T, f: () -> () with E) -> T with E` (`f()`, then `x`) and its wrappers infer `Cleanup of T`; `fn apply(consume x: T, f: (T) -> U with E) -> U with E = f(x)`, which moves `x` before `f` runs, a borrowed parameter, and a callback of a row without an abortive effect (`with Console`) need none. The analysis is a fixed point over the call graph, so declaration order does not change it, and the inferred `Cleanup of T` is part of an exported contract. A result is protected until delivered: when a scope (a function body, block, `match` case, lambda or branch arm) has produced its owned value and one of its own exit cleanups aborts, or a call has returned and the cleanup of a borrowed temporary argument aborts, nobody receives that value, so it is cleaned there too, once, after those cleanups; the first failure goes on, and a failure of the result's cleanup is suppressed on it. An abort cleans the owners live where it occurs last acquired first: an abort in an argument of a call or an operand of an operator that moves an earlier owner cleans a later live owner before the earlier one, and an abort in the callee leaves the moved owner to the callee, which cleans it, and then cleans the later one. A dropped value (a statement whose owned value is discarded, `let _ = e`, or a wildcard that drops an owned part) whose cleanup aborts leaves no owner behind: the owners still live there are cleaned after it, last acquired first, and its failure stays the first. For a wildcard these include the other parts of the same pattern, in a `let` or a `match` case, nested patterns included: the parts bound before it, and the parts not yet bound, other dropped parts among them, each cleaned once; a part already dropped is not cleaned again. A guard binds its case without its drops; the case taken drops them, once. A delivered result and the placeholder of a scope whose body aborted are never cleaned. Such a scope therefore needs the cleanup of its result type when its written row has an abortive operation, or when one of those cleanups can abort (the cleanup of a type parameter, or a release with an abortive effect): `fn keep(consume x: T, consume y: U) -> T = x` needs `Cleanup of U` and `Cleanup of T`. Tuple parameters and results follow the same structural rule. Clean the second component before the first, recursing into nested pairs. Include each concrete cleanup effect in the row unless handled locally (`error[E080]`). An `AffineResource` bound never removes a cleanup: a mandatory resource instantiating it is cleaned with its own release. *(Item 52, `docs/plans/resource-ownership.md`.)*

**Rule Q7.6.e (Values that only a bound names).** A local, a result, a list element or a field can have a type that only a bound names: `let a = Optional.some(h)`, `it: is Optional of A`, `x: is Late`. One data type stands for that bound (`spec/type_system.md` §6.5). The value has the obligations of that data type: it is released once, a second use is `error[E072]`, and the row names the effects of the release (`error[E080]`). In a default body of a capability `Self` is not such a type, as the satisfying type is not known there (Rule Q7.6.c, item 1). Where no data type satisfies a capability, its value is a structure of its constructor's parameters (`spec/type_system.md` §6.6), which has no cleanup: a call of the constructor that gives it an owner is `error[E085]`, and a type parameter given to it takes no resource.

**Rule Q7.6.0 (Operands that wait).** The operands of a call, an operator or a built value are evaluated from left to right. An owned value that is finished waits until the last one is, and so does a named owner that an operand moves. It has the obligations of a named owner there:

1. Where an operand after it can abort, the abort cleans it, the last one first. The function needs its cleanup, as for a named owner: `Two.Two(open(1), open(3))` performs the release effects of the first value where `open` can fail, so the row has to name them (`E080`). In generic code, `Two.Two(f(t.a), f(t.b))` with `f: A -> B` infers `Cleanup of B`.
2. Where an operand after it performs a `multishot` operation, Rule Q7.6.d applies (`E072`). A temporary that a call only borrows is live until the call is over.
3. An operator with a check that stays (`Overflow`, `DivideByZero`) can abort. One whose check the prover removed cannot.
4. Where nothing after it can abort, nothing is needed: `fn two() -> Two of H = Two.Two(H.H(1), H.H(2))` has no row.
5. The body of a member is held to this rule too: in a `map`, `Two.Two(f(self.a), f(self.b))` infers `Cleanup of B` (Rule Q7.6.c, item 4). So is a member that the compiler makes (Rule Q7.6.c.1).

**Rule Q7.6.a (Owned failure payloads).** An abortive operation (Rule E3.3) takes its payload: `Fail.fail(H.H(9))` transfers the new `H` to the failure, so the performing function has no cleanup of it and needs none of its effects. The clause that catches the failure owns the payload as a binder of the clause scope. A binder still owning it where the clause ends, normally or by an abort in the clause, is cleaned there, so the enclosing function's row (or an enclosing `handle`) provides the release effects, else `error[E080]`; a wildcard parameter (`Fail.fail(_)`) drops it at once, and a wildcard inside a destructuring parameter drops the part it skips. A move (`err.release()`, `Fail.fail(err)`, returning it, passing it to a taking parameter) hands it on once, and a second consuming use is `error[E072]`. A clause that moves it under an abortive written row needs its cleanup as any moved owner does. Linear operation clauses retain their existing borrowing rules.

An explicit `return(p)` clause takes ownership of the successful subject result. Wildcards drop their parts when the pattern binds. Each named part must transfer at most once (`E072`), and the clause cleans any mandatory parts it still owns on normal or abortive exit. The enclosing row must provide the cleanup effects (`E080`). Returning a binder transfers it to the caller. A borrowed temporary result belongs to the caller until the borrowing call finishes. Without an explicit return clause the subject result passes through unchanged.

**Rule Q7.6.b (Suppressed payload ownership).** Suppression transfers a payload's outstanding obligations to the compiler-managed scope of the receiving clause. The scope exists even when the payload is never inspected. The primary payload follows Rule Q7.6.a independently. Each occurrence owns its own obligations, including those in stored fields, tuples and generic containers. A reference-count drop alone cannot discharge a mandatory obligation.

A matching `payload()` projection of an owned type permits only a borrow. The borrow lasts at most until the receiving clause begins exit cleanup. Pattern matching, aliases, field selection, generic calls and closure captures preserve this restriction. Repeated inspection and copying ordinary data out of a borrow are legal. Reject release, transfer, rethrow, duplication of ownership or any other consuming use of the borrow with `E072`. Reject an escaping borrow or a resource projection without proof of a live originating clause with `E085`. A snapshot can outlive that clause under Rule E3.3.a without extending a borrow.

On each supported exit, end borrows and run the remaining cleanup plan, including on an abort before the first lookup. Each mandatory obligation gets one terminal attempt. An affine-only payload requires no release of its own. Preserve nested obligations and continue after failures under Rule E3.3.a. Require the cleanup effects at the receiving boundary even for an ignored list (`E080` if missing). A release body may use its satisfaction row to discharge local cleanup obligations.

The current checker conservatively includes potential resource payloads from the subject’s effect row even when suppression cannot occur. It rejects a closure capturing a borrowed projection and a generic projection helper instantiated at a resource type when it cannot establish the originating clause (`E085`). The same holds of a type parameter `A` where the function, or one it calls, has an `Array of A`: an array runs no release (`spec/compilation_model.md` Rule CM3.6), so a resource there is `E085` at the call. The same holds where the function holds a value of `A` across a multi-shot operation (Rule Q7.6.d). The same holds where a closure that reads a value of `A`, which came from no parameter, leaves the scope of the value (Rule Q7.6). An interface names all of these kinds of parameter.

**Rule Q7.6.c (Members of capabilities).** Rule Q7.6 holds for the body of every member: one that a satisfaction writes, and a default body of a capability. The callers of a member do not see which body runs, so its modes come from the capability and not from the body:

1. A call through a value borrows `self` and every argument whose parameter the capability does not declare `consume`. A name that a `let` or a `match` gives to such a value, or to a part of it, borrows too. A body that hands on a concrete owner it borrowed is `error[E072]`. A body may hand on a part of a generic `self` (`fn get = self.v` on a `Box of T`); a call of it, where the receiver or the argument carries an obligation, is `error[E072]`. The same holds of a default body of a capability, where `Self` stands for any type that satisfies it: `fn me -> Self = self` and `fn late -> (() -> u64) = () -> self.val` take no resource. A default body that drops a value of type `Self`, one that it takes (`fn eat(consume o: Self) -> u64 = 3`) or makes (`let q = Self.mk(7)`), takes no resource either, as `Self` has no cleanup there. This holds of a static member too (`H.take(h)`). A resource may satisfy such a capability, and may write a body of its own for that member. A function that calls a member on a value of a type parameter `C`, itself or through a call, does not show the body that runs. The call that gives a type with an obligation to `C` decides: `error[E072]` where the member's body on that type hands on a part, or, for a member of the prelude, of another package or made by the compiler, where its result can hold a part (Rule Q7.6.c.1, item 3) or is a function. So `fn rest(xs: C is Sequencing of H) -> C = xs.tail()` takes no `List of H` with a resource `H`, and `fn count(xs: C is Sized of (H, u64)) -> u64 = xs.size` takes one. Where the type is known but for an argument (`Box of T`), that argument takes no resource (`error[E085]`). The interface of a package names these members (`memberUses`, `spec/compilation_model.md` Rule CM7.1).
2. A `consume` parameter of the capability's member, and every parameter of a static member, passes to the body. The body cleans it where it still owns it.
3. The row of the member, as the capability writes it, has to name the effects of the cleanups in the body, else `error[E080]`.
4. A member takes the evidence `Cleanup of T` for each type parameter of its own, such as `B` in `fn map(f: Part -> B) -> Self of B`, whether its body uses it or not: a table's entries have one calling convention for all bodies *(owner's decision of 2026-12-29)*. A body infers which of them it uses, as a `fn` does. A call where the body is known has to provide the release effects of those; a call through a bound, which does not show the body, has to provide those of all (`E080`). A type parameter of the type or of the capability has no such evidence: in a program with a `Resource`, a body that has to clean up a value of one is `error[E080]`, unless item 1 already keeps owners from it.

**Rule Q7.6.c.1 (Members without a body in the program).** For a member of the prelude, or one that the compiler makes, the rule follows from what the member does:

1. A member holds a result while it calls the function again if it builds a value with several parts: the `map` and the `unfold` of a list or a tree, the `fold` of a tree. A call whose function can abort then needs the release effects of the results (`E080`), and an abort cleans them, the last one first. The `map` of a type with one part at most, and the `fold` of a list, hold none.
2. `fold`, `foldRight` and `foldSetBits` declare their `init` as `consume`: the value goes into the first call of the function, or is the result.
3. A member whose result can hold a part of what it borrows takes no owner: `head`, `tail` or `find` on a list of resources, and `orElse` on a `Maybe` of one, are `error[E072]`. A `match` takes the value apart.
4. An `unfoldN` drops the seed that is left at its limit, and may put the value for the limit in several places or in none. An owner as either is `error[E072]`; a constructor without fields is none. So is an owner as the seed of an `unfold` whose step can abort, where a child is inside another type (`List of Self`).

A member that takes a function of an owned part of its receiver hands that part over, as every call of a function value does. `fold`, `foldRight`, `foldMap` and `map` of the prelude hand over each part once, so they take the receiver, and the function given cleans the parts. A `map` that the compiler makes also moves the parts it does not map into its result. Where that function has an abortive effect, or where another member of this kind may also keep a part (`filter`), a receiver that carries an obligation is `error[E072]` *(author's choice)*; a `match` does the same work.

A temporary that a member's call, an operator or a `match` only borrows is cleaned after it, as that of a function's call is: `w.peek(H.H(3))`, `H.H(4).n`, `H.H(6) == H.H(7)`.

Moving a field moves just that field. Siblings remain available. Once a field moves, using the whole owner or moving the field again is `error[E072]`. The current compiler also rejects leaving owned parts behind, splitting an owner differently across branches or moving a part needed by the owner's own `release`. A release body may discharge its own fields individually. For a polymorphic owner, an unsafe split makes its originating parameters duplicating, preventing resource instantiations.

A reusable closure cannot leave the scope of a resource that it reads: a borrowed parameter, or an owner that the scope made and cleans where it ends (`error[E085]`). To read an owner is an effect, which the row of the closure names (`spec/effects.md` Rule E8.8), so the entry is in the type of each value that keeps the closure, and no type may name an owner that is not in scope there. So `range(0, 5) |> map((n) -> n.wrappingAdd(h.n))` is no result of a function that made `h`, and `xs.map((n) -> n.wrappingAdd(h.n))` is one. A function type without a row variable in a field (`data Box: Box(f: () -> u64)`) takes no such closure, in the scope either (`error[E085]`); `Box(f: () -> u64 with E)` does. Where the type of the owner is not known at the place that reads it, the closure is refused too, and the type has to be written. An abort is a way out too: a closure in the payload of an abortive operation, or given to a call whose row can abort with one, has to be caught by a `handle` inside that scope (`error[E085]`). So is an operation that resumes: its handler may use a closure that it is given only if it is inside that scope.

Within the scope, a closure is used only while what it reads is there. After the owner, or a part of it, moved or was released, on any path that leads there, a use of the closure, or of a value that keeps it, is `error[E072]`, as a use of the owner is. One call cannot be given both an owner and a closure that reads it.

If the captured value is of a type parameter, the same rule decides, but the function is no error. Where its closure leaves the scope, or is used after the value moved, infer a duplicate mode for the parameter that the value came from. This permits ordinary instantiations and rejects callers that supply a resource (`error[E072]`). Where it came from no parameter of the function, as that of a lambda, the type parameter takes no resource (`error[E085]` at the call).

When a named function becomes a value, check its contract at instantiation, including through aliases. Reject a duplicating parameter that may receive an owner, a borrowing parameter whose argument requires cleanup under the function-value calling convention, or an affine-only parameter receiving a mandatory resource. If the instantiation needs inferred cleanup evidence that the function type omits, report `error[E072]`. Plain instantiations remain valid.

**Rule Q7.6.d (Multi-shot resource ownership barrier).** An owned value whose type carries an obligation — `Resource of E` or `AffineResource`, including through stored fields, tuples, generic containers and type arguments — cannot remain live across:

1. a `multishot` operation (including an operation declared `multishot fn` in a mixed plain effect);
2. a call whose instantiated effect row contains an effect with at least one `multishot` operation (even if the callee performs only the effect's linear or affine operations); or
3. a call through a row-variable callback — `() -> () with E`, named or unnamed — whose row variable is instantiated with an effect that has a `multishot` operation.

Each is `error[E072]` at the use that leaves the owner live. The reason is semantic: every resumed shot repeats the computation with the same owned value, so a move or terminal release would happen once per shot. Borrowing a resource across a multishot operation is safe and allowed; a resource acquired and released strictly before or after the operation is not live across it.

Precision and scope:

- **Per-operation precision.** Calling a `linear fn` or `affine fn` directly on a mixed effect does not trigger the barrier: only a `multishot` operation does.
- **Row-variable contracts.** A function with a body whose row variable callback runs while an owner is live records that row variable as non-multishot in its summary and exported ownership contract (`nonMultishotRowVars` in `spec/compilation_model.md` Rule CM7.1). Where the owner is of a type parameter `T` of the function, the contract names `T` with the row variable, and only a call that gives `T` a type with an obligation is refused: `fn gen(f: () -> B) -> Two of B = Two.Two(f(), f())` takes a `multishot` callback at `u64`. The requirement propagates through forwarding functions and is checked at every call against the callee's summary and imported contract. A generic function that itself performs a multishot operation while it holds such a value refuses an owner there: a value that comes from a parameter gives that parameter the duplicate mode (`E072`), another one is `E085` at the call.
- **Local handles.** An owner acquired before a local (non-escaping) `handle` and only borrowed inside its subject stays allowed; each shot merely reads the borrow. Moving that owner inside the subject across a multishot operation is `E072`. Capturing it, even when borrowed, in an escaping continuation is `E085` (Rule Q7.6; a continuation that escapes can outlive the owner).
- **Ordinary and single-shot effects.** Calls and handlers of plain, `linear` and `affine` effects leave resource ownership unchanged; the barrier is specific to `multishot`.

## 8. Shared values

A value that is not exclusively owned is **shared**: a quantity-ω binding that kept it, a parameter received under `own`, or a field of a shared value. Whether it costs reference counting depends on its lifetime class (`spec/memory_management.md` §3.2): values that live in a data-stack region carry no RC. For `Heap` and `Region` values, the Perceus pass inserts:

1. **`dup` operations** at every share point (when a binding is used in more than one downstream position).
2. **`drop` operations** at every consumption point that is not the last use.
3. **Reuse opportunities** at the last use, when the value's representation matches a constructor application of the same shape, after a runtime `rc == 1` test (Rule Q7.2).

Sharing is the default for most user code and bears no programmer obligation.

## 9. Arguments and calls

### 9.1 Where an argument's value goes (Rule Q9.1)

At a call, each binding contributes according to where its **value** goes, not where its name appears in the argument:

1. **Passed as itself.** In `f(y)`, `y` meets the parameter's demand.
2. **Stored inside a composite argument.** In `f(List.Cons(y, rest))`, `y` meets the demand of the field it lands in, within the parameter's demand (Rule Q4.1.a). If `f` overwrites only the outer cell, `y` is merely `own`.
3. **Read to compute a new value.** In `go(i - 1, b, a + b)`, `+` reads `a`; the demand on `go`'s parameter applies to the sum, not to `a`.
4. **Captured by a lambda argument.** The closure body's demand on the capture, scaled by how often the callee calls the closure (Rule Q5.7).
5. **Demand `0`.** The argument's value is erased; its evaluation remains if it has effects (Rule Q6.1.3).

For quantities, the same rule applies: an argument expression is evaluated once, so a binding used inside a composite argument is counted once, while a binding passed as itself, and a lambda argument's captures, are scaled by the parameter's quantity. The v0.3 rule scaled every binding inside an argument, which in a strict language counts work that never happens twice and contradicted §10.1.

```fixed
fn pairDouble(x: String) -> String = x ++ x     // x: own (kept twice)

fn caller(y: String) -> String =
    pairDouble(y)                                // y passed as itself: own
```

### 9.2 Evaluation order (Rule Q9.2)

Arguments are evaluated **left to right**, and a call's receiver before its arguments. A move into an `own` or `exclusive` parameter takes effect **when the call starts**, after every argument has been evaluated. A read of a binding in a sibling argument therefore happens before the binding is moved. This rule also fixes the order in which argument effects are performed.

### 9.3 Shared versions (Rule Q9.3)

Every function has a **shared version**: its baseline version (`spec/compilation_model.md` Rule CM3.1), compiled for input the caller does not exclusively own. The shared version allocates the cells it rebuilds, shares the parts it does not touch, and for `Heap` input may still reuse after a runtime `rc == 1` test (Rule Q7.2). It is always a correct callee.

An **exclusive version** is a clone of it, compiled for a caller that exclusively owns some of the `exclusive` parts: there reuse is unconditional. When a caller passes an exclusively owned value to an `exclusive` parameter and that clone exists, it calls the clone; otherwise it calls the shared version, or, for a value it keeps, the copy of it that borrows the value (`spec/memory_management.md` Rule PR8.2.a). The caller knows statically which kind of value it holds, so the choice is made at compile time. A call through a capability table, or in a package a closure, makes the same choice between two entries (Rule Q4.1.e).

**Which exclusive versions are requested (Rule Q9.3.a).** A caller requests an exclusive version for every argument that it exclusively owns and that the callee demands `exclusive`, in any class (`spec/memory_management.md` Rule PR6.3.a). The requests of a `fip fn` and of every clone it requests are mandatory (`spec/compilation_model.md` Rule CM5.5); the others are built by score within the budget. For an argument that has no per-value count (`Frame`, stack `Dest`, `Region`) the shared version cannot reuse at all; for a `Heap` argument it can, after a test at each cell or write.

```fixed
fn bump(xs: List of u64) -> List of u64 with Overflow =
    match xs:
        List.Cons(h, t) => List.Cons(h + 1, t)     // xs: exclusive on the first cell, own on t
        List.Nil => List.Nil

fn main() -> () with Console =
    let a = upto(3)                                 // fresh: exclusively owned
    let b = bump(a)                                 // a is used again below: shared version
    Console.printLine(a.show())
```

Had `main` printed `a` before calling `bump`, the call would be `a`'s last use and `a` would still be exclusively owned. The call requests the exclusive version (Rule Q9.3.a), which overwrites `a`'s cell. Where the budget did not build it, the shared version runs: if `a` is `Heap`, its `rc == 1` test succeeds and the cell is overwritten too; if `a` is `Frame`, a new cell is built.

**Which exclusive versions exist.** An exclusive version is one axis of a clone key, beside known types and classes (`spec/compilation_model.md` Rule CM5.1). Clones are built for the combinations that call sites request under Rule Q9.3.a, in the order of their score, while the function's clone budget lasts (Rules CM5.3, CM5.4). A package also exports the ownership combinations of its public functions within the same budget, for classes with no per-value count only (Rule CM6.4). A combination that was not built costs nothing but the opportunity: the caller calls the shared version. Earlier drafts capped the number of versions at four and made the caller copy beyond the cap; both are withdrawn.

**Copying.** A `fip fn` has no shared body, because a body that tested counts or allocated would not be `fip`. It has no shared entry either (the owner's ruling on question 70-1): a call that cannot give it a shared argument exclusively is refused (`spec/memory_management.md` Rule MM18.3), and a program that keeps the value copies it itself, with a function that is not `fip`. Copying is the strategy Neut applies to every share (`spec/memory_management.md` §7.3); Fixed applies it nowhere implicitly.

### 9.4 Aliasing (Rule Q9.4)

An argument meets an `exclusive` demand only if no other argument or capture of the same call reaches the same value or a part of it. `f(a, a)`, `f(xs, xs.tail)`, and `f(a, () -> a.size())` with `f`'s first parameter `exclusive` all call the shared version (or, through a table or closure, the shared pointer): otherwise the callee could overwrite what it reads through the other argument.

## 10. Worked examples (from `examples/*.fixed`)

### 10.1 `examples/01_basics.fixed` — `fibIter`

```fixed
fn fibIter(n: N is Numeric) -> N with Arithmetic + Diverge =
    Nat.unfold(n, (k: N, build) ->
        if k == 0:
            Nat.Zero
        else:
            Nat.Succ(build(k - 1))          // k used in the condition and here
    ).fold(
        () -> (0, 1),
        (acc) ->
            let (a, b) = acc
            (b, a + b)                      // a used once, b twice
    ).first
```

The loop is an `unfold` followed by a `fold` (`spec/type_system.md` Rule 7.4.b.1), not a function that calls itself: the earlier form of this example, a nested `go(i - 1, b, a + b)`, is `T027` under Rule 7.4.h, since `i - 1` is not a sub-value of `i`. The row has `Overflow` because the body does arithmetic at a type parameter (`spec/effects.md` Rule E3.6.c), and `Diverge` because the step does not reach `Nat.Zero` for every `N` (at `f64`, `n = 0.5` never does), so the termination of the `unfold` is not established (`spec/type_system.md` Rule 7.4.i).

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, items 22, 24 and 31. Its quantities below are read by no pass yet (§4).

Quantity walk for the parameters of the two lambdas under Rule Q5.9 (branching uses join):

- `k` in then-branch: 0; in else-branch: 1 (used in `k - 1`). The condition `k == 0` uses `k` once, outside the branches. Total: `1 + (0 ⊔ 1) = 1 + 1 = ω`.
- `build`: called once in one branch. Total: `0 ⊔ 1 = 1`.
- `acc`: used once, by the `let` pattern. Total: 1.
- `a`: used once (in `a + b`). Total: 1.
- `b`: used twice (as the first component and in `a + b`). Total: `1 + 1 = ω`.

So the step of the `unfold` has `(k: ω, build: 1)` and the step of the `fold` has `(acc: 1)`, with `a: 1` and `b: ω` inside it. Under Rule Q9.1 the sum `a + b` is computed once, although `b` is also used beside it.

In a clone for a scalar `N` the values are unboxed scalars, so their demands are `read` (`k`, compared and subtracted) and `own` (`a`, `b`, placed in the new pair), and the code is the same for every non-zero demand.

### 10.2 `examples/05_phantom_types.fixed` — `Door` and `Quantity`

```fixed
cap Door of (State):                  // State inferred phantom (§5.9)
    Self.fn new(name: String) -> Self
    fn name -> String

fn unlock(door: is Door of Locked) -> is Door of Unlocked =
    Door.new(door.name)
```

- `State` is phantom → quantity 0 (Rule Q5.4). Erased entirely.
- `door` parameter: used once in the body, to read its name → quantity 1, demand `read`. The phantom-type change is reflected at the type level only; the result is built from the name, and nothing of `door` records its state.

This is the canonical case where QTT's erasure makes phantom-typed state machines truly zero-cost: the runtime data is identical to a single-state structure, with type-level distinction enforced at compile time.

### 10.3 `examples/11_properties.fixed` — `Bounded` constructor

```fixed
data Bounded of (N is Numeric + Ord, lo: N = 16, hi: N = 24):
    Bounded(value: N)
    prop inRange: forall (b: Self) -> b.lo <= b.value && b.value <= b.hi

let x = Bounded.Bounded(5) is Bounded of (i64, 0, 10)   // ascription, spec/type_system.md Rule 5.11
let result = x.value + x.lo                     // x.value: runtime read; x.lo: compile-time constant
```

- `lo` and `hi` are `of` value-params → quantity 0 (Rule Q5.3).
- `x.lo` in `x.value + x.lo` is a quantity-0 read in a runtime arithmetic context. Per Rule Q6.2, the typer **materialises** `x.lo` as the compile-time constant `0` (from the type `Bounded of (i64, 0, 10)`). The arithmetic becomes `x.value + 0`, which the optimiser may further simplify.
- `x.value` is a regular runtime field of quantity ω (or 1 if `x` is consumed exactly once after).

## 11. Open questions

- ~~**OQ-Q1 — Multi-shot handlers.**~~ Resolved 2026-12-28 with `spec/effects.md` OQ-E1: per-operation and uniform resumption contracts `linear`, `affine` and `multishot` (Rule Q5.11), with `resume` at quantity ω for `multishot` operations, immutable Perceus continuation cells built by lazy yield-bubbling (`spec/memory_management.md` §14), and the multi-shot resource ownership barrier of Rule Q7.6.d.

- ~~**OQ-Q2 — User-declared quantities on parameters.**~~ Resolved in v0.3. Parameters stay unannotated. The way to demand FBIP is the function-level `fip fn` contract (§7.5), which the compiler checks against the inferred quantities. No quantity appears in the surface syntax.

- **OQ-Q3 — Closure-of-closure quantities.** Rule Q5.7's multiplication composes through one closure layer. For nested closures (a closure that returns a closure that captures the outer scope), the composition is straightforward by induction, but worked examples will reveal corner cases. Add concrete worked examples in v0.2 of this doc once the typer is implemented.

- **OQ-Q4 — Quantity polymorphism.** A truly generic `id : T -> T` could be quantity-polymorphic — the parameter's quantity equals the call site's. Idris 2 has limited quantity polymorphism; Fixed has so far inferred everything. The shared baseline with exclusive clones (Rule Q9.3) gives ownership polymorphism without syntax; whether anything beyond that is needed waits for benchmark code.
- ~~**OQ-Q7 — Version cap.**~~ Closed in v0.5. There is no version cap: exclusive versions are clones under the one size budget of `spec/compilation_model.md` Rule CM5.3, and a function larger than the budget has only its shared version. The budget's value is to be measured (OQ-CM3).

- **OQ-Q5 — Resolved 2026-12-18.** Effect rows carry no usage quantities. The declaration constrains control flow per invocation (Rule E3.5). QTT tracks continuations, handler captures and values independently (Rule Q7.4).

- **OQ-Q6 — A signed sum that may overflow.** Decided on 2026-12-29: unsigned checked `+` is cut into runs, and the whole loop runs again in order after any failure (Rule Q5.13.c.1). Open: signed checked `+`, where another grouping can overflow though the loop in order does not, and the reverse (`formal/Fixed/Reduce.lean`, `signed_differs`), so a run must also say how low and how high its sums went. It stays in order. Checked `*` does too: a factor of 0 after an overflow gives a product that fits (`product_differs`).

## 12. Cross-references

| Document | Relationship |
|---|---|
| [`spec/syntax_grammar.ebnf`](syntax_grammar.ebnf) | Syntactic forms whose bindings are governed by these rules |
| [`spec/type_system.md`](type_system.md) | Rule 4.1, §5.9, Rule 6.1, §7.3.b — type-level rules referenced here |
| [`spec/properties.md`](properties.md) | Static verification of `prop` bodies; this doc states they are quantity 0 and excluded from the compiled artifact (Rule Q5.5) |
| [`spec/effects.md`](effects.md) | Effect-row composition and resumption contracts (`spec/effects.md` §3.5); this doc fixes `resume`'s quantity by contract (Rule Q5.11) and the resource barrier (Rule Q7.6.d) |
| [`spec/pattern_matching.md`](pattern_matching.md) | Match desugaring; pattern bindings (Rule Q5.8) follow standard rules |
| [`spec/memory_management.md`](memory_management.md) | Demand and exclusivity × lifetime class decide RC and reuse: exclusive → move and reuse in place; shared ∧ `Heap`/`Region` → dup/drop and `rc == 1` reuse; `0` → erased. Multishot continuation cells, handler snapshots and yield-point barriers are §14 there. M10 also computes the escape facts and classes of §20 there |
| [`spec/compilation_model.md`](compilation_model.md) | The baseline version demands are inferred on; clones (Rule Q9.3); the table convention (Rule Q4.1.e) |
| [`spec/cost.md`](cost.md) | Cost props: `releases` is defined on `exclusive` parts |
| [`docs/references/scala3-compiler-reference.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/references/scala3-compiler-reference.md) | The Recheck pattern (§5.4) that this pass adopts |
| [`docs/plans/implementation-plan.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md) | Phase 3 deliverable: `qtt/QuantityChecker.scala` (Recheck phase) |
