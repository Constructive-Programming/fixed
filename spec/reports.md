# Fixed Reports: Coverage, Cardinality and the Tool Interface

> Part of the [Fixed specification guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/specification.md) · [documentation guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/README.md).

**Status:** Draft v0.2.52
**Specifies:** two analyses the compiler runs and reports — coverage of code by verification, and cardinality of types — the report of what the link step chose, the files a build reads besides its sources, the interface external tools use, and the exit codes of every command.
**Last revised:** 2026-12-31
**Why this document exists.** Both analyses were proposed as optional plugins. Both turned out to be things the compiler needs for itself: counters are the input of measured selection and specialisation (`spec/properties.md` Rule P7.9), and counting inhabitants is already done three times (exhaustiveness, generators, layout). They are therefore compiler passes with reports, and tools outside the compiler read those reports and the package interface. The decisions are recorded in `docs/decisions/P5-reports-and-tools.md`.

**Changes from v0.2.51.** Rule RP4.1: `Rounding` in a row adds no outcome (`spec/effects.md` Rule E3.6.k).

**Changes from v0.2.50.** Rule RP5.5: `E064`, class 16, a choice point whose candidates give different results and that the program does not choose between (`spec/type_system.md` Rule 6.5.5.a).

**Changes from v0.2.49.** Rule RP5.5: `T036`, a `build` of codata used before its result, the next free number, class 6.

**Changes from v0.2.48.** Rule RP5.5: `E115`, an `else` on a requirement that cannot be tested, the next free number, class 8.

**Changes from v0.2.47.** Rule RP5.5: `W108` also reports an `assume prop` in a satisfaction that names a prop of a capability of its own package which the prover shows for the type.

**Changes from v0.2.46.** Rule RP5.5: `W116` no longer reports a satisfaction that breaks a prop of a capability of its own package; that is `E102` (`spec/properties.md` Rule P3.1.a).

**Changes from v0.2.45.** Rule RP5.5: `W116` also reports a law of a capability of another package.

**Changes from v0.2.44.** Rule RP5.5: `W116` also reports a law of a prelude capability that a program's satisfaction leaves open.

**Changes from v0.2.43.** The notes on the implementation name the files where they are now (`docs/plans/architecture.md`). No rule changes.

**Changes from v0.2.42.** Rule RP4.1: a function without `Diverge` is total also where data or an effect gives it itself (`spec/type_system.md` Rule 7.4.n). No count changes.

**Changes from v0.2.41.** Rule RP5.5: `W119`, an advisory warning when a parameter fixes a concrete type or capability intersection more tightly than the function needs, with verified suggested signatures and machine-readable `edits` in `--format json` output (`warnings`); controlled by `--warn-parameter-specificity=<off|default|all>` and `--no-warn-parameter-specificity` (`docs/plans/parameter-specificity.md`).

**Changes from v0.2.40.** §5.4: `--explain-memory` names each unproved arithmetic site that blocks fold fusion as `unproved Overflow at line:col` or `unproved DivideByZero at line:col` (`spec/memory_management.md` §19).

**Changes from v0.2.39.** Rule RP5.5: `E083` now also reports declaration conflicts of resumption contracts (uniform effect modifier versus operation modifier, explicit modifier on an abortive `-> !`, abortive operation in a `linear effect`) besides a declared linear operation violating direct tail resumption; `E072` also covers the multi-shot resource barrier (`spec/quantities.md` Rule Q7.6.d); `E085` covers a borrowed resource captured by an escaping multi-shot continuation.

**Changes from v0.2.38.** Rule RP5.5: `ship --dev` for a GPU target is `B004`.

**Changes from v0.2.37.** Rule RP5.5: `E114`, a constant without a value, the next free number, class 8.

**Changes from v0.2.36.** Rule RP5.5: `T035`, a recursive function without the mark `rec`; `W117`, recursion; `W118`, a `rec` that is not needed; the next free numbers.

**Changes from v0.2.35.** Rule RP4.3: that use of the count is built.

**Changes from v0.2.34.** Rule RP5.5: `E085` is a borrowed resource or payload that a closure keeps too long (`spec/quantities.md` Rules Q7.6.b and Q7.6). A closure that outlives a handler is no error any more, since its type names the effect (`spec/effects.md` Rule E5.5.a). Rule RP4.1: a function type without a `with` clause in a parameter counts as before, without the row variable that it now has.

**Changes from v0.2.33.** Rule RP4.3: layout uses the count (owner's decision of 2026-12-27; `spec/compilation_model.md` Rule CM3.9, not built). The rule said that it does not.

**Changes from v0.2.32.** Rule RP5.5: `W116`, a satisfaction that leaves a prop of its capability open, the next free number.

**Changes from v0.2.31.** Rule RP5.5: `W115`, a constant that the compiler could not compute, the next free number.

**Changes from v0.2.30.** Rule RP5.5: `E113`, a lane of a `par` that may not run in parallel, joins class 14, and `P020`, a `par` without a call or without two to eight arguments to compute, class 4 (`spec/quantities.md` Rule Q5.13.e.1).

**Changes from v0.2.29.** Rule RP5.5: `E112` also stands for a law of `Updating` or `Grid` that is not shown (`spec/stdlib.md` Rule S4.16.i).

**Changes from v0.2.28.** Rule RP5.5: `W070`, a value a block drops (`spec/quantities.md` Rule Q5.10.a), joins the warning codes.

**Changes from v0.2.27, twenty-second part.** Rule RP5.5, classes 8 and 9 (owner's decision of 2026-12-16, "point 3: A"; the coordinator's queue, item 55): the compiler's `T018` and `T020` are renumbered `E093` and `E091`, the specs' numbers, and retired; no error is numbered differently by the compiler and the specs any more, so the sentence that said so is gone.

**Changes from v0.2.27, twenty-first part.** Rule RP5.5: `W114`, a `fip fn` the `fip` check could not lower and so did not check (`spec/memory_management.md` Rule MM18.1.a), the next free number.

**Changes from v0.2.27, twentieth part.** Rule RP5.5, class 8: `E084` says it is not built.

**Changes from v0.2.27, nineteenth part.** Rule RP5.5, class 9: `E099` (a struct pattern that names a field twice, `spec/pattern_matching.md` Rule M3.6.c) is new and built.

**Changes from v0.2.27, eighteenth part.** Rule RP5.5, class 8: `E096` (a handler clause or a call that fits several instances of one effect and names no alias, `spec/effects.md` Rules E6.1.a, E6.1.b) is given its class; it keeps its number.

**Changes from v0.2.27, seventeenth part.** Rule RP5.5, class 8: `E086` (a handler clause that names an alias of several effects, `spec/effects.md` Rule E4.5.c.1) is new, in place of the `E097` that rule gave; `E097` stays the pattern code of class 9.

**Changes from v0.2.27, sixteenth part.** Rule RP5.5, class 9: `E094` is retired; a guard that is not `bool` is `T002`, class `6` (`spec/pattern_matching.md` Rule M5.6.a).

**Changes from v0.2.27, fifteenth part.** Rule RP5.5, class 9: `E090` also for a refutable pattern in a handler clause, a `return` clause or a do-bind (`spec/pattern_matching.md` Rule M10.1).

**Changes from v0.2.27, fourteenth part.** Rule RP5.5, class 9: `E090` (a refutable pattern in a `let`, `spec/pattern_matching.md` Rule M4.3) is built.

**Changes from v0.2.27, thirteenth part.** Rule RP5.5, class 9: `E095` (or-pattern alternatives that bind different names) is built, and `E097` is new (variant patterns of two data types at one place of a value typed by bounds, `spec/pattern_matching.md` Rule M6.1).

**Changes from v0.2.27, twelfth part.** `T011` also for a variant pattern on a value typed only by a bound, where the data type satisfies the bound in two ways that give the pattern different types (`spec/stdlib.md` Rule S4.9.d).

**Changes from v0.2.27, eleventh part.** `T034`: a capability with one type parameter is not `Part`-less; the report has a hint.

**Changes from v0.2.27, tenth part.** `W113`: at a block whose body runs only, a replaced static member's too, which was `B005`.

**Changes from v0.2.27, ninth part.** Rule RP5.5: `T034` (class 6), `Part` in a capability whose `of` clause has no non-phantom type parameter (`spec/type_system.md` Rule 5.3), the next free number.

**Changes from v0.2.27, eighth part.** Rule RP5.5: `W113`, a program's satisfaction that replaces a built-in member of a primitive or prelude type, the next free number; `E066` also for a replaced member of `Numeric`, `Limits` or `Float` on a primitive, `B005` for a replaced static member (`spec/stdlib.md` §5).

**Changes from v0.2.27, seventh part.** Rule RP5.5: the `B005` of the sixth part is gone: the backend compiles a capability's default bodies (`spec/type_system.md` Rule 6.1).

**Changes from v0.2.27, sixth part.** Rule RP5.5: `B005` also for a satisfaction whose `eq`, `lt`, `le` or `compare` is a program's capability's default body, which the backend does not compile yet (`spec/stdlib.md` Rule S4.8.a).

**Changes from v0.2.27, fifth part.** Rule RP5.5: a float's block that reaches `Substitutive` is `E109` alone, without `W112` (`spec/stdlib.md` Rule S4.9.f).

**Changes from v0.2.27, fourth part.** Rule RP5.5: `W112`, a program's own satisfaction of `Eq`, `StrictPartialOrd`, `PartialOrd` or `Ord` on a primitive type, the next free number; `E109` also for such a satisfaction that reaches `Substitutive` (`spec/stdlib.md` Rule S4.9.f).

**Changes from v0.2.27, third part.** Rule RP5.5: `E109` no longer refuses a declared `Substitutive` for its order; `W108` also for an `assume prop` of a law that holds by construction (`spec/stdlib.md` Rules S4.7.b, S4.8.a).

**Changes from v0.2.27, second part.** Rule RP5.5: `E109` at the site of a read of a declared `Substitutive` type's structure that is not through a parameter of its owner (`spec/stdlib.md` Rule S4.7.b).

**Changes from v0.2.27.** Rule RP5.5: `E109` also names a member that a derived field accessor serves, a member of another type that reads the structure, and a function over a holder (`spec/stdlib.md` Rule S4.7.b).

**Changes from v0.2.26.** Rule RP5.5: `E112`, a law of a declared order that the prover neither proves nor refutes and that no `assume prop` names (`spec/stdlib.md` Rule S4.8.a), is class `11`, the next free number: no code had this meaning.

**Changes from v0.2.25.** Rule RP5.5: `E111`, a data invariant that the prover refutes or does not show where a value is built (`spec/properties.md` Rule P3.2.a), is class `11`. The props' decade `E10x` is full, so it takes the first free number *(author's choice)*.

**Changes from v0.2.24.** `W063`, a constructor pattern with a literal field against a type with a declared `Eq` (`spec/pattern_matching.md` Rule M3.4.d).

**Changes from v0.2.23.** Rule RP5.5: `E109` (class 11), a declared `Substitutive` whose reader of the structure performs effects or lacks a proved or assumed prop of its substitution, or whose type has an order (`spec/stdlib.md` Rule S4.7.b).

**Changes from v0.2.22.** Rule RP5.5: `T033` (class 6), a value of the float subset `Ordered` built other than by `ordered()`, and `E098` (class 9), a float literal pattern on a plain float (`spec/stdlib.md` Rule S4.9.g, `spec/pattern_matching.md` §3).

**Changes from v0.2.21.** Rule RP5.5: the compiler reports `W060`, a declaration that hides a prelude name (`spec/type_system.md` Rule 4.3.a); the number has that one meaning.

**Changes from v0.2.20.** Rule RP5.5: `W062`, a qualified call of a member the receiver's bound excludes (`spec/type_system.md` Rule 6.2.e, owner's decision of 2026-11-30, item 3), joins the warning codes.

**Changes from v0.2.19.** Rule RP5.5: `E105` is retired (owner's decision of 2026-11-30, item 2; `spec/properties.md` Rule P10.3); its number is never reused.

**Changes from v0.2.18.** Rule RP5.5: `E103` also covers a call in a prop body that keeps `Overflow` or `DivideByZero` (`spec/properties.md` Rule P4.2, owner's decision of 2026-11-30, item 6).

**Changes from v0.2.17.** Rule RP5.5 (owner's decision of 2026-11-26, "The sum of capabilities", items 4 to 6; `spec/type_system.md` Rules 6.2.c, 6.2.g, 6.2.h): `E069`, a merge item or a statement of equivalence that cannot hold, is class `6`; `E108`, a type passed to a merging bound without a proved or assumed equivalence, is class `11`; `E068` now means two bodies of one member not shown equivalent; `W061`, a merge item that no use takes, joins the warning codes.

**Changes from v0.2.16.** Rule RP5.5 (owner's decision of 2026-11-26, "The sum of capabilities"; `spec/type_system.md` Rules 6.2.b and 6.2.c; `spec/properties.md` Rule P10.2): `E104` is retired, since props never conflict; `E067`, a name that several members answer to and the arguments do not decide, is class `5`; `E068`, two bodies for one member of a type, is class `6`; `W069`, a child's member that no argument tells apart from its parent's, joins the warning codes. `T013`, the diamond rule's incompatible inherited signatures, is retired with that rule; its number is never reused.

**Changes from v0.2.15.** Rule RP5.5: `E103`, an integer operation of a prop body not shown free of `Overflow` or `DivideByZero` (`spec/properties.md` Rule P4.2), is class `10`, malformed prop, and among the codes the compiler emits.

**Changes from v0.2.14.** Rule RP5.5: `W109` is retired (a counterexample to an `assume prop` is `E102`, owner's decision of 2026-11-26); its number is never reused.

**Changes from v0.2.13.** Rule RP4.1.b: a finite power is exact up to a printable size; Rule RP4.1.c: a recursive step multiplies the base variants' count by its tier (from the other session's commit `38dec3d`).

**Changes from v0.2.12.** Rule RP5.5: the props line counts the four statuses (`props: P proved, A assumed, O open, F failed`, `spec/properties.md` Rule P7.7.b); `W108` and `W109` join the table of warning codes; `E100` and `E106` are among the codes the compiler emits.

**Changes from v0.2.11.** Applies decision P8 (`docs/decisions/P8-pbt-repositioning.md`) as the owner amended it on 2026-11-25: the specification status `tested` is retired (Rule RP3.2); execution coverage comes from `fixed test --coverage` and instrumented runs (Rules RP3.2–RP3.4); Rule RP3.5 serves the falsifier; Rule RP4.3 cites finite enumeration in the prover (`spec/properties.md` Rule P7.3); Rule RP5.4 drops results obtained under another binding; Rule RP5.5 lists the commands of P8 (`fixed compile`, `link`, `ship`, `release`; `fixed falsify`, `test`, `bench`), retires `--no-pbt`, `--strict-pbt` and `fixed verify`, and keeps class `19` for `fixed falsify`.

## 1. Scope

This document specifies coverage (§3), cardinality (§4), and the tool interface with the files and reports it reads (§5). It does not specify the report of `spec/memory_management.md` §19, to which `spec/compilation_model.md` Rule CM5.8 and `spec/cost.md` Rule CT6.4 add; it only places the new reports in the same family.

## 2. Dependencies

- `spec/properties.md` — §7 (verification, statuses), Rule P7.3 (finite enumeration), Rule P7.8 (lanes), Rule P7.9 (measurement and PGO), §8 (the falsifier and its generators), Rule P9.2 (`unreachable` discharge).
- `spec/compilation_model.md` — clones (§5), the interface tier (Rule CM7.1), choice points (Rule CM8.1), usage summaries (Rule CM8.3), selection at link (Rule CM8.4), the lock file (Rule CM8.5), the profile file (Rule CM8.6).
- `spec/cost.md` — Rule CT8.2 (measured objectives and static fallback).
- `spec/pattern_matching.md` — §6 (exhaustiveness).
- `spec/type_system.md` — §6.4 (refinement capabilities), §6.5 (representation selection), Rule 6.5.5 (disambiguation).
- Implementation plan, Phase 6 (profile data).

## 3. Coverage

### 3.1 Regions (Rule RP3.1)

A **region** is a piece of source whose execution is worth counting: a function or method body; each arm of a `match`; each branch of an `if`; each handler clause; each lambda body.

Not regions: `prop` bodies (quantity 0, `spec/properties.md` §4.1); erased code (demand `0`); members the compiler derives.

A region is identified by its declaration and its ordinal within it, so its identity survives edits elsewhere in the file.

### 3.2 Two questions, two statuses (Rule RP3.2)

Line coverage answers one question badly. Fixed separates two.

**Was the region executed?** Each region has an *execution status*:

| Status | Meaning |
|---|---|
| `unreachable` | A prop in the facts lane (`proved` or `assumed`, `spec/properties.md` Rule P7.8) discharges every path to it (Rule P9.2). It is not counted in any total. |
| `executed` | Its counter is non-zero after `fixed test`, `fixed bench` or an instrumented PGO run executed. |
| `not executed` | Otherwise. |

**Is the declaration constrained by a property?** Each function and member has a *specification status*: the strongest status (`proved`, then `assumed`, the order of `spec/properties.md` Rule P7.7) among the accepted props whose body calls it, or calls a function that (transitively) calls it. A declaration reached only by open props is `open`; one no prop reaches is `unconstrained`.

The two are independent. The static prover does not look inside function bodies (Rule P7.2), so a `proved` prop constrains a function without executing any region of it; and a region can be executed by a test that asserts nothing about it.

### 3.3 Counters (Rule RP3.3)

In `fixed test`, `fixed bench`, a build instrumented for PGO profiling, and the falsifier build, the compiler puts a counter at the entry of every region. Counters are inserted in the Core of the baseline version, before specialisation, so every clone carries the counters of the regions it copies, labelled with its key (`spec/compilation_model.md` Rule CM5.1).

The same build counts, per call site, which clone key the call requested, and, per choice point (Rule CM8.1), how often each capability method was called on its values.

These counters are the **demand side of the measurement lane** (`spec/properties.md` Rules P7.8, P7.9). The run writes them to the profile file (Rule CM8.6): the request counts are the measured `weight` of Rule CM5.4, and the per-method counts are the measured `usage` of `spec/cost.md` Rule CT8.2. They choose among alternatives that are all correct; no count licenses a fact. Benchmark/test counters rank below a production profile's (Rule P7.9.d). The counters of the falsifier build serve only Rule RP3.5 and are not written to the profile file.

Instrumentation must not disable a mandatory specialisation (Rule CM5.5): a fused loop keeps the counters of the step bodies it contains.

### 3.4 What the report shows (Rule RP3.4)

`fixed test --coverage` prints, and with `--format json` emits:

- per region: execution status and count, in total and per version (baseline and each clone key);
- per declaration: specification status and the props that give it;
- totals: regions executed over regions reachable, and declarations by specification status.

This report is specified here so that the counters and the statuses have one definition. State of the implementation: `docs/plans/implementation-plan.md`.

### 3.5 Counters as a generator input (Rule RP3.5)

The falsifier (`fixed falsify`, `spec/properties.md` §8) may use region counters to prefer inputs that reach regions not yet executed. This is permitted, not required, and gives no status.

## 4. Cardinality

### 4.1 The count (Rule RP4.1)

The **cardinality** of a type is the number of values it has. For a finite type the count is exact, up to the printable size of Rule RP4.1.b. Above the finite tier the report gives a **structural estimate**, not a cardinal number: every countably infinite type has the same cardinality, so the count records how the space is built — a sum, a product, a power, or an unbounded number of factors — because that is what the report compares. The estimate is the four-term polynomial of Rule RP4.1.a.

- A sum adds: a `data` type's cardinality is the sum over its variants.
- A product multiplies: a variant's cardinality is the product over its fields.
- A function type exponentiates: `|A -> B| = |B|^|A|`, evaluated in the carrier of Rule RP4.1.a. The expression is exact in Fixed for a function without `Diverge` in its row, because such a function is total and pure: there is no non-termination and no exception to add (`spec/type_system.md` Rules 7.4.h, 7.4.i and 7.4.n).
- A row adds outcomes to the result (owner's decision, fourth round of P6): `|A -> B with R| = (|B| + outcomes(R))^|A|`. `outcomes(R)` is the sum over the abortive effects of `R`, and an abortive effect counts the sum, over its operations, of the count of the operation's arguments, since a call that performs the operation ends with those values in place of a result. So `Diverge` gives 1 (the call may not return, `spec/type_system.md` Rule 7.4.h), `Overflow` 1 and `DivideByZero` 1 (the position is hidden from the program, `spec/effects.md` Rule E3.6.j), `Fail of E` gives `|E|`, and `Decode` gives `|u64|`, the offset its handler receives (`spec/stdlib.md` Rule S3.7.a). `Rounding` gives 0: it has no operation, so no call ends by it, and the value that the call returns is counted already. `bool -> bool` counts 4, and `bool -> bool with Diverge` counts 9. This is the **pure count** of the function: the total pure results, including the abortive outcomes, before any resumable effect is applied; `outcomes(R)` counts only the abortive effects. An effect removed by proof (`spec/effects.md` Rules E3.6.e to E3.6.e.3) is not in the row and adds nothing, so the count falls when an effect is proved away.
- An effect adds to the result: `A -> B with Fail of E` counts as `A -> (B + E)`. A function whose row contains an effect with a resuming operation (`Console`) counts as `ε₀` times its pure count: the count of the same function type with the resumable effects removed from the row, abortive outcomes still included. Each resumable effect contributes a factor `ε₀`; since `ε₀ · ε₀ = ε₀`, the row contributes one such factor. So `bool -> bool with Console` is `4ε₀`, `bool -> bool with Console + Diverge` is `9ε₀`, and `String -> bool with Console` is `ε₀ · ω = ε₀`. A resuming operation may run and resume arbitrarily many times, so the handler's meaning is an unbounded sequence of pure results; that is the `ε₀` tier. The unnamed row variable of a function type without a `with` clause (`spec/effects.md` Rule E8.5) counts as no effect; a written row variable keeps the count symbolic. The coefficient distinguishes functions whose pure count is finite. Where the pure count is infinite the coefficient is dropped and the function counts one `ε₀` (owner's decision, for now): this is a rule of this bullet, apart from the arithmetic of Rule RP4.1.b, where a product with `ε₀` keeps its coefficients.
- `String` counts as `ω` (countably infinite).
- A recursive type counts from its construction (Rule RP4.1.c): the count of its base variants times `ω` for a productive recursion with a finite label space per step (`Nat` is `ω`), a product of two independent recursive values is `ωⁿ` (`(Nat, Nat)`), and a recursion whose depth multiplies an infinite label space is `ε₀` (`List of String`).
- A refinement capability (`spec/type_system.md` §6.4) lowers the finite part when the prover can count its inhabitants: `u8 + between(0, 150)` is 151. Otherwise the count of the base type stands as an upper bound.

The function bullet is exact as an expression; the tiers evaluate it structurally. Above the finite tier, `ω^ω` is the `ε₀` tier, not the cardinal `2^ℵ₀`: the report measures the space a finite program can build, not the set of all mathematical functions. Rule RP4.1.b gives the power rules.

#### 4.1.1 The carrier (Rule RP4.1.a)

A count is a four-term polynomial

```text
a·ε₀ + b·ωⁿ + c·ω + d        a, b, c, d >= 0
```

The terms are the four **tiers**, highest first: `ε₀`, `ωⁿ`, `ω`, and the finite part `d`. `ωⁿ` is the **intermediate power tier**: it stands for `ω^k` for any finite `k > 1`, without recording or comparing the exponent. `ω²`, `ω³` and `ω^(2^32)` are the same tier, and the report prints it as `ωⁿ`.

`ε₀` is the least fixed point of `α ↦ ω^α`, the tier above every finite power of `ω`. It caps a construction whose number of factors is unbounded. It is a countable ordinal, not an uncountable cardinal, and it is a marker: the report does not claim that a type in the `ε₀` tier has more values than one in the `ωⁿ` tier.

**Why these four terms.** The tiers are a structural scale, not cardinal numbers. `ω` is one countably infinite factor (or a sum of countably many alternatives); `ωⁿ` is a finite product of at least two countably infinite factors; `ε₀` is a construction with unbounded multiplicative depth. All three are countable in the finite-program reading, and the report does not claim that one tier has more values than another in the set-theoretic sense. The order is the order of the constructions, which is what the report compares. For example, a data type with two `String`-only variants is `2ω`, while a variant with two `String` fields is `ωⁿ`; without the intermediate tier both would read `ω`, and the report could not tell the tagged sum from the product.

- Coefficients are kept because a sum is tagged: two countable alternatives (`2ω`) are not one countable space (`ω`), and collapsing them would lose the case count. Addition is componentwise.
- Finite powers are collapsed because the exponent is not a decision the report makes. Every finite product of countably infinite spaces is countably infinite, and recording `2^32` or a symbolic exponent costs space without changing which type has the larger state space. The tier keeps the distinction that matters: a product of countables (`ωⁿ`) ranks above a countable sum (`2ω`), because it has more independent infinite choices to narrow. That is the order a state-space report needs.
- `ε₀` caps unbounded degree. A finite polynomial cannot represent a construction whose number of factors is itself unbounded (`List of String`); the least fixed point of `α ↦ ω^α` is the smallest tier above every finite power, and it is countable, so it does not turn the estimate into an uncountable claim.
- `ε₀` does not absorb the lower terms: `ε₀ + 1` is above `ε₀`, and `2ε₀` is above `ε₀`. Keeping the coefficients makes addition distributive and keeps `a` meaningful.

**Order (Rule RP4.1.a.1).** Two numeric counts compare lexicographically by `(a, b, c, d)`: `ε₀` first, then `ωⁿ`, then `ω`, then the finite part. So `ωⁿ > 2ω`, `ε₀ + 1 > ε₀`, `2ε₀ > ε₀`, and `4ε₀ > 3ε₀`. For a finite count this is the ordinary numeric order. For the infinite tiers it is structural, not a cardinal inequality: the tiers themselves are countable ordinals. A count with a symbolic coefficient (Rule RP4.2) is not ordered unless the coefficients are provably ordered.

**Rendering (Rule RP4.1.a.2).** The report prints the polynomial in descending tier order, omitting zero terms and a coefficient of one: `0`, `1`, `ω`, `2ω`, `ωⁿ`, `2ωⁿ`, `ε₀`, `2ε₀`, `ωⁿ + 2ω + 1`, `ε₀ + ω + 3`. A finite count prints as its decimal value. The JSON form gives the four coefficients as numbers, or as symbolic expressions under Rule RP4.2, beside the rendered form.

#### 4.1.2 Arithmetic (Rule RP4.1.b)

Addition is componentwise:

```text
(aε₀ + bωⁿ + cω + d) + (a'ε₀ + b'ωⁿ + c'ω + d')
  = (a+a')ε₀ + (b+b')ωⁿ + (c+c')ω + (d+d')
```

Coefficients are natural numbers for a closed count and expressions in symbols under Rule RP4.2; they are never absorbed. This is the **natural sum**, not ordinal addition: `1 + ω` and `ω + 1` are both `ω + 1`. Zero is the empty sum and annihilates a product (`0 · x = 0`); one is the finite `1` and preserves it (`1 · x = x`).

Multiplication is bilinear over the tier table:

| × | 1 | ω | ωⁿ | ε₀ |
| --- | --- | --- | --- | --- |
| 1 | 1 | ω | ωⁿ | ε₀ |
| ω | ω | ωⁿ | ωⁿ | ε₀ |
| ωⁿ | ωⁿ | ωⁿ | ωⁿ | ε₀ |
| ε₀ | ε₀ | ε₀ | ε₀ | ε₀ |

Multiply the coefficients and add every contribution to its output tier. Written out, the product of `aε₀ + bωⁿ + cω + d` and `a'ε₀ + b'ωⁿ + c'ω + d'` is:

```text
ε₀: a·a' + a·(b' + c' + d') + a'·(b + c + d)
ωⁿ: b·b' + b·c' + c·b' + c·c' + b·d' + d·b'
ω:  c·d' + d·c'
1:  d·d'
```

In particular `2ω · 3ω = 6ωⁿ`, `ωⁿ · ω = ωⁿ`, and `(ωⁿ + ω)·ω = 2ωⁿ`. The `ε₀` row retains the coefficient (`2ε₀ · 3ω = 6ε₀`), so distributivity holds there too. The table is the tier operation, not ordinal multiplication: `ε₀ · ε₀` stays `ε₀` (with the coefficients multiplied), because `ε₀` is the cap.

Powers use the same table by repeated squaring on the four coordinates:

- `x^0 = 1` and `x^1 = x` for every count `x`, including `x = ε₀`.
- `ω^k = ωⁿ` and `(ωⁿ)^k = ωⁿ` for a finite `k > 1`; `ε₀^k = ε₀` for `k > 0`.
- An infinite base raised to an infinite exponent is `ε₀`: `ω^ω = ε₀`, `(ωⁿ)^ω = ε₀`.
- A finite base greater than one raised to an infinite exponent is `ω`: `2^ω = ω`. A base of `0` or `1` follows the identities `0^x = 0` (`x > 0`) and `1^x = 1`.
- A mixed sum raised to a finite power is multiplied out with the table; do not select its highest tier. `(1 + ω)^2 = 1 + 2ω + ωⁿ`, which prints `ωⁿ + 2ω + 1`.
- A power whose exponent is a finite bound the analysis cannot evaluate stays an expression with that bound; the report does not replace it with a guessed coefficient.

A finite base greater than one raised to a finite exponent is multiplied out exactly while the result stays printable: under a fixed cap of 200,000 bits, about 60,000 decimal digits. Past the cap the power is reported at the `ω` tier, because the report is a structural scale and cannot print a number no reviewer can read *(author's choice: the cap and the tier it falls to)*.

The arithmetic identities `b^0 = 1`, `b^1 = b`, `1^b = 1` and `0^b = 0` (`b` nonzero) hold for every tier.

#### 4.1.3 Collections and recursion (Rule RP4.1.c)

Count a collection from the model it denotes, not by iterating its recursive equation in the carrier. The equation alone cannot distinguish a fixed product from an unbounded number of factors; both eventually reach `ωⁿ`. The **label space** of a recursive step is the set of labels its constructors carry at that step — the element type of a `List`, the non-recursive field values of a variant. A finite label space and a finite number of recursive positions per step is `ω`; an infinite label space or an infinite number of recursive positions can reach `ε₀`.

- `List of A` is the type of finite sequences of `A`.
  - `List of !` is `1` (the empty list only).
  - `List of A` with `|A|` finite and at least `1` is `ω`: finitely many symbols per position, unbounded length.
  - `List of A` with `|A|` infinite is `ε₀`: the length is unbounded and each position ranges over an infinite set, so no finite power of `ω` bounds it.
- A tuple or a single-variant `data` type is a product: `(String, String)` is `ωⁿ`, a third `String` field in a variant does not change the tier, and `(bool, String)` is `2ω`.
- A `data` type whose variants are sums of products follows the same rules: a type with two `String`-only variants is `2ω`; a variant with two `String` fields is `ωⁿ`; a type with both contributes both terms.
- A concrete data type that denotes finite subsets or finite partial functions counts by that model. For a finite `A` with `n` values, the finite-subset type over `A` is `2^n`; for an infinite `A` it is `ω`, because a finite subset is a finite amount of data. A finite partial function with an infinite domain is `ω`, not the `ε₀` of the total function space. With a finite domain `D` and codomain `V`, each key is absent or holds a value, so the count is `(1 + |V|)^|D|`; a finite partial function from `bool` to `String` is `(1 + ω)^2 = ωⁿ + 2ω + 1`. A total function `A -> B` is the exponential of Rule RP4.1; it is not a finite partial function.
- A recursive type is counted by its construction: the count of its base variants multiplied by the tier of a productive step. `Nat` (`Z` and `S(prev: Nat)`) is `1 · ω = ω`: each step adds one constructor and the label space is finite; a base variant holding a `String` under such a step (`data Mixed: Stop(s: String), More(t: Mixed)`) is `ω · ω = ωⁿ`. A type with no base variant of its own, or whose base cannot be counted, is the tier alone. `(Nat, Nat)` is `ωⁿ`, because it is the product of two independent recursive values; a type with one `Nat` field is `ω`, not `ε₀`.
- Do not promote a type to `ε₀` merely because a field is recursive. Promotion requires unbounded multiplicative depth: the recursive equation must multiply an infinite label space at each step, as `List of String` does. A settled `Nat` used once stays `ω`; two independent uses multiply to `ωⁿ`; a consumer of a recursive value does not collapse just because its child is recursive.

Worked examples:

| Type | Count |
| --- | --- |
| `bool` | `2` |
| `String` | `ω` |
| a `data` type with two `String`-only variants | `2ω` |
| a variant with two `String` fields | `ωⁿ` |
| a variant with three `String` fields | `ωⁿ` |
| `(bool, String)` | `2ω` |
| `(Maybe of String, Maybe of String)` | `ωⁿ + 2ω + 1` |
| `bool -> String` | `ωⁿ` |
| `String -> bool` | `ω` |
| `String -> String` | `ε₀` |
| `i64 -> String` | `ωⁿ` |
| `bool -> bool with Console` | `4ε₀` |
| `bool -> bool with Console + Diverge` | `9ε₀` |
| `String -> bool with Console` | `ε₀` |
| `List of !` | `1` |
| `List of bool` | `ω` |
| `List of String` | `ε₀` |
| `Nat` | `ω` |
| `(Nat, Nat)` | `ωⁿ` |

### 4.2 Capability-bounded types are symbolic (Rule RP4.2)

A type variable bounded by capabilities (`x: T is C`) has no number: the representation is not the programmer's, and across a package edge it is never known. Its cardinality is a **symbol**, and the cardinality of a signature that mentions it is an expression in such symbols.

This holds for a named type parameter (bound per use) and for a type variable whose bound makes it a choice point (bound per link unit, Rule CM8.1) alike, with one difference: a choice point gets a number at application link. Before link, a package's interface and the report give the symbol; after link, the link report (Rule RP5.4) gives the number of the chosen type. The number describes the chosen representation and does not change the symbolic bound in the interface, which must stay valid for every choice.

Substituting a number for the symbol over-counts the implementations of a polymorphic signature, because a polymorphic function can only use what its bounds provide. The report therefore gives two things for a signature with bounded type variables:

1. the **symbolic bound**: the expression of Rule RP4.1 with the symbols left in place;
2. the **parametric count**, only where it is finite: the number of distinct terms of the result type that can be built from the parameters and the members of the bounds. It is finite when no member of the bounds can be applied to its own result without end. Otherwise the report says `law-bounded` and gives no number: counting terms up to the capabilities' props is not decidable in general.

The four-term normal form of Rule RP4.1.a is the closed form of that expression; while symbols remain, the report prints the expression and does not claim a tier order.

**An unbounded type variable admits no inspection.** `show`, `==` and `clone` on a value of an unbounded type parameter are type errors (`docs/decisions/P6-resolution-round-2026-11-20.md` D10), and diagnostics, which print any value, return nothing to the program (`spec/diagnostics.md` Rule DG3.3). So `T -> T` with `T` unbounded has one implementation, and the parametric count is as above. The alternative debated was universal `show` and `==`: every type variable would then count as bounded by `Show + Eq`, the count would still exist but would be the count for that bound, and every signature's count would grow. It was rejected.

### 4.3 Who uses the count (Rule RP4.3)

Counting inhabitants is one service with several users inside the compiler:

- exhaustiveness of `match` and of handler clauses (`spec/pattern_matching.md` §6);
- compile-time finite enumeration: when the product of a prop's binder cardinalities is finite and within the static prover's cutoff, the prover evaluates every combination statically (`spec/properties.md` Rule P7.3); a count with a nonzero infinite tier is never enumerable;
- layout (owner's decision of 2026-12-27): a type with fewer values than its bits can tell apart leaves patterns that a sum around it uses in place of a tag (`spec/compilation_model.md` Rule CM3.9). `Maybe of A` has `1 + |A|` values, and is as large as `A` if `A` leaves one pattern;
- the report below.

Layout reads the finite part of the count, of a primitive type and of a sum or product of such types. It does not depend on the prover, whose verdict can change with a time limit: a refinement lowers the count of the report and does not change a layout. (To do, `docs/plans/flat-values.md`: a bound written as a literal in a field's declaration, which needs no prover.) A type that is a cell keeps its link-unique tag (`spec/memory_management.md` Rule PR3.1).

### 4.4 The report (Rule RP4.4)

`fixed compile --explain-cardinality` prints, per `data` declaration, its state space, and per public signature, its implementation space, each as a finite number or a four-term count (Rule RP4.1.a), or as a symbolic expression with the parametric count where Rule RP4.2 allows one. `--format json` gives the same data, with the four coefficients beside the rendered form. The symbolic cardinality of every public declaration is part of the interface tier (`spec/compilation_model.md` Rule CM7.1), so two versions of a package can be compared.

## 5. The tool interface

**Implementation status.** This section and Rule RP4.4 describe the target interface. See [available commands and reports](https://github.com/Constructive-Programming/fixed/blob/main/README.md#available-commands-and-reports) for the current CLI, including supported output formats and the distinction between `props.lock` and the application lock.

### 5.1 Tools read; they do not plug in (Rule RP5.1)

The compiler has no plugin interface. An external tool reads:

- the **interface tier** of a compiled package, and the **body tier** where a package ships one (`spec/compilation_model.md` §7);
- the **reports**: `--explain-memory`, `--explain-cardinality`, `--explain-selection` (Rule RP5.4) and `fixed test --coverage`, each with `--format json`;
- the **lock file** and the **profile file** (Rule RP5.3).
- the **exit code** of every command (Rule RP5.5).

A tool that only reads cannot change what a program means or whether it compiles, and it does not break when a compiler pass changes.

### 5.2 When an analysis belongs in the compiler (Rule RP5.2)

An analysis is a compiler pass when a compiler decision consumes its result. Cardinality (Rule RP4.3) and cost (`spec/cost.md` §8) are passes for that reason. An analysis nothing in the compiler consumes stays outside it.

A way for a library to add a checked discipline to the type system (a third grading beside quantities and effect rows) is not specified.

### 5.3 The lock file and the profile file (Rule RP5.3)

An application build reads the following selection inputs when supplied.

- The **lock file** (`spec/compilation_model.md` Rule CM8.5) holds, per choice point bound at link, the satisfaction chosen, its score, objective identity, measured or fallback mode and fallback reason, and any pin the user wrote. It records no satisfaction site: every site is resolved at package compile (`spec/type_system.md` Rule 8.4.b). It is checked in.
- The **profile file** (Rule CM8.6), one per target, holds the measurements of `spec/properties.md` Rule P7.9: the supply side (`fixed bench`: cost of one call per capability method, satisfaction, size class and target; machine facts) and the demand side (PGO / `fixed bench` / `fixed test`: region, request and usage counters). Each record carries its source (`production`, `bench`, or `test`) and its target label.
- The **cost function** and its configuration (Rule CT8.2.a) are explicit linker inputs when the application overrides the default target CPU cycle objective.

Measurement happens separately in `fixed bench`, `fixed test` or an instrumented production run. Builds and continuous integration never re-measure. For a fixed toolchain and target, identical sources, dependencies, lock file, profile and cost function configuration (including function contents) give the same choices and clones. Ignore a profile for a different target. Without a matching profile use static demand weights and any compatible reference measurements under Rule CT8.2.

The link step writes the lock file. A choice or objective change appears in its diff. A viable user pin takes precedence under Rule 6.5.5. Checking in the profile is optional.

Tools read both files as they read the reports. A tool that rewrites the lock file (to pin a choice) changes a build input, as editing a source does; it does not plug into the compiler (Rule RP5.1).

### 5.4 The link report (Rule RP5.4)

`fixed link --explain-selection` (and the same flag on `fixed compile` and `fixed ship` of an application) prints, and with `--format json` emits, per choice point bound at link:

- the choice point: its declaration, the bound set and the usage vector the link step summed (Rule CM8.3), with the source of each usage number (production profile, benchmark/test run, or static weight);
- the objective identity and output unit, the scoring mode for the whole choice point and the reason for any static fallback,
- each candidate's viability, any failed contract, and its own cost claims alongside the capability's requirements (Rule CT6.1). For each viable candidate show its score and either the measured objective value with the per-member inputs, units and sources, or the static dimensions,
- the chosen satisfaction and the deciding rule (Rule 6.5.5), including whether an objective change excluded the previous choice from the tie preference,
- whether the choice differs from the one in the lock file before this link;
- the cardinality of the chosen type (Rule RP4.2);
- the facts-lane decisions that rest on `assumed` props (`spec/properties.md` Rule P7.8.a), with the props.

The report is the place to see why a representation was chosen; it is not needed to reproduce the choice, which the lock file records.

**Memory reports.** `fixed compile --explain-memory` (`spec/memory_management.md` §19) reports the exact unproved arithmetic sites when arithmetic effects block fold fusion, naming each as `unproved Overflow at line:col` or `unproved DivideByZero at line:col` from the final typer state over the step's span.

### 5.5 Exit codes (Rule RP5.5)

**Status: class list confirmed by the owner (2026-11-21), with `not supported yet` moved to `99`; number `13` is free** (`docs/decisions/P6-resolution-round-2026-11-20.md`, fourth round, decision 1). The commands are those of P8 as the owner decided them on 2026-11-25; `fixed verify` is retired, and its class `19` serves `fixed falsify`.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 18.

The exit code is the first thing a tool reads from a run, so it is specified here, with the other things tools read. No spec specifies the command line as a whole (`spec/properties.md` Rule P7.6 gives the verification flags); `docs/plans/implementation-plan.md` lists the commands and flags.

Every command uses this one table: the checker `fixed <file>...`, `fixed compile`, `fixed link`, `fixed ship`, `fixed release`, `fixed falsify`, `fixed test`, `fixed bench`, and a composition `a + b`. Exit code `0` means no failure. Every other exit code is the number of one **error class**. A command returns only the classes of the phases it runs.

| Exit code | Class | Where it arises | Diagnostic codes |
|---|---|---|---|
| `0` | no failure | — | none; warnings (`W…`, and `T005` where the typer reports a gap) and notes never set an exit code, and every command prints them, a build that succeeds included. |
| `1` | internal compiler error | any command | none: the compiler itself faulted (an uncaught exception, a failed assertion); it is also what the JVM returns for an uncaught exception |
| `2` | usage error | the command line, before any phase runs | none: an unknown command or flag, a missing or extra argument, flags that exclude each other, a `ship` flag `--target=`, `--cpu=`, `--sysroot=` or `--clang=` with an empty value, an input file that cannot be read |
| `3` | scan error | package compile: scanner | `E001`–`E009` |
| `4` | parse error | package compile: parser | `P001`–`P099` |
| `5` | name error | package compile: namer and typer | `T001`, `T003`, `T004`; `E063`, `E067` (a name that several members answer to, and the arguments do not choose between them, `spec/type_system.md` Rule 6.2.b) |
| `6` | type error | package compile: typer | `T002`, `T006`, `T007`, `T008`, `T010`, `T014`, `T022`, `T023`, `T024`, `T025`, `T027`, `T028`, `T029` (an empty list whose element type nothing fixes, Rule 5.10, or a data type's argument under a bound that nothing fixes, `spec/type_system.md` Rule 5.9.a), `T031`, `T032`, `T033` (an `Ordered` built other than by `ordered()`, `spec/stdlib.md` Rule S4.9.g), `T034` (`Part` in a `Part`-less capability, `spec/type_system.md` Rule 5.3, with a hint that names its type parameters), `T035` (a function that calls itself and is not written `rec fn`, `spec/type_system.md` Rule 7.4.h.2), `T036` (`build` used in the step of a codata `unfold` before the observation has a result, `spec/type_system.md` Rule 7.7.b); `E062`, `E065`, `E066`, `E068` (two bodies for one member of a type, whose equivalence is not proved, Rule 6.2.c), `E069` (a merge item or an equivalence that cannot hold, Rules 6.2.g, 6.2.h). `T013` is retired (2026-11-27) with the diamond rule; the number is never reused |
| `7` | ambiguous satisfaction | package compile: typer (`spec/type_system.md` Rule 8.4.b) | `E061`; `T011` |
| `8` | effect error | package compile: typer (effect inference) | `E080`, `E084` (an alias that mixes capabilities and effects, `spec/effects.md` Rule E4.5, not built), `E086` (a handler clause that names an alias of several effects, `spec/effects.md` Rule E4.5.c.1, not built), `E093` (a handler that misses an operation), `E096` (a handler clause or a call that fits several instances of one effect and names no alias, `spec/effects.md` Rules E6.1.a, E6.1.b), `E114` (a constant that has no value, since computing it aborts or reaches a limit, `spec/type_system.md` Rule 5.13), `E115` (an `else` on a requirement that cannot be tested at a call, `spec/effects.md` Rule E3.6.e.16); `T009`, `T016`, `T019` |
| `9` | pattern error | package compile: typer | `E090` (a refutable pattern in a `let`, a handler clause, a `return` clause or a do-bind, `spec/pattern_matching.md` Rules M4.3, M10.1), `E091` (a `match` that is not exhaustive), `E095` (or-pattern alternatives that bind different names, `spec/pattern_matching.md` Rule M5.5.a), `E097` (variant patterns of two data types at one place of a value typed by bounds, Rule M6.1), `E098` (a float literal pattern on a plain float, `spec/pattern_matching.md` §3), `E099` (a struct pattern that names a field twice, Rule M3.6.c). `E094` is retired (2026-12-08): a guard that is not `bool` is `T002`, class `6` (Rule M5.6.a); the number is never reused |
| `10` | malformed prop | package compile: typer and static prover | `E100`, `E103` (an integer operation or a call of a prop body not shown free of `Overflow` or `DivideByZero`, `spec/properties.md` Rule P4.2). `E105`, an override that does not imply its parent, is retired (2026-11-30, `spec/properties.md` Rule P10.3); the number is never reused. `E104` is retired (2026-11-27): props never conflict (`spec/properties.md` Rule P10.2); the number is never reused |
| `11` | prop failed | package compile: static prover; `fixed falsify` | `E102`; `E107` (an integer refinement not proved where it is established); `E108` (a type passed to a merging bound without a proved or assumed equivalence, `spec/type_system.md` Rule 6.2.g); `E109` (a declared `Substitutive` not met, `spec/stdlib.md` Rule S4.7.b, or declared on a primitive type, Rule S4.9.f); `E111` (a data invariant refuted or not shown where a value is built, `spec/properties.md` Rule P3.2.a); `E112` (a law of a declared order, of a size or of a monoid neither proved nor refuted nor assumed, `spec/stdlib.md` Rules S4.8.a, S4.16.i and S4.18.b) |
| `12` | quantity error | package compile: quantity inference | `E070`, `E072`, `E083` |
| `14` | `fip` contract, lane contract or the life of a borrow violated | package compile and the clones of a release link: effect, demand and memory inference | `E071`, `E110`, `E085`, `E113` (a lane of a `par` with an effect that does not abort, or that changes the count of a value made outside it, `spec/quantities.md` Rules Q5.13.e.1 and Q5.13.e.2) |
| `15` | cost bound not met | package compile: cost checker | `E120` (not reported yet: cost props are deferred to a future release, `spec/cost.md` §1) |
| `16` | no viable representation | selection, at package compile or application link | `E060`; `E064` (candidates that give different results, among which the program does not choose, `spec/type_system.md` Rule 6.5.5.a) |
| `17` | link error | application link | none yet: a package or symbol the link unit lacks, a lock file or profile file that cannot be read, or an invalid cost function or result |
| `18` | toolchain failure | `ship`, `link`: the toolchain, native or cross (`fixed ship --target=<triple>`) | `B004` (`clang` or another tool of the target missing or failed; a runtime function the `amdgcn` device runtime does not define, or `--stats`, `--dev` or a checked build for `amdgcn`; no GPU ISA given or reported by `rocminfo`; or no WASI sysroot for a wasm target: none of `--sysroot=`, `WASI_SDK_PATH`, `WASI_SYSROOT`); an output file that cannot be written |
| `19` | no generator | `fixed falsify` | `E101`, `E101a` |
| `20` | prop not proved | after the verifiers, under `--require-proved` | `E106` |
| `99` | not supported yet | package compile: a limit of the compiler, found by the namer, the typer or lowering | `T005` where the namer, or the check of structural recursion (a cycle with more assignments than it tries), reports it as an error; `T026`; `B002`, `B003`, `B005` |

**Several classes in one run.** The exit code is the smallest class number among the errors the run reported. The rule is deterministic and does not depend on the order in which diagnostics are printed. A phase that fails stops the phases after it, so the errors of one run come from the first phase that failed, or from the front end (scanner, parser, typer), which keeps going on partial input; the classes of errors in the program that the front end finds (`3` to `10`) come first and in front-end order, so the code names the first phase that failed. A limit of the compiler that the namer or the typer finds (`T005`, class `99`) ranks below them: an error in the program is fixed first. The application link and the runners (`fixed falsify`, `fixed test`, `fixed bench`) run only after a package compile that succeeded, and among their own classes the number decides. An internal compiler error outranks everything the run reported; a usage error stops the run before any phase.

**Standard output and standard error** (owner's decision of 2026-11-25). Every diagnostic of every command, usage and I/O errors included, goes to the standard error. The standard output keeps only what the command was asked for: the props line (`props: P proved, A assumed, O open, F failed`, `spec/properties.md` Rule P7.7.b) of a build that succeeds, the reports of `--explain-memory` (with `--format json`, the JSON document alone) and `--explain-effects`, and the checker's summary line per file (`<file>: parsed N top-level items; props: …`) *(author's choice)*. Any other command prints its summary line, when it prints one, on the standard error, so a failing build prints nothing on the standard output.

**Composed commands.** `a + b` runs `a`, then `b` only when `a` exited `0`. Its exit code is that of the first stage that did not exit `0`, or `0`. `fixed falsify + ship` with a falsified prop exits `11` and builds nothing.

**Range.** Classes take the numbers `1` to `64`; `21` to `64` are free for classes added later, and `65` to `125` are not used. The shell reserves `126` and above (`126` cannot execute, `127` not found, `128 + n` killed by signal `n`), so a class never collides with them. A run killed by a signal shows the shell's code, not a class. The exit code of a program that `fixed ship` built is the program's own and is not covered here: a run-time abort, such as an unhandled `Overflow` at `main` (status `101`, `spec/effects.md` Rule E3.6.j), is not a class.

**Resumption contracts (`E083` and `E072`, class 12).** For `E083`, name the effect and operation. Point to the declaration conflict (a uniform `linear`, `affine` or `multishot` effect with a conflicting operation modifier, an explicit modifier on an abortive `-> !` operation, or an abortive operation in a `linear effect`) or, for a declared linear operation, to the missing or non-tail resume, capture, or call that prevents verification. Identify the failing path or unresolved effect where available. Suggest a direct tail resume, or an ordinary or affine effect when general control is intended. Repeated operations are legal. For `E072`, report repeated or escaping uses of an affine continuation (`spec/effects.md` Rule E3.5.a, `spec/quantities.md` Rule Q5.11.a) and an owned `Resource of E` or `AffineResource` left live across a multishot operation, a call whose row contains a multishot operation, or a non-multishot row variable instantiated with such an effect (`spec/quantities.md` Rule Q7.6.d); suggest moving or borrowing the resource around the operation, or using a linear/affine effect. `E085` reports a borrowed resource captured by an escaping closure or escaping multi-shot continuation (`spec/quantities.md` Rule Q7.6).

**Classes and diagnostic codes.** A class is not computed from a code. Codes are grouped by origin: in the compiler, `E` for the scanner and a few later checks (`E064`, `E066`, `E067`, `E068`, `E069`, `E072`, `E080`, `E083`, `E090`, `E095`, `E097`, `E098`, `E099`, `E100`, `E102`, `E103`, `E106`, `E107`, `E108`, `E109`, `E110`, `E111`, `E112`, `E113`, `E114`, `E115`), `P` for the parser, `T` for the typer, `B` for the backend, and `W` for the warnings, as the specs number them (`compiler/src/main/scala/fixed/diagnostics/Reporter.scala`); in the specs, `E` codes, and `W` codes for warnings, by decade per document (`E06x` and `W060` satisfactions, selection and scope, `E07x` quantities, `E08x` effects, `E09x` patterns, `E10x` props, `E11x` memory, `E12x` cost). A class gathers codes by what the user must fix, which cuts across both: the `T` family spans six classes, and the `B` family two. Every code that is an error belongs to exactly one class, and a new code is given its class in this table when it is introduced.

**Warning codes** (owner's decision of 2026-11-25). A code is a `W` code if and only if the compiler reports it only as a warning, which never sets an exit code (class `0`). A flag that makes a warning an error would report it under an error code of its own *(author's choice)*; there is none. A `W` code keeps the number of the code it replaces (the table); a dated record in `docs/decisions/` or `docs/baselines/` keeps the old code. `T005` is not a `W` code: the namer and the check of structural recursion report it as an error (class `99`), and the typer's warning `T005` states a gap of the compiler, not a fault of the program *(author's choice)*.

| Code | Warning | Replaces | Rule |
|---|---|---|---|
| `W021` | a binder never used, unless its name starts with `_` | `T021` | `spec/quantities.md` Rule Q5.1 |
| `W081` | an unused declared effect | `E081` | `spec/effects.md` Rule E3.6.e.3 |
| `W060` | a top-level declaration that takes a name the prelude declares, and hides it in its package | — | `spec/type_system.md` Rule 4.3.a |
| `W061` | a merge item that no use takes | — | `spec/type_system.md` Rule 6.2.g |
| `W062` | a qualified call of a member that the receiver's bound excludes | — | `spec/type_system.md` Rule 6.2.e |
| `W063` | a constructor pattern with a literal field against a type whose `Eq` is declared: it compares structure, not `==` | — | `spec/pattern_matching.md` Rule M3.4.d |
| `W069` | a child capability's member that takes the parameter types of a parent's member of its name with another result: no argument tells them apart | — | `spec/type_system.md` Rule 6.2.c |
| `W070` | an expression of a block, not its last, whose value nothing uses | — | `spec/quantities.md` Rule Q5.10.a |
| `W092` | an unreachable `match` case, handler clause or `return(…)` clause | `E092` | `spec/pattern_matching.md` Rule M7.1, `spec/effects.md` §5.3 |
| `W108` | an `assume prop` the static prover proves (in a satisfaction, for its type), or of a law that holds by construction (`spec/stdlib.md` Rule S4.8.a), so `assume` is unnecessary | — | `spec/properties.md` Rule P7.1, step 4 |
| `W109` | *retired* (2026-11-26): a counterexample to an `assume prop` is `E102`; the number is never reused | — | `spec/properties.md` Rule P7.1, step 4 |
| `W111` | a `clone` not needed | — | `spec/memory_management.md` Rule MM5.5.a |
| `W112` | a program's own satisfaction of a capability that reaches `Eq` or `StrictPartialOrd` on a primitive type: the type has it in the whole program, and a float's laws fail at NaN; one per block, whatever the state of its laws, but not on a block refused by `E109` | — | `spec/stdlib.md` Rule S4.9.f |
| `W113` | a program's satisfaction that gives a built-in member of a primitive, `String` or a data type of the prelude a body, written or by its capability's default (`cap Loud extends Show` with `u8 satisfies Loud`): the type gets the program's member in the whole program, in place of the prelude's; one per block whose body runs (a default that another block's written body replaces is none), a static member's included; the hint names a wrapper `data` type | — | `spec/stdlib.md` §5 |
| `W114` | a `fip fn` the `fip` check has no code to read, so it is not checked: generic with no instance, refused by lowering for a reason that is not the contract (the reason is given), nested in a function nothing calls, or generic and nested; at its declaration, at build | — | `spec/memory_management.md` Rule MM18.1.a |
| `W115` | a constant the program uses whose value the compiler could not compute, with the reason; each use computes it; at its declaration, at build | — | `spec/compilation_model.md` Rule CM5.9 |
| `W116` | a satisfaction for which the prover neither shows nor refutes a prop of its capability (a refuted one is `E102`): the prop is open, and a call on a value known only by a bound does not use it; also a law of a capability of the prelude or of another package, one for each law; at the satisfaction | — | `spec/properties.md` Rules P3.1.a, P3.1.b |
| `W117` | recursion, which is discouraged, with the way to write it by `fold`, `para` or `unfold`; one for each cycle, at its first function | — | `spec/type_system.md` Rule 7.4.h.2 |
| `W118` | a `rec fn` that does not call itself | — | `spec/type_system.md` Rule 7.4.h.2 |
| `W119` | a parameter whose type fixes an unused capability in an intersection (expanding aliases for analysis only) or fixes a primitive used solely through capability members where a verified more general signature preserves typing, inferred caller types (including literals), selected members, effects, totality, refinements, props, quantities and ownership; advisory, with suggested signature and machine-readable `edits` in `--format json` (`warnings`). Enabled by default for high-confidence private functions (`--warn-parameter-specificity=default`); `--no-warn-parameter-specificity` or `--warn-parameter-specificity=off` disables it; `--warn-parameter-specificity=all` enables opt-in review of `pub` functions, uncalled private helpers, and conversion/formatting capabilities. An explicit type ascription in the body (e.g. `let x = x is u32`) retains an intentional concrete representation. | — | `docs/plans/parameter-specificity.md` |

The specs name further `W` codes that the compiler does not report yet: `W087`, `W106`, `W110`, `W120`.

## 6. Open questions

- **OQ-RP1 — Typed-tree access for tools.** A tool that needs the typed tree of a package's own source has no format to read (`spec/compilation_model.md` Rule CM7.4 serialises none). A JSON dump is the obvious candidate; wait for a tool that needs it.
- **OQ-RP2 — Specification status through capability tables.** A prop that calls a capability method constrains the requirement. Whether it also constrains each satisfying type's implementation is counted per (prop, satisfaction) pair when the prop is inherited (Rule P7.7.a), and not otherwise.
- **OQ-RP3 — Counter cost.** Region counters in fused loops cost a load and a store per step. Whether the falsifier build and `fixed test` need sampling instead is to be measured.
- **OQ-RP4 — Counting refinements.** Which refinement shapes the prover can count (intervals, finite sets) and which fall back to the base type.
- **OQ-RP5 — Format and merging of the profile file.** How several runs (test runs on several machines of one target, production samples) are merged, and how old records age out, is not specified.

## 7. Cross-references

| Document | Relationship |
|---|---|
| [`spec/properties.md`](properties.md) | Statuses (Rule P7.7), the verdict and its exit code (Rule P7.7.b, Rule RP5.5), compile-time finite enumeration (Rule P7.3), lanes (Rule P7.8), measurement and PGO (Rule P7.9), `unreachable` (Rule P9.2) |
| [`docs/decisions/P8-pbt-repositioning.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/decisions/P8-pbt-repositioning.md) | Repositioning of PBT as the owner amended it: retirement of `tested`, the falsifier, the split commands |
| [`spec/compilation_model.md`](compilation_model.md) | Clone keys label counters; request counters are the measured weight of Rule CM5.4; the interface tier carries cardinality; choice points (Rule CM8.1), summaries (Rule CM8.3), the lock file (Rule CM8.5), the profile file (Rule CM8.6) |
| [`spec/cost.md`](cost.md) | Rule CT8.2 reads the counters as usage; Rule CT8.1 viability is shown in the link report |
| [`spec/diagnostics.md`](diagnostics.md) | Rule DG3.3 keeps diagnostics out of the parametric count |
| [`spec/pattern_matching.md`](pattern_matching.md) | §6 exhaustiveness shares the inhabitant count |
| [`spec/type_system.md`](type_system.md) | §6.4 refinement capabilities lower the count; Rule 6.5.5 names the disambiguation rule the link report shows |
| [`spec/memory_management.md`](memory_management.md) | §19 is the first report of the family |
| [`docs/decisions/P5-reports-and-tools.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/decisions/P5-reports-and-tools.md) | The decision and the alternatives rejected |
