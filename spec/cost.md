# Fixed Cost Contracts

> Part of the [Fixed specification guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/specification.md) · [documentation guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/README.md).

**Status:** Draft v0.2.11. Cost props are **deferred to a future release** (§1); the compiler accepts none today
**Specifies:** what a cost contract bounds (steps, constructions, releases), how one is written (cost props, `fip`), the size index, how cost is inferred and verified, when a change to a contract is an ABI change, and how representation selection uses contracts and measured costs.
**Last revised:** 2026-12-30

**Changes from v0.2.10.** §8: zero viable candidates is the only error of selection about cost; `spec/type_system.md` Rule 6.5.5.a adds `E064`, which is not.

**Changes from v0.2.9.** §1 says what is deferred: cost props, their inference and their check wait for a future release (owner's decision of 2026-12-22). No rule changes.

**Changes from v0.2.8.** Rules CT4.1 and CT4.2 retain named props, use `is O(…)` for asymptotic bounds and ordinary comparisons for numerical contracts. Rule CT6.2 specifies the evidence each comparison needs. This resolves OQ-CT1.

**Changes from v0.2.7.** Rule CT4.2 uses one total-size threshold for all feasible input combinations and defines integer logarithms. Rule CT8.2 specifies measured objectives, fallback and the scope of score stability.

**Changes from v0.2.6.** A `fip` callee takes no shared input: such a call is refused (item 71).

**Changes from v0.2.5.** Applies decision P8 (`docs/decisions/P8-pbt-repositioning.md`) as the owner amended it on 2026-11-25: the status `tested` is retired (Rules CT6.1, CT6.2, CT6.5, CT8.1); the falsifier `fixed falsify` may find a counterexample to an exact bound and gives no status; `fixed bench` measures growth against an asymptotic bound (`W120`); usage comes from a production profile, then benchmark and test runs, then static weights (Rule CT8.2).

**Why this document exists.** In Fixed the programmer does not pick a data structure, so the source alone does not say what an operation costs: `get(i)` is constant on an array and linear on a list. Cost is therefore a **contract on capability members**. A representation that cannot meet a capability's contract cannot satisfy the capability; among those that can, the contracts, and measured costs where they exist, tell representation selection how they differ. The decisions behind this document are recorded in `docs/decisions/P3-cost-contracts.md`.

## 1. Scope

This document specifies:

- The three quantities a contract bounds, and why they do not depend on ownership, lifetime class or version (§3).
- Cost props and the `fip` modifier as the two ways to state a contract (§4).
- The size index and symbolic cost terms (§5).
- Inference of cost on Core, verification, and statuses (§6).
- Compatibility of contracts across versions of a package (§7).
- The use of contracts and measured costs in representation selection (§8).

It does **not** specify:

- A cost model for machine time. A step is an abstract unit (§3.1).
- Peak memory. `constructs` counts cells built, cumulatively; the high-water mark is a different analysis and is not specified (OQ-CT3).
- Contracts on plain functions beyond `fip`. They wait for function-level props (`spec/properties.md` §3.3).

**Deferred to a future release** (owner's decision of 2026-12-22). This document is the design for that release. Until then:

- A cost prop (Rule CT4.1) is an error in either form: `is O(…)` does not parse (`P014`), and the cost terms of a numerical bound are names not found (`T001`). A program states no bound on `steps`, `constructs` or `releases`.
- Nothing infers or checks a cost (§5, §6), `E120` and `W120` are not reported, and no compile records a bound that selection could refuse a candidate for (Rule CT8.1).
- The static fallback (Rule CT8.2) finds no bound on any member of a source build, so each counts as *other* (Rule CT8.3), the same for every candidate: contracts decide no choice there, and the selection report prints no claims.

Not deferred: `fip` and `fip(strict)` on a function declaration, which are built (`spec/memory_management.md` §18), and selection by measured costs (Rule CT8.2), which is built in part.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, items 43 and 7.

## 2. Dependencies and prior art

- `spec/type_system.md` — §6.1 (capability members), §6.5 (representation selection), §7.4 (derived `fold` / `unfold`: the only loops).
- `spec/quantities.md` — §4.1 (demands, `exclusive` parts).
- `spec/memory_management.md` — §11 (reuse), §18 (`fip`), §20.3 (Core).
- `spec/properties.md` — §3 (where props appear), §7 (verification, statuses).
- `spec/compilation_model.md` — the interface tier that carries contracts (Rule CM7.1), ABI changes (Rule CM6.7), choice points and their binding at link (Rules CM8.1, CM8.2, CM8.4), usage summaries (Rule CM8.3), the lock file (Rule CM8.5), the profile file and measured costs (Rule CM8.6).
- `spec/properties.md` — Rules P7.8 (lanes) and P7.9 (measurement via `fixed bench`, `fixed test`, and PGO).

Prior art, cited from general knowledge and not re-checked for this draft:

- Hofmann and Jost; Hoffmann, Aehlig, Hofmann — automatic amortised resource analysis (AARA, Resource Aware ML): polynomial bounds inferred by solving linear constraints that typing generates. Fixed needs less machinery than that, because its only recursion is `fold` and `unfold` (§6.1); AARA is the place to look if the simple inference proves too weak.
- Wang, Wang, Chlipala — TiML: cost bounds as indices in types, discharged by an SMT solver. The model for §6.2's static path.
- Danielsson's `Thunk` monad and the Agda developments that follow it (cost monads, complexity signatures) — bounds certified by hand-written proofs. Fixed takes the idea of a bound in the interface and not the proof burden.
- Lorenzen, Leijen, Swierstra — FP²: `fip` and `fip(n)`, of which the allocation contract here is the symbolic generalisation.
- Okasaki — amortised bounds do not survive sharing. The reason Rule CT3.4 ties in-place bounds to exclusive ownership.
- The complexity requirements the C++ standard places on containers and iterator categories — cost as part of an interface.

## 3. What a contract bounds

### 3.1 Steps (Rule CT3.1)

A **step** is one of: a call of a function, method or closure; a primitive operation; a constructor application; a `match` or `if` dispatch.

`steps(m)` is the number of steps one call of `m` performs, including the steps of everything it calls.

### 3.2 Constructions (Rule CT3.2)

`constructs(m)` is the number of **cells** one call of `m` builds, including the cells built by everything it calls: constructor applications whose result is a reference (`spec/compilation_model.md` Rule CM3.3), closures with captures, and strings it creates. Nullary variants and immediates build no cell.

`constructs` does not say where a cell is placed. That is decided at each call site by the destination and its lifetime class (`spec/memory_management.md` §5, §7.1): the same construction is a bump of a data stack for one caller and a heap allocation for another.

### 3.3 Releases (Rule CT3.3)

For each parameter part on which `m` has an `exclusive` demand (`spec/quantities.md` Rule Q4.1.a), `releases(m)` counts the constructions of `m` that reuse a cell of that part when the caller exclusively owns it (`spec/memory_management.md` §11). `releases(m)` without a part is the sum over all parts.

By definition `releases(m) ≤ constructs(m)`.

### 3.4 Allocation at a call site (Rule CT3.4)

A contract states `constructs` and `releases`. Neither depends on what the caller owns. The compiler derives the cells a call actually takes from its destination:

| The caller passes the `exclusive` parts as | Fresh cells |
|---|---|
| exclusively owned | `constructs(m) − releases(m)`, guaranteed |
| shared, `Heap` | between that and `constructs(m)`, decided at run time by the `rc == 1` test (Rule PR6.3) |
| shared, any other class | `constructs(m)` |

This is why no quantity or ownership appears in the surface syntax (`spec/quantities.md` OQ-Q2): the contract is about the callee, and the call site supplies the rest.

A `fip` callee takes no shared input: a call that cannot give it exclusively refuses (`spec/memory_management.md` Rule MM18.3), so it costs `constructs(m) − releases(m)` only.

An in-place bound (`constructs(m) − releases(m) ≤ 0`) holds only for callers that exclusively own the input. For the same reason an amortised argument is valid only there: a shared value can be used again after the expensive step.

### 3.5 Contracts do not depend on the version (Rule CT3.5)

Witness operations (`spec/compilation_model.md` §4), reference-count operations and diagnostics (`spec/diagnostics.md` Rule DG3.3) are not steps and build no cell. A call that the link step binds to a chosen satisfaction (`spec/compilation_model.md` Rule CM8.2) costs what a direct call costs. A contract therefore says the same about a function's baseline version and about each of its clones. What a clone saves is the plumbing, which a contract does not count and the reports of `spec/memory_management.md` §19 do.

## 4. Stating a contract

### 4.1 Cost props (Rule CT4.1)

A **cost prop** is a `prop` (`spec/properties.md` §3) whose body is a comparison with a cost term on the left:

```ebnf
prop <name>: <cost term> is O(<bound>)
prop <name>: <cost term> <comparison> <bound>

<comparison> ::= "==" | "!=" | "<" | "<=" | ">" | ">="

<cost term> ::= steps(<member>)
              | constructs(<member>)
              | releases(<member>)
              | constructs(<member>) - releases(<member>)
```

`<member>` is the name of a member of the enclosing `cap` or `data` declaration, including a member the data type gets from a `satisfies` block or by derivation. It is named, not called.

```fixed
cap RandomAccess of (Part, Index is Numeric):
    fn get(index: Index) -> is Optional of Part

    prop getSteps: steps(get) is O(1)

cap Functor:
    fn map(f: Part -> B) -> Self of B

    prop mapSteps:    steps(map) is O(size(self) * steps(f))
    prop mapCells:    constructs(map) <= size(self) + size(self) * constructs(f)
    prop mapInPlace: constructs(map) - releases(map) <= size(self) * constructs(f)
```

The asymptotic form uses `is O(…)` only as the whole body of a cost prop. It asserts an upper bound on growth, so a constant-time implementation also meets a linear-time contract. The numerical form uses the ordinary comparison operators. `O(…)` is a class and cannot serve as a numerical operand.

The names `steps`, `constructs`, `releases`, `size`, `O`, `log` and `max` have their cost meaning only in these forms. Elsewhere they are ordinary identifiers. The grammar gives `is` no new meaning in ordinary expressions.

### 4.2 Bounds (Rule CT4.2)

A **bound** is built from:

- non-negative integer literals;
- size terms `size(self)` and `size(p)` for a parameter `p` of the member (§5.1);
- latent cost terms `steps(f)` and `constructs(f)` for a function-typed parameter `f` (§5.2);
- `+`, `*`, `log(e)` and `max(e1, e2)`.

A numerical comparison such as `c <= size(self) + 1` or `constructs(get) == 0` is **exact**. The stated relation must hold on every feasible call, including calls on empty inputs. Bound expressions use mathematical integers. For a nonnegative argument `x`, `log(x)` is the least nonnegative integer `b` such that `2^b ≥ x + 1`, equivalently `⌈log₂(x + 1)⌉`. Thus `log(0) = 0`, `log(1) = 1` and `log(2) = 2`.

**Total input size.** For a call `a`, let `N(a)` be the sum of the sizes (Rule CT5.1) of the receiver, if present, and all input parameters. Count each argument position once, even if its size appears several times in the bound or is omitted entirely. Two parameters supplied the same value still occupy two positions. An empty sum is zero. Feasible calls are those admitted by the member's types and established preconditions.

**Asymptotic bounds.** A bound written `c is O(e)` holds if there are constants `k > 0` and `N₀ ≥ 0` such that

```text
for every feasible call a with N(a) ≥ N₀,  c(a) ≤ k × e(a).
```

The same constants must work for every distribution of the total size among the inputs. Individual sizes may be zero or remain fixed while others grow. Evaluate `e` with the actual sizes of the arguments it names. The sum governs only the threshold. When total size is bounded over all feasible calls, use `N₀ = 0` so that a threshold beyond the entire domain cannot establish the contract.

For example, suppose two collections have sizes `n` and `m`. An operation costing `n²` when `m = 1` and `n + m` otherwise fails `O(n + m)` if arbitrarily large `n` are feasible with `m = 1`. The ratio `n² / (n + 1)` is unbounded on that family alone.

The **class** of a bound is the first of these that contains it under the same uniform comparison: `O(1)`, `O(log N)`, `O(N)`, `O(N log N)`, `O(N²)`, *other*. Latent cost terms count as constants for classification. They remain symbolic in the contract (Rule CT5.2).

### 4.3 `fip` is a contract (Rule CT4.3)

`fip fn` (`spec/memory_management.md` §18) states, among its other conditions, `constructs − releases ≤ 0` with every reused part exclusively owned. `fip(n) fn` states `constructs − releases ≤ n` for a literal `n`, and is otherwise `fip`. Cost props are the symbolic generalisation: a bound that depends on sizes, and bounds on steps.

The `fip` modifiers may be written on a capability **method requirement** and on a `satisfies` **method**, not only on a function declaration (`spec/syntax_grammar.ebnf` `FipModifier`). On a requirement it obliges every satisfaction. It is also what lets a `fip fn` call that method through a capability table (`spec/compilation_model.md` Rule CM4.7). This resolves `spec/memory_management.md` OQ-MM1.

### 4.4 Where a contract may be stated (Rule CT4.4)

| Place | Meaning |
|---|---|
| on a capability | An **obligation**: every satisfying type's member must meet it (§6.3). A caller that sees only the capability may rely on it. |
| on a `data` declaration | A **claim** about that type's member. It may be tighter than the capability's. Callers that know the type may rely on it. |
| on a function (`fip`, `fip(n)`, `fip(strict)`) | An obligation on that function. |

A member with no contract has an inferred cost (§6.1), which is reported and is not a promise.

### 4.5 `clone` (Rule CT4.5)

`clone` returns a value equal to its receiver (`spec/stdlib.md` §4.11). The satisfier chooses whether it **shares** (the result is the same cell, with its count raised) or **copies** (the result is new cells), and its cost prop says which:

```fixed
Rope satisfies Clone:
    fn clone -> Self = self                       // shares
    prop cloneCells: constructs(clone) == 0

Buffer satisfies Clone:
    fn clone -> Self = …                          // copies
    prop cloneCells: constructs(clone) <= size(self)
```

The capability `Clone` states only the copying bound, so that both kinds satisfy it. A caller that knows the type relies on the claim of its satisfaction (Rule CT4.4); the selector sees it as the cost of `clone` (Rule CT8.2). A satisfaction with no cost prop on `clone` has the inferred cost of its body. A type whose values must not be duplicated does not satisfy `Clone`.

## 5. Size and symbolic terms

### 5.1 The size index (Rule CT5.1)

`size(x)` is the number of elements a `fold` over `x` visits. For a value of a recursive `data` type that is the number of cells along its recursive positions; for a non-recursive value it is 1.

The size index is **erased**: it has demand `0` and is never computed at run time. It exists so that a bound can mention it. A capability that also offers a `size` method (`Sized`) may relate the two with an ordinary prop.

For a value seen only through a capability bound, `size(x)` is abstract: the contract is stated in terms of it and each satisfying type interprets it by its own `fold`.

### 5.2 Cost of a function-typed parameter (Rule CT5.2)

The cost of calling a parameter `f` is not known where the member is declared. A bound mentions it symbolically: `steps(f)` and `constructs(f)` are the cost of **one** call of `f`. The member's own contract then says how many calls it makes (`size(self) * steps(f)`).

Cost terms are not like effect rows. A row is an idempotent set and is charged at the call that a callback is passed to (`spec/effects.md` Rule E5.5.a). Cost is additive and scales with the number of calls, so it stays a term in the bound until a call site supplies the callback and its cost.

### 5.3 Cost of an effect operation (Rule CT5.3)

The cost of performing `E.op` depends on the handler, which the performer cannot see. In a bound it is the symbolic term `steps(E.op)`. It is resolved where a `handle` supplies the clause. Installing a handler and capturing a continuation are steps and constructions of the `handle` expression, counted where it appears (`spec/memory_management.md` §14).

## 6. Inference and verification

### 6.1 Inferred cost (Rule CT6.1)

The compiler infers `steps`, `constructs` and `releases` for every function from the Core of its baseline version (`spec/memory_management.md` §20.3), by these rules:

- a sequence adds; a branch takes the maximum over its arms;
- a direct call adds the callee's inferred cost; a call through a capability table, and a call on a value of a choice point that the package does not bind itself (`spec/compilation_model.md` Rules CM8.1, CM8.2), add the requirement's **declared** contract, or the unknown cost `?` if it has none; a call of a function-typed parameter adds the symbolic term of §5.2;
- a derived `fold` over `x` with step `s` costs `size(x) · (cost(s) + k)` for a constant `k`; a derived `unfold` costs the same in the number of calls of its step, which is the size of its result where no step skips a level;
- a constructor application adds one construction; one that the reuse analysis pairs with a cell of an `exclusive` part (`spec/memory_management.md` §11) also adds one release.

Functions cannot call themselves, so the only source of a size factor is a `fold` or an `unfold`. The inference is therefore syntax-directed: it solves no recurrences.

A call on a choice-point value costs the contract and not the chosen satisfier's cost, because the choice is made after the package is compiled and the package is compiled once for every choice. Where the requirement states no contract the term is `?`, and a cost prop that depends on it stays open unless the programmer writes `assume prop` (Rule CT6.2). The link step reads no bodies and does not infer cost again; the link report (`spec/reports.md` Rule RP5.4) shows the chosen satisfier's claims beside the contract.

The size of a result is known where the member that built it says so (a `map` keeps the size; a constructor adds one). Where it is not known the result's size is a fresh symbol, and a bound that depends on it is `?`.

### 6.2 Verification and status (Rule CT6.2)

A cost prop is verified like any prop (`spec/properties.md` §7) and gets a status (Rule P7.7):

1. **Static.** The cost checker, on Core, compares the inferred cost with the declared bound symbolically; if that does not decide, it passes the comparison to the solver in a call of its own. For an asymptotic comparison, apply the single threshold of Rule CT4.2. A proof restricted to inputs that all grow together is insufficient unless the established preconditions imply that restriction. Cost props do not go through the static prover of `spec/properties.md` Rule P7.1.
   - For `is O(e)`, `<=` and `<`, check the inferred upper bound against the stated relation. A successful check gives `proved`. A known excess (including equality for `<`) gives `error[E120]: cost bound not met`, naming the inferred cost and the construct responsible. A conservative upper bound can cause rejection even when the real cost meets the contract.
   - For `>=` and `>`, proof requires a sufficient lower bound. For `==`, prove both inequalities. For `!=`, exclude equality on every feasible call. A demonstrated violation on a feasible call gives `E120`. For example, an upper bound of one construction alone cannot prove exactly one construction. An upper bound of zero proves exactly zero because counts are nonnegative.
   - Use bounds in the direction required by the expression. For example, an upper bound on net constructions needs a lower bound on releases or a direct bound on the difference. Subtracting two independent upper bounds is unsound. A callee contract supplies only the information its relation guarantees.
   - If the available bounds or the solver leave the comparison undecided, continue with step 2.
2. **Otherwise** the prop is open (`spec/properties.md` Rule P7.1). Its status is `assumed` only if the programmer wrote it with `assume` (`spec/properties.md` Rule P7.7).

A cost prop is therefore `proved`, failed by step 1 (`E120`), open, or `assumed` by the programmer; the status `tested` is retired (`docs/decisions/P8-pbt-repositioning.md`). The falsifier (`fixed falsify`, `spec/properties.md` §8) may count steps and constructions around a call and report a counterexample to an exact bound (`E102`, printed by Rule P8.4); it gives no status, and a bound written with `O(…)` cannot be refuted by a finite sample. For an open or `assumed` asymptotic bound, `fixed bench` (`spec/properties.md` Rule P7.9.a) measures the member at doubling sizes and reports **W120** when measured growth exceeds the declared class. W120 is a warning, because a finite benchmark proves nothing.

### 6.3 Obligations of a satisfaction (Rule CT6.3)

When `T satisfies C` is processed, each member of `T` that implements a member of `C` must meet every cost prop `C` declares for it, and must be `fip` where the requirement is. The inferred cost of `T`'s member is checked against the bound by §6.2, per (prop, satisfaction) pair (Rule P7.7.a).

This check replaces the per-satisfaction re-check of default bodies for cost: a default body is compiled once against the capability's contracts (`spec/type_system.md` Rule 6.1.1).

### 6.4 Reporting (Rule CT6.4)

`fixed compile --explain-memory` (`spec/memory_management.md` §19) adds, per function: the inferred `steps`, `constructs` and `releases`, with `?` where unknown and the call that made it unknown; and per cost prop its status. `--format json` gives the same data.

### 6.5 Contracts are in the measurement lane (Rule CT6.5)

`spec/properties.md` Rule P7.8 separates decisions that are wrong if a claim is false (the facts lane) from choices among alternatives that are all correct (the measurement lane). Every use of a cost contract is in the measurement lane: viability (Rule CT8.1), the score (Rule CT8.2), clone weights and the budget. A wrong contract makes a program slower, never wrong. What code does at a call site (whether a cell is reused, whether a branch is removed) is decided from the inferred cost and the reuse analysis of the code itself (Rules CT3.4, CT6.1), never from a cost prop.

So the status of a cost prop never licenses a fact. An open or `assumed` bound is taken as stated for selection, and `fixed bench` reports `W120` when measured growth contradicts it.

`fip` is not a cost prop in this sense: it is checked on the code (Rule CT4.3), and its failure is an error, not a status.

## 7. Compatibility

### 7.1 Changing a contract (Rule CT7.1)

Contracts are part of a package's interface (`spec/compilation_model.md` Rule CM7.1).

- **Tightening** a bound, adding a cost prop to a `data` or `satisfies` block, or adding `fip` to a function is compatible.
- **Weakening** a bound, removing a cost prop, or removing `fip` is an ABI change: importers and their representation choices relied on it.
- **Adding** a cost prop or `fip` to a capability requirement is an ABI change for packages that satisfy the capability, and compatible for packages that only use it.
- A change of an **inferred** cost that no contract covers is compatible. It shows in a comparison of two interfaces as a performance change.
- A **reference cost table** that a package ships in its interface (Rule CT8.2) is measurement, not contract. It is labelled with its target, a change to it is compatible, and it is not part of the content hash of `spec/compilation_model.md` Rule CM7.1, so a package built on two machines has one interface.

## 8. Contracts and measured costs in representation selection

### 8.1 Viability (Rule CT8.1)

The selector's **candidates** at a choice point (`spec/compilation_model.md` Rule CM8.1) are satisfactions. For each data type that satisfies the bound set, the one satisfaction that the resolution order of `spec/type_system.md` Rule 8.4 picks at the site that created the choice point is the candidate. If the resolution there does not decide between several satisfactions of the pair, that data type is not a candidate at the choice point; no satisfaction is resolved at link (`spec/type_system.md` Rule 8.4.b, §6.5.2). Two satisfactions of the same (type, capability) are never ranked against each other, because they differ in results and not in speed.

A candidate that fails a cost prop of a capability in the bound set (Rule CT6.2, step 1) is **not viable**. A candidate whose cost prop is `proved`, `assumed`, or open (`spec/properties.md` Rule P7.1, step 3) remains viable: a wrong cost is a performance fault, not an unsound program (Rule CT6.5).

Viability is decided where the choice is made:

- **At package compile**, for a choice point whose values never leave the package (`spec/compilation_model.md` Rule CM8.4).
- **At application link**, for every other choice point. The link step checks each candidate against the cost props that the interface tier records for the requirements of the capabilities in the bound set, with the status the candidate's package recorded. It reads no bodies. A declared satisfaction that fails a cost prop is already rejected when its package is compiled (Rule CT6.3, `E120`), so the check at link catches what no package compile could: version skew (a candidate compiled against another version of the capability than the one linked) and implicit satisfactions (derived and built-in) that no package compile checked against these props.

Zero viable candidates at a choice point bound at link is a **link error** that names the choice point, the bound set and, per candidate, the cost prop it failed. It is the only error selection can produce for cost (`spec/type_system.md` Rule 6.5.5); the other, candidates that give different results, is not about cost (`E064`, Rule 6.5.5.a there).

This is where contracts decide. If `RandomAccess` promises `steps(get) is O(1)`, a linked list never competes for a value bounded by `RandomAccess`: its `get` is a `fold` over the list, its inferred cost is `O(n)`, and the prop fails.

### 8.2 Measured objectives and static fallback (Rule CT8.2)

The selector minimises one cost per viable representation `r` at choice point `p`. The default objective is expected **target CPU cycles**. For each member with positive usage, multiply its cycles per call by its usage and sum. Cache misses, allocations and other counters remain available for diagnostics and custom objectives. They have no implicit conversion into cycles.

- **Demand.** Use the first available usage vector for `p` in order of production profile, benchmark/test usage (Rule P7.9.b), then static summary weights (Rule CM5.4). An observed all-zero vector is present. Do not replace it with a lower-priority source.
- **Supply.** For each used member and candidate, take the first complete, compatible record for the objective from the application's target profile, then the package's target-labelled reference table (Rule CM8.6). Match the target, size class, units and measurement scope. Keep paired measurements from the same observation together. Ignore zero-usage members, even when their measurements are missing.

**Application-supplied cost function (Rule CT8.2.a).** An application may supply one cost function to the linker (Rule CM8.4). It declares the measurements it needs, their units and scope, and one output unit common to all candidates. The linker evaluates it separately for each viable candidate with the same configuration. Its input is the build target and the candidate's rows in canonical member order, each containing the member identity, size class, usage and requested per-call measurements. The function receives the whole vector so it can compute ratios as well as sums. It returns one finite nonnegative cost, lower being better, or `unavailable`.

The function must be pure, total and deterministic. It may read only those inputs and its explicit configuration. It cannot measure during the build, consult the host clock or environment, or alter candidate viability, pins, proof status or clone budgets. Evaluation uses reproducible arithmetic and comparisons across build hosts. The linker accepts only an explicitly supplied function. Profiles, reference tables and lock files supply data and cannot request execution of code. The function's encoding and command-line spelling remain open under OQ-CM2.

For usage `u`, elapsed seconds per call `t` and joules per call `e`, examples include the following.

| Objective | Candidate cost |
|---|---|
| Elapsed time for serial work | `Σ(u × t)` seconds |
| Energy consumed | `Σ(u × e)` joules |
| Average power over the measured work | `Σ(u × e) / Σ(u × t)` watts, or `unavailable` if total elapsed time is zero |

Elapsed time summed across overlapping calls does not predict end-to-end wall time. Average power requires matching energy and time windows and a common measurement scope, such as the same device. Minimising watts can favour a slower candidate that consumes more joules.

**Comparison (Rule CT8.2.b).** Apply these rules in order at each choice point.

1. If usage is absent or no member has positive usage, use the static fallback for every candidate.
2. If any required measurement is missing or incompatible, or any result is `unavailable`, use the static fallback for every candidate. A missing measurement is never zero. No candidate switches to a different objective within a comparison.
3. Otherwise let `b` be the minimum cost. If `b = 0`, all zero-cost candidates score 10 and all others score 0. If `b > 0`, each candidate scores `10 × b / cost`. Compare before display rounding. Apply Rule 6.5.5 to ties and pins as usual.

For example, costs `[0, 0, 4]` score `[10, 10, 0]` and `[2, 4]` score `[10, 5]`. With no usage, even a complete table of zero costs goes through step 1. A malformed function or an invalid result (negative, non-finite or a failed evaluation) is a link configuration error, class 17, distinct from missing data. Report the objective and offending input. Do not silently substitute cycles.

**Static fallback.** Let the **written bounds** be the capabilities of the bound set as the program states them, before `extends`-closure. For a candidate `r` and a written bound `c`, let `steps_fit(c, r)` be the usage-weighted mean, over the members of `c` (inherited ones included) with positive usage, of the table value (Rule CT8.3) of `r`'s bound on `steps` of that member; if none has positive usage, the lowest such value over all members of `c`. `cells_fit(c, r)` is the same for the bounds on `constructs − releases`. A member with no bound counts as *other*. A written bound with no members (a refinement capability) is skipped.

```text
access_fit(r)      = max(0, 10 − 0.6 × Σ_c (10 − steps_fit(c, r)) / 10)
contract_cells(r)  = max(0, 10 − 0.6 × Σ_c (10 − cells_fit(c, r)) / 10)
allocation_cost(r) = min(class_score(r), contract_cells(r))
```

`class_score(r)` is the placement score of the value's lifetime class (`spec/memory_management.md` §3.1). Provisional values: `Inline` 10, `Static` 9, `Frame` and stack `Dest` 8, `Region` 5, `Heap` 3, less the charge for expected copy-out of a packed candidate (§16.2).

**Marginal score stability.** Compare two static fallback scores for a candidate viable before and after adding one written capability bound. Hold all existing scoring inputs fixed, including the usage weights and costs of existing members, placement, layout and scoring weights. Each new `steps_fit` and `cells_fit` lies in `[0, 10]`, so the added bound, including its inherited members, contributes at most 0.6 points of penalty to each derived dimension. Clamping at zero and taking the minimum with a fixed placement score cannot increase that change. With the current weights the total change is at most `K = 0.30 × 0.6 + 0.30 × 0.6 = 0.36`.

This bound covers only the additional term. Changes to existing inputs, candidate viability or measurement availability fall outside it. Rule 6.5.4 of `spec/type_system.md` gives the conditions for retaining a recorded choice. The lock file's tie preference (Rule 6.5.5) also applies to measured scores, which have no such bound.

### 8.3 Table of classes (Rule CT8.3)

| Class | Raw value |
|---|---:|
| `O(1)` | 10 |
| `O(log N)` | 8 |
| `O(N)` | 5 |
| `O(N log N)` | 3 |
| `O(N²)` | 1 |
| other, or no bound | 0 |

The table is the static fallback of Rule CT8.2; measured costs replace it where they exist. The values are provisional, like the weights of Rule 6.5.4. Rule CT8.2's factor `0.6` must be lowered if the weights of the two derived dimensions are raised, so that `K < ε` survives.

### 8.4 Across a package edge (Rule CT8.4)

A package cannot see how an importer uses a value it returns, nor how a dependency implements a capability it calls. What crosses the edge: a callee's declared bounds, a capability's obligations and a `data` type's claims, in the interface tier; per choice point and per parameter, the usage vectors of the summaries (`spec/compilation_model.md` Rule CM8.3); and, optionally, a reference cost table. The package selects for the choice points whose values never leave it. The link step selects for the rest, from these summaries and the profile file, and writes the result to the lock file.

## 9. Standard library

`spec/stdlib.md` §4.12 lists the contracts of the core capabilities. They are provisional until the library is written in Fixed (implementation plan, Phase 5).

## 10. Open questions

- **OQ-CT1 — Resolved 2026-12-18.** Keep named `prop` declarations with `is O(…)` for asymptotic bounds and ordinary comparisons for numerical contracts (Rule CT4.1).
- **OQ-CT2 — Size relations.** Rule CT6.1 knows the size of a result only for derived members. A way to state `size(result)` in terms of the inputs (it is a postcondition, `spec/properties.md` §3.3) would let more bounds be `proved`.
- **OQ-CT3 — Peak memory.** A bound on live cells composes by maximum and needs liveness. Not specified.
- **OQ-CT4 — Expected versus worst case.** A hash map's lookup is constant in expectation and linear in the worst case. A contract states one bound; which one a hash map implementation should state is open (`spec/stdlib.md` OQ-S2).
- **OQ-CT5 — Contracts on functions.** Needs function-level props.
- **OQ-CT7 — Resolved.** Target CPU cycles by default, with an application-supplied cost function at link (Rule CT8.2.a).
- **OQ-CT6 — How often `?` appears.** If most inferred costs are unknown, the static path of Rule CT6.2 proves little. To be measured on the examples once inference exists.

## 11. Cross-references

| Document | Relationship |
|---|---|
| [`spec/type_system.md`](type_system.md) | §6.5.3 viability, Rule 6.5.4 (score) and Rule 6.5.5 (disambiguation) use §8; Rule 8.4 resolves which satisfaction is a candidate; Rule 6.1.1 uses Rule CT6.3 |
| [`spec/quantities.md`](quantities.md) | `releases` is defined on `exclusive` parts (Rule Q4.1.a); Rule Q4.1 lists cost props beside `fip` as the ways to state a demand |
| [`spec/memory_management.md`](memory_management.md) | §11 reuse pairs give `releases`; §18 `fip` is the zero case; §19 carries the report |
| [`spec/properties.md`](properties.md) | Cost props are props: §3 placement, §7 verification, Rule P7.7 statuses; Rule P7.8 lanes; Rule P7.9 measurement |
| [`spec/compilation_model.md`](compilation_model.md) | Contracts travel in the interface tier; Rule CM6.7 makes weakening an ABI change; Rule CM4.7 on `fip` through a table; Rules CM8.1–CM8.6 on choice points, summaries, selection at link, the lock file and the profile file |
| [`spec/reports.md`](reports.md) | Rule RP5.3 (the lock file and the profile file as build inputs), Rule RP5.4 (the link report) |
| [`spec/diagnostics.md`](diagnostics.md) | Rule DG3.3: diagnostics are not steps |
| [`spec/stdlib.md`](stdlib.md) | §4.12 contracts of the core capabilities |
| [`docs/decisions/P3-cost-contracts.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/decisions/P3-cost-contracts.md) | The decision and the alternatives rejected |
