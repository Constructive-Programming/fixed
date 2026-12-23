# P7 — Stratified verification: quantity-0 proofs, erased abstraction views, effect observers, and environmental contracts

**Status:** Proposed (RFC), 2026-11-25. Design direction from brainstorming; not yet normative in `spec/`.
**Affects (when adopted):** `spec/properties.md` (§3.3, §7, §9, OQ-P4, OQ-P6), `spec/quantities.md` (§3, §4, Rule Q5.5, OQ-Q5, OQ-Q6), `spec/type_system.md` (§6, §7.4, Rule 8.2, OQ-T3, OQ-T5), `spec/effects.md` (§3.5, §6), `spec/compilation_model.md` (§6.7, §7.1–§7.3, §8.4), `spec/reports.md` (Rules RP5.2, RP5.3, RP5.5), `spec/syntax_grammar.ebnf`. Companion decision: `docs/decisions/P8-pbt-repositioning.md`.

## Problem

Fixed's current `prop` system (`spec/properties.md`) handles local value, data, capability, and cost invariants via two compile-time verifiers — Princess SMT (with opaque function bodies, Rule P7.2) and the cost checker — plus the runners of decision P8 as the owner amended it (`fixed falsify`, the compiler-owned property-based testing, which gives no status; `fixed test`; `fixed bench`). That leaves two distinct ceilings:

1. **Behavioral depth ceiling.** Multi-step, inductive, and relational properties—such as `sort(xs).size == xs.size`, Bend-style game/domain laws (`forall moves -> not isWon(replay(start, moves))`), or algebraic laws like associativity needed for parallel fork site 3 (`spec/quantities.md` OQ-Q6)—stay `open` in Princess because function bodies are opaque and Fixed has no user-supplied proof mechanism (`OQ-P4`). `fixed falsify` searches them for counterexamples without giving them a status, so only a proof, or an `assume`, puts them in the facts lane.
2. **Semantic altitude and boundary ceiling.** A `prop` attaches only to a single `cap`, `data`, or `fn -> cap`. Fixed has no way to:
   - lift a concrete subsystem into an arbitrarily high domain abstraction purely for reasoning, with zero runtime cost;
   - express causal or ordering invariants over effect traces (`OQ-P6`, e.g. *"every state mutation commits an outbox entry in the same transaction"*, *"a billing period is charged at most once"*);
   - enforce meta-structural or cross-system envelopes inside Fixed (effect containment across layers, cardinality budgets, verification-coverage gates, or alignment with external schemas like SQL migrations and OpenAPI).

Two external designs illuminate the two halves of the gap:
- **Bend 2** (`LAWS.bend` / `PROOF.bend`) enforces deep behavioral laws via dependent types and explicit proof terms checked rapidly by normalization—well suited to AI-authored proofs, but coupled to concrete definitions and lacking meta-structural/architectural altitude.
- **Enamel** (`ahoy-jon/enamel`) enforces arbitrary semantic altitude via translucent envelopes ($F \dashv U \dashv \gamma$): deterministic forgetful adapters $U$ project a system into a monotonic constraint lattice where $\gamma(c_1 \mathbin{\&} c_2) = \gamma(c_1) \cap \gamma(c_2)$. Because host languages like TypeScript hide effects and purity, Enamel pays an adapter-fidelity gap and must bolt on an external theorem prover (`Rocq`) for behavioral properties.

Fixed already occupies the intersection: capabilities are forgetful projections over representations, algebraic effects make all external interaction explicit in types, QTT already provides quantity-0 erasure, and the compiler already computes sound facts (effect rows, four-term cardinalities, `fip`/cost contracts, verification statuses, and lock files).

## Proposal: one stratified verification stack

Instead of bolting an external structural linter onto a separate theorem prover, extend Fixed's existing primitives into four composable layers that bridge behavioral proofs and arbitrary semantic altitude while preserving **separate compilation** (`spec/compilation_model.md` §6), **representation independence** (§8), and **two-lane soundness** (`spec/properties.md` Rule P7.8).

### 1. Erased abstraction views (`spec cap` / `spec fn`) — the internal forgetful functor $U$

Allow capabilities, capability members, and helper functions to be marked `spec` (erased, quantity `0`):

- A `spec cap` defines a pure specification-level semantic altitude: observation methods (`spec fn`) and `prop`s, with **zero runtime footprint** (no capability table entries, no witnesses, no floor entries, no layout impact).
- `Concrete satisfies AbstractModel` (or `LowCap extends HighCap`) defines an abstraction map $\alpha: \text{Concrete} \to \text{Abstract}$—Enamel's forgetful projection $U$, inside Fixed.
- Views stack arbitrarily high:

```text
ConcreteStore ──satisfies──▶ AtomicOutbox ──satisfies──▶ SubStateMachine ──satisfies──▶ BillingDomain
```

- **Representation independence preserved:** Changing a concrete `data` layout or letting the application link select a different choice-point candidate (`Rule CM8.4`) only re-checks the bottom `satisfies` edge. Higher-altitude theorems stated over `SubStateMachine` or `BillingDomain` do not reference concrete representations and stay valid.
- **Separate compilation (`Rule CM6.7`, `Rule CM7.2`):** `spec fn` bodies travel in the interface tier alongside `prop` bodies, because cross-package proofs may unfold them. Changing a `pub spec fn` body is an ABI/proof-interface change; changing an ordinary `fn` body remains ABI-transparent.

### 2. Quantity-0 explicit proof terms (resolving `OQ-P4`, addressing `OQ-Q6`, `OQ-T3`, `OQ-T5`)

Retain Princess SMT as the default automatic engine for local L0–L1 goals (`Overflow`, `DivideByZero`, `between`, `unreachable`), so programmers never write proofs for routine arithmetic or refinements. When Princess returns `open`, allow a programmer or agent to supply a **quantity-0 proof term** (`proof <name> = ...`) that lifts the obligation to `proved`.

#### Design boundaries

1. **Two-level separation, hybrid proof syntax, and proof irrelevance (direction for `OQ-P7.1`).**
   - Runtime types remain in Fixed's capability + refinement world.
   - Proof obligations (`prop`s) inhabit an erased quantity-0 proof universe (`Prop`), with propositional equality (`Eq`), `rewrite`, and structural induction over Fixed's `match` / derived `fold` / `para` (`spec/type_system.md` §7.4).
   - **Hybrid structured surface over a small bidirectional kernel:** proofs are ordinary total quantity-0 functions (`match` + `let`) plus three proof-only combinators — `by smt` (with optional `using` lemmas and `unfold`), `rewrite`, and indented `calc:` equational chains — all elaborating to one minimal proof-irrelevant kernel (`intro`, `match`, `apply`, `rewrite`, `unfold`, `smt`, `absurd`). No implicit global normalizer is required in the runtime typer.
   - **Proof irrelevance:** Any two proofs of the same `prop` are definitionally equal. Proof terms are erased before Core/LLVM lowering and **never** affect clone keys (`Rule CM5.1`), ABI symbols (`Rule CM6.5`), Perceus/FBIP demands, or choice-point selection.

2. **Hybrid SMT handoff (`by smt`) and controlled unfolding (direction for `OQ-P7.2`).**
   - A proof term supplies the high-level inductive or algebraic skeleton and delegates leaf arithmetic, EUF, ADT, and division subgoals to Princess via `by smt`, still bounded by the deterministic step budget (`Rule P7.1.a`).
   - **Three-tier unfolding hygiene:** same-package pure total functions (no `Diverge`, no `impossible`) are unfoldable inside local proofs with no annotation; across package boundaries, ordinary `pub fn` stays opaque (`Rule CM6.7`, consumers see signature + postconditions only), `pub spec fn` is erased + unfoldable, and `pub transparent fn` is an explicit opt-in that exports a pure total runtime function's defining equation in the interface tier (making body changes a proof-ABI change while preserving representation independence over capabilities).
3. **Capability-polymorphic `law`s and function postconditions.**
   - Re-enable function-result postconditions (`spec/properties.md` §3.3, resolving `docs/decisions/X6-result-binder.md` with contextual `result`).
   - Add top-level / link-unit `law` declarations (Fixed's capability-polymorphic counterpart to `LAWS.bend`): cross-cutting behavioral laws quantified over capabilities rather than concrete data types.
   - **No cross-abstraction unfolding:** Inside a proof over an abstract bound (`C is Stack`), the proof checker never unfolds an unknown satisfaction's methods—it reasons purely from `Stack`'s exported `prop`s and postconditions. Concrete proofs live inside `satisfies` blocks.

4. **Non-negotiable soundness prerequisites (protecting the facts lane, `Rule P7.8.a`).**
   A false `proved` status turns facts-lane optimisations (`unreachable` discharge, unchecked arithmetic, fork sites) into undefined behaviour. Proof terms therefore require three strict gates:
   - **Strict positivity (closing `OQ-T5` for proof-relevant types):** Any `data` type appearing in a proof-relevant position must be strictly positive (rejecting negative self-application such as `data Rec: R(f: Rec -> u64)`).
   - **Totality and purity:** Proof terms must have an empty effect row—no `Diverge`, no runtime effects, no unhandled `Overflow`/`DivideByZero`—and only structural recursion (`spec/type_system.md` Rule 7.4.h).
   - **No unchecked partiality:** Proof terms may not invoke `impossible`-mapped constructors (`spec/type_system.md` Rule 8.2) or `unreachable` unless discharged by an earlier facts-lane premise.

5. **Locking and recording (`Rule P7.1.b`).**
   `props.lock` records whether a `proved` prop was discharged by `smt`, `proof` (plus leaf `by smt` step counts), or compile-time finite `enumeration` (moved out of PBT per `P8`), preserving deterministic builds and reviewable diffs.

### 3. Effect-trace observers and protocol laws (resolving `OQ-P6`)

In Fixed, all I/O, state, and external interaction passes through algebraic effects (`spec/effects.md`). The effect row is therefore a compiler-enforced, exhaustive alphabet of observable events.

Introduce **`spec observer`** — a quantity-0 ghost handler that folds one or more effects into an erased abstract state machine and attaches `prop`s to transitions and completion:

```fixed
// Illustrative syntax sketch (not normative)
pub spec observer AtomicOutbox over PgTx:
    state dirty: bool = false
    on PgTx.writeSub(_)      -> dirty = true
    on PgTx.insertOutbox(_)  -> dirty = false
    on PgTx.commit           -> prop mustEnqueue: not dirty
```

- **Production build:** Completely erased (`quantity 0`); zero runtime evidence-vector or allocation cost.
- **Static verification:** Discharged by quantity-0 proofs (or linear-effect typing once `spec/quantities.md` OQ-Q5 closes).
- **Testing (`fixed test`):** Attached as an executable handler wrapper in effectful integration tests, reporting counterexample *event traces* through `Rule P8.4` without minting a compiler verification status (see `P8`).

### 4. Environmental contracts and spec generation (native Enamel layer)

Environmental contracts live inside Fixed as two coupled mechanisms: **generated external specs** (Enamel's adapters $U_{\text{ext}}$) and **human-owned contract envelopes** (Enamel's $\gamma$).

#### 4.1 Spec generation (`*.env.fixed` + `env.lock`)

External deterministic generators observe real environmental artifacts—SQL migrations, OpenAPI/Protobuf/JSON Schemas, NATS/Kafka topologies, IAM policies, or CUE models—and emit read-only Fixed spec modules (`*.env.fixed`):

- **Typed boundary effects (`env effect`):** operations crossing into the external system (e.g., `PgTx`, `HttpIngress`, `NatsPub`).
- **Refined boundary types:** `data`/`cap` definitions with exact cardinalities and `prop`s derived from external constraints (`NOT NULL`, `CHECK`, `UNIQUE`, enum bounds).
- **External axioms (`env prop`):** guarantees provided by the external system rather than proved in Fixed (e.g., Postgres `UNIQUE(subscription_id, period_id)` or transaction atomicity).
- **Drift lock (`env.lock`):** Records, per generated module, the generator identifier/version, the content hash of every observed external artifact, and any configured integration probe. `fixed test` re-runs generators/probes deterministically so stale environmental specs fail the build rather than silently drifting.

#### 4.2 In-language environmental contracts (`env contract`)

Human-owned, monotonically composable declarations checked at package compile and application link over the compiler's own sound facts:

| Constraint family | Compiler fact consumed | Example |
|---|---|---|
| **Effect containment** | Transitive effect rows (`spec/effects.md`) | `forbid effect PgTx in pkg.api` |
| **Abstraction / dependency boundary** | Package imports & visibility (`Rule CM6.2`) | `forbid concrete pkg.infra in pkg.domain` |
| **Observer attachment** | Effect-trace verification (§3 above) | `require observer AtomicOutbox on pkg.repository` |
| **Cardinality budgets** | Four-term count (`spec/reports.md` Rule RP4.1) | `require cardinality(SubStatus) <= 8`; `cardinality(ApiDto) < ε₀` |
| **Verification & trust gates** | Prop statuses (`Rule P7.7`) + `env.lock` | `require proved in pkg.domain`; `forbid assume in pkg.billing` |
| **Cost & link envelopes** | Choice-point selection & `fip` (`spec/cost.md`) | `require fip in pkg.hotpath`; `require steps <= O(1) on pkg.hotpath` |

- **Monotonic composition:** Multiple `env contract`s compose by intersection: $\gamma(c_1 \mathbin{\&} c_2) = \gamma(c_1) \cap \gamma(c_2)$. Adding a contract only narrows the set of accepted builds/representations; removing or loosening one is an explicit, reviewable source diff.
- **Alignment with `spec/reports.md` Rule RP5.2 and Rule RP5.5:** Because the compiler consumes `env contract`s directly—to reject non-conforming builds and filter link-time choice-point viability—they qualify as a compiler pass under `Rule RP5.2` (no plugin API is introduced). Violations take a dedicated exit-code class from the free `21–64` range of `Rule RP5.5` (proposed: class `21`, `env contract violated`).
- **External interoperability preserved:** Fixed's interface tier and JSON reports (`Rule RP5.1`) remain the read-only surface for multi-language/cross-service Enamel harnesses observing Fixed alongside non-Fixed systems.

## Trust-boundary accounting

A key lesson from Enamel (`docs/rocq.md`) is that proofs over external models are only as trustworthy as the adapter boundary. Fixed therefore distinguishes four verification/trust grades instead of lumping external facts into `assumed`:

| Grade | Meaning | Enters facts lane? | Allowed under `--require-proved`? |
|---|---|---|---|
| `proved` | Checked by Princess SMT, quantity-0 proof term, or compile-time finite enumeration (`P8`), with only `proved` premises | Yes | Yes |
| `proved (env: …)` | Checked proof whose premises include hash-pinned `env prop`s from `env.lock` | Yes (facts derived from audited boundary) | Only for `env prop`s explicitly whitelisted by the enclosing `env contract` |
| `assumed` | Programmer wrote `assume prop` in source (unbacked assertion) | Yes (explicit programmer liability, `Rule P7.8.a`) | No |
| `open` | Not yet discharged statically (may be probed by `fixed falsify` for counterexamples per `P8`) | No | No |

`fixed compile` and the link report (`Rule RP5.4`) list every `env prop` relied on alongside its artifact hash and probe status, keeping the trust boundary inspectable.

## End-to-end sketch

Adapting Enamel's `subscription-service` example shows how the four layers bridge behavioral proofs and environmental envelopes in one language:

```fixed
// 1. GENERATED from migrations/001_initial.sql (hash-pinned in env.lock)
pub env effect PgTx:
    fn writeSub(sub: SubRow) -> ()
    fn insertOutbox(evt: OutboxEvent) -> ()
    fn commit -> ()
    env prop uniqueRenewal: ...
    env prop atomicCommit: ...

// 2. HUMAN-OWNED erased domain abstraction (quantity 0)
pub spec cap SubStateMachine:
    spec fn state -> SubStatus
    prop terminalAbsorbing:
        forall (s: Self, cmd: SubCmd) ->
            (s.state == Cancelled || s.state == Expired)
            implies apply(s, cmd).state == s.state

// 3. EFFECT-TRACE OBSERVER bridging PgTx to outbox atomicity
pub spec observer AtomicOutbox over PgTx:
    state dirty: bool = false
    on PgTx.writeSub(_)      -> dirty = true
    on PgTx.insertOutbox(_)  -> dirty = false
    on PgTx.commit           -> prop mustEnqueue: not dirty

// 4. IMPLEMENTATION + QUANTITY-0 PROOF (erased at runtime)
SubRepo satisfies SubStateMachine:
    spec fn state = ...
    proof terminalAbsorbing = ...   // structural induction + `by smt` leaves

// 5. HUMAN-OWNED ENVIRONMENTAL CONTRACT (monotonically narrows the build)
pub env contract SubscriptionEnvelope:
    forbid effect PgTx in pkg.api
    require observer AtomicOutbox on pkg.repository
    require proved in pkg.domain       // no `open`, no internal `assume`
    allow env axioms { PgTx.uniqueRenewal, PgTx.atomicCommit }
    require cardinality(SubStatus) <= 8
    require fip in pkg.hotpath
```

## Phased roadmap

Each stage delivers standalone value and respects dependencies in `docs/plans/implementation-plan.md`:

| Stage | Deliverable | Depends on | Closes / advances |
|---|---|---|---|
| **Stage 0** *(existing plan)* | Princess static prover, `props.lock`, four-term cardinality pass, package interface tier | Phase 3 / Phase 4.2 | `OQ-P1`, `spec/properties.md` §7, `spec/reports.md` §4 |
| **Stage 1 — Environmental contracts & spec generation** | `env contract` checker over existing compiler facts (transitive effect rows, visibility/imports, cardinalities, `fip`/cost, prop statuses); `env prop` trust grade; `env.lock`; exit class `21`; first external spec generator (e.g., SQL or OpenAPI $\to$ `*.env.fixed`) | Stage 0 | Native Enamel envelope; immediate agent guardrails before building a proof calculus |
| **Stage 2 — Erased abstraction views & fn contracts** | `spec cap` / `spec fn` (quantity-0 erased views serialized in interface tier); function-result postconditions (`spec/properties.md` §3.3); capability-polymorphic `law` declarations | Stage 0 | `spec/properties.md` §3.3, `X6` |
| **Stage 3 — Quantity-0 explicit proofs** | Strict positivity on proof-relevant `data`; totality/no-`impossible` proof gate; proof-irrelevant `Eq` + `proof` terms + quantity-0 `fold` induction + `by smt` Princess handoff | Stage 2 | `OQ-P4`, `OQ-T5`, `OQ-Q6` (associativity for parallel fork site 3); informs `OQ-T3` |
| **Stage 4 — Effect-trace observers** | `spec observer` over algebraic effects — usable as executable runtime monitors in `fixed test` integration suites, and statically discharged via Stage 3 proofs and linear effects | Stage 3 (and `OQ-Q5` for linear-effect fast path) | `OQ-P6`, `OQ-Q5` |

## Alternatives rejected

- **Full dependent types everywhere (Bend/Idris-style unified term/type language):** Allows arbitrary runtime-value computation in types, complicating Fixed's bidirectional typer (`spec/type_system.md` §10), choice-point selection, and separate-compilation ABI hashing. Keeping full proofs strictly proof-irrelevant at quantity `0` gives the same behavioral proof power without destabilising the runtime compiler.
- **External-only architectural linting (pure CUE/Enamel outside Fixed, no `env contract`):** Leaves architectural and boundary rules outside Fixed's build/link loop and forces duplication between Fixed's effect/cardinality types and external policy files. Keeping `env contract` in Fixed while retaining JSON reports (`Rule RP5.1`) gives both native enforcement and external multi-system composition.
- **Unfolding concrete function bodies across packages by default:** Breaks separate compilation (`Rule CM6.7`) and couples proofs to concrete representations, defeating Fixed's core premise. Keeping `pub fn` opaque by default and restricting cross-package unfolding to `pub spec fn` and explicit `pub transparent fn` opt-ins preserves both.

## Open questions (to settle per stage before promoting to `spec/`)

- **OQ-P7.1 — Proof-term surface syntax.** *Preferred direction:* hybrid structured proofs (`match` + `let` + `calc:` + `rewrite` + `by smt`) over a small proof-irrelevant kernel (no implicit global normalizer in the runtime typer). Exact grammar and premise-selection syntax for `by smt` to be finalised in Stage 3.
- **OQ-P7.2 — Transparent runtime functions.** *Preferred direction:* same-package automatic unfolding for pure total fns; cross-package `pub fn` stays opaque, with both `pub spec fn` (erased) and `pub transparent fn` (explicit proof-ABI opt-in). Exact ABI compatibility rules to be finalised in Stage 2.
- **OQ-P7.3 — Scope selectors and library-shipped `env contract`s.** Exact scoping syntax (`pkg.api`, sub-packages, capability tags) and whether an imported library can ship an `env contract` that binds an application link or only its own package.
- **OQ-P7.4 — Spec-generator invocation protocol.** How `package.fixed` declares external spec generators and probes so `fixed test` can check `env.lock` freshness deterministically without embedding SQL/OpenAPI parsers into the compiler.
- **OQ-P7.5 — Overlap with `OQ-T3` (dependent integer ranges).** Whether quantity-0 proofs + refinements (`fn -> cap`) supersede index-dependent integer types, or whether `OQ-T3` still merits value-indexed numeric types. Proposed answer: both, `docs/decisions/P10-indexed-types.md`.

## Prior art examined

- **Bend 2** (`bendlang/bend`): `LAWS.bend` / `PROOF.bend` workflow for AI-authored proofs verified rapidly by conversion. Fixed adopts explicit proof witnesses and law blocks while keeping representation independence (capability-polymorphic laws) and automatic SMT discharge for local goals.
- **Enamel** (`ahoy-jon/enamel`): translucent envelopes, $F \dashv U \dashv \gamma$, monotonic constraint unification, governed relaxation, adapter contracts, and explicit trust-boundary accounting (`docs/rocq.md`). Fixed internalises $U$ via quantity-0 `spec cap` / `spec observer`, bridges external artifacts via hash-pinned `*.env.fixed` spec generation, and grounds `env contract` in compiler-verified facts.
- **Atkey / Idris 2 (QTT):** quantity-0 erasure for proofs and specifications so verification carries zero runtime cost.
- **F\*, Liquid Haskell, Why3, Dafny:** hybrid SMT + explicit ghost/inductive lemmas with proof irrelevance.
- **TLA+ / Event-B / Refinement Calculus:** abstraction maps and trace refinement across semantic levels.
