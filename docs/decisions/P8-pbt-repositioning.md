# P8 — Repositioning PBT: removing `tested` from the core verifier; keeping falsification, integration probes, and PGO

## Amendments of 2026-11-25 (owner)

The owner decided this document point by point on 2026-11-25 (`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-25, evening, "Property-based testing stays compiler-owned"): "The compiler-owned PBT is meant to STAY, it will simply have different responsibilities." The text below is kept as written; where it differs from these points, the points hold and the specs follow them.

1. *Generators* — not adopted: the compiler keeps deriving generators and shrinkers for the falsifier, and programs compose and reuse generators themselves. `spec/properties.md` keeps Rules P5.3 to P5.3.d, P8.1 and P8.2, `E101`, `E101a`, OQ-P2 and OQ-P7, restated as serving the falsifier; exit class `19` serves `fixed falsify`.
2. *`suchThat`* — not adopted: it stays in the grammar, the tokens, the AST and the parser. The prover reads `forall (x) suchThat c -> body` as `c implies body`; the falsifier also takes `c` as a hint for generation (Rule P5.4, `W106`).
3. *The status `tested`* — adopted: the statuses are `proved` and `assumed`, and an undecided prop is open; the falsifier reports "no counterexample in N tries" with its seed, and nothing of a random run enters `props.lock`. `W103` and `W107` are retired.
4. *Finite enumeration* — adopted with a change: it counts against the one step budget, one step per case evaluated; over the budget the goal is open; the cutoff of 1 024 cases stays as the largest domain tried; the same for props and range goals (Rule P7.3, OQ-P8.3 answered).
5. *Commands* — adopted: `fixed compile`, `link`, `ship`, `release`; the runners `fixed falsify` (the compiler-owned property-based testing), `fixed test`, `fixed bench`; `fixed verify` retired; `a + b` chains them. `--check-clones` is not adopted: the comparison of baseline and clone stays Rule P5.3.c of the falsifier build.
6. *Rule numbers* — not adopted where this document reused them: a retired number is never reused, a new rule gets a fresh number, a moved rule keeps its old number as an alias. Rule P5.3 keeps its meaning; enumeration is Rule P7.3, with Rule P8.5 as its alias; counterexample reporting stays Rule P8.4 (Rule P8.2 is shrinking, which stays).
7. *`implies`* — not adopted in every expression: it stays vocabulary of props, accepted only in prop positions, binding looser than `||`, `P001` elsewhere (Rule P4.3).
8. *Arithmetic in a prop body* — a prop body has quantity 0 and never runs in the compiled program: typing it creates no range goals, no lines of the lock's range section and no effects, and (the coordinator's reading) no `W021` for its binders and no count towards the round bound; for the prover its integers are mathematical, and a prop about overflow states its bounds (replaces the sketch of Rule E3.6.g).
9. *Positivity* — the check stays unwired, with its code and tests, until OQ-T5 is decided. (Decided 2026-12-30: `docs/decisions/P11-metaprogramming.md`, §9. The typer uses it.)

**Status:** Decided 2026-11-25 (owner confirmed split commands and adoption into `spec/` and `site/`).
**Affects:** `spec/properties.md` (§1, §4.1, §5.3–§5.4, §6.2–§6.3, §7, §8, OQ-P2, OQ-P3, OQ-P7), `spec/syntax_grammar.ebnf` (`suchThat`), `spec/cost.md` (Rules CT6.2, CT6.5, CT8.2), `spec/compilation_model.md` (§5.2, §8, Rule CM8.6), `spec/reports.md` (Rules RP3.2–RP3.5, RP4.3, RP5.3–RP5.5), `spec/quantities.md` (§4, Rule Q5.5), `spec/effects.md` (Rules E3.6.e, E3.6.g), `spec/memory_management.md` (§20.3), `spec/diagnostics.md` (Rule DG3.5), `spec/type_system.md` (§1, §6.5.1, §12), `compiler/`, `examples/11_properties.fixed`, `editors/`, `project/FixedSyntax.scala`, `README.md`, `site/docs/cookbook/properties.md`, `docs/plans/implementation-plan.md`.
**Supersedes:** `docs/decisions/P6-resolution-round-2026-11-20.md` D6 ("property-based testing (a separate test build)" and piggybacking Rule P7.9 measurements on PBT); `docs/decisions/P5-reports-and-tools.md` decision 2 (`tested` specification status) and decision 3 (test-build enumeration).

## Problem

Under the current specs (`spec/properties.md` v0.3.5 and `P6` D6), property-based testing is a compiler-owned third verifier with its own build mode (`test build`), verification status (`tested`), surface keyword (`suchThat`), generator/shrinker derivation rules (`§8`), cache invalidation rules (`Rule P7.4`), exit-code class (`19`), and measurement hook (`Rule P7.9`).

With static SMT (`Princess`), quantity-0 explicit proofs (`P7`), and environmental contracts (`P7`), that prominent position no longer pays for its complexity:

1. **Zero facts-lane value.** By `Rule P7.8.a`, `tested` never enters the facts lane—it cannot elide `Overflow`/`DivideByZero`, discharge `unreachable`, license reuse, or unlock fork site 3.
2. **Moral hazard in AI-assisted development.** A green `tested` count looks verified while hiding unproved corner cases behind sparse `suchThat` predicates and 100 random samples.
3. **High language and compiler tax.** `tested` forces `suchThat` into the core grammar, non-deterministic wall-clock timeouts (`W103`, `--prop-timeout`, `--strict-pbt`) beside a deterministic step-budgeted prover (`Rule P7.1.a`), generator export for private data types (`OQ-P7`), custom generator syntax (`OQ-P2`), coverage-thinning satisfaction sampling (`Rule P5.3.b`), and link-binding-sensitive cache keys (*"tested under another binding"*, `Rule RP5.4`).
4. **Distorted performance data.** `Rule P7.9.e` already concedes that PBT inputs are not production inputs: random depth-5 values and prop-shaped call ratios (`push`/`pop` 1:1) actively distort both supply-side microbenchmarks (power-of-two size classes, cache/branch misses) and demand-side usage vectors (`usage(p, m)`).
5. **Broken phase ordering for finite enumeration.** Running `Rule P8.5` enumeration in the post-compile test build meant a finite proof could only enter the facts lane of *importers*, never the package that defined it (`Rule P7.8.c`).

## Decision

Remove PBT from the core compiler verification pipeline, grammar, and verification status lattice, and relocate each of its genuinely useful jobs to a dedicated, purpose-built mechanism.

### 1. Core verification becomes purely static and deterministic

- **Two compile-time verifiers (plus `P7` proofs):** the static prover (Princess SMT + finite compile-time evaluation, and Stage 3 quantity-0 proof terms) and the cost checker. There is no compiler-managed PBT "test build" as a verification pass.
- **Verification statuses collapse to:** `proved` (including `proved (env: …)` under `P7`), `assumed`, and `open` (failed props remain compile errors, `E102`). `tested` is retired.
- **Grammar and diagnostics simplified:**
  - Remove `suchThat` (`spec/syntax_grammar.ebnf`, `spec/properties.md` §5.4). `implies` is the single conditional connective in `prop` bodies.
  - Remove compiler-mandated generator derivation, shrinking, satisfaction sampling, and PBT flags (`§8.1–§8.3`, `Rule P5.3.b`, `Rule P5.3.d`, `W103`, `W106`, `W107`, `E101`, `E101a`, `--no-pbt`, `--strict-pbt`, `--prop-*`, `OQ-P2`, `OQ-P7`).
  - Retire exit class `19` (`no generator`) in `spec/reports.md` Rule RP5.5 and remove *"tested under another binding"* from the link report (`Rule RP5.4`).
  - `spec/properties.md` §4.1 and `spec/quantities.md` Rule Q5.5 return to their clean framing: `prop` bodies are strictly quantity-0 (erased from runtime code) and travel in the interface tier (`Rule CM7.2`).

### 2. Where each genuinely useful capability lives instead

| Capability | Former home (overloaded on PBT) | New home |
|---|---|---|
| **Fast counterexample search** (killing false `prop`s—including `f64` NaN/±∞—before spending effort proving) | `fixed verify` PBT pass minting `tested` (`Rule P7.1` step 4) | **Standalone falsifier (`fixed falsify` or userland tool)** reading `prop` bodies from the interface tier (`spec/reports.md` Rule RP5.1). Best-effort counterexample finder (on the model of Isabelle's Nitpick / Lean's Plausible): prints shrunken counterexamples, never mints a verification status, never writes to the interface tier, never enters compiler decisions. |
| **Integration probes & runtime effect monitoring** (validating `env prop`s against real Postgres/NATS/HTTP; exercising `spec observer`s before static proof) | Impossible in pure PBT (`Rule P4.2` forbids effects in `prop` bodies) | **Executable test runner (`fixed test`)** over ordinary effectful Fixed test functions, optionally instrumented with `spec observer` monitors and region coverage counters (`Rule RP3.3`). Validates `env.lock` probes in `P7`. |
| **Supply-side performance measurement** (`steps`, `constructs`, `releases`, cycles, cache/branch misses per `(method, satisfaction, size class, target)`, plus `W120` asymptotic-growth sanity checks) | Piggybacked on random PBT runs (`Rule P7.9.a`, `spec/cost.md` Rule CT6.2) | **Dedicated benchmark harness (`fixed bench`)** running controlled size sweeps ($2^0 \dots 2^k$, warmed caches) per `(method, satisfaction, size class, target)`, writing supply-side records to the profile file (`Rule CM8.6`) and package reference cost tables. |
| **Demand-side PGO & execution coverage** (`usage(p, m)` per choice point, clone request `weight`, region execution counters) | Piggybacked on PBT (`Rule P7.9.b`, `Rule RP3.3`) | **Real PGO runs** (instrumented application binary on real or representative workloads, plus `fixed bench` / `fixed test` workloads), writing demand-side counters to the profile file (`Rule CM8.6`), with static summaries (`Rule CM8.3`) as fallback. |
| **Finite-domain exhaustive proof** (checking all inhabitants of small finite types) | Post-compile test build (`Rule P8.5`, importer-only facts lane) | **Static prover / compile-time evaluator** during package compile. Proves small finite props deterministically in package compile so the `proved` status immediately reaches the package's own facts lane. |
| **Baseline-vs-clone differential checking** (verifying specialiser equivalence) | `Rule P5.3.c` inside test build | **Compiler QA / debug flag** (`--check-clones`) run against compiler test suites and benchmarks, outside the user-facing `prop` specification. |

### 3. Build model after repositioning

The three builds of `spec/compilation_model.md` §8 collapse to **two core builds** plus **opt-in execution runners** that read/write profiles and reports without altering language semantics:

| Build / Runner | Role |
|---|---|
| **Package compile** (`fixed compile`) | Typer; static prover (SMT + finite evaluation + `P7` quantity-0 proofs); quantity inference; lowering to polymorphic Core; demand & memory inference; cost checker; `P7` `env contract` checks; baseline code, clones, interface tier, body tier, summaries, `props.lock`. |
| **Application link** (`fixed ship` / `fixed release`) | Reads interface tier, `fixed.lock`, and optional profile file; checks link-level `env contract`s; binds choice points; builds link-time clones (release); emits executable and link report. |
| **Execution runners** (`fixed falsify`, `fixed test`, `fixed bench`, instrumented PGO run) | Optional tools outside core compilation: falsify `open` props, run effectful integration tests & `env.lock` probes, run size-sweep microbenchmarks, and collect real-world PGO profiles into the target profile file (`Rule CM8.6`). |

## What this buys

- **Deterministic verification end to end:** Every status in the compiler (`proved`, `proved (env)`, `assumed`, `open`) is reproducible across machines from source + `props.lock` + `env.lock` without wall-clock timeouts or random seeds.
- **Honest PGO and benchmarking:** Supply-side costs come from controlled size sweeps and demand-side weights come from real workloads, eliminating the small-input / prop-ratio bias acknowledged in `Rule P7.9.e`.
- **Cleaner core language:** Drops `suchThat`, generator derivation/export (`OQ-P2`, `OQ-P7`), exit class `19`, and a large cross-cutting chunk of `spec/properties.md` and `spec/reports.md`.
- **Preserves every high-value testing workflow:** Fast counterexample search (`fixed falsify`), real-world integration probes (`fixed test`), and PGO (`fixed bench` / instrumented runs) stay first-class tools without polluting the proof lattice.

## Risks and mitigations

- **Interim gap before `P7` Stage 3 (quantity-0 explicit proofs) lands:** Until explicit proofs exist, props Princess leaves `open` have no static discharge. *Mitigation:* `fixed falsify` provides immediate counterexample search on `open` props from the interface tier without locking `tested` or `suchThat` into the language spec; programmers can still opt into `assume prop` explicitly where a facts-lane optimization is needed (`Rule P7.8.a`).
- **Floating-point (`f64`) properties:** IEEE 754 edge cases (NaN, signed zero, rounding) are hard for SMT and verbose in manual proofs. *Mitigation:* `fixed falsify` (with IEEE special-value seeding) remains the primary falsifier for `f64` props; exact/interval bounds still use Princess where decidable.

## Open questions

- ~~**OQ-P8.1 — Command structure.**~~ Closed 2026-11-25 (owner's decision): **split commands** — `fixed compile`, `fixed link`, `fixed ship`, `fixed release` for builds; `fixed falsify`, `fixed test`, `fixed bench` as separate execution runners (`fixed verify` is retired). Composed commands `a + b` still chain any of them (e.g. `fixed test + ship`, `fixed falsify + compile`).
- **OQ-P8.2 — Generator hints for `fixed falsify`.** Since `suchThat` leaves the core grammar, `fixed falsify` filters on the antecedent of `implies` (or optional non-semantic tool config) without adding syntax to `PropExpr`.
- **OQ-P8.3 — Finite-domain cutoff in the static prover.** Exact inhabitant-count ceiling (`spec/reports.md` Rule RP4.1) and step budget for compile-time finite evaluation replacing `Rule P8.5`.
