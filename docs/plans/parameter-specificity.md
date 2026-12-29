# Warn when a parameter fixes more than the function needs

**Implemented (Stages 1–2, `W119`) · 29 December 2026** · Applied benchmark audit (`ed77bb9d`, 34 functions in 19 files) · [Benchmark opportunities](benchmark-opportunities.md) (bit operations tracked on a separate branch)

Start with a warning for private helpers where Fixed can demonstrate a more general signature. Show the replacement, explain which operations justify it, and keep the original signature unless the author accepts the edit. The compiler should leave a concrete type in place when it carries a semantic guarantee the proposed bound would lose.

## What the author sees

```text
warning[W119]: mix fixes x to u32 but only requires Bits
  fn mix(x: u32) -> u32 =
            ^^^
  xor, shiftLeft and shiftRightLogical preserve the receiver type
  suggested signature
  fn mix(x: N is Bits) -> N
```

`W119` is registered in [Reporter.scala](../../compiler/src/main/scala/fixed/util/Reporter.scala) and [spec/reports.md](../../spec/reports.md) (Rule RP5.5).

```fixed
fn mix(x: N is Bits) -> N =
    let a = x.xor(x.shiftLeft(13))
    let b = a.xor(a.shiftRightLogical(17))
    b.xor(b.shiftLeft(5))
```

The distance literals get their types from the shift methods. The type of `x` flows through both local bindings and the result. A named `N` preserves that relationship. Two independent anonymous `is Bits` bounds would lose it. The histogram must still supply a `u32` seed for its specified 32-bit stream. A different width changes the sequence.

## Evidence from the benchmarks

I tested the signature changes (applied on this branch in commit `ed77bb9d`) in scratch copies against `perf/combined-fixed` at `29f2b66f` (compiler `14a3e80f`). They cover **34 functions in 19 files**. The patch preserves the bodies and leaves the published inputs and timing baselines untouched. Its changes include candidates for manual review as well as examples suitable for an automatic suggestion.

| Area | Functions | More general contract |
|---|---:|---|
| [JSON navigation](../../bench/comparison/fixed/04.fixed) | 1 | Accept `is Folding of String` for the path. Keep the matched JSON document type. |
| [Memory kernels](../../bench/comparison/memory) | 4 | Drop `Updating` from the keys in `count`, the bins in `digest`, the stack in `pop` and the input in `consume`. Keep it for bins updated by `count`. |
| [Continuation controls](../../bench/comparison/continuations/extended) and [Queens](../../bench/comparison/continuations/idiomatic/queens.fixed.inc) | 3 | Both digest functions and `totalBoards` need read access. The [fold-based digest](../../bench/comparison/continuations/styles/ext-main.fixed.inc) already does this. |
| [Runtime](../../bench/runtime) | 7 | Five consumers can accept `Folding`. In `tree_twice`, keep the tree shape while making the label numeric for `sum` and unconstrained for `count`. |
| [Imaging](../../bench/imaging) | 19 | Eighteen readers can drop update capability on one or more inputs. In `registration`, use `fn greater(a: N is Float, b: N) -> N` to retain the common type and IEEE comparison. |

**Validation.** Twenty native programs passed 22 checks, including immutable and mutable capture in both extended programs and 73,712 solutions for each of the two Queens builds that share the changed fragment. The PGM output path of `filter_chain` also matched the original executable byte for byte on a 16×16 input. Four representative programs passed with `--no-specialise` (JSON, closures, records and registration). For the six runtime programs and registration, all recorded allocation, frame, reuse, reference-count and witness counters matched the earlier instrumented builds. These checks do not establish equal timing or equivalence for all possible providers.

The generic mixer also type-checked with the proposed `Bits` declaration in a standalone fixture. Built-in integer execution and code generation for it belong to the separate bit-operations implementation.

### Counterexamples that should shape the warning

- **Effects depend on width.** Replacing `u32` by `N is Integral` in [the recurrence step](../../bench/comparison/continuations/direct.fixed) produced `E080` for `Overflow` and `DivideByZero`. Arbitrary providers need not represent the constants or discharge the same checks. Keep the original.
- **Similar member names can have different contracts.** Generalizing [JSON `block`](../../bench/comparison/fixed/04.fixed) to `Sequencing + Folding` introduced `Overflow` through `length`. Generalizing `navigate` worked in the same file.
- **Callback effects matter.** For [closures](../../bench/runtime/closures.fixed), a simple replacement with `is Folding of (u64 -> u64)` failed at the caller with `T010`. The checked version is `fn apply(fs: is Folding of (A -> A with E), x: A) -> A with E`. Keep this as a manual change until the analysis can track effect variables.
- **Representation and cost are part of the task.** Keep little-endian reads in [detector input](../../bench/imaging/beer_lambert.fixed), explicit list pattern matching in [stack](../../bench/comparison/memory/stack.fixed), and the arithmetic XOR control. Preserve the `RandomAccess` cost promise when dropping `Updating`, even though `DenseIndexed` also exposes `at`. Keep the [door and socket state parameters](../../bench/comparison/fixed/05.fixed) even when a method body reads only a name or port.

## Compiler implementation

### 1. Find candidates using the final typed program

Run once after [typing and effect inference](../../compiler/src/main/scala/fixed/typer/TyperPhase.scala) stabilize. Issue suggestions only for declarations that passed totality and resource checks. Initially consider private, explicitly typed, nonrecursive functions with known callers. Skip exported APIs, overrides, foreign boundaries, generated declarations, primitive implementations, required callback signatures and unresolved or ambiguous calls.

Use [resolved members](../../compiler/src/main/scala/fixed/typer/Resolution.scala) and symbol identities. Track the parameter through aliases, locals, branches, argument positions and the returned expression. Group positions that must have the same type through `Self` or unification. Equal spelling alone is insufficient. In the mixer, the receiver and result form a group. The distance is independent. In `greater`, both inputs and the result form one group.

Build candidates in this order.

1. Remove an unused capability from an intersection, expanding aliases for analysis only. Keep the strongest remaining performance, ownership and refinement obligations. Rewrite the use site, never a shared alias.
2. Replace a primitive used solely through a unique set of capability members with a fresh named type variable when equality must be preserved. Otherwise use an anonymous bound. Avoid name capture. Resolve inherited requirements to their declaring capability.
3. In a later release, recognize collection folds and unnecessary specialization inside type arguments. Derived folds and capability folds require separate evidence of compatible behavior. Defer recursive groups, escaping function values and higher-order effect inference until supported.

### 2. Verify each suggested signature in isolation

Recheck the proposed function and affected callers in a scratch typing context with fresh type variables. Reuse the normal compiler checks. Never write trial diagnostics, proof goals, lock files or interface hashes back to the real compilation. Cache by typed declaration, relevant dependencies and candidate. Cap the work per compilation and skip unverified candidates.

Require all of the following before warning.

- Instantiating at the original types reproduces the original contract. Existing callers still infer the same types, including literals and numeric defaults. No newly required annotation, conversion, ambiguous provider or changed overload.
- The candidate preserves the resolved operation at the original provider, effect rows, callback multiplicity, quantity, ownership, cleanup, termination and refinement proofs. Do not trade a warning for a new effect or an assumed proof.
- The function has no observable dependency on a fixed representation that would be lost. Be conservative about layout, external formats, width-dependent constants, primitive-specific laws and unchecked provider assumptions. If several incompatible abstractions fit, stay silent.

Treat a successful recheck as evidence that the broader signature is valid. It cannot prove the author intended a general API. Keep the warning advisory, with one diagnostic per connected group and one complete signature edit. Do not rewrite bodies or silently change inference.

### 3. Roll out with low noise

Register the warning in [the diagnostic catalogue](../../compiler/src/main/scala/fixed/util/Reporter.scala) and [reporting spec](../../spec/reports.md). Start opt-in on the benchmark corpus. Include source spans, the capabilities actually used and a machine-readable edit for editors and agents. Show the proposed edit only when verified. A second check after accepting it should produce no repeat warning.

Enable the high-confidence cases by default for private helpers after reviewing false positives. Provide a narrow, documented way to retain an intentional representation. Keep public API review and broader refactoring suggestions opt-in. Let CI flag new findings in changed code without forcing churn in historical controls.

**Release gates.** Cover positive and negative examples above, shadowed methods, tied and unrelated parameters, literal-only callers, alias expansion, lane-local callbacks and linear captures. Test package interfaces, warning locations, stable output and unchanged code generation with warnings enabled. Measure clean and incremental compiler overhead. Run the benchmark edits with and without specialization and compare outputs, fusion decisions, allocations and execution time before adopting them as new timing baselines.

## Implementation status and scope

Implemented in [ParameterSpecificity.scala](../../compiler/src/main/scala/fixed/typer/ParameterSpecificity.scala), [SpecificityFlow.scala](../../compiler/src/main/scala/fixed/typer/SpecificityFlow.scala), and [SpecificityVerify.scala](../../compiler/src/main/scala/fixed/typer/SpecificityVerify.scala):

- **Delivered (Stages 1–2):**
  - Unused capability removal from intersections (including transitive alias expansion, rewriting only the use site, preserving marker/cost capabilities such as `RandomAccess`, `Resource` obligations, and parameter/return refinements such as `within(parent)`), covering both nonrecursive functions and single self-recursive functions whose candidate parameter is passed identically unchanged.
  - Primitive generalization for parameters used solely through capability members, preserving shared receiver/parameter/result types via a fresh non-capturing type variable (`N`, `T`, …) or an anonymous bound when independent, and resolving inherited methods to their declaring capability.
  - Isolated in-memory verification through parsing, typing, totality, props, quantities and ownership with read-only goal lookup, bounded cache and per-unit work cap, zero `props.lock` writes and zero effect on typing, LLVM IR or package interface hashes.
  - Machine-readable `edits` in `--format json` output (`warnings` array in [PropReport.scala](../../compiler/src/main/scala/fixed/prover/PropReport.scala)).
  - CLI control: `--warn-parameter-specificity=<off|default|all>` (default `default`) and `--no-warn-parameter-specificity`. Explicit type ascription (`let x = x is u32`) retains an intentional concrete representation in source.
- **Deferred (Stage 3):**
  - Collection fold generalization (`List of A -> is Folding of A`), specialization inside compound type arguments (`Tree of u64 -> Tree of (N is Numeric)`), mutual recursion groups, escaping function values, and higher-order callback effect-variable inference (`fn apply(fs: is Folding of (A -> A with E), x: A) -> A with E`).
  - Default mode conservatively skips `Numeric`/`Integral`/`LittleEndian` on primitives, `LittleEndian` binary-format intersections (e.g. `Bytes`), and standalone `Show`/`ToFloat`/`ToInteger` primitive conversions (`--warn-parameter-specificity=all` opts in for review).
