# Design decisions

[Documentation](../README.md) · [Plans](../plans/README.md) · [Specification guide](../specification.md)

Use these records to understand why a rule changed. Read the corresponding specification
for the rule itself and the [phase status table](../plans/implementation-plan.md#phase-status)
for implementation progress. An accepted direction can still have unbuilt stages.

## Reviews and amendments

The [P0 review](P0-spec-review-2026-11-20.md) describes the November 2026 snapshot.
The [P6 resolution record](P6-resolution-round-2026-11-20.md) collects the responses
and later dated amendments. Search it by decision number and topic. Later entries revise
parts of P1–P5, and [P12](P12-effect-rows.md) replaces P6 D14.

## Compilation, costs and tooling

| Record | Question | Where to follow it |
|---|---|---|
| [P1 · Package ABI](P1-package-abi.md) | What crosses a package boundary? P6 revises coherence and binding. | [Compilation model](../../spec/compilation_model.md), §§6–7 |
| [P2 · Baseline and clones](P2-baseline-and-clones.md) | How does generic code acquire specialized versions? Read the reversal of decision 2 and the change of decision 3 for layouts. | [Specialiser plan](../plans/phase-4.1-baseline-specialiser.md) and [flat values](../plans/flat-values.md) |
| [P3 · Cost contracts](P3-cost-contracts.md) | How can capabilities constrain steps and allocations? Cost properties were deferred. | [Cost rules](../../spec/cost.md) |
| [P4 · Interface and body tiers](P4-interface-and-body-tiers.md) | Which parts of a package must ship? | [Compilation model](../../spec/compilation_model.md), §7 |
| [P5 · Reports and tools](P5-reports-and-tools.md) | How do coverage and cardinality reports work? P8 revises the testing decisions. | [Reports](../../spec/reports.md) and [JSON examples](../json-reports.md) |

## Verification, types and effects

| Record | Scope and status | Related rules |
|---|---|---|
| [P7 · Stratified verification](P7-stratified-verification.md) | Proposal for levels of verification | [Properties](../../spec/properties.md) |
| [P8 · Property-based testing](P8-pbt-repositioning.md) | Revises the role of testing in reporting verification results | [Reports](../../spec/reports.md) |
| [P9 · Algebraic properties](P9-algebraic-props.md) | Adopted design and implementation stages | [Properties](../../spec/properties.md) |
| [P10 · Indexed types](P10-indexed-types.md) | Accepted direction for shapes and selection by index; value parameters of a capability come in stage 5. See §13 for open questions. | [Type system](../../spec/type_system.md) |
| [P11 · Metaprogramming](P11-metaprogramming.md) | Staged design, including what the compiler already derives | [Standard library](../../spec/stdlib.md) |
| [P14 · Codata](P14-codata.md) | Built: types given by observation, and streams that fuse | [Type system](../../spec/type_system.md) §7.7 |
| [P15 · Reading an owner](P15-reading-an-owner.md) | Built for resources of a known type: a closure that reads one names it in its row. Open for generic code. | [Quantities](../../spec/quantities.md) Q7.6 |
| [P12 · Effect rows](P12-effect-rows.md) | Implemented change making rows part of the type | [Effects](../../spec/effects.md) and [type system](../../spec/type_system.md) |
| [P14 · Rounding](P14-rounding.md) | Implemented effect that marks results that are not exact, and groups of effects | [Effects](../../spec/effects.md), Rules E3.6.k and E4.5.f |

## Earlier language questions

Several files retain the original **Open** heading. Read the **Answered** line immediately
below it for the resolution, including any conditions or deferrals.

| Question | Resolution or remaining condition |
|---|---|
| [L4 · Generator right bias](L4-cap-generator-right-bias.md) | [Type system](../../spec/type_system.md), rule 6.3.2 |
| [L5 · Generator termination](L5-cap-generator-termination.md) | [Type system](../../spec/type_system.md), rule 6.3.3 |
| [L6 · Capturing a linear binding](L6-linear-effect-clause-capture.md) | The answer depends on OQ-Q5. See [quantities](../../spec/quantities.md) Q7.4 and [effects](../../spec/effects.md) §3.5. |
| [L7 · Mutually recursive data](L7-mutual-data-scc-derivation.md) | [Type system](../../spec/type_system.md), rule 7.5.a |
| [X3 · Handler coverage](X3-handler-clause-coverage.md) | [Pattern matching](../../spec/pattern_matching.md), rule M6.4 |
| [X5 · Default methods](X5-default-method-typing.md) | [Type system](../../spec/type_system.md), rule 6.1.1 |
| [X6 · Result binder](X6-result-binder.md) | Deferred with function postconditions in [properties](../../spec/properties.md) §3.3 |
| [X7 · Higher-order generators](X7-higher-order-cap-generators.md) | [Type system](../../spec/type_system.md), rule 6.3.1 on capability identity |
