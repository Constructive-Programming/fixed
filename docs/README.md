# Fixed documentation

For a first program, follow [Getting started](https://fixed.constructive.dev/getting-started.html)
or use the [quick start in the repository](../README.md#quick-start).
For a language question, start with the [specification guide](specification.md).
For what the compiler can run today, check [implementation status](plans/implementation-plan.md#phase-status).

## Find a guide

| I want to… | Start here | Go deeper |
|---|---|---|
| Learn by example | [Cookbook](../site/docs/cookbook/README.md) | [Example programs](../examples/) and [expected output](../examples/golden/) |
| Set up an editor | [Installation guide](../site/docs/editors.md) | [Grammars, extensions and highlighters](../editors/README.md) |
| Build or link a program | [Compiler commands](../README.md#running-the-compiler) | [Compilation targets](../site/docs/compiler/compilation-targets.md) |
| Understand a compiler message | [Value printing and tracing](../spec/diagnostics.md) | [Report semantics](../spec/reports.md) and [JSON examples](json-reports.md) |
| Check whether features work together | [Feature matrix](feature-matrix.md) | [Executable matrix tests](../compiler/src/test/fixed/matrix/README.md) |
| Follow a value through the runtime | [Memory diagrams](diagrams/memory-value-flow.md) | [Memory rules](../spec/memory_management.md) and [Lean model](../formal/Memory.md) |
| Check a proof claim | [Proof overview](../site/docs/proofs.md) | [Lean build and scope](../formal/README.md) and [assumptions](../site/docs/references/assumptions.md) |
| Reproduce a measurement | [Benchmark guide](../site/docs/benchmarks.md) | [Dated baselines](baselines/README.md) |
| Research the design | [Bibliography](../site/docs/references/bibliography.md) | [Scala compiler reading guide](references/scala3-compiler-reference.md) |

## Follow a change from proposal to implementation

The [language specification](specification.md) defines the rules. Some rules describe
features still under development. The [roadmap](plans/implementation-plan.md#phase-status)
tracks delivery, and the [feature matrix](feature-matrix.md) records tested combinations.
Check the revision and the program shape before generalizing a result.

* **[Plans](plans/README.md)** describe work in progress, proposals and completed milestones.
  The [Phase 3 conformance report](Phase3Conformance.md) describes the early typer at M5.
* **[Decisions](decisions/README.md)** explain why a rule changed. Check for later amendments
  and deferred questions before relying on an original proposal.
* **[Baselines](baselines/README.md)** preserve the inputs, methods and measurements for each
  experiment. Compare runs with the same workload, target and measurement method.

For example, to investigate parallel execution, read the [lanes plan](plans/parallel-lanes.md),
look up the [quantity rules](../spec/quantities.md) and [effects](../spec/effects.md),
then compare the [lanes measurements](baselines/lanes-2026-12-25.md) with the relevant
feature-matrix cases.

## Maintain the documentation

1. Change language rules in [spec/](../spec/). The site builds its reference pages
   directly from those files. Keep the [grammar](../spec/syntax_grammar.ebnf),
   compiler examples and tests aligned with the rules.
2. Edit tutorials and public explanations in [site/docs/](../site/docs/).
   Register new pages in [FixedSite.scala](../project/FixedSite.scala), which controls
   the sidebar and reading order. Keep existing URLs and rule numbers stable.
3. Keep engineering records here in `docs/`. Link new records from their directory
   guide. Preserve the revision and method when adding a newer measurement.
4. Run `sbt docs/tlSite` from the repository root to build the public site.
   Check repository-only links separately, since the site excludes this directory.
   See [quality checks](../README.md#quality-checks) for the compiler and test suite.
