# Implementation plans

[Documentation](../README.md) · [Decisions](../decisions/README.md) · [Measurements](../baselines/README.md)

Start with the [phase status table](implementation-plan.md#phase-status) for an overview of
what runs. The [full roadmap](implementation-plan.md) tracks individual milestones and open work.
The [language rules](../specification.md) can be ahead of the implementation.

## Runtime and code generation

| Topic | What the plan covers | Related material |
|---|---|---|
| [Moving the runtime into Fixed](runtime-into-fixed.md) | Proposal for moving library operations out of C and C++. The final section lists open decisions. | [Standard library](../../spec/stdlib.md) |
| [Flat values](flat-values.md) | Known sizes, flat layouts and exclusive array updates. Steps 1–4 are complete. | [Change to P2](../decisions/P2-baseline-and-clones.md) |
| [Parallel lanes](parallel-lanes.md) | CPU execution of tabulation, independent calls and `par`, including when the runtime stays sequential. | [Lane measurements](../baselines/lanes-2026-12-25.md) |
| [Numeric arrays](phase-5.1-numeric-arrays.md) | Phase 5.1 uses imaging programs to exercise packed arrays, binary input and floating-point operations. | [Imaging measurements](../baselines/README.md#imaging) |
| [Results in the caller's area](result-areas.md) | Follow the separate stages for placing returned values in caller-owned storage. | [Memory rules](../../spec/memory_management.md) |
| [Streams](streams.md) | `std.stream` in lanes (built), without chunks (decided against), the capabilities that `Stream` satisfies, and notes on resources and concurrency: what each waits for and what to decide. | [P14](../decisions/P14-codata.md) |
| [Compiler performance](compiler-performance.md) | Changes to the compiler alone that make existing programs faster: what each had to reach, what it measured, and what was refused. | [Benchmark opportunities](benchmark-opportunities.md) |
| [Benchmarks as early warning](benchmark-suite.md) | Categories for the benchmark programs, what each guards, and the gate that blocks losses. Built; what is left is to join runners that overlap. | [The performance gate](../../bench/comparison/README.md#the-performance-gate) |
| [A standard library in modules](standard-library.md) | Draft: which names stay in the prelude, which go to a module, and in what order. | [Standard library](../../spec/stdlib.md) |
| [Resource ownership](resource-ownership.md) | Design draft on responsibility for deterministic cleanup. | [Quantities](../../spec/quantities.md) |

## The compiler itself

| Topic | What the plan covers | Related material |
|---|---|---|
| [Architecture](architecture.md) | The packages of the compiler, what each may use and how `sbt check` holds them to it. | [The rules](../../wiremap/model.txt) |
| [Incremental compilation](incremental-compilation.md) | What a build keeps from the one before. Steps 1–4 are built. | [Reports](../../spec/reports.md) |
| [Self-hosting](self-hosting.md) | Proposal for moving the compiler from Scala 3 into Fixed itself, with blockers, waves, bootstrap gates and open decisions D1–D5. | [Feature matrix](../feature-matrix.md) |

## Compiler milestones

These plans preserve the scope of each milestone. For later changes to the original
backend and quantity rules, read the [P6 amendments](../decisions/P6-resolution-round-2026-11-20.md).

| Phase | Read this for | Follow up |
|---|---|---|
| [2 · Parser and AST](phase-2-parser-ast.md) | The initial parser and tree representation | [Grammar](../../spec/syntax_grammar.ebnf) |
| [2.1 · Incremental parsing](phase-2.1-incremental-parser.md) | The implemented first layer and deferred lossless tree and on-edit work | [Scala compiler comparison](../references/scala3-compiler-reference.md) |
| [3 · Typer](phase-3-typer.md) | The base typer and the division of later work into milestones | [Part A conformance at M5](../Phase3Conformance.md) |
| [3.1 · Capability closure](phase-3.1-capability-closure.md) | Resolving capability requirements and satisfactions | [Type system](../../spec/type_system.md) |
| [3.2 · Effects](phase-3.2-effects.md) | The first effect checker | [P12 effect rows](../decisions/P12-effect-rows.md) |
| [3.4 · Quantities](phase-3.4-qtt.md) | Usage and erasure checks | [Quantity rules](../../spec/quantities.md) |
| [4.0 · Backend slice](phase-4.0-backend-slice.md) | The first end-to-end native programs and limits of the initial backend | [Compilation model](../../spec/compilation_model.md) |
| [4.1 · Baseline and specialiser](phase-4.1-baseline-specialiser.md) | Witness passing, specialisation and the original clone budget | [P2 rationale and revisions](../decisions/P2-baseline-and-clones.md) |
