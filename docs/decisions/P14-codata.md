# P14 — Codata, and streams that fuse

**Status:** Built on 2026-12-31. The owner chose `codata` over data with functions in it.
**Specified in:** `spec/type_system.md` §7.7, `spec/compilation_model.md` Rule CM3.10, `spec/effects.md` Rule E8.6,
`spec/reports.md` (`T036`), `spec/syntax_grammar.ebnf` (`CodataDecl`). It answers question 12 of the
[implementation plan](../plans/implementation-plan.md).

## 1. Question

A stream without an end could be written as `data` with a function in it, `rest: () -> Step`. Each stage then makes a
closure and a cell for each element, and nothing says which of these the compiler removes. What should the language have
for such values?

## 2. Decided

- A third form of declaration, `codata`, given by observations. There are no thunks to write and none to read.
- `unfold` is the only way to make a value: a seed and a step. This is the same word, and the same form, as for data.
- `build` stands only in the result of an observation (`T036`). A syntactic check is enough, and its message can say
  what to write.
- A known pipeline fuses. That is a rule of the language, not an optimisation level, and the memory report says where a
  value is built and why.
- Effects belong to the type: `Stream of (E, A)`, with `step: … with E`. A pure stream is `Stream of ((), A)`.

## 3. How it fuses

The seed and the step are apart, so a pass that knows both runs the step where the value is observed. The seed of a stage
is the stage before it, so the parts of all seeds become variables of one loop. The pass (`backend/CodataFusion.scala`)
evaluates functions on known values and makes one copy of a recursive function for each form of them. It needs no rewrite
rule for each stage, so a stage that a program defines fuses as well as any other.

Measured on 2026-12-31 ([streams](../baselines/streams-2026-12-31.md)): two allocations for a run in place of 7.9 million,
and the time of the same loop in C, to within 2 %. A stage chosen at run time does not fuse and takes 3.1 times as long as
C with function pointers.

**`Skip` is a choice of the program.** A step that can say "nothing yet" keeps each observation short and without
`Diverge`. A step without it is a smaller type, and makes fewer cells where a stream does not fuse, but a stage that drops
elements has to look for the next one, which may not end. Both fuse to the same loops: a function that calls itself last
and returns codata takes what follows its call along.

## 4. Not done

- **A stream library.** The prelude has no `Stream`: stages are a few lines each, and chunks, resources and concurrency
  need decisions of their own.
- **Fusion across packages.** It needs the bodies of the package at the compile of the importer, or a pass at the link.
- **Consumers without `Diverge`.** `take(n)` ends, but its type does not say so. A consumer that runs for at most `n`
  observations can recurse on the number.
- **`W117` for a consumer.** A function that observes a stream to its end has to call itself, and the warning's hint
  (`fold`, `para`) does not apply to it.
