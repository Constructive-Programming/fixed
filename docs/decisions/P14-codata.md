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

## 4. The library

`std.stream` is a module of the standard library (owner's request of 2026-12-31).

- **`Step` has no `Skip`** *(author's choice)*. A stage and a consumer then have two cases to write and not three, and a
  known pipeline is the same loop. The price is `Diverge` on `step`.
- **The names are those of fs2** (`map`, `filter`, `flatMap`, `scan`, `takeWhile`) *(author's choice)*. They are common words,
  so a program has them by a `use` alone.
- **It is compiled with the program**, as the prelude is: the bodies of another package do not reach the importer, so a
  stream library in a package of its own did not fuse then; a release link now fuses it (§5). It adds about 0.2 s to a compile of 3.8 s.
- **One loop for a stage that searches.** Where the consumer does nothing before it asks for an element, `fold` over
  `filter` is one loop (`CodataFusion.shortened`). The measurements are in
  [the baseline](../baselines/streams-2026-12-31.md).

## 5. Not done

- **More of the stream library.** `std.stream` (`spec/stdlib.md` §4.19) has the stages of one element at a time. Chunks
  are decided against, and the loops of known streams run in lanes (2027-01-01). Resources and concurrency need decisions of
  their own: [notes](../plans/streams.md).
- ~~**Fusion across packages.**~~ **Built (2027-01-01)** as a pass at the link, for release builds
  (`spec/compilation_model.md` Rule CM8.7, [measurements](../plans/compiler-performance.md#fusion-across-packages)). A
  library of stages compiled once gives its clients the loops that they have with its source. It does not apply to a
  program that reaches a handler which captures, a lane, a `fip fn` or a value to release.
- **Consumers without `Diverge`.** `take(n)` ends, but its type does not say so. A consumer that runs for at most `n`
  observations can recurse on the number.
- **`W117` for a consumer.** A function that observes a stream to its end has to call itself, and the warning's hint
  (`fold`, `para`) does not apply to it.
