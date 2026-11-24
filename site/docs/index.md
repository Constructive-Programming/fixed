# Fixed

A purely functional programming language that works at the
**capability** (typeclass) level. It applies the tagless final
encoding, in the style of Quine's
[predicate functor logic](https://en.wikipedia.org/wiki/Predicate_functor_logic),
to the whole language.

## Capabilities, not data

Most functional languages ask you to commit early to concrete data
representations: `List`, `Vec`, `HashMap`, `Either`. Fixed programs
declare *capabilities*: what values can do, not which container holds
them. The compiler is to pick the representation.

```fixed
fn sum(numbers: is Folding of (N is Numeric)) -> N with Overflow =
    numbers.fold(0, (acc, x) -> acc + x)
```

`sum` works on any collection that can be folded. Integer `+` performs
the effect `Overflow` when the result leaves the range of the type
([`effects.md` §3.6](effects.md)), so generic code over `N is Numeric`
declares it.

Request `Sequencing + Folding`? The compiler might choose a linked
list. Add `RandomAccess + Sized`? Now it *should* use a contiguous
array. The capability set narrows the representation space.
Representation selection is specified and not built yet.

## Effects, quantities, ownership

- **Algebraic effect handlers**: effects are declared, tracked in
  types, and handled with handlers. A function lists its effects in
  its type; there are no monads and no monad transformers.
- **QTT**: Quantitative Type Theory tracks how often each binding is
  used: 0 (erased, type-level only), 1 or ω (many). Erasure is what
  makes dependent types sound with reference counting. In-place update
  (FBIP) and the Perceus counts follow a separate inferred fact,
  ownership: a value owned exclusively is updated in place, a shared
  one only after a run-time `rc == 1` test. Using a binding once does
  not make its value exclusively owned.
- **Evidence passing**: effects compile to evidence-vector lookups,
  not full delimited continuations (specified; today only operations
  that abort are compiled, as direct calls and checked aborts).

Several of these features come from
[Koka](https://koka-lang.github.io/koka/doc/index.html): Perceus
reference counting, FBIP, and algebraic effects compiled by evidence
passing. The compilation target of Fixed is LLVM IR.

## Hello, world

```fixed
use std.io.Console

fn greet(name: String) -> () with Console =
    Console.printLine("Hello, ".concat(name).concat("!"))

fn main() -> () with Console =
    Console.printLine("What is your name?")
    let name = Console.readLine()
    greet(name)
```

With `Ada` as input it prints `What is your name?` and `Hello, Ada!`.
`with Console` declares the effect: a function that does input or
output says so in its type.

## The specification

The language is specified in these documents, served from `spec/`:

- [Type system](type_system.md)
- [Syntax grammar (EBNF)](syntax_grammar.ebnf)
- [Effects](effects.md)
- [Pattern matching](pattern_matching.md)
- [Properties](properties.md)
- [Quantities (QTT)](quantities.md)
- [Memory management](memory_management.md)
- [Standard library](stdlib.md)
- [Compilation model](compilation_model.md)
- [Cost contracts](cost.md)
- [Reports](reports.md)
- [Diagnostics](diagnostics.md)

## Cookbook

[Recipes](cookbook/README.md) for common questions: capability
bounds, error handling with effects, recursion schemes, phantom-typed
state machines, effects and handlers, properties. Each sample is
marked: either it compiles with the compiler at the head of `main`, or
it is marked **specified, not built**.

## Status

The compiler is under development. The
[README](https://github.com/Constructive-Programming/fixed/blob/main/README.md#status)
gives the state of each phase, and the roadmap lives in the
[implementation plan][plan].

## Where to go next

- [Cookbook](cookbook/README.md): one page per feature cluster, with
  the example program and spec section each recipe draws on.
- [Benchmarks](benchmarks.md): the runtime baseline (wall time, peak
  RSS, instructions, allocation and reuse counts per program, against
  C), the front-end JMH suite, and how to reproduce both.
- [The specification](type_system.md): start with the type system;
  the other spec pages cross-reference it.
- [Source, tests and quality gates](https://github.com/Constructive-Programming/fixed):
  the README documents the toolchain (scalafmt, scalafix, CPD, JMH)
  and how to run it. The test suite runs all 11 programs under
  `examples/` through the parser and the type checker. Examples `01`
  to `06` type-check with no diagnostics; `01`, `03`, `04` and `05`
  also compile to native code and run against pinned output
  (`examples/golden/`). Examples `07` to `11` still have errors and do
  not compile.
- [Implementation plan][plan]: phases, milestones and open questions.

[plan]: https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md
