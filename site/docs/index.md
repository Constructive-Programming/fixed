{%
laika.excludeFromNavigation = false
%}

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
  its type; there are no monads and no monad transformers. Every effect
  and operation declares a resumption contract — `linear` (exactly one
  direct tail resume), `affine` (the default: at most one) or
  `multishot` (any number, at quantity ω) — per operation or uniformly
  on the effect.
- **QTT**: Quantitative Type Theory tracks how often each binding is
  used: 0 (erased, type-level only), 1 or ω (many). Erasure is what
  makes dependent types sound with reference counting. In-place update
  (FBIP) and the Perceus counts follow a separate inferred fact,
  ownership: a value owned exclusively is updated in place, a shared
  one only after a run-time `rc == 1` test. A `map` over a list that
  its caller still uses goes to a copy of `map` that borrows the list
  and builds a new one, with no test and no count for its cells.
  Using a binding once does not make its value exclusively owned. A
  function declared `fip fn`,
  whether `main` calls it or not, is refused (`E110`) unless it, and
  every function it calls,
  allocates nothing on the heap and performs no `dup` or `drop` at any
  type: each value it owns is used once, or taken apart by a `match`
  that moves every counted field out of the cell it frees or reuses.
  A `fip fn` takes a value its caller gives up: a caller that uses
  the value again after the call is refused at that call, for
  instance `` error[E110]: fip contract of `bump` violated: shared
  value at a call (Rule MM18.3): `twice` still holds `xs`, a value of
  type `L`, after it gives it to `bump`, which reuses it in place; a
  `fip fn` takes no copy: give it a value nothing else holds ``. A
  caller that must keep the value gives `bump` a copy it makes with a
  function that is not `fip`. The one exception is a top-level
  `fip fn` that only reads the value: it has a borrowing copy, so
  `g(l) + g(l)` compiles when `g` only reads `l`
  ([`spec/memory_management.md` §18](memory_management.md)).
- **Evidence passing**: effects compile to evidence-vector lookups;
  verified direct tail resumes, including linear operations, lower in
  direct style, and general or multi-shot resumptions lower through lazy
  yield-bubbling continuation frames in standard Perceus cells, direct
  scalar operation dispatch (`fx_yield_start_op`/`fx_yield_start`), and
  per-site monomorphic `fx.resume.<site>` dispatchers (link-tagged
  closures in package mode), with a local LIFO `fx_kframe` area for
  lane-local capturing handlers. The effect contracts, quantity and
  ownership checks (including the multi-shot resource barrier),
  interface contracts, runtime primitives and all 15 audited Lean 4
  continuation theorems are built.

Several of these features come from
[Koka](https://koka-lang.github.io/koka/doc/index.html): Perceus
reference counting, FBIP, and algebraic effects compiled by evidence
passing. The compilation target of Fixed is LLVM IR.

## Targets

The compiler emits LLVM IR with no target triple, so the same program builds for any target
`clang` supports. `fixed ship` builds natively by default; a WebAssembly target goes through
[wasi-sdk](https://github.com/WebAssembly/wasi-sdk), and an AMD GPU through HIP:

```sh
fixed ship hello.fixed -o hello                 # native executable
WASI_SDK_PATH=/opt/wasi-sdk fixed ship hello.fixed -o hello.wasm --target=wasm32-wasip1
wasmtime hello.wasm                             # or Node's node:wasi
fixed ship hello.fixed -o hello.gpu --target=amdgcn --gpu-arch=gfx1151
./hello.gpu
```

`--cpu=<name>` lets a build use the instructions of a newer processor (`x86-64-v3`, `native`).
`--sysroot=<dir>` and `--clang=<path>` override the paths `WASI_SDK_PATH` gives; `--gpu-arch`
names the GPU's ISA (`rocminfo` supplies the first one when absent) and `--hipcc` the host
compiler. See [Compilation targets](compiler/compilation-targets.md) for the layout rules the IR
keeps on every target and what a WASI or GPU build needs.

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
- [Cost contracts](cost.md) (planned for a future release)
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

- [Getting started](getting-started.md) — build the compiler, check a
  program, compile it to LLVM IR, and ship a native executable.
- [Editor support](editors.md) — VS Code, Zed, Neovim/Helix,
  Pygments, highlight.js, Shiki, and the Laika highlighter.
- [Cookbook](cookbook/README.md) — worked recipes, one page per
  feature cluster, with the example program and spec section each
  recipe draws on.
- [Benchmarks](benchmarks.md) — the runtime baseline (wall time, peak
  RSS, allocation and reuse counts per program), the front-end JMH
  suite, and how to reproduce both.
- [The specification](type_system.md) — start with the type system;
  every other spec page cross-references it.
- [Source, tests and quality gates](https://github.com/Constructive-Programming/fixed)
  — the README documents the toolchain (scalafmt, scalafix, CPD,
  JMH) and how to run it.
- [References](references/README.md) — assumptions, the bibliography and
  the projects Fixed learns from.
- [Implementation plan][plan] — phases, milestones and open questions.

[plan]: https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md
