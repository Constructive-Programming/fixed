{%
laika.excludeFromNavigation = false
%}

# Fixed

**A purely functional language that proves what it can, frees memory
without a garbage collector, and compiles to native code.**

You say what a value can do. The compiler works out how to store it, which
checks it can leave out, what it can update in place and what it can run
on several cores.

[Take the tour](tour.md) · [Build your first program](getting-started.md) · [See the benchmarks](benchmarks.md)

```fixed
use std.io.Console

fn greet(name: String) -> () with Console =
    Console.printLine(s"Hello, $name!")

fn main() -> () with Console + Decode =
    Console.printLine("What is your name?")
    let name = Console.readLine()
    greet(name)
```

`with Console` is part of the type: a function that prints says so.
`Console.readLine` also performs `Decode`, since its input may not be
valid UTF-8.

## What you get

**[Capabilities instead of containers](tour.md#ask-for-what-you-need).**
A function asks for something it can fold, `is Folding`, and not for a
`List`. It asks for `Numeric` or `Ord`, and not for one number type. The
whole language is built this way, by the tagless final encoding in the
style of Quine's
[predicate functor logic](https://en.wikipedia.org/wiki/Predicate_functor_logic).

**[Structure instead of recursion](tour.md#recursion-is-discouraged).**
The functions that build a value and take it apart are derived from its
shape. A function that calls itself has to be marked, and the compiler
shows the fold to write instead.

**[Laws the compiler proves](tour.md#state-a-law-and-have-it-proved).**
State that merging two sorted lists gives a sorted list, beside the code
that merges. The compiler proves it by induction, or shows you values that
break it.

**[Explicit algebraic effects](tour.md#explicit-algebraic-effects).**
Input, output and failure are declared, inferred and handled. There are no
monads to stack. [Effects have linearity](tour.md#effects-have-linearity):
unless one says otherwise, its handler resumes at most once, so most effects
compile to direct code. A `multishot` effect may resume many times, as a
search does.

**[Checks that cost nothing](tour.md#compiler-drops-effects-it-can-prove-impossible).**
Overflow, division by zero and array bounds are checked. Where the prover
shows that a check cannot fail, it is gone from the program and from the
type.

**[Memory without a collector](tour.md#update-in-place-without-mutation).**
Reference counts are placed by the compiler and mostly removed again. A
value that nobody else holds is updated in place, and files and handles
close where their owner ends.

**[Several cores without asking](tour.md#several-cores-same-result).**
Independent work runs on several threads, with the result of the
sequential program.

**[Three targets](tour.md#one-program-three-kinds-of-machine).**
Native executables, WebAssembly and AMD GPUs, from one source.

## How fast is it?

CPU time of four of the [nine workloads](benchmarks.md#compared-with-other-languages),
in milliseconds. Less is better:

<!-- languages:short -->

| CPU time, ms | Fixed | C | Rust | Goose | Blood | Bend |
|---|---:|---:|---:|---:|---:|---:|
| Generator | 131.8 | 121.8 | 121.6 | 122.2 | 121.3 | 170.3 |
| Array snapshots | 75.9 | 76.9 | 76.2 | 82.9 | 75.7 | 76.1 |
| Binary trees | 98.3 | 255.2 | 268.2 | 32.9 | 108.5 | 92.0 |
| 13 queens | 71.0 | 51.4 | 61.4 | 51.5 | 53.0 | 80.0 |

<!-- /languages:short -->

Loops and arrays run close to the speed of C, and trees take two fifths of
the time that `malloc` needs. The search for the queens takes 1.4 times the
time of C. On ten of eleven [imaging
kernels](benchmarks.md#imaging-kernels), Fixed takes 0.9 to 1.1 times the
cycles of C, CT reconstruction included. The exception is an MRI
reconstruction, at 1.7 times.

## Where it stands

Fixed is under development. There is no release yet: you [build the compiler from source](getting-started.md). Every
program in the tour is checked against the compiler. The choice of a
representation across compiled packages is specified and not built. The [implementation plan][plan] tracks each phase, and the
[feature matrix](https://github.com/Constructive-Programming/fixed/blob/main/docs/feature-matrix.md)
shows which features have been tested together.

## Go deeper

- [Design Manifesto](manifesto.md): what Fixed aims for, the decisions that
  follow, and what they cost.
- [Cookbook](cookbook/README.md): recipes for errors, recursion, JSON,
  state machines, effects and properties.
- [Compilation targets](compiler/compilation-targets.md) and [editor
  support](editors.md).
- [Lean proofs](proofs.md) of the memory model and of parallel execution.
- [References](references/README.md): the research that Fixed builds on,
  first of all [Koka](https://koka-lang.github.io/koka/doc/index.html).
- [Source and tests](https://github.com/Constructive-Programming/fixed) on
  GitHub.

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

[plan]: https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md
