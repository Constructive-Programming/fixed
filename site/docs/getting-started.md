{%
laika.excludeFromNavigation = false
%}

# Getting started

Build the compiler from source with sbt, then use it to check, compile and
ship Fixed programs. What the compiler builds today is recorded in the
[implementation plan][plan] (Phase status and Examples); the README's
[status section][readme] summarises it. This page does not repeat it.

## Prerequisites

- A JDK (CI uses Temurin 25)
- [sbt](https://www.scala-sbt.org/) 1.12 or later
- `clang` on `PATH` for `ship` — the compiler emits LLVM IR, and clang links
  it with the runtime
- `git`

## Get the source

```sh
git clone https://github.com/Constructive-Programming/fixed.git
cd fixed
```

## Build the compiler

```sh
sbt launcher
```

This writes `target/fixed`, a script that runs the compiler from any
directory, without sbt. Run `sbt launcher` again after you change or update
the source. While you work on the compiler itself, `sbt "run -- <arguments>"`
does both steps in one.

### A faster compiler

With [GraalVM](https://www.graalvm.org/) for JDK 25 installed and
`GRAALVM_HOME` set to its directory, build the compiler ahead of time:

```sh
sbt nativeImage
```

This writes `target/native/fixed`, an executable that takes the same arguments
and gives the same results. It needs no JVM and checks a small file in 0.05
seconds, where `target/fixed` takes about 2. It runs on every x86-64 processor,
with glibc 2.34 (2021) or later. CI builds and tests it on Linux x86-64 only.

The executable contains libraries of others. If you pass it on, give the files in
`target/native/licenses` with it.

## Check a program

With no mode the compiler checks the file, prints its diagnostics, and exits
with the smallest error class among them:

```sh
target/fixed examples/01_basics.fixed
```

Exit code `0` means no errors. A parse error is `4`, a type error `6`; the
full table is in [Reports](reports.md). A warning sets no exit code: an
example that declares a name the prelude declares (`cap Optional` in
`02_collections`) gets `warning[W060]`, since its declaration hides the
prelude's in that package.

## Your first program

Create `hello.fixed`:

```fixed
use std.io.Console

fn main() -> () with Console =
    Console.printLine("Hello, Fixed!")
```

Check it:

```sh
target/fixed hello.fixed
```

`with Console` is not decoration: `Console.printLine` performs the `Console`
effect, and `main` must declare it. Remove the clause and the compiler rejects
the program:

```text
hello.fixed:4:5: error[E080]: effect Console is not declared by main
```

The exit code is `8`, the class of effect errors.

## Compile to LLVM IR

```sh
target/fixed compile hello.fixed -o hello.ll
```

The output is textual LLVM IR. The compiler does not invoke a linker in this
mode.

## Build and run a native executable

```sh
target/fixed ship hello.fixed -o hello
./hello
```

`ship` emits IR, invokes `clang`, and links the runtime from
`compiler/src/main/resources/runtime`. Build with `--stats` to compile the
runtime counters in, and run the executable with `FIXED_RT_STATS=1` to print
them.

While you work on a program, `ship --dev` builds it sooner. It leaves out the
optimisation, so the program runs several times slower, with the same results. A deep
recursion may need more stack than in a normal build (`FIXED_RT_STACK`, below).

`ship` keeps the compiled runtime in `~/.cache/fixed`, or in `$XDG_CACHE_HOME/fixed`
where that is set. You can delete the directory at any time: the next `ship` compiles
the runtime again, which takes about 0.3 s.

`ship` writes nothing else beside the executable. To look at what `clang` gets, add
`--save-temps`: the LLVM IR (`hello.ll`), the runtime's source and its bitcode
(`hello.rt.bc`) are then beside it.

A program uses several threads where there is enough work, without being asked:

- for the elements of a large array (`tabulate`);
- for the subtrees of a tree that a `fold` reads, or that an `unfold` builds;
- for the `map` of an array, also one of strings or of records with strings, and of a tree
  that the program still uses afterwards. A tree that it does not use again is rewritten in
  place, on one thread: ask with `parMap` if the function is expensive;
- for a sum, a count, or another `foldMap` over a range or an array, if the way to combine is
  known to be associative: `wrappingAdd`, an unsigned `+`, or any `Monoid`, whose laws the
  compiler checks. A sum of floats stays in order, since its result depends on the grouping;
- for the first of the highest or lowest values of a range or an array by a key, such as
  `people.fold(nobody, (best, p) -> if p.age > best.age: p else: best)`. With `>=`, which
  finds the last of them, the loop stays in order;
- for a function of your own that calls itself more than once, where no call needs
  the result of another. What it calls between them may run beside them. Checked
  arithmetic between them, as in `sum(l) + v + sum(r)`, does not keep them in order,
  and neither does an `if` or a `match` that needs none of their results and holds no
  such call itself.

`fixed compile program.fixed --explain-memory` says of each of these whether it runs so,
under `forks`, and if not, what keeps it in order and where that stands in the source.

This holds in baseline generic code too, where a function is not specialised
for the type, except where a lane would `dup`, `drop` or store a shared value
whose witness says it is a reference, or the call goes through a capability
table ([`quantities.md`](quantities.md) Rule Q5.13).

The result is that of the sequential program: if several parts fail, the failure
that comes first in that order is the one you see. `FIXED_RT_LANES=4` runs the
executable on 4 threads, and `--no-parallel` on `ship` builds one that uses a
single thread. More threads do not mean more memory: what one thread frees, the
others use again, and a large array is freed by all of them.

A recursion that is not a loop takes a stack frame for each level. A program has a stack
of 16 MiB for that: about 500,000 levels of a small function, and fewer where the frames are
larger. A recursion that goes deeper ends with `fixed: stack overflow` and status 102.
`FIXED_RT_STACK=1024` runs the executable with a stack of 1024 MiB; memory is used only as
deep as the recursion goes.

To ask for threads yourself, write `par` before a call. It computes the arguments in
parallel and then makes the call:

```fixed
let (total, deepest) = par (sum(tree), depth(tree))
let report = par Report.Report(count(xs), sum(ys), build(n))
```

It takes two to eight arguments, not counting names, literals and lambdas. The result is that
of the call without `par`. Where the arguments cannot be computed in parallel, the program does
not compile, and the error says why: an argument may read what exists already
and keep it whole in its result, as in `par (List.Cons(1, xs), List.Cons(2, xs))`, but not print, and not keep only a
part of it, such as the tail of a list. It may build a new value from the parts: `par f(work(moved(p, 1)),
work(moved(p, 2)))` compiles where `moved` returns a changed copy of `p`.
Calls shorter than about 100 µs mostly run on one thread.

For the same work on every part of a value, ask with a member of `Parallel`, or write `par`
before a `tabulate`:

```fixed
let scores = readings.parMap((r) -> score(r))
let report = readings.parFoldMap((r) -> summary(r))
let image = par Grid.tabulate(w, h, (x, y) -> shade(x, y)) is Raster of f32
```

`parMap` and `parFoldMap` give what `map` and `foldMap` give, in the same order, or do not
compile. An array has them. A type of your own asks for them, and each field that holds elements is
computed on its own:

```fixed
data Tree of A:
    Leaf
    Node(left: Tree of A, value: A, right: Tree of A)
Tree satisfies Parallel
```

A `List` does not have them, nor does a type shaped like one: its parts come one after another. Where
the shape does not say how to divide the work, write the two members with `par`.

## Look at the memory story

```sh
target/fixed compile examples/01_basics.fixed --explain-memory
```

The report gives every function's demands, allocations, fork-site facts and
copies; `--format json` gives the same facts in the form of the checked-in
`examples/golden/01_basics.memory.json`. The model is in
[Memory management](memory_management.md).

## Which examples run

The examples that compile and run are pinned by their output under
`examples/golden/`; which parts of the language are built, and which
examples compile, is in the [implementation plan][plan] (Phase status
and Examples).

## Where to go next

- Try [a cookbook recipe](cookbook/README.md) or [set up your editor](editors.md).
- To build for WebAssembly or an AMD GPU, see [compilation targets](compiler/compilation-targets.md).
- To inspect the compiler’s decisions, read about [reports](reports.md) and [benchmarks](benchmarks.md).
- For language rules, start with the [type system](type_system.md). The
  [specification guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/specification.md)
  maps rule numbers to chapters.

[readme]: https://github.com/Constructive-Programming/fixed/blob/main/README.md#status
[plan]: https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md
