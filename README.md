# Fixed

A purely functional programming language that operates at the capability (typeclass) level — taking everything possible from [Koka](https://koka-lang.github.io/koka/doc/index.html) but pushing the entire language to work in the style of tagless final encoding and Quine's predicate functor logic.

**Start here:** [Quick start](#quick-start) · [Status](#status) · [Documentation](#documentation) · [Commands and reports](#available-commands-and-reports) · [Language tour](#quick-tour)

## Quick start

Install a prebuilt compiler binary (no JVM required):

```sh
curl -fsSL https://fixed.constructive.dev/install.sh | sh
```

Or try Fixed directly in your browser in the [Playground](https://fixed.constructive.dev/playground.html). [Getting started](https://fixed.constructive.dev/getting-started.html) walks through installing `fixed` and running your first Hello World program (`clang` on `PATH` is needed for native `ship` builds; type-checking and proving work standalone).

To build the compiler from source (JDK 25 + sbt 1.12+), see [Contributing](https://fixed.constructive.dev/contributing.html):

```sh
sbt launcher
target/fixed examples/01_basics.fixed         # check: diagnostics, exit code by error class
target/fixed ship examples/01_basics.fixed -o 01
./01
```

`examples/01_basics.fixed` prompts for your name and prints the first 20 Fibonacci numbers. All eleven examples (`01` through `11`) compile and run end to end; the [cookbook](https://fixed.constructive.dev/cookbook/) walks through the language, and [Running the compiler](#running-the-compiler) lists every command.

## Status

**Built today.** The compiler checks files, emits LLVM IR, compiles multi-file packages, links compiled packages (`fixed link`), and builds native, WebAssembly through WASI and AMD GPU targets (`fixed ship`). It implements algebraic effects with handlers that abort, resume once or resume several times, `std.io.Console` and `std.io.FileSystem`, runs the static prover over bounded integers/booleans and refinements (`fn -> cap`, `cap Name(params)` sugar, parameterized refinement aliases), and reports memory, effects, cardinality and representation selection. All eleven examples (`01` through `11`) compile and run end to end against pinned golden outputs.

**Specified or planned, not built today.** Representation selection beyond source lowering and package linking (full rebinding in precompiled packages, link-time type tables, release clones, source-level cost inference), named satisfactions and `using`, refinements outside the built sites, properties outside the prover fragment, `fixed release`, `fixed falsify`, `fixed test`, `fixed bench`, and composed commands (`a + b`). The samples under [Specified, not built](#specified-not-built) follow the grammar and cited rules but are not implemented.

**Effects and multi-shot continuations.** Per-operation and uniform resumption contracts (`linear`, `affine`, `multishot`) are parsed and checked (`E083`), carried in package interfaces and SHA-256 identities, and tracked by QTT and ownership, including multishot `resume` at quantity ω and the multi-shot resource barrier (`E072`). Both runtimes share persistent linked-list handler evidence cells (`fx_header`, 6 slots) with O(1) counted snapshots, yield-bubbling continuation frames and a local LIFO `fx_kframe` area for Native, WASI and AMD GPU, and Lean models prove direct/yield equivalence, Perceus cell and kframe safety, and multi-shot semantics (`formal/Fixed/Continuation.lean`, `formal/Fixed/Memory/Runtime/Continuation.lean`, 15 audited theorems). Verified direct tail resumes lower direct-style; general yielding and multishot clauses lower through yield-bubbling continuation frames, direct scalar operation dispatch (`fx_yield_start_op`/`fx_yield_start`), per-site monomorphic `fx.resume.<site>` dispatchers (link-tagged closures in package mode), and the yield-point memory barriers of Rule PR9.4.

The [phase status table](docs/plans/implementation-plan.md#phase-status) tracks compiler milestones and examples. The [feature matrix](docs/feature-matrix.md) records which combinations have been tested.

The language design is explored through 11 example programs covering:

- Basic I/O, numeric polymorphism, named/anonymous capability aliases
- Capability-driven collections (Sequencing, Functor, Folding, RandomAccess, etc.)
- Optional/Result, error handling, the `Fail` effect, `satisfies` bridge
- JSON parsing with recursive data types and deep pattern matching
- Phantom-typed state machines and unit-safe arithmetic
- Higher-kinded types (`Functor`, `Self of B`) and algebraic effects replacing `Monad`/`do`-notation
- Recursive data types, BST operations, recursion schemes (catamorphism, anamorphism, hylomorphism, paramorphism)
- Multiple effect composition, handler nesting, channel-based concurrency as effects
- A mini interpreter with fold-based eval on capabilities
- Geometry with type aliases and data declarations
- Property-based invariants (`prop`, `forall`, `implies`) and dependent types (`fn -> cap`, refinement types)

## Documentation

- [`docs/README.md`](docs/README.md) — index of implementation plans, decisions, baselines, reports and the [feature matrix](docs/feature-matrix.md).
- [`docs/specification.md`](docs/specification.md) — guide to the formal specification, the source of truth for language rules.
- Published guides at [fixed.constructive.dev](https://fixed.constructive.dev/): [Getting started](https://fixed.constructive.dev/getting-started.html), [Playground](https://fixed.constructive.dev/playground.html), [Tour](https://fixed.constructive.dev/tour.html), [Design Manifesto](https://fixed.constructive.dev/manifesto.html), [Contributing](https://fixed.constructive.dev/contributing.html), [Cookbook](https://fixed.constructive.dev/cookbook/), [Compilation targets](https://fixed.constructive.dev/compiler/compilation-targets.html), [Runtime and parallelism](https://fixed.constructive.dev/compiler/runtime.html), [Editor support](https://fixed.constructive.dev/editors.html), [Benchmarks](https://fixed.constructive.dev/benchmarks.html), [Lean proofs](https://fixed.constructive.dev/proofs.html), and [References bibliography](https://fixed.constructive.dev/references/bibliography.html).

## Running the compiler

### Available commands and reports

A check handles each input independently. `compile` takes one source file or a package directory; reports take one source file. The examples below run `target/fixed`, a script that `sbt launcher` writes (see [Examples](#examples)).

| Command | Standard output on success |
|---|---|
| `fixed <file>...` | One summary per file, including property counts |
| `fixed compile <package-dir> -o <out-dir>` | Compile the sources listed in `fixed.json` and write a package directory. |
| `fixed compile <file> -o <out.ll>` | Property counts. Writes LLVM IR to the output file. |
| `fixed link <app-dir or file.fixed> [<dependency-dir>...] [-o <out>] [--dev]` | Link compiled package directories or source files into an executable, or write LLVM IR when `<out>` ends in `.ll`. Updates the application lock and prints the selection report when `--explain-selection` is given. |
| `fixed compile <file> --explain-selection [--format text\|json]` | Report representation choices and update the application lock. |
| `fixed ship <file> -o <out>` | Property counts. Builds the executable or target module. |
| `fixed compile <file> --explain-memory [--format text\|json]` | Memory and specialization report. |
| `fixed compile <file> --explain-cardinality [--format text\|json]` | State counts for data declarations and implementation counts for function signatures |
| `fixed compile <file> --explain-effects [--format text\|json]` | Effect summaries. The file summary goes to standard error. |

Diagnostics go to standard error. Check the exit code before consuming a report. `--format json` or `--format=json` selects [property verdicts and effect summaries](docs/json-reports.md), and JSON memory, cardinality and selection reports; text is the default. A check emits one verdict document across all input files, including when a property fails. Failed builds, usage errors and input/output errors leave standard output empty. Coverage reports (`fixed test --coverage`) are still planned.

Run `fixed --help` or `fixed help [compile|ship|link]` for usage. A planned command such as `fixed falsify` exits with code 2. To check a file named `link`, pass `./link`.

When a check or build reaches the prover, it updates `props.lock` beside the source. This JSON Lines file records proof results, range goals and per-file budgets. It will also hold the counterexamples `fixed falsify` finds; the compiler already rejects a property with a recorded counterexample until the code changes. The application linker records representation choices separately in `fixed.lock`. The compiler takes the budget from `--prover-steps=N`, then the manifest’s `prover-steps` for packages, then the recorded budget, then the default of 100,000 steps. Use `--require-proved` to reject open or assumed properties. Each record carries a hash, so the compiler finds a record edited or merged by accident and proves it again. A deliberate forgery can include the right hash: compile code you did not write, and CI builds, with `--no-prop-cache`, which proves everything without the lock.

The exit code is the smallest error class among the errors of the run (`spec/reports.md` Rule RP5.5): `0` no error, `4` a parse error, `6` a type error, `18` when a toolchain command fails, `99` for a form the compiler does not support yet, and so on; `2` is a usage error.

### Compiling packages

Pass a directory or its `fixed.json` to `fixed compile`. The provisional v1 manifest resolves paths relative to its directory.

```json
{
  "format": "fixed-package-manifest",
  "version": 1,
  "name": "math.core",
  "sources": ["types.fixed", "ops.fixed"],
  "ship-bodies": false
}
```

Compile dependencies first. For example, after `fixed compile lib -o out/lib`, an application in `app/` can declare `"dependencies": {"math.core": "../out/lib"}` and import public functions with `use math.core.{get}`. Declarations are private by default. The output contains `interface.json`, LLVM code in `package.ll` when emitted, and by default a `body.json` file with Core bodies. Setting `ship-bodies` to false omits the Core file and keeps the compiled public entry points.

After an edit that leaves the public declarations of a library as they were, or adds one, compile only the library and link again: the packages that import it stay valid. If a declaration they were compiled against has changed, the link stops with `L001`, names it, and they must be compiled again ([Rule CM7.1.a](spec/compilation_model.md#71-interface-tier-rule-cm71)).

`fixed compile app -o out/app --fuse-imports` copies the functions of imported packages by which a list of the application fuses, so that a `--dev` link does not build the list either. The importer is then stale also when a body that it copied changes ([Rule CM7.3.a](spec/compilation_model.md#73-body-tier-rule-cm73)).

### Linking and representation selection

```sh
fixed compile lib -o out/lib
fixed compile app -o out/app
fixed link out/app out/lib -o out/program --explain-selection --format json
```

List the application first, followed by its compiled dependencies. The default `fixed.lock` lives in the first input directory or beside a source input. Use `--lock <path>` to override it. Native linking uses Clang. A link without `--dev` compiles the packages again as one program where the Core they ship allows it ([Rule CM8.7](spec/compilation_model.md#87-clones-at-link-rule-cm87)). A public function that it cannot compile again, such as a `fip fn`, stays as its package compiled it; any other program is linked from the `package.ll` files. On Linux with `ld.lld`, such a link keeps what `clang` made in `link/` inside the application's compiled package, and after an edit makes again only what the edit changes ([Rule CM8.9](spec/compilation_model.md#89-work-that-a-link-uses-again-rule-cm89)); the folder can be deleted at any time. Combining multiple modules into a single `.ll` file requires `llvm-link`.

For a single source, try `fixed ship app.fixed -o app --profile profile.json --objective energy --explain-selection`. The built-in objectives are `cycles` (default), `elapsed-time`, `energy` and `average-power`. Use `--cost-fn <file.json>` for a declarative objective. The [linker tests](compiler/src/test/scala/fixed/linker/LinkerSuite.scala) include a complete example that divides total energy by elapsed time. The v1 profile, objective and lock formats are provisional.

Source builds can apply the chosen representation during lowering. Compiled packages support ordinary public calls. Full representation rebinding in precompiled code, link-time type tables, release clones and source-level cost inference remain open. The compiler can analyze usage for some abstract results that it cannot lower yet. A package build reports B005 if a public LLVM definition would be missing.

### Examples

`sbt launcher` packages the compiler and writes `target/fixed`, which runs it without sbt and with the JVM options that suit a short run; it takes the same arguments from any directory. Run it again after a change to the compiler. `sbt "run -- <arguments>"` compiles what changed and runs the compiler inside the build.

`sbt nativeImage` builds the compiler ahead of time with [GraalVM](https://www.graalvm.org/) for JDK 25, with the standard library already checked inside it. It writes `target/native/fixed`, one executable that takes the same arguments, gives the same results and needs no JVM: a small file is checked in 0.05 s, not 2 s. Set `GRAALVM_HOME`, or have `native-image` on `PATH`. It runs on every x86-64 processor, with glibc 2.34 (2021) or later. CI builds it on Linux x86-64 and compares it with the compiler on the JVM; elsewhere it is not tested. The licences of the libraries in it are written to `target/native/licenses` ([list](THIRD_PARTY_LICENSES.md)): give them with the executable if you pass it on. The build takes about two minutes on 16 cores and 5 GB of memory.

```
target/fixed examples/01_basics.fixed                          # check; prints diagnostics, exit code by error class
target/fixed compile examples/01_basics.fixed -o 01.ll         # LLVM IR
target/fixed ship examples/01_basics.fixed -o 01               # native executable, via clang
target/fixed ship examples/01_basics.fixed -o 01 --dev         # the same program, built sooner and slower to run
target/fixed ship examples/01_basics.fixed -o 01 --cpu=native  # with the instructions of this machine's processor
target/fixed ship examples/01_basics.fixed -o 01.wasm --target=wasm32-wasip1 # WASI module
target/fixed ship examples/01_basics.fixed -o 01.gpu --target=amdgcn --gpu-arch=gfx1151 # AMD GPU executable
target/fixed compile examples/01_basics.fixed --explain-memory # memory and clone report
target/fixed compile examples/01_basics.fixed --explain-memory --format json
target/fixed compile examples/01_basics.fixed --explain-effects --format json
target/fixed compile examples/01_basics.fixed --explain-cardinality --format json
target/fixed examples/01_basics.fixed --format json
```

A WebAssembly target needs [wasi-sdk](https://github.com/WebAssembly/wasi-sdk): set `WASI_SDK_PATH`, or pass `--sysroot=<dir>` and `--clang=<path>` (`WASI_SYSROOT` gives the sysroot alone). Run the module with `wasmtime 01.wasm`, or in Node with `node examples/wasi.mjs 01.wasm`, which says so where a recursion runs out of stack.

A GPU target needs ROCm (`hipcc`, `llvm-link`, `opt`, `llc`, `ld.lld`) and a `gfx` target; `--gpu-arch` names it (`rocminfo` supplies the first one when absent) and `--hipcc` overrides the host compiler. The program runs as one work item with a device arena and gives the output and exit status of its native build; `--stats` and checked builds are refused with `error[B004]`. See [Compilation targets](https://fixed.constructive.dev/compiler/compilation-targets.html).

`--no-specialise` builds no clones beyond the mandatory ones. `--prover-steps=N` sets the static prover's budget per prop. `--constant-steps=N` limits the steps that the compiler runs to compute one constant (5,000,000 by default). `ship --dev` compiles the program without optimisation, for the time while you work on it: a build takes 60 to 75 % of the time, and the program runs about four times slower. `ship` keeps the compiled C runtime in `~/.cache/fixed` (`$XDG_CACHE_HOME/fixed` where that is set), which is safe to delete at any time, and leaves nothing beside the executable: it works in a directory under `$TMPDIR` that it removes. `ship --save-temps` writes the LLVM IR, the runtime's source and its bitcode beside the executable instead. `ship --stats` builds the runtime's counters into the executable (`FIXED_RT_STATS=1` prints them). An executable computes the elements of a large array (`tabulate`) on several threads, with the result of the sequential loop: `--no-parallel` builds one that never does, and `FIXED_RT_LANES=n` sets the number of threads of a run. A program has a native stack of 16 MiB; for a deeper recursion `FIXED_RT_STACK=n` makes it `n` MiB, and 0 leaves it on the stack the system gives. `--budget <n>`, `--no-ownership-clones`, `--no-flat-values` (a record or variant of 65 to 512 bits is then a cell and not plain values), `--no-frames`, `--no-loans` (no frame cell borrows), `--no-frame-reuse` (none is rebuilt in place), `--no-local-clauses` (every handler that resumes saves its continuation), `--no-fusion` and `--no-scalar` are for measurement. `--max-step-inline-size=N` bounds optional copies for known closures to functions of at most N Core lets (32 by default), and `--no-step-copies` turns those optional copies off; known callbacks on derived `fold`, `unfold` and `unfoldN` of a statically known data type are still specialised without a closure or indirect call in every mode.

### Planned commands

The following commands are specified as proposals and are not built yet: `fixed release` (the release executable: clones built at link, `inspect` and `trace` stripped unless `--keep-diagnostics`; `fixed ship` stays the development build, and there is no `--release` flag), the runners `fixed falsify` (property-based testing: derived and composed generators, `suchThat` hints, shrinking), `fixed test` (effectful tests and coverage), and `fixed bench` (size-sweep measurement into the profile file), plus composed commands `a + b`. The [implementation plan](docs/plans/implementation-plan.md) tracks their specified flags.

## Motivation

### The problem with data

Most functional languages ask programmers to commit early to concrete data representations: `List`, `Vec`, `HashMap`, `Either<L, R>`. This creates a tension — you pick a structure, then discover it doesn't compose, doesn't perform, or locks you into an API. Refactoring means rewriting.

John De Goes articulated this in ["Death of Data"](https://degoes.net/articles/kill-data): functions that traffic in concrete types like `Either` commit prematurely to representations. The alternative is to work with *capabilities* — declare what operations you need, not what container holds your values.

W.V.O. Quine showed a parallel result in logic: the full expressive power of first-order predicate logic survives without bound variables, using only five structural combinators on predicates ([predicate functor logic](https://en.wikipedia.org/wiki/Predicate_functor_logic)). No names for "slots" are needed — only operations that crop, pad, permute, reflect, and compose predicates.

Fixed takes both insights seriously:

> **Just as Quine showed logic doesn't need bound variables,
> Fixed shows programming doesn't need bound data types.**

Capabilities *are* predicate functors over the type universe. Cropping = existential types. Padding = phantom parameters. Reflection = type equality constraints. Composition = capability bounds. The five operations are complete — nothing is lost.

### Keeping performance without explicit data

- **Algebraic effect handlers** — effects are declared, tracked in types, and handled with handlers. A function lists its effects in its type; there are no monads and no monad transformers.
- **Codata** — `codata` declares a type by what you can observe of it, such as a stream with no end. Stages the compiler knows become one loop with no cell for an element ([recursion schemes](site/docs/cookbook/recursion-schemes.md#streams-codata))
- **QTT** — Quantitative Type Theory tracks how often each binding is used: 0 (erased, type-level only), 1 or ω (many). Erasure is what makes dependent types sound with reference counting. In-place update (**FBIP, Functional But In-Place**) and the Perceus counts follow a separate inferred fact, ownership: a value owned exclusively is updated in place, a shared one only after a run-time `rc == 1` test. Using a binding once does not make its value exclusively owned.
- **Evidence passing** — effects compile to evidence-vector lookups. Every effect and operation declares a resumption contract — `linear` (exactly one direct tail resume), `affine` (the default: at most one) or `multishot` (any number, `resume` at quantity ω) — per operation or uniformly on the effect. Verified direct tail resumes lower direct-style; general and multi-shot continuations lower through lazy yield-bubbling continuation frames in Perceus cells, direct scalar operation dispatch (`fx_yield_start_op`/`fx_yield_start`), per-site monomorphic `fx.resume.<site>` dispatchers (link-tagged closures in package mode), and a local LIFO `fx_kframe` area for lane-local capturing handlers, with 15 audited Lean 4 continuation theorems.

Several of these features come from [Koka](https://koka-lang.github.io/koka/doc/index.html): Perceus reference counting, FBIP, and algebraic effects compiled by evidence passing. The compilation target of Fixed is LLVM IR — native, WebAssembly through WASI, or AMD GPU through HIP.

#### What Fixed changes

Where Koka still has `struct`, `enum`, and named data types, Fixed pushes the language up one level of abstraction:

| Koka | Fixed |
|---|---|
| `struct Point { x: int; y: int }` | `cap HasX` with the member `fn x -> f64`, and `cap HasY` with `fn y -> f64`; a function asks for `P is HasX + HasY` |
| `type list<a> { Cons(a, list<a>); Nil }` | `cap Sequencing`, with `fn head -> is Optional of Part` and `Self.fn cons(h: Part, t: is Sequencing of Part) -> Self` |
| `type either<a,b> { Left(a); Right(b) }` | `cap Result of (E, A)`, with `Self.fn ok(value: A) -> Self` and `Self.fn err(error: E) -> Self` |
| Programmer picks the representation | Compiler picks the representation |

The programmer writes **capabilities** — what values can do — and the compiler decides how to lay them out in memory. Request `Sequencing + Folding`? The compiler might choose a linked list. Add `RandomAccess + Sized`? Now it *should* use a contiguous array. The capability set narrows the representation space.

The choice is made late. A package is compiled once, to code that works for every representation; where a representation depends on how the rest of the program uses a type, it is chosen when the application is linked, from usage summaries, and recorded in a lock file. Nothing is recompiled when a choice changes. Declarations are private unless marked `pub`. Several satisfactions of one capability by one type may coexist (`Money satisfies Ord as ByAmount`), and `using` chooses between them (`sort(xs) using ByAmount`); an ambiguity that no `using` settles is an error where it occurs. (Specified in `spec/compilation_model.md` §8 and `spec/type_system.md` Rules 8.4 and 8.6; linking is partial, and named satisfactions and `using` remain planned.)

This is the tagless final encoding applied to an entire language: programs are written against abstract interfaces, and the "interpreter" (the compiler) chooses the concrete semantics.

## Quick tour

Every sample below was compiled and run with the compiler in this repository and the output shown is what it printed, unless it is marked **Specified, not built** or **Built in part**. Samples with no built implementation are grouped under [Specified, not built](#specified-not-built). Longer working programs are in `examples/`; all eleven examples (`01`–`11`) compile and run.

The compiled samples use no integer arithmetic. An integer operation that is not proved to stay in range performs the effect `Overflow` (`spec/effects.md` §3.6), and a function that does such arithmetic declares it. Arithmetic on `f64` follows IEEE 754 and performs `Rounding`, which says that the result is the nearest `f64` and may not be the exact one.

### Hello world

```fixed
use std.io.Console

fn greet(name: String) -> () with Console =
    Console.printLine("Hello, ".concat(name).concat("!"))

fn main() -> () with Console + Decode =
    Console.printLine("What is your name?")
    let name = Console.readLine()
    greet(name)
```

With `Ada` as input the program prints `What is your name?` and `Hello, Ada!`.
The `greet` function declares `Console` for output. In `main`, `Console.readLine`
can also perform `Decode` on invalid UTF-8, so the signature declares both
effects ([Rule S3.7.a](spec/stdlib.md)). A function body follows `=`, on the
same line or indented below it. The last expression of a block is its value.

### Capabilities, not types

A function states the capabilities it needs from its arguments, not the data structure that holds them:

```fixed
use std.io.Console

// A bundle of capabilities, named with a type alias.
type Label = Show + Ord

// Works on any collection that can be folded: a list, a tree, an array.
fn describe(items: is Folding of (T is Label)) -> String =
    items.fold("", (text, item) -> text.concat(item.show()).concat(" "))

// `T` names one type: the elements and `first` share it.
fn largest(items: is Folding of (T is Label), first: T) -> T =
    items.fold(first, (best, item) -> if item > best: item else: best)

// An anonymous result: the signature does not say which type is returned.
fn ifPositive(n: i64) -> is Optional of i64 =
    if n > 0: Optional.some(n) else: Optional.none

fn main() -> () with Console =
    Console.printLine(describe([3, 12, 40]))
    Console.printLine(largest(["pear", "fig", "plum"], "apple"))
    Console.printLine(ifPositive(-4).fold((n) -> n.show(), () -> "none"))
```

It prints `3 12 40 `, `plum` and `none`. `T is Label` names the element type, so that `largest` can take a `first` of the same type; a bound without a name (`is Optional of i64`) leaves the type unnamed. The caller picks the type of a named parameter. The type of an anonymous result is chosen for the whole program when the application is linked (`spec/compilation_model.md` §8). That link step is not built: today a stand-in rule gives such a result the one data type in the program that has all the capabilities.

### The `is` / `of` syntax

Not having to name the data structure is the main reason Fixed exists:

```fixed
use std.io.Console

// The type of the collection is never named.
fn joined(words: is Folding of String) -> String =
    words.fold("", (text, word) -> text.concat(word))

fn main() -> () with Console =
    Console.printLine(joined(["is", " ", "of"]))
```

It prints `is of`. `is` introduces a bound and `of` gives a capability its type arguments. The type of `words` appears nowhere; the function still knows that it holds strings and can be folded.

### Data types: planning structure

When a closed set of variants is needed, `data` declares the shape, one variant per line:

```fixed
use std.io.Console

data Color:
    Red
    Green
    Blue
    Rgb(red: u8, green: u8, blue: u8)

data Expr:
    Lit(value: f64)
    Add(left: Expr, right: Expr)
    Mul(left: Expr, right: Expr)
    Neg(inner: Expr)

// `fold` is derived from the shape of `Expr`: one function per variant,
// and each recursive field arrives already evaluated.
fn eval(e: Expr) -> f64 with Rounding =
    e.fold(
        (v) -> v,
        (l, r) -> l + r,
        (l, r) -> l * r,
        (x) -> -x,
    )

fn main() -> () with Console + Rounding =
    Console.printLine(Color.Rgb(255, 128, 0).show())
    let e = Expr.Add(Expr.Lit(1.5), Expr.Mul(Expr.Lit(2.0), Expr.Neg(Expr.Lit(3.0))))
    Console.printLine(eval(e).show())
```

It prints `Rgb(255, 128, 0)` and `-4.5`. Neither type declares `fold` or `show`: the compiler derives `fold`, `unfold`, `para`, `map`, `show`, `==` and `compare` from the shape. `data` is where structure gets planned. The compiler still owns the representation: the program declares the shape, not the layout.

### Algebraic effects

```fixed
use std.io.Console

fn ratio(a: f64, b: f64) -> f64 with Fail of String + Rounding =
    if b == 0.0: Fail.fail("division by zero") else: a / b

// The handler removes `Fail` from the row; the mark `Rounding` stays.
fn report(a: f64, b: f64) -> String with Rounding =
    handle ratio(a, b):
        Fail.fail(e) => "error: ".concat(e)
        return(v) => "ratio: ".concat(v.show())

fn main() -> () with Console + Rounding =
    Console.printLine(report(3.0, 4.0))
    Console.printLine(report(1.0, 0.0))
```

It prints `ratio: 0.75` and `error: division by zero`. `Fail` is declared in the prelude, and its operation `fail` returns `!`: it never returns, so the handler clause gives the value of the whole `handle`. An effect that is not handled before `main` is a compile error: a `main` that calls `ratio` without a handler is rejected with `error[E080]: effect Fail of String is not declared by main`. The runtime handles a few effects at `main` itself, such as `Console`. `Diverge`, the effect of a function that may not return, has no handler. Abortive operations like `fail` compile as direct calls and checked aborts; a resumable operation whose clause is a verified direct tail resume also lowers direct-style. General and multi-shot resumptions lower through yield-bubbling continuation frames in Perceus cells (with a local LIFO `fx_kframe` area for lane-local capturing handlers), direct scalar dispatch via `fx_yield_start_op` or `fx_yield_start`, and per-site monomorphic `fx.resume.<site>` dispatchers; the yield-point memory barriers, runtime primitives and 15 audited Lean 4 continuation theorems are built.

**Overflow, division by zero and rounding.** **Built in part** (not built: `widen`, removal at a call beyond calls of a `fn` by name, and refinements outside the built sites of `spec/effects.md` §3.6) (`spec/effects.md` §3.6, Rules E3.6.b–E3.6.k):

```fixed
fn sum(numbers: is Folding of (N is Numeric)) -> N with Arithmetic =
    numbers.fold(0, (acc, x) -> acc + x)

fn describeSum(numbers: is Folding of u8) -> String with Rounding =
    arithmeticOrNone(() -> sum(numbers)).fold((n) -> n.show(), () -> "does not fit a u8")

fn scale(a: u32, b: u32, c: u32) -> u32 with Arithmetic =
    widen(() -> a * b / c)
```

Integer `+`, `-`, `*` and negation perform the effect `Overflow` when the result leaves the range of the type, and so do `MIN / -1`, `MIN % -1` and a conversion to a narrower type. `/` and `%` perform `DivideByZero` when the divisor is zero. `+`, `-`, `*` and `/` of `f32`, `f64` and `Decimal64` perform `Rounding`: the result is the nearest value of the type, which may not be the exact one. `Arithmetic` names all three, as a group: a function declared `with Arithmetic` may perform any of them (Rule E4.5.f). Nothing wraps or rounds silently. `Rounding` is a mark and costs nothing at run time; `rounded(x)` performs it and `nearest(() -> …)` removes it (Rule E3.6.k). The first two effects are absent from an operation's type where the static prover or a refinement shows the result in range, or where every operand is a constant. Generic code over `N is Numeric` always declares `Overflow` and `Rounding`, whatever type it is called at. The prelude handles `Overflow` and `DivideByZero` into an optional value (`arithmeticOrNone`) or a result (`arithmeticOrError`), and `widen` computes a block at the next wider integer type and narrows once at the end. Unhandled at `main`, the program stops with the position of the operation and exit status `101`. The `wrapping…` and `saturating…` members of `Numeric` (`a.wrappingAdd(b)`, Rule E3.6.i) perform no `Overflow`. The compiler builds the `wrapping…`, `saturating…` and `checked…` members and conversions between integer types, but not `widen` (planned `T026`; today `error[T001]: not found: widen`), removal at a call beyond calls of a `fn` by name, or refinements outside the built sites of `spec/effects.md` §3.6 ("Built today").

## Specified, not built

The samples below state language rules the compiler does not implement yet. Each says what part, if any, is built today; treat them as specification and proposals, not current behavior.

### Properties: lightweight theorem proving

`prop` declares an invariant next to the capability or data type it governs. The static prover decides a small fragment today (props over bounded integers and `bool`); these two samples are outside it and are **specified, not built** (`spec/properties.md` Rules P3.1, P3.2 and P5.4; the second sample is the worked example of §11.1):

```fixed
cap Sorted of (Part is Ord) extends Sequencing:
    prop sorted: fold(true, (acc, prev, curr) -> acc && prev <= curr)

data Bounded of (N is Numeric + Ord, lo: N = 16, hi: N = 24):
    Bounded(value: N)

    prop inRange: forall (b: Self) ->
        b.lo <= b.value && b.value <= b.hi
```

```fixed
cap Stack extends Sequencing + Sized:
    fn push(value: Part) -> Self
    fn pop -> Self

    prop pushIncrements: forall (s: Self, x: Part) ->
        s.size < 18446744073709551615 implies s.push(x).size == s.size + 1

    prop popDecrements: forall (s: Self) suchThat s.size > 0 ->
        s.pop().size == s.size - 1

    prop pushPopIdentity: forall (s: Self, x: Part) ->
        s.push(x).pop == s
```

The static prover checks a prop during the package compile (by proof, or by enumerating a small finite domain); a prop it cannot decide stays open, and the falsifier `fixed falsify`, property-based testing with generators the compiler derives, searches it for counterexamples without giving it a status. Only a proved prop, or one the program states with `assume prop` (Rule P7.7), steers what the compiler does. The compiler today types `prop` bodies (an effect in one is `E100`) and sends the props of its fragment to the static prover (`proved`, `error[E102]` with a counterexample, or open): integers, `bool` and `Self` binders with `suchThat`, `+`, `-`, `*` by a constant, `/`, `%`, `if`, `let`, `implies`, uninterpreted calls, `data` values with `match`, the props of capabilities and data types as premises, and enumeration of a small finite domain; it leaves other props open. `assume prop` gives a prop the status `assumed` (`W108` when the prover proves it; a counterexample is `E102`, as for any prop), and `--require-proved` makes an assumed or open prop an error (`E106`); the props line counts proved, assumed, open and failed props.

### Refinements: functions that generate capabilities

A function can return a capability, which refines a type with a prop. **Specified, not built** (`spec/properties.md` Rule P3.4, `spec/type_system.md` Rule 6.3.0, and `TypeAliasParams` in §7 of the grammar):

```fixed
fn between(min: N is Ord, max: N) -> cap of N =
    prop inRange: min <= Self && Self <= max

fn validateAge(age: N is Numeric + between(0, 150)) -> N =
    age

type Port = u16 + between(1, 65535)
type PortRange(min: u16, max: u16) = u16 + between(min, max)
```

A capability generator is used in a bound by calling it (`between(0, 150)`); as a value, for example a parameter, it has the type `(N, N) -> cap of N`. A type alias can take value parameters; it is expanded where it is used. The arguments of a refinement are constants (Rule 6.3.3): `PortRange(1024, 2048)` is legal, a bound that names a value of the run is not. Types that depend on run-time values (dependent types) are an open direction, not a feature (`spec/type_system.md` OQ-T3). A refinement costs nothing at run time: it is checked at compile time, nothing wraps the value, and the value keeps its type. `cap Between(min: N is Ord, max: N) of N` is sugar for the function `between` (`spec/type_system.md` §6.3). The compiler today accepts these declarations and checks no refinement.

## Design principles

1. **`cap` is the primary abstraction** — capabilities describe what values can do, not what they are
2. **`data` is where structure gets planned** — `data` lets you express the shape of your data when you need a specific closed set of variants
3. **`prop` invariants are specified in place** — properties (from property-based testing) are built into the language as a form of lightweight theorem proving
4. **Functions are total unless they declare `Diverge`** — recursion goes through `fold`, `para` and `unfold` on recursive data, or is structural (each recursive call passes, in the same parameter position, a strict sub-value bound by a `match` on that parameter, or an integer that the prover shows to be less than it at every call, or greater at every call); other recursion between functions needs `with Diverge`, otherwise it is an error (`T027`); a recursive function is written `rec fn`, and the compiler warns of it (`W117`): recursion is discouraged, and a future version may not allow it; a capability's default bodies may not recurse through `self` at all (`T028`)
5. **No mutation** — purely functional; the compiler optimizes in-place updates via FBIP
6. **Everything is an expression** — no statements, no semicolons; blocks return their last expression
7. **No explicit layouts** — the programmer never writes references; the compiler handles borrowing/moving/cloning via Perceus
8. **Algebraic effects for all side effects** — declared with `effect`, handled with `handle`/`resume`; each operation declares `linear`, `affine` (default) or `multishot` resumption (direct tail resumes lower direct-style; general and multi-shot yielding clauses lower via yield-bubbling continuation frames and per-site `fx.resume.<site>` dispatchers)
9. **Quantities and ownership are inferred, not written** — the compiler infers how often each binding is used (0, 1, ω) and which values are borrowed, owned or exclusively owned. The programmer writes capabilities; the compiler infers resource usage
10. **Agent friendly** — each diagnostic has a code, a position and, where one exists, a suggestion that can be copied, so people and automated tools read the same output

## Theoretical foundation

Quine's five predicate functor operations map directly onto Fixed's capability combinators. The last row adds quantities, which are not one of Quine's operations:

| Quine | Logic | Fixed |
|---|---|---|
| **Cropping** | Existential quantification (hide a variable) | Existential capabilities — return `is Cap`, hide the concrete type |
| **Padding** | Add a vacuous variable | Phantom type parameters — `data Tagged of (Tag, Value)` with the one variant `Tagged(value: Value)`: `Tag` appears in no field |
| **Permutation** | Reorder arguments | Capability bounds are unordered — `A + B` = `B + A` |
| **Reflection** | Identify two variables | Named aliases — `N is Numeric` constrains multiple params to share a type |
| **Composition** | Conjoin predicates | Capability composition — `extends`, `+` bounds |
| **Quantities** | Multiplicity of variable usage | QTT quantities — 0 (erased), 1, ω. Quantity 0 is erased; reference counting and reuse follow inferred ownership |


## Repository structure

```
examples/           11 example programs exercising the language design
spec/               Formal specification (type system, grammar, effects, memory, ...)
docs/               Implementation plan, phase plans, decisions, baselines, reports and feature matrix
docs/diagrams/      Mermaid diagrams of memory layouts and value flow
compiler/           Compiler front end and backend (Scala 3)
scalafix/           Custom Scalafix rules + testkit harness
bench/              JMH benchmarks for the front end; bench/programs/: the programs that CI measures, by category; bench/languages/: nine workloads in six languages
site/               Laika + Helium sources for fixed.constructive.dev
```

Start with [`docs/README.md`](docs/README.md) for the implementation material and
[`docs/specification.md`](docs/specification.md) for the specification; published
guides are at [fixed.constructive.dev](https://fixed.constructive.dev/). Editor and
highlighter artifacts are documented in `editors/README.md`; the
site has an [editor support page](https://fixed.constructive.dev/editors.html).

## Quality checks

```
sbt check   # scalafmt + scalafix (lint, unused, import order) + PMD CPD (copy-paste) + architecture; fails on any finding
sbt fix     # apply scalafix rewrites and scalafmt formatting, write the packages' uses to wiremap/
```

`sbt architecture`, a part of the check, reads which package of the compiler uses which from the compiled classes. It
fails if a use breaks a rule in `wiremap/model.txt`, if packages use one another in a circle, if a package has no rule, or
if `wiremap/` is not what the code gives. `docs/plans/architecture.md` has the packages and the reasons.

`sbt check` runs as a **pre-commit hook** (`.githooks/pre-commit`; loading the sbt build sets
`git config core.hooksPath .githooks` automatically). **CI** (`.github/workflows/ci.yml`, on
pushes to `main` and on pull requests) validates commit messages, runs `sbt check test`, and
runs the Lean and counted-code jobs below. The tests take several minutes,
so the hook leaves them to CI: run `sbt test` before you push.

### Commit messages

[Conventional Commits](https://www.conventionalcommits.org/) with a required scope,
checked by `.githooks/commit-msg` and again in CI:

```
perf(scanner): remove boxing on the hot path

Optional body, wrapped at 72 columns.
```

- **types:** `feat` `fix` `perf` `refactor` `test` `docs` `build` `ci` `chore` `revert`
- **scopes:** `ast` `scanner` `parser` `typer` `backend` `runtime` `driver` `util` `spec` `examples` `docs` `site` `build` `bench` `chore` `revert`
  (several: `feat(parser,spec): …`; breaking change: `refactor(ast)!: …`)
- subject ≤ 72 chars, no trailing period, blank line before the body.

`main` requires two checks of every change, `CI result` and `performance result`. What runs before them depends on the
paths that changed ([`.github/changed.sh`](.github/changed.sh)): a change to the site, `docs/` or `spec/` alone runs no
compiler tests, except the suites that read the tour, the feature matrix or the grammar. A path the script does not know
runs everything.

Config: `.scalafmt.conf`, `.scalafix.conf`; CPD threshold is `cpdMinTokens` in `build.sbt`.

Mutation testing (stryker4s) shows what the tests miss: it changes the compiler's source in small ways and
reports the changes no test notices. It runs on demand, for the files and suites you name, and is no gate:

```sh
.claude/skills/improve-test-leverage/scripts/qa.sh mutate source/SourceFile.scala source.SourceFileSuite
```

Benchmarks (JMH, `bench/`): `sbt "bench/Jmh/run -prof gc fixed.bench.FrontEndBench"` —
time of the scanner, the parser, the namer and the typer over `examples/`, with allocation per op.

Programs (`bench/programs/<category>/`): [one category](docs/plans/benchmark-suite.md#categories) for each cost that they
guard, with the versions in other languages beside the Fixed source. `bench/programs/run.sh` builds and runs
those that have a C version and writes a report to `target/bench-programs/`; `CATEGORY=reuse` takes one category. `REPORT_DIR=docs/baselines` writes it to
`docs/baselines/` instead, to keep a milestone baseline. The latest runtime report is
[`docs/baselines/runtime-2027-01-02-walks.md`](docs/baselines/runtime-2027-01-02-walks.md),
measured at commit `eea7af72`; the [benchmarks guide](https://fixed.constructive.dev/benchmarks.html)
summarises the results.

Language comparison ([`bench/languages/`](bench/languages/README.md)): nine workloads in Fixed, C, Rust,
Goose, Blood and Bend. `bench/languages/run.py` checks every result, measures, and writes the tables of the
benchmarks guide and of the landing page; `--check` tests that the pages agree with the recorded runs.

Packages ([`bench/packages/`](bench/packages/README.md)): seven programs divided into packages. `run.py` compares the
code that compilers make of them, and `times.py` the time of compiles and links after edits.

The performance gate (`.github/workflows/performance.yml`) blocks a change that costs more than 1% in instructions or
cells, 5% in compiler memory, or 20% in run time or build time. A commit message can accept a loss with
`Bench-accept: <program> <reason>`. The limits, the baseline and how to run it are in
[`bench/comparison/README.md`](bench/comparison/README.md#the-performance-gate).

Continuous benchmarks (`.github/workflows/benchmarks.yml`): every Monday and on demand
(`gh workflow run benchmarks.yml`), a GitHub-hosted runner measures Fixed against C, Rust, Bend, Goose
and Blood, and the front end, and checks every answer of the native programs. It publishes a summary and a
`results.json` with all samples. What the numbers can and cannot say is in
[`bench/comparison/README.md`](bench/comparison/README.md#continuous-benchmarks).

## Lean formalization

[`formal/`](formal/README.md) is a standalone Lean project that proves type
safety for a small core calculus and for the proposed types indexed by sizes, the
quantity algebra, and memory safety for
abstract machines of frames, ownership and reference counts, and for a model of
the runtime's heap whose programs are also run against the C runtime. These are
proofs about the models, not about the compiler; what the models leave out is
listed in [`formal/Memory.md`](formal/Memory.md). Build with
`cd formal && lake build` ([elan](https://github.com/leanprover/elan) reads the
toolchain from `formal/lean-toolchain`) and compare with the runtime with
`formal/conformance/run.sh`; CI runs both, checks the reference counts the compiler
places in its test programs, and tests that checker on random programs
([Counted code](formal/README.md#counted-code)).

## References

The full annotated bibliography, grouped by the part of the language each
source informs, is on the site:
[References](https://fixed.constructive.dev/references/bibliography.html).

Core sources:

- [Death of Data](https://degoes.net/articles/kill-data) — De Goes on eliminating premature type commitment
- [Quine's Predicate Functor Logic](https://en.wikipedia.org/wiki/Predicate_functor_logic) — variable-free predicate logic
- [Tagless Final](https://okmij.org/ftp/tagless-final/) — encoding programs against abstract interfaces
- [Koka language](https://koka-lang.github.io/koka/doc/index.html) — algebraic effects, Perceus RC, FBIP, evidence passing
- [Quantitative Type Theory](https://bentnib.org/quantitative-type-theory.html) — Atkey, 2018. Dependent types with resource tracking via usage quantities
- [Perceus: Garbage Free Reference Counting with Reuse](https://doi.org/10.1145/3453483.3454032) — Reinking et al., PLDI 2021
- [FP²: Fully in-Place Functional Programming](https://doi.org/10.1145/3607840) — Lorenzen, Leijen, Swierstra, ICFP 2023
- [Counting Immutable Beans](https://doi.org/10.1145/3412932.3412935) — Ullrich, de Moura, IFL 2019
- [The Goose Language — Specification](https://aardappel.github.io/goose/docs/goose_spec.html) — data stacks, destinations, regions
- [Neut](https://vekatze.github.io/neut/) — closed resource functions and value witnesses
- [Capturing Types](https://doi.org/10.1145/3618003) — Scala 3's capture checker, the closest analog to capabilities
- [Rethinking Data and Codata through Matrix Transposition](https://hackernoon.com/rethinking-data-and-codata-through-matrix-transposition) — data/codata duality and its implications for language design

## License

Copyright 2026 Constructive Programming. MIT licensed ([`LICENSE`](LICENSE)). A program that `fixed` builds contains its runtime: give the text of `LICENSE` with the program if you pass it on.
