{%
laika.excludeFromNavigation = false
%}

# Contributing

Build the Fixed compiler from source with sbt, run the verification gates,
and develop on the compiler, standard library, specification or site. If
you only want to install the compiler and run Fixed programs, see
[Getting started](getting-started.md).

What the compiler builds today is recorded in the
[implementation plan][plan] (Phase status and Examples); the README's
[status section][readme] summarises it.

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

### Build a native compiler binary

With [GraalVM](https://www.graalvm.org/) for JDK 25 installed and
`GRAALVM_HOME` set to its directory, build the compiler ahead of time:

```sh
sbt nativeImage
```

This writes `target/native/fixed`, an executable that takes the same arguments
and gives the same results. It needs no JVM and checks a small file in 0.05
seconds, where `target/fixed` takes about 2. It runs on every x86-64 processor,
with glibc 2.34 (2021) or later. CI builds and tests it on Linux x86-64.

The executable contains libraries of others. If you pass it on, give the files in
`target/native/licenses` with it.

## Check and run from a checkout

With no mode the compiler checks a file, prints its diagnostics, and exits
with the smallest error class among them:

```sh
target/fixed examples/01_basics.fixed
```

Exit code `0` means no errors. A parse error is `4`, a type error `6`; the
full table is in [Reports](reports.md). A warning sets no exit code: an
example that declares a name the prelude declares (`cap Optional` in
`02_collections`) gets `warning[W060]`, since its declaration hides the
prelude's in that package.

Emit textual LLVM IR without invoking a linker:

```sh
target/fixed compile examples/01_basics.fixed -o 01.ll
```

Build and run a native executable, or inspect the memory report:

```sh
target/fixed ship examples/01_basics.fixed -o 01
./01
target/fixed compile examples/01_basics.fixed --explain-memory
```

See [Runtime and parallelism](compiler/runtime.md) for `--dev`, `--stats`,
`--save-temps`, automatic parallelism, and runtime environment variables.

## Run tests and checks

Loading sbt configures `.githooks/` so the pre-commit gate runs
automatically. To run the full quality gate and test suite by hand:

```sh
sbt check test
```

`sbt check` runs formatting (`scalafmtCheckAll`, `scalafmtSbtCheck`),
semantic lints (`scalafixAll --check`), copy-paste detection (`cpd`), and
package-boundary checks (`architecture`). Run `sbt fix` to auto-format and
refresh `wiremap/`.

To build or preview this documentation site locally:

```sh
sbt docs/tlSite
sbt docs/tlSitePreview
```

Keep specifications (`spec/`), engineering notes (`docs/`), and site guides
(`site/docs/`) aligned with code changes in the same commit.

## Which examples run

The examples that compile and run are pinned by their output under
`examples/golden/`; which parts of the language are built, and which
examples compile, is in the [implementation plan][plan] (Phase status
and Examples).

## Where to go next

- Read the compiler [Architecture](compiler/architecture.md) and
  [Compilation targets](compiler/compilation-targets.md).
- Inspect the [Lean proofs](proofs.md) of the memory model and parallel
  execution.
- Start with the [Type system](type_system.md) or the
  [specification guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/specification.md)
  for language rules.

[readme]: https://github.com/Constructive-Programming/fixed/blob/main/README.md#status
[plan]: https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md
