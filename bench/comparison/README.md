# What four small programs tell us about Fixed

**29 December 2026** · [Combined compiler results across five languages](continuations/integrated/README.md)

[Parameter specificity and W119](parameter-specificity/README.md) compares 34 edits with specialization enabled and disabled, including allocation counters and a five-language rerun.

[Continuous benchmarks](#continuous-benchmarks) says how to get numbers from a hosted machine instead of a personal one.

See the [three-way Fixed comparison and language gaps](continuations/styles/README.md) for the recursion-free variants.

See the [Fixed continuation results and full benchmark rerun](continuations/FIXED-RESULTS.md).

See the [language-specific implementations and research](continuations/idiomatic/README.md) for native parallel N-Queens, early exits and generators.

See the [continuation workloads](continuations/README.md) for linear, affine, multi-shot and mixed-handler controls.

[Design opportunities for Fixed](../../docs/plans/benchmark-opportunities.md) consolidates the language, compiler, runtime and library proposals from all four studies.

See the [multicore histogram study](multicore/README.md) for Fixed automatic parallelization, Bend scaling and independent single-core verification.

See the [memory benchmarks](memory/README.md) for peak resident memory, allocation counters and ports of upstream workloads.

See the [single-core scaling benchmarks](scale/README.md) for per-item costs across millions of operations. The tables below measure short-lived example programs.

Fixed main at [47040ea8](https://github.com/Constructive-Programming/fixed/tree/47040ea8) on 2026-12-28. The unit of comparison is the behavior exercised by each example's main function on its checked-in input. There are 20 new programs plus four unchanged Fixed controls. The original examples still teach the wider language.

## Performance

### Elapsed time in µs

| Program | 01 Basics | 03 Result | 04 JSON | 05 Units |
|---|---:|---:|---:|---:|
| Original Fixed | 2583.2 | 2596.1 | 2650.6 | 2761.3 |
| Fixed | 2864.9 | 2795.8 | 2564.5 | 3081.3 |
| Rust | 1763.7 | 2368.6 | 1907.9 | 2038.7 |
| Bend | 3663.1 | 2019.1 | 1930.2 | 2024.1 |
| Goose | 1872.2 | 2036.9 | 2235.2 | 2321.3 |
| Blood | 1885.2 | 1941.8 | 1783.0 | 1610.3 |

Each cell gives the median elapsed microseconds per executable launch. See [the summary](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/results.csv) for p10, p90 and executable bytes, and [the samples](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/samples.csv) for each round (elapsed in ns and child CPU in µs). Sizes are as emitted. Debug sections, static linking and runtime packaging differ, so bytes on disk cannot tell us peak memory usage.

### Child CPU time in µs

| Program | 01 Basics | 03 Result | 04 JSON | 05 Units |
|---|---:|---:|---:|---:|
| Original Fixed | 840 | 799 | 778 | 843 |
| Fixed | 855 | 816 | 804 | 844 |
| Rust | 740 | 767 | 750 | 761 |
| Bend | 1038 | 766 | 773 | 796 |
| Goose | 770 | 730 | 813 | 748 |
| Blood | 722 | 548 | 686 | 673 |

These medians use the difference in cumulative Linux RUSAGE_CHILDREN user plus system time around each launch. They include the loader, runtime and output work, and exclude CPU spent in the Python parent. They are less sensitive to scheduling delays. Wall time minus CPU time is not a direct measurement of queueing.

**The rewrites did not show a CPU speedup.** Their median child CPU times were 1–26 µs higher than the originals. All four original and rewritten p10–p90 intervals overlap substantially. For 01, the rewrite used 855 µs of CPU at the median, with elapsed times ranging from 865 µs at p10 to 11,711 µs at p90. Even a large reduction in Fibonacci work is hard to distinguish at this scale.

Blood had the lowest median child CPU time on all four fixtures. Fixed was 49–115 µs above Rust. Those figures include startup work and differ by less than the spread within each Fixed program. Fixed emitted the smallest executables for all four workloads (17,624–42,896 bytes). To investigate launch costs, start with a blank program per runtime and measure dynamic loading and system calls before changing the language.

### Measurement protocol

* On Linux x86-64, AMD Ryzen Threadripper PRO 3955WX, 16 logical CPUs available to the process, Python 3.13.18. Shared host, default scheduling and thread counts. No isolation or frequency control.
* Compile once, outside timing. For each of five warmup and 101 measured rounds, shuffle all 24 programs with a seeded RNG. Each trial starts a fresh process. Open the golden input before timing. Measure Python subprocess launch through stdout capture and exit with a monotonic clock. Check return status and compare stdout after timing. The reported percentiles are sorted observations 11, 51 and 91. They describe run-to-run spread, not confidence intervals.
* One exception to byte equality applies to Bend 05. Require the exact labels, units and surrounding text, but compare the four quantities with relative tolerance 0.000001. Bend 2 has F32. It prints 10.438414 for the speed and omits the decimal point on 80 and 75. Other implementations use double precision.
* This measures running tiny command-line programs. It includes process startup, dynamic linking, I/O, formatting and shutdown. Several inputs are literals that optimizers can evaluate early. Do not extrapolate to parser throughput, allocation costs, parallelism, compile speed or large services. A fastest-language ranking would overstate what the fixtures distinguish.

## Source size

| Program | 01 Basics | 03 Result | 04 JSON | 05 Units | Total |
|---|---:|---:|---:|---:|---:|
| Original Fixed | 34 | 77 | 72 | 115 | 298 |
| Fixed | 14 | 11 | 64 | 100 | 189 |
| Rust | 14 | 9 | 55 | 80 | 158 |
| Bend | 23 | 9 | 87 | 92 | 211 |
| Goose | 17 | 11 | 15 | 43 | 86 |
| Blood | 18 | 8 | 10 | 53 | 89 |

Fixed falls from 298 to 189 lines, a 36.6% reduction. Example 03 accounts for 66 of those 109 removed lines. Across 04 and 05 together the saving is 23 of 187 lines (12.3%). These two programs are the stronger guide to remaining language friction.

Physical nonblank lines excluding comment-only lines, including imports, braces, declarations and main. Blood's shared one-line package manifest and the common harness are excluded. Rust uses rustfmt and Goose uses its formatter. Layout and standard library coverage matter. A compact implementation of a single lookup has less scope than a reusable path interpreter.

## What is kept here

The runners that CI and the site use, and the text of each study, with the programs that only a study uses. The programs that CI measures are in [`bench/programs`](../programs), one directory for each [category](../../docs/plans/benchmark-suite.md#categories), with their versions in other languages beside them. The Blood versions stay in `blood/` and the Rust queens in `continuations/idiomatic/`, where their build tools look for them. The raw data of finished studies and the scripts that only they used were deleted on 2 January 2027. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison) is the last that has them, and links to them lead there. A runner writes its CSV files beside the programs, where git ignores them.

## The performance gate

The workflow [`performance.yml`](../../.github/workflows/performance.yml) blocks a change that makes the compiler, or the programs it builds, worse by more than a limit. [`gate.py`](gate.py) builds two compilers on one machine, gives both the same programs (the Fixed ones of [Continuous benchmarks](#continuous-benchmarks)), and compares them:

| Job | Measure | Compared with | Limit |
|---|---|---|---:|
| `performance counts` | instructions of each program, on one lane, under valgrind | the commit before the change | +1% |
| | heap cells, heap and frame cells, `dup`s and `drop`s, witness calls | the same | +1% |
| | memory that the compiler allocates for each build, and for the first one of a JVM | the same | +5% |
| `performance times` | run time of each program, and on all CPUs where it is parallel | the baseline | +20% |
| | build time of six programs in a warm JVM, and of one in a new JVM | the baseline | +20% |

The gate runs when a change can affect what it measures: the compiler, its build, or a program of `bench`. [`changed.sh`](../../.github/changed.sh) decides that from the paths, and decides which tests run too.

A loss of fewer than 1,000 instructions, cells or counts is ignored. A time is the median ratio of 11 rounds (7 for the new JVM) in which both compilers take turns. What is too slow is measured again for twice as many rounds, and only the second result counts.

**The baseline** is the commit that the tag `bench-baseline` names. It is built and run again beside the change, since milliseconds from another run may come from another CPU. Every Monday and for every release, both jobs compare `main` with it, with three times the limits for counts and memory. If nothing is lost, the tag moves to that commit. If something is, the run fails and the tag stays.

**To accept a loss**, give the reason in a commit message, in a line of its own for each program. `*` stands for any text, and a name that starts with `build/` means what the compiler spends:

```text
Bench-accept: recursion/rbset the insertion now checks its bounds
Bench-accept: build/* the prelude has 40 more functions
```

A line counts for every comparison that spans its commit, so an accepted loss does not block the changes that follow. The reverse also holds: until the baseline moves past the line, the time of that program is not guarded. Name single programs where you can.

**On your machine.** The gate needs valgrind, clang and sbt. The base is a clone, since sbt does not load in a linked worktree with a detached `HEAD`:

```sh
git clone . /var/tmp/base && git -C /var/tmp/base checkout --detach bench-baseline
python3 bench/comparison/gate.py counts /var/tmp/base target/gate
python3 bench/comparison/gate.py times /var/tmp/base target/gate --filter '^reuse/'
```

**What it cannot see.** Instructions do not show cache misses or a lost vectorization until the time moves 20%. A program that the older compiler cannot build is named in the summary and not compared. Several changes that each stay under a limit can add up; the weekly run finds them only if they pass its wider limits.

## What the programs guard

A program warns of a lost optimization only if it needs that optimization. A line in the program says which ones it needs:

```text
// guards: frames, fusion
```

Built with `--no-frames`, or with `--no-fusion`, the program then runs at least 10% more instructions. Every Monday the job `guards` of [`performance.yml`](../../.github/workflows/performance.yml) runs [`guards.py`](guards.py), which builds each program with each of its switches. The job fails if a switch costs a program no more than 1%, the limit of the gate. Then the compiler no longer needs the optimization there, or the program has to change. It does not hold back the baseline. A test asks that each switch of the compiler has a program that guards it, so a new optimization brings a switch and a program. The exception is `parallel`: instructions are counted on one lane, so only the run time on all CPUs, in `performance times`, shows its gain.

```sh
python3 bench/comparison/guards.py target/guards   # needs valgrind, clang and sbt
```

## Continuous benchmarks

The workflow [`benchmarks.yml`](../../.github/workflows/benchmarks.yml) measures Fixed on a GitHub-hosted runner every Monday and on demand. Anyone who can push to the repository can start it on any branch:

```sh
gh workflow run benchmarks.yml                                     # everything, on main
gh workflow run benchmarks.yml --ref my-branch -f filter='^arrays/' -f rounds=41
gh run download <run-id>                                           # results.json and summary.md of each job
```

GitHub offers the manual start, and runs the schedule, only once the workflow is on `main`. Results are on the page of the run for as long as GitHub keeps it, and in its artifacts for 90 days. The workflow gates nothing, holds a read-only token and does not run for pull requests.

| Job | Programs | Compared with |
|---|---|---|
| `native` | `*/*`: [38 programs of `bench/programs`](../programs) with a C version beside them, eleven of them the numeric kernels of `arrays` | C, `clang -O2` |
| | `scalar/startup`, `recurrence`, `gcd` and `decimal`: one program, [`scale.fixed`](../programs/scalar/scale.fixed) | Rust (`-O`, overflow checks), Bend, Goose, Blood |
| | `recursion/subset-sum`: a search that chooses and gives up, by effect handlers and by direct calls | direct calls in Rust, Bend, Goose and Blood |
| | `recursion/trees`: binary trees | Bend, Goose and Blood; Rust with `Box` and with an arena |
| | `recursion/queens-13`: all solutions for 13 queens, with `BitSet` on `u64`, on one CPU and on all | Rust with rayon, Bend, Goose and Blood, on the same CPUs |
| | `arrays/histogram`: 2^24 keys, on one CPU and on all, with [`histogram.fixed`](../programs/arrays/histogram.fixed) | Bend, Goose and Blood on the same CPUs; C, `clang -O3`, on one CPU |
| | `arrays/set-bits-*`: `foldSetBits` | nothing |
| | `placement/rint` and `rstr`, `recursion/pint` and `pstr`: [two reads of a short list](placement/README.md), by recursion and by folds | nothing |
| `front-end` | JMH over the scanner, parser, namer and typer | nothing |

**How `native` measures.** [`ci.py`](ci.py) builds everything first. It then runs one warm-up round and 21 timed rounds, each with all programs in a new order from a fixed seed. Each run is a fresh process. [`memory/measure.c`](memory/measure.c) takes its wall time, CPU time and peak memory, start-up included. A program on one CPU is pinned to it. Every run's output is checked, the warm-up's too. A program that does not build, fails or answers wrongly is named in the summary, loses all its samples, and fails the job after the others are measured. The runtime's counters (allocations, reuses, `dup`s and `drop`s) come from a separate `--stats` build that is not timed.

`results.json` holds the metadata (commit, local changes, link to the run, runner image and its version, kernel, CPU, memory, load, versions of every compiler, Java, Python and sbt), the summary rows, the counters, the failures and every sample. For `front-end` it holds the metadata and JMH's own output.

**What the numbers can say.**

* Compare ratios. A hosted runner is a shared virtual machine, and the next run may get another CPU model. Milliseconds of two runs are comparable only if the metadata agree, and then only roughly.
* A ratio is the median of the ratios of each round, with its first and third quartile. That range is a spread, not a confidence interval. Ratios can move too when the CPU model changes.
* The counters do not depend on the machine. A change in them is a change in the compiler, the runtime or the program.
* Some programs take a few milliseconds, so process start-up weighs on them. `scalar/startup` shows how much. `bench/programs/run.sh` times `main` alone.
* The CPUs of a runner are hardware threads, and may share cores. The rows on all CPUs show that programs run in parallel, not how they scale.
* There are no instruction or cycle counts: the runners do not offer the hardware counters. Use `bench/programs/run.sh` on a machine that has them.
* The answers of the front-end job are not checked. The test suite does that.
* [`peers.sh`](peers.sh) pins Bend, Goose and Blood by commit and SHA-256, and the workflow pins Rust. These are the latest versions of 29 December 2026: Bend `6dda2093` on Bun 1.5.0, Goose `939062aa`, Blood 0.0.26 and Rust 1.101.0. All but Bend are newer than in the studies above, so their numbers differ for that reason too. The pins move by hand, not on their own.
* The ports state the same work, not the same machine steps. For the trees, the Fixed program is written with [`unfold` and `fold`](../programs/recursion/trees.fixed), as the language asks, and the compiler joins the two: it builds no tree at all, so its row measures the whole program and not an allocator. Goose and the Rust arena take nodes from a pool, and the [Bend](../programs/recursion/trees.bend), [Blood](blood/src/trees.blood) and Rust `Box` programs are written with a cell for each node. For the histogram, Fixed, [Goose](../programs/arrays/histogram.goose) and [Blood](blood/src/histogram.blood) write the keys in parallel and count them on one thread, while the upstream Bend program does both in parallel.
* The 38 programs of the first row have C versions alone.
* The two kernels of `arrays` on measured data are absent, since the data is not in the repository.
* Nothing here compares a run with the one before or raises an alarm. [The performance gate](#the-performance-gate) does, for Fixed alone.

**On your machine.** The same runner works on any Linux machine with the build environment of Fixed, clang, Rust 1.101.0 and network access (six upstream sources are fetched and checked by SHA-256, and cargo fetches rayon). `peers.sh` installs Bend, Goose and Blood in a new directory, on x86-64, and takes a few minutes:

```sh
bench/comparison/peers.sh /var/tmp/peers > /var/tmp/peers.env && . /var/tmp/peers.env
python3 bench/comparison/ci.py native /var/tmp/results --rounds 5 --filter '^arrays/'
(cd bench/comparison && python3 -m unittest test_ci)
```

As with `run.sh`, a build may rewrite the tracked `props.lock` beside the programs. Restore it with `git checkout` unless you mean to update it.

## Program-by-program review

### 01 · Console and Fibonacci

[Fixed](fixed/01.fixed) · [Rust](rust/01.rs) · [Bend](bend/01.bend) · [Goose](goose/01.goose) · [Blood](blood/src/basics.blood)

[The original](../../examples/01_basics.fixed) unfolds a list of indices and rebuilds a Nat per index. At 20 terms it performs 190 Fibonacci updates. The ports carry the pair forward in 20 updates. The change is algorithmic. It would be misleading to attribute any improvement solely to code generation. Fixed accepts the decreasing unsigned counter without Diverge and emits a loop backedge in the IR. The old comments suggest an unnecessary restriction on recursion.

Rust and Goose use loops, Blood uses a range, and Bend matches a Nat. The checked input is one line containing Ada. Bend uses Linux /dev/stdin and reads at most 65536 bytes. Blood reads a bounded whole input and trims whitespace, so its interactive EOF and whitespace behavior differs. The benchmark does not test arbitrary names.

### 03 · Fallible parsing

[Fixed](fixed/03.fixed) · [Rust](rust/03.rs) · [Bend](bend/03.bend) · [Goose](goose/03.goose) · [Blood](blood/src/result.blood)

[The original](../../examples/03_option_result.fixed) defines a local Optional, providers, search helpers and a Fail handler. Its only executed call parses "42", doubles it, divides by three and prints 28. Each rewrite keeps a fallible parse and a failure branch. Constant three cannot be zero. No port needs a dynamic zero-divisor check here. Most of the LOC reduction comes from dropping teaching scaffolding. This fixture exercises neither an invalid parse nor optional user lookup. Error text and overflow semantics differ, including Bend's U32 range.

Fixed's first rewrite hit T011 on Result.err with candidates Decoded.Err and Parsed.Err. The working version names Parsed.Ok and Parsed.Err and keeps ParseError until display. Rust's question mark and Blood's checked failures propagate the error directly. Goose returns a value and success flag. Bend matches Maybe.

### 04 · Ordered JSON and navigation

[Fixed](fixed/04.fixed) · [Rust](rust/04.rs) · [Bend](bend/04.bend) · [Goose](goose/04.goose) · [Blood](blood/src/document.blood)

[The original](../../examples/04_json.fixed) and Fixed port use a derived fold returning indentation-sensitive functions. The port factors common delimiter and padding logic into block. Rust uses recursive matching, a vector of pairs to preserve order and try_fold on a path. Bend uses a recursive tagged tree with explicit list and field variants. Its tree allows malformed combinations, and lookup evaluates the remainder even on a hit.

Goose and Blood parse a compact literal into their standard document representations, then format the root and a looked-up subtree. They include parsing and library code, while the other three construct a tree directly. Only Fixed and Rust retain general object-key paths. The others implement the single key exercised. The hand-written printers assume the fixture's safe strings and number range. They are unsuitable as general JSON encoders. Exact order, whitespace, boolean case and second rendering are checked.

### 05 · State transitions and dimensions

[Fixed](fixed/05.fixed) · [Rust](rust/05.rs) · [Bend](bend/05.bend) · [Goose](goose/05.goose) · [Blood](blood/src/units.blood)

[The original](../../examples/05_phantom_types.fixed) simulates a socket. No network traffic is timed. The port uses a pipeline for the door, keeps the reusable same-unit add, and removes unused operations. Rust consumes typestate wrappers with PhantomData and uses unit newtypes. Goose uses distinct records per state and unit. Bend indexes types by erased state and measure values. Blood uses generic tags and explicit moves for door names. Only the exercised conversions are compared.

Two negative probes against the rewritten Fixed program produced T002. After relocking, open(door) required Unlocked and received Locked. After computing speed, add(distance, time) required Meters and received Seconds. This verifies state and dimension mismatches. It does not show that old aliases are unusable or that all wrappers disappear after optimization.

## Language features in the tested versions

| Concern | Fixed | Rust | Bend 2 | Goose | Blood |
|---|---|---|---|---|---|
| Abstraction | Capability bounds, satisfactions, concrete data | Traits, generics, enums | Indexed data, laws, proofs | Records, enums, generic instantiation and overloads | Traits, generic structs and enums |
| Iteration | Structural descent and derived folds | Loops, iterators, recursion | Structural matches and recursion | Imperative loops and case functions | Loops, pattern matching |
| Failure | Result folds, typed effects and abort handlers | Result, Option, ? | Maybe, Result and IO | Multiple returns, nullable references and guards | fails, ?, try/catch |
| I/O boundary | Console and Decode in effect rows | Library calls returning io::Result | IO(Unit) with do notation | Ordinary calls to standard modules | Stdio service in needs |
| Storage model | Compiler-selected layouts, ownership analysis, RC and regions where supported | Ownership, borrowing and explicit containers | Pure values, linearity and sharing annotations | Compiler-managed data stacks, rooted references | Borrow by default, explicit move and mut |
| Numeric choice here | u64, f64, BigDecimal in the tree | u64, f64, i64 tree leaf | Nat, U32, F32 | Signed loop counters, u64 parse, f64 | u64 and f64 |
| Formatting | show and concat chains | Format strings | Explicit show and ++ | Variadic print and builders | Interpolation |
| Native path tested | ship through LLVM | rustc optimized | Bend 2 C backend | Optimized C build | Release build |

This table describes available idioms and the paths used. Fixed's broader specification includes planned behavior. In particular these cases do not demonstrate general resumable handlers, representation selection across packages, or automatic parallelization. No concurrency workload is present.

## What to change in Fixed

1. **Teach executable idioms first.** Put the decreasing-counter version beside the capability tutorial and show the inferred loop in compiler documentation. Preserve the polymorphic unfold exercise separately. Add a regression that rejects accidental list or Nat allocation in the one-pass loop. A range fold should lower to the same loop and handle zero iterations without evaluating its body.
2. **Make the common Result path independent of provider names.** Reproduce the String-error variant of 03 with Result.err and report the expected error type beside each rejected candidate. [The prelude contract](../../spec/stdlib.md) gives Parsed a ParseError, so silently selecting it for a String error would be wrong. Provide or expose a success-map operation that preserves the error and provider. Test a valid integer, invalid text, overflow and two genuine matching providers. Retain ambiguity errors when evidence cannot select a unique implementation.
3. **Give ordinary output the formatting convenience already visible in trace.** Start with a library operation for writing multiple Show values to one destination. Reuse the interpolation grammar only if evaluation order, escaping, effects and single evaluation are specified. Exercise nested quotes and UTF-8. Measure allocations per Fibonacci line before committing to syntax.
4. **Reduce the cost of recursive rendering.** The function-valued fold in 04 expresses inherited indentation but requires lists of renderers. Prototype a fold with a context parameter or a destination-based document writer. Require byte parity on empty, wide and deep trees, escaped strings and missing fields. Compare allocated bytes and peak memory as depth and width vary independently. Keep the existing general fold available.
5. **Keep the phantom checks and simplify their declarations.** The pipeline reads cleanly. Most remaining ceremony is declaring marker types, repeating bounds and extracting values. Evaluate a concise zero-field declaration and a safe way to change an erased index inside the defining module. Preserve both T002 probes. A general unchecked retag would undermine the door example.
6. **Expand native coverage before drawing broader conclusions.** On this checkout the first native failures were B005 for 02 (unresolved representation), 06 and 09 (DoExpr) and 10 (StructLit). The first errors for 07, 08 and 11 were T001 on max, String.fold and C.foldRight respectively. Several files have additional diagnostics. Address DoExpr first to unblock two examples at once, then add a golden fixture for each newly runnable program.

### Next performance experiment

Run a separate batch suite with a runtime-supplied seed and a checked output digest. Sweep record counts until each process spends at least 100 ms computing. Measure three sizes plus an empty driver, retain the intercept and compare slopes in ns per record. Separate JSON parsing from tree traversal and rendering. Include both library and hand-written versions. Exercise successful and failing parses, and use bounded inputs to prevent width differences from changing the answers. Compare generated code and allocation counters before attributing a timing difference to capabilities or effects.

## Reproduction and sources

Run the numeric tolerance tests and both negative Fixed probes with `cd bench/comparison && python3 -B -m unittest`. From the repository root, run `python3 bench/comparison/run.py`. It overwrites the two CSV files, builds into a temporary directory, and uses the repository's existing golden files. A normal Fixed native build environment with sbt, Java, LLVM and a C compiler is required. Set FIXED_CP to a previously exported compiler classpath to skip sbt. Ensure the following tools are on PATH.

* Fixed uses `sbt 'export compiler/Compile/fullClasspath'`, then `java -cp … fixed.Main ship`. See [the project guide](../../README.md) and [memory design](../../spec/memory_management.md).
* [Rust](https://doc.rust-lang.org/std/marker/struct.PhantomData.html) 1.99.1, rustc -O, 2021 edition with overflow checks enabled. See the [compiler options](https://doc.rust-lang.org/rustc/codegen-options/index.html).
* [Bend 2.0.41](https://github.com/bendlang/bend/tree/6dda2093ab084e21529e1906b3d0e55b8b5ebe50), native -o output. We ran bend2/main.ts with Bun 1.4.0. Set BEND to an executable wrapper that forwards arguments to this entry point if the installed bend is the older HVM version. See [Base](https://github.com/bendlang/bend/blob/6dda2093ab084e21529e1906b3d0e55b8b5ebe50/bend2/base.bend).
* [Goose 55c1b44](https://github.com/aardappel/goose/tree/55c1b442f617f9d57e5a05b0d0d897b94e636b23), CMake Release compiler, goose build defaults with GCC 16.2.1. Set GOOSE_STDLIB to the checkout's stdlib when using a build tree. See [JSON](https://github.com/aardappel/goose/blob/55c1b442f617f9d57e5a05b0d0d897b94e636b23/docs/stdlib.md#json).
* [Blood 0.0.25](https://github.com/anomalyco/blood/releases/tag/v0.0.25), blood build --release. See [the language guides](https://github.com/anomalyco/blood/tree/v0.0.25/docs/guide). The local driver warned that it could not verify the Clang 23 configuration. The builds succeeded and their outputs were checked.
