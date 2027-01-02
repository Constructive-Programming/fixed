# How each language expresses the workload

> This study is finished. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/idiomatic) is the last with its raw data and all of its scripts. Check it out to run the commands below.

For a language comparison, start with the solutions below. For the incremental
cost of a Fixed handler, compare [direct Fixed](../extended/direct.fixed)
with [effectful Fixed](../extended/effects.fixed) from the **same compiler**.
The [original controls](../extended/README.md) keep a common algorithm
where possible. This study adds alternatives without replacing those files.

## Implementation choices and sources

| Language | Search and scheduling | Control flow and storage |
|---|---|---|
| Rust | [Bit masks and Rayon](queens.rs) split work at the first two rows, then recurse locally. | [Result propagation, successors and Rc](flow.rs) express an early exit, a lazy stream and single-threaded copy-on-write. |
| Bend 2 | [A balanced fork tree](../../../programs/recursion/queens.bend) dispatches prefix searches. A decreasing fuel argument bounds recursion. | [Result matching](flow.bend) propagates failure. The [existing emit loop](../extended/main.bend) already fuses generation and reduction. |
| Goose | [Worker-local arrays](../../../programs/recursion/queens.goose) retain a row's unused choices during iterative backtracking. A `par for` writes independent counters. | [Nonlocal return and a coroutine](flow.goose) provide the early exit and a producer with 128 yields and a final return value. |
| Blood | [A task pool](../../blood/src/queens.blood) dynamically assigns prefixes, one per chunk. | [Typed failure, Iter and service layers](../../blood/src/flow.blood) use Blood's own interfaces for failure, iteration and nested calls. |
| Fixed | [Tabulate over independent prefixes](queens.fixed.inc) with either direct or effectful search. The compiler decides whether to distribute the work. | The existing examples use `handle`, affine emission, multi-shot choice and functional array updates. See the [measured scaling](../FIXED-RESULTS.md#parallel-search). |

### Why these choices

- **Rust.** [Theodz's N-Queens walkthrough](https://theodz.github.io/tutorial/rust/2016/11/22/rust-n-queens.html)
  explores backtracking and the cost of constructing follow-up boards. Here only
  the count is observed, so three masks suffice. [Rayon's parallel iterators](https://docs.rs/rayon/1.12.0/rayon/iter/trait.ParallelIterator.html)
  let us sum independent prefix counts. [successors](https://doc.rust-lang.org/std/iter/fn.successors.html)
  includes the seed, so taking 129 terms covers the 128 emitted values plus
  the terminal value. [Rc::make_mut](https://doc.rust-lang.org/std/rc/struct.Rc.html#method.make_mut)
  fits a local snapshot. The matched control retains Arc.
- **Bend.** The pinned [upstream Queens implementation](https://github.com/bendlang/bend/blob/6dda2093ab084e21529e1906b3d0e55b8b5ebe50/bench/runtime/queens/main.bend)
  uses four opening rows, a permutation, parallel forks and candidate masks.
  We use two rows for this smaller board. [How BendRT runs programs](https://bend2.dev/notes/bendrt-explained/)
  explains fork balance and when arrays copy. The immutable and updated
  [array controls](../extended/main.bend) retain linear threading and explicit
  cloning respectively. A shared writable fork would change snapshot semantics.
- **Goose.** The project's [N-Queens solver](https://github.com/aardappel/goose/blob/55c1b442f617f9d57e5a05b0d0d897b94e636b23/bench/plb2/goose/nqueen.goose)
  uses an explicit stack. The [parallel loops guide](https://aardappel.github.io/goose/docs/parallel_loops.html)
  explains why static contiguous partitions need care. The upstream
  [resume benchmark](https://github.com/aardappel/goose/blob/55c1b442f617f9d57e5a05b0d0d897b94e636b23/bench/coro/resume_cost.goose)
  compares coroutines to state machines, and the [calculator example](https://github.com/aardappel/goose/blob/55c1b442f617f9d57e5a05b0d0d897b94e636b23/bench/goose/calc.goose)
  exits from nested calls. The [Fibonacci fixture](https://github.com/aardappel/goose/blob/55c1b442f617f9d57e5a05b0d0d897b94e636b23/bench/bddicken/fibonacci/goose/fibonacci.goose)
  also uses naive recursion. That remains the regression workload.
- **Blood.** The v0.0.25 [concurrency guide](https://github.com/anomalyco/blood/blob/v0.0.25/docs/guide/concurrency.md),
  [effects guide](https://github.com/anomalyco/blood/blob/v0.0.25/docs/guide/effects.md)
  and [language guide](https://github.com/anomalyco/blood/blob/v0.0.25/docs/guide/language.md)
  describe the APIs used here. The service layers are provided once at the
  root. The test observes the same sequence of calls but does not measure
  reinstalling two handlers per iteration.
- **Fixed.** The [CPU lanes plan](../../../../docs/plans/parallel-lanes.md)
  and [registration benchmark](../../../programs/arrays/registration.fixed) motivate
  tabulation. The [13-column par version](../extended/lanes.fixed.inc) is still
  available for comparison. The current Fixed search tests individual columns
  using arithmetic. The peers peel available bits directly. That difference
  affects serial performance as well as scaling.

### What stayed comparable

All search variants count complete solutions without symmetry shortcuts.
A slot maps to `(137 * slot) % 256`, whose high and low nibbles give the
first two columns. The multiplication permutes all 256 pairs. At N=13 exactly
132 are legal. In natural order, eight blocks of 32 would contain 21, 20, 20,
20, 20, 20, 11 and 0 legal pairs. The permutation gives 17, 17, 16, 15, 16,
18, 15 and 18. Subtrees still vary in cost. Peer programs are checked at
N=8, 12 and 13. The Fixed entry point targets N=13 only.

The control row for Queens is the original serial scan. The new implementation
changes both search and scheduling, so compute scaling only against its own
one-CPU run. The older process-based results answer a different question.
For early exit, the control computes 16 transitions. The alternative descends
through 16 calls and exits before return-side work can execute. A compiler may
eliminate the unwinding entirely. The generator returns a sum over exactly
129 states. Only Goose uses an explicit coroutine in this comparison.

For linear chains, depth sweeps, repeated calls, binary fork, pruning,
replay and BST enumeration, keep the direct loops, structural recursion
and paired accumulators in the [original](../README.md) and
[extended](../extended/README.md) suites. They implement the output contract
without inventing a continuation runtime in each peer. Replacing enumeration
with the Catalan formula or naive Fibonacci with fast doubling would measure
different algorithms. The Python oracle can use those shortcuts.

## Measurements

[Raw samples](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/idiomatic/samples.csv) and [summary with peak RSS and wall-time spread](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/idiomatic/results.csv)
cover 41 configurations × seven rounds. The tables here use medians.
All timed outputs passed the same reference checks. The host was busy, so
use CPU time for serial comparisons. A follow-up on an idle host is needed
before drawing conclusions about scheduler scaling.

### Serial CPU time in milliseconds

| Test | Rust | Bend | Goose | Blood |
|---|---:|---:|---:|---:|
| 13-Queens, original scan | 74.48 | 112.94 | 79.03 | 72.04 |
| 13-Queens, native solver on one CPU | 32.27 | 55.92 | 32.63 | 47.80 |
| Two million early exits, direct control | 101.16 | 101.40 | 102.74 | 100.54 |
| Two million early exits, language idiom | 101.78 | 111.14 | 104.49 | 119.03 |
| Generator, direct control | 77.98 | 78.10 | 78.64 | 77.80 |
| Generator, language idiom | 78.26 | same source | 78.25 | 77.89 |

The generator implementations were within 1% of their own controls in this
run. The Goose coroutine performs real yield/resume operations in source.
The other programs can fuse generation with consumption. These numbers cannot
establish an isolated cost per suspension. The early-exit test always takes
the failure path. Its results do not predict the cost of infrequent errors.

Two extra within-language comparisons used the same outputs. Blood's layered
services took 77.86 ms versus 77.63 ms for direct calls. For Rust's 16 MiB
snapshot, Rc took 99.42 ms read-only and 116.30 ms updated versus 99.13 ms
and 113.16 ms for Arc. Both approaches retain the base while visiting a
branch. Reading the entire array dominates the reference-count operations.

### Single-process 13-Queens elapsed time in milliseconds

| Allowed logical CPUs | Rust | Bend | Goose | Blood |
|---:|---:|---:|---:|---:|
| 1 | 39.01 | 71.77 | 45.80 | 81.89 |
| 2 | 46.97 | 58.67 | 47.20 | 61.66 |
| 4 | 27.45 | 54.17 | 44.94 | 42.99 |
| 8 | 31.20 | 53.02 | 38.80 | 45.78 |

For example, the Rust two-CPU median had a 17.64 ms median absolute deviation.
That variation is larger than the apparent slowdown from one to two CPUs.
CPU affinity limits where a process runs and does not reserve those CPUs.
The table reports the CPU allowance, not a measured count of busy workers.

## Reproduce

Use the [pinned peer toolchains](../../README.md#reproduction-and-sources),
Cargo and GNU time on Linux. Rayon 1.12.0 and its dependencies are locked in
[Cargo.lock](Cargo.lock). Rust release builds keep integer overflow checks.
Goose uses its default build, Blood uses release mode and Bend runs CPU-only.
Blood warned that it could not verify the Clang 23 configuration. The
[runner](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuation_idioms.py) builds into a temporary directory.
It warms up each configuration and shuffles alternatives and controls
together each round. It sets affinity and the corresponding thread settings.
Measurements include program launch, runtime initialization, input/output,
GNU time and exit. Builds and oracle computation are excluded.

From the repository root:

```sh
python3 -B bench/comparison/continuation_idioms.py
(cd bench/comparison && python3 -B -m unittest test_continuations test_continuation_extra test_continuation_idioms)
```

Add `--with-fixed` to include the new direct and
effectful two-row N-Queens variants. It writes separate `combined-*.csv`
files. Use the [extended runner](../extended/README.md#reproduce) for the
other Fixed workloads.
