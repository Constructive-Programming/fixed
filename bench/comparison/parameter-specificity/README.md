# How much does generalizing a Fixed parameter cost?

> This study is finished. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity) is the last with its raw data and all of its scripts. Check it out to run the commands below.

The 34 signature edits in 19 files (`ed77bb9d`) kept all measured answers and
all default-build allocation, reuse, reference-count and witness counters
unchanged. Across the 22 workloads the median ratio of after to before CPU
time was 0.999. The largest cost appears when specialization is disabled.
Five manual changes from a concrete list to `Folding` then cost between 1.35×
and 11.45× as much CPU time. The current W119 warning does not suggest these
five edits.

The [design and scope](../../../docs/plans/parameter-specificity.md) distinguish
two questions. Enabling the warning leaves generated code unchanged. Accepting
a suggested edit changes the program the optimizer sees.

## What W119 detects

- The compiler checks the proposed signature and its callers in a scratch
  compilation. It reports high-confidence private cases by default. Use
  `--warn-parameter-specificity=all` for broader review or
  `--no-warn-parameter-specificity` to disable it.
- [Warning counts](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/w119-counts.csv) across 20 builds of the edited programs fell
  from 33 to zero by default, and from 40 to seven in the opt-in mode. On 26
  additional programs the counts stayed at zero and 16 respectively.
  The two Queens builds reuse helper code, so these counts include duplicates.
  [Diagnostic details](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/w119-details.json) record the suggested edits.
- All [40 LLVM comparisons](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/ir-parity.csv) matched byte for byte with the
  warning enabled and disabled on the same input. These cover the original and
  edited sources independently. The [paired run](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/results.csv) compares
  **different sources** with the same compiler at `723be3e8`.

## Cost of the warning itself

[This probe](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/WarningCost.java) repeatedly runs the Fixed checker in a single
JVM. It alternates between an unchanged file and a new comment appended on
each round. The comment changes the source cache key without changing the
program. Four warmups precede 11 randomized rounds per file. These are check
times in milliseconds and exclude JVM startup, code generation and linking.

| Standalone file | Changed, off | Changed, default | Unchanged, off | Unchanged, default |
|---|---:|---:|---:|---:|
| Original histogram, two warnings | 71.31 | 201.60 | 72.76 | 72.26 |
| Original image filter chain, seven warnings | 581.13 | 4,630.34 | 578.82 | 583.61 |
| Generalized image filter chain, zero warnings | 573.33 | 574.36 | 572.14 | 571.90 |

The seven-warning file took **7.97×** as long after an edit. W119 rechecks
each candidate separately, up to 32 per unit. The cache helps repeated checks
of identical standalone files. The updated compiler bypasses this cache for
packages because a sibling file or dependency can invalidate a previously
safe suggestion. A regression test changes a sibling caller from a typed
argument to an untyped literal and verifies that the obsolete suggestion
disappears.

**Recommendation.** Before expanding W119, limit the next verification pass
to the affected functions and callers, with a fallback to checking the full
unit when dependencies are uncertain. A per-unit time budget would also let
an editor defer remaining suggestions. Measure the changed-file case when
evaluating improvements. The [raw observations](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/warning-cost.csv) show why
a repeated check of identical input can hide the cost.

## Paired measurements

One pinned CPU, one warmup, five randomized pairs, separate instrumented
executables. CPU medians include process launch. Every measured output was
checked against a reference, including both 16 MiB captures and 73,712
solutions in each Queens build. The [440 timed samples](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/samples.csv) and
[88 instrumented runs](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/counters.json) cover both compiler modes. Timings
below are milliseconds. Small variations are consistent with run-to-run noise.

| Workload | Default before | Default after | Specialization off before | Specialization off after | Extra heap allocations with specialization off |
|---|---:|---:|---:|---:|---:|
| Closures | 9.14 | 9.13 | 10.40 | 14.08 | 200,000 |
| Failing chain | 4.34 | 4.39 | 4.38 | 23.87 | 4,100,000 |
| Fresh map | 8.44 | 8.44 | 8.59 | 27.87 | 4,000,000 |
| Generic chain | 8.42 | 8.45 | 8.50 | 46.30 | 4,000,200 |
| Records | 1.29 | 1.30 | 1.34 | 15.32 | 2,000,000 |
| Histogram | 297.14 | 297.02 | 298.99 | 299.05 | 0 |
| Queens, direct | 451.71 | 451.90 | 452.01 | 452.07 | 0 |
| Queens, effects | 480.82 | 481.04 | 481.61 | 481.37 | 0 |

### Why the five folds differ

In [records](../../programs/fusion/records.fixed), `total` receives the output of
`orders(n).map(discount)`. With a concrete list, even the unspecialized LLVM
contains a second fused loop with a double accumulator. With `is Folding of Order`
and specialization off, `total` receives a capability table and a witness.
The list's mapping and folding functions survive as distinct calls. That
run allocated 2,000,003 heap cells and executed 3,000,000 witness operations.
The concrete version allocated three cells and executed zero witness operations.

The [fusion diagnostics](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/fusion.csv) also lose one fused reference each in
`fail_chain`, `fresh_map` and `generic_chain` with specialization off.
`closures` keeps its fused reference count but pays for 200,000 extra allocations
and 3.2 million extra duplicates. A fused-loop count alone cannot establish
cost equivalence. Every measured allocation and frame count balanced its frees.

**Recommendation.** Keep collection-to-capability rewrites under manual review.
Before making these suggestions automatic, have the compiler show when
generalization removes a known consumer and whether the chosen build mode
recovers fusion. Keep a concrete representation when callers rely on that cost.

## Five-language rerun

The following data comes from the W119 branch, which uses arithmetic histogram
and Queens controls. The bit-operations branch was measured separately.
Use the paired table above to isolate the signature changes.

### Serial CPU time

Median process CPU milliseconds for the largest input of each workload.
The two Fixed columns use recursion schemes without and with handlers.
Other languages implement the same observable work using their own control
flow. The numbers include algorithm and compiler differences. In particular,
recursive inlining in Fixed can share repeated subproblems in Fibonacci and
tree enumeration. These timings do not establish equal recursive call counts.

| Workload | Fixed plain | Fixed handlers | Rust | Goose | Bend | Blood |
|---|---:|---:|---:|---:|---:|---:|
| Linear loop | 149.34 | 149.20 | 149.33 | 149.47 | 149.45 | 149.19 |
| Affine | 133.24 | 238.40 | 155.96 | 163.40 | 156.24 | 128.23 |
| Fork | 153.62 | 748.62 | 160.59 | 153.17 | 269.89 | 160.83 |
| Prune | 208.12 | 756.24 | 211.99 | 172.48 | 261.41 | 203.43 |
| Replay | 152.13 | 365.90 | 131.78 | 190.37 | 160.88 | 151.11 |
| Fibonacci 37 | 1.34 | 1.17 | 105.05 | 21.99 | 150.89 | 82.05 |
| Abort | 99.40 | 150.84 | 99.31 | 101.01 | 99.66 | 99.30 |
| Generator | 82.64 | 252.33 | 76.63 | 76.92 | 76.93 | 76.31 |
| Depth 512 | 115.68 | 209.93 | 135.95 | 136.31 | 135.98 | 111.52 |
| Repeated resume | 31.70 | 135.36 | 32.25 | 38.97 | 42.22 | 34.80 |
| Nested | 76.45 | 76.29 | 76.25 | 104.64 | 76.38 | 76.26 |
| BST 16 | 5.22 | 677.79 | 165.96 | 33.16 | 218.84 | 179.70 |
| Queens 13 | 2,438.40 | 483.43 | 84.12 | 78.22 | 109.89 | 71.10 |
| Immutable capture | 95.42 | 95.35 | 95.97 | 95.27 | 96.82 | 94.83 |
| Mutable capture | 110.08 | 109.23 | 110.69 | 106.50 | 107.77 | 105.41 |

[Core controls](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/continuations/core-results.csv) use seven rounds.
[Extended controls](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/continuations/ext-results.csv) use five. The
[native sweep](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/continuations/native-results.csv) uses seven and includes
alternative idioms and multicore Queens. Each has a matching samples file.

### Native 13-Queens

Median elapsed milliseconds for the native parallel implementations.
All rows use the same program in both columns. The arithmetic Fixed versions
still spend time scanning columns and checking arithmetic.

| Implementation | 1 CPU | 8 CPUs |
|---|---:|---:|
| Fixed plain | 2,291.55 | 378.71 |
| Fixed handlers | 519.97 | 90.96 |
| Fixed direct | 460.79 | 78.73 |
| Fixed direct with effects | 491.45 | 83.46 |
| Rust | 32.18 | 7.38 |
| Goose | 33.67 | 8.98 |
| Bend | 56.80 | 11.40 |
| Blood | 46.64 | 16.70 |

### More results

- [Examples, source lines and binary sizes](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/examples/results.csv) include
  101 samples per program. The tiny workloads are dominated by startup.
- [Scaling](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/scale/results.csv) puts Fixed at 2.956 ns/item for the recurrence
  and 40.482 for GCD. Decimal formatting costs 65.721 ns/item compared with
  Rust at 57.655 and Blood at 24.338.
- [Memory](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/memory/results.csv) shows the Fixed range at 11.36 ms CPU and
  32.24 MiB compared with Rust at 11.82 ms and 32.47 MiB. The packed stack
  reduces peak RSS from 123.86 to 32.30 MiB.
- [Recursion-free memory kernels](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/folds/memory/results.csv) reduced the tree
  workload from 113.02 ms CPU and 9.90 MiB to 18.33 ms and 1.90 MiB. The
  [fold scaling run](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/folds/scale/results.csv) measured 2.878 ns/item on the
  recurrence, 43.629 on GCD and 73.527 on decimal formatting.
- [Multicore histogram](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/multicore/results.csv) shows the arithmetic Fixed
  control going from 1,183.85 ms on one CPU to 122.75 ms on 16. Bend goes
  from 55.33 to 24.71 ms for the same 16,777,216 keys.
- [Runtime versus C](runtime-2026-12-29-w119.md) and
  [imaging versus C](imaging-2026-12-29-w119.md) use the repository runner's
  best of five internal wall times. Keep those separate from the process
  medians reported above. The two measured imaging datasets ran in 722.2 ms
  for LoDoPaB and 2,400.1 ms for Walnut, 1.10× and 1.09× their C times.

## Verification and limits

The W119, CLI and specialization suites passed all 41 targeted tests.
A temporary build combining W119 with built-in bit operations passed 14
warning tests and nine bit-operation tests. On the real histogram code,
W119 suggested `fn mix(x: N is Bits) -> N` and left the concrete key generator
alone. Both generic histogram variants passed without warnings after the
read-only parameter edits. The documentation site built. The broader compiler test reports had one known
failure in the ten-million-node deep-tree fold with recursive inlining on.
That failure also appeared on the separate bit-operations branch. The
measurements here are for native Linux x86-64 on this machine. A single
CPU and input distribution cannot establish that all providers have the
same cost.

## Reproduction

The compiler and source edits are on `kryptt/fixed-parameter-specificity`.
The original signature snapshot is `29f2b66f`. The W119 implementation is
`723be3e8`. The cache fix in `110a7ff5` changes how package warnings are checked
when another file changes. These benchmark programs are standalone files.

Use the [comparison toolchains](../README.md) on Linux with 16 available
CPUs and a full Git checkout containing the baseline. This run used the
Threadripper PRO 3955WX and Clang 23.1.6. Blood printed a Clang configuration
warning. The peer drivers validated all outputs. The memory and multicore
runs used offline copies of the upstream inputs verified against the
[driver's hashes](../memory.py). The regular drivers can also fetch them.

Run from a disposable checkout. The comparison drivers write to their usual
directories. Copy the results into a new snapshot when preserving a run.

```sh
export FIXED_CP="$(sbt -Dsbt.supershell=false compiler/compile 'export compiler/Compile/fullClasspath' | tail -1)"
out=bench/comparison/parameter-specificity
python3 "$out/paired.py"
(
  cd bench/comparison
  for suite in run scale memory multicore
  do
    python3 "$suite.py"
  done
  for suite in core ext native
  do
    python3 integrated.py "$suite"
  done
  python3 fold_comparison.py scale
  python3 fold_comparison.py memory
)
for suite in runtime imaging
do
  SUITE="$suite" MODES=default NAME=w119 REPORT_DIR="$out" bash bench/runtime/run.sh 5
done
```

[The paired driver](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/parameter-specificity/paired.py) reads the original sources from Git and
constructs both Queens entry points. It checks outputs during warmup, during
timing, and in separate `--stats` builds with `FIXED_RT_STATS=1`. The two
16 MiB capture cases use independent reference digests. The extra compiler flag
`-XX:TieredStopAtLevel=1` affects the JVM compiling Fixed, outside the
native timing interval.

To reproduce the warning probe from the repository root, use the same
`FIXED_CP` and `out` variables.

```sh
tmp=$(mktemp -d)
mkdir "$tmp/before" "$tmp/after"
git show 29f2b66f:bench/comparison/memory/histogram.fixed > "$tmp/before/memory_histogram.fixed"
git show 29f2b66f:bench/imaging/filter_chain.fixed > "$tmp/before/imaging_filter_chain.fixed"
cp bench/programs/arrays/filter_chain.fixed "$tmp/after/imaging_filter_chain.fixed"
javac -cp "$FIXED_CP" -d "$tmp" "$out/WarningCost.java"
java -cp "$FIXED_CP:$tmp" WarningCost "$tmp/before/memory_histogram.fixed" \
  "$tmp/before/imaging_filter_chain.fixed" "$tmp/after/imaging_filter_chain.fixed"
```
