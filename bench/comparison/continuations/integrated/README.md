# Fixed after continuation optimization and recursive inlining

> This study is finished. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated) is the last with its raw data and all of its scripts. Check it out to run the commands below.

29 December 2026 · compiler `14a3e80f` · [All tables](RESULTS.md) · [Raw main trials](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/core-samples.csv) · [Extended trials](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/ext-samples.csv) · [Native trials](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/native-samples.csv)

**Folds now beat Goose on the two recursive workloads that prompted this investigation.** At one CPU, Fixed took 1.66 ms for Fibonacci 37 and 5.38 ms to count 35,357,670 binary search trees. Goose took 22.35 and 33.14 ms. Two important exceptions are search expressed with repeated multi-shot resumption and arithmetic-heavy board operations.

The compiler applies the recursive inliner from `81dc46df` to the continuation and fusion branch at `26e3af76`. The pass runs after value spreading and before evidence cleanup and yield splitting. This isolates those changes from unrelated main-branch changes. These measurements apply to the combined branch.

## Which implementation is idiomatic?

[Plain Fixed](../styles/ext-plain.fixed.inc) uses folds and bounded unfolds. [Handler Fixed](../styles/ext-handlers.fixed.inc) expresses requests through linear, affine, abortive and multi-shot operations. Both have zero explicit recursion. They use capabilities for indexed storage, with explicit word widths for the benchmark arithmetic and the shared input protocol. They still have to specify some accumulator seeds, index conversions and depth limits.

The [tables](RESULTS.md) keep both columns throughout, plus two recursive Fixed controls. The Fibonacci function is identical in both higher-level programs and performs no effects. Small timing differences there are build and measurement variation. The other languages express equivalent observable computations with their own control flow. They do not all capture continuations. A ratio between complete programs includes differences in algorithms and representation.

For each peer, [native implementations](../idiomatic/README.md) take precedence where available. We use language-specific early exits, generators (Bend already has a fused loop), Rust Rc snapshots, Blood service layers for nested handlers, and native 13-Queens prefix searches. Other rows come from the [core](../README.md) and [extended](../extended/README.md) controls. Selection is independent of timing. Those linked studies describe the programs and contain earlier measurements.

## What changed

- **Inlining and fusion compose.** In [nine randomized pairs](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/inline-pair.csv), changing only `--no-recursive-inline` to the default cut median CPU from 99.952 to 2.001 ms for Fibonacci and from 166.589 to 5.792 ms for BST. This is a separate build and run from the peer table. Repeated subproblems can share work after inlining. The observed speedups do not generalize to every recursive function. [Manual expansion](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/recursion/expand-results.csv) can slow the optimized build substantially.
- **The redundant bound can go.** [Plain BST](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/styles/fusion-samples.csv) took 5.42 ms versus 5.75 ms with a manual slot guard. Its one-lane run used about 2 MiB peak RSS, two heap allocations and zero frame allocations. The [older compiler](../styles/README.md) materialized the tree at 2,606 MiB.
- **Linear operations remain cheap.** For 51.2 million steps, plain and handler Fixed took 153.65 and 153.81 ms. Nested handlers cost 77.88 ms versus 77.66 ms plain. Abortive unwind still cost 153.15 versus 101.01 ms.
- **Local frames still cost time.** Across 15 separate [instrumented handler runs](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/styles/counters.json) there were 37 heap allocations and 222,486,776 frame allocations. Both counters balanced their frees. For BST, 48,760,366 local frames help explain why two heap allocations can accompany 686.78 ms of CPU work. Generator time was 255.20 versus 84.09 ms plain. At depths 1, 32, 128 and 512 the handler took 1.69, 14.52, 54.21 and 212.84 ms. These are whole workloads including traversal.
- **Large captures behave well.** With a 16 MiB array, sharing took 96.62 ms and about 18 MiB peak RSS. Updating a private copy took 111.69 ms and about 34 MiB. Three updates failed the uniqueness test and the final one reused storage. All four branch digests were checked through the result.

## Parallelism and memory

- **Lane-local handlers now parallelize.** [Automatic tabulation](../styles/native.fixed.inc) completed 13-Queens in 578.31 ms at one CPU and 173.08 ms at eight in the first sweep. [Explicit par](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/styles/par-handlers-samples.csv) also compiled and returned 73,712 at every width. The explicit split uses a different partition and three rounds. The native sweep uses seven. In a [fresh build](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/repeat/native-results.csv) after the other language suites finished, the same handler went from 538.16 to 101.40 ms, a 5.31× speedup. Rust went from 33.97 to 7.96 ms. Host load affects both runs. [Separate worker processes](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/ext-results.csv) and [recursive lane trials](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/native-lanes.csv) are controls.
- **Queens remains expensive.** Fixed checks individual columns using division and remainder. The peers peel available bits using masks. In the separate single-column-partition benchmark, the plain unfold materializes 64,490,205 heap cells because checked producer and consumer arithmetic can both fail. Reordering those failures would change semantics. The handler needs only two heap allocations, yet its native one-CPU time is still around sixteen times Rust's. The bit operations and the two search strategies both matter.
- **Tree checksums benefit from fusion.** The [fold port](../../../programs/recursion/trees.fixed) took 18.87 ms and 2.05 MiB versus 116.25 ms and 10.05 MiB for the original Fixed tree workload and 64.43 ms and 7.87 MiB for Goose. Fixed can eliminate intermediate trees, so this measures end-to-end checksum performance. It cannot rank allocators. The fold stack used 124 MiB versus 32 MiB for packed Fixed and Blood.
- **Histogram scaling hides a slow primitive.** At 2²⁴ keys, Fixed went from 1,268.25 to 173.34 ms at 16 workers, while Bend went from 62.50 to 32.03 ms. Changing just the XOR helper in temporary LLVM gave 47.06 and 32.58 ms. [This probe](../../multicore/README.md) is experimental. The smaller one-worker memory run again measured 14.05 ms CPU in Bend at 2²² keys, one block, one round. The [independent sweep](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/multicore/verification.csv) checks sizes and rounds against a C oracle.
- **Formatting remains a separate issue.** Decimal round trips in the fold version cost 74.39 ns per item versus 24.26 in Blood. [The isolated formatting probe](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/scale/format_probe.csv) tests a specialized digit writer. The plain numeric recurrence is already within 1% of Rust, Bend and Blood.

## Next compiler and library work

1. Give fixed-width integers native XOR, masks, shifts and set-bit iteration. Measure the same Queens branching strategy in each language before attributing the remainder to effects.
2. Prove board and count bounds through bounded unfolds or allow checked invariants at their boundaries. Preserve the order of observable arithmetic failures.
3. Specialize local, non-escaping resumptions that immediately reduce both branches. Keep ownership, snapshot isolation and resource checks. Track frame count and CPU alongside heap allocations.
4. Provide a packed stack through capabilities, improve unsigned formatting and expose range folds without constructing a nominal list. See the [design backlog](../../../../docs/plans/benchmark-opportunities.md).

## Evidence and reproduction

Linux x86-64, Threadripper PRO 3955WX, 16 physical cores. The machine was shared and some suites ran concurrently. Serial rankings use median process CPU including launch and measurement overhead. Multicore tables use elapsed time and show both native runs. Treat small differences and exact scaling factors cautiously. The smallest inlined programs approach launch cost. Rust used optimized builds, Bend 2 ran on CPU, Goose used its release C backend and Blood used release mode. Blood warned that it could not verify the Clang 23 configuration. Outputs were validated. See [toolchain setup](../../README.md) and [pinned upstream inputs](../../memory.py).

The first sweep includes 560 core trials (seven rounds), 760 extended trials (five rounds), and 399 native trials (seven rounds). The independent native repeat adds 399. All use randomized order with warmup. [Examples and source lines](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/examples/results.csv), [scale slopes](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/scale/results.csv), [fold ports](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/folds/scale/results.csv), [memory](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/memory/results.csv), [fold memory](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/folds/memory/results.csv), [histograms](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/multicore/results.csv), [sustained runs](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/multicore/sustained.csv), [recursion controls](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/recursion/results.csv) and [recursive counters](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/counters.json) are separate measurements. The [runtime](runtime.md) and [imaging](imaging.md) reports compare Fixed to C using the repository runner's best of five internal wall times.

From a disposable checkout of this branch with at least 16 available CPUs, run the commands below. Several supporting drivers overwrite older snapshots in their own directories. Run them sequentially. The checked-in report can be regenerated directly from the archived CSVs with `python3 integrated_results.py` from `bench/comparison`.

```sh
export FIXED_CP="$(sbt -Dsbt.supershell=false 'export compiler/Compile/fullClasspath' | tail -1)"
cd bench/comparison
python3 integrated.py core
python3 integrated.py ext
python3 integrated.py native
python3 inline_pair.py
for suite in run scale format_probe memory memory_stats multicore verify_histogram bend_sustained recursion_probe recursion_expand recursion_folds style_fusion continuation_stats
do
  python3 "$suite.py"
done
python3 continuation_stats.py --styles
python3 continuation_styles.py par
python3 continuation_styles.py par-handlers
python3 continuation_extra.py --fixed-lanes
python3 fold_comparison.py scale
python3 fold_comparison.py memory
python3 integrated.py collect
cd ../..
for suite in runtime imaging
do
  SUITE="$suite" MODES=default NAME=combined bash bench/runtime/run.sh 5
done
```

For the independent repeat, save the first native pair of CSVs, rerun `integrated.py native`, move the second pair into `continuations/integrated/repeat/` and restore the first pair. The repository runner writes its two reports under `target/bench-*`. Imaging requires the measured datasets described in that runner.
