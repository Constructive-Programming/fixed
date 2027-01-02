# Fixed continuation benchmarks at 1af4151e

> This study is finished. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations) is the last with its raw data and all of its scripts. Check it out to run the commands below.

See the [three-way Fixed comparison and language gaps](styles/README.md) for the recursion-free variants.

The integrated backend ran every serial workload correctly. Linear and nested handlers matched direct Fixed within 1%. **Branching and suspension are the expensive paths.** Binary fork took 12.57× the CPU time of direct Fixed. The native handler-based N-Queens solver showed no measurable scaling across eight CPUs.

This December 28, 2026 run used a clean build of the pre-review integration commit on a shared AMD Threadripper PRO 3955WX. Suites overlapped, so small changes warrant isolated reruns. Timings include process startup and exclude compilation. The peer columns measure equivalent computations using each language's control flow. Use the paired Fixed columns to estimate handler overhead.

## Serial workloads

Median CPU milliseconds for seven [core trials](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/combined-samples.csv) at full size and five [extended trials](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/extended/combined-samples.csv) per configuration. The ratio divides handler time by direct time. The last column compares direct Fixed with the [pre-change compiler](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/extended/baseline-results.csv) on identical sources. A dash means no earlier measurement.

| Workload | Direct | Handlers | Ratio | Rust | Bend | Goose | Blood | Earlier direct |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| linear | 150.91 | 150.58 | 1.00× | 151.04 | 151.04 | 151.30 | 150.96 | — |
| affine | 129.10 | 330.52 | 2.56× | 157.15 | 157.10 | 164.44 | 129.25 | — |
| fork | 151.80 | 1908.31 | 12.57× | 157.07 | 270.67 | 153.71 | 158.06 | — |
| prune | 210.47 | 1591.20 | 7.56× | 211.87 | 263.00 | 173.75 | 205.00 | — |
| replay | 170.69 | 468.29 | 2.74× | 131.86 | 161.09 | 190.65 | 151.22 | — |
| abort | 99.04 | 126.81 | 1.28× | 99.53 | 99.17 | 100.89 | 98.93 | 100.14 |
| bst | 163.10 | 1812.33 | 11.11× | 147.99 | 218.13 | 33.11 | 174.91 | 166.43 |
| depth 1 | 1.26 | 1.94 | 1.53× | 1.46 | 1.65 | 1.47 | 1.41 | 1.55 |
| depth 32 | 7.99 | 17.06 | 2.14× | 9.74 | 9.88 | 9.61 | 8.12 | 8.50 |
| depth 128 | 28.83 | 61.45 | 2.13× | 35.02 | 35.11 | 35.15 | 28.84 | 29.42 |
| depth 512 | 111.73 | 239.79 | 2.15× | 135.98 | 136.26 | 136.25 | 111.77 | 113.15 |
| fib | 59.05 | 64.55 | 1.09× | 97.21 | 149.92 | 22.00 | 80.11 | 60.90 |
| generator | 76.93 | 565.34 | 7.35× | 77.06 | 76.83 | 77.68 | 77.00 | 77.36 |
| immutable 4 MiB | 25.01 | 24.91 | 1.00× | 24.91 | 25.16 | 24.86 | 24.82 | 25.15 |
| immutable 16 MiB | 96.55 | 96.62 | 1.00× | 97.22 | 97.55 | 96.69 | 95.83 | 96.73 |
| mutable 4 MiB | 27.62 | 27.96 | 1.01× | 27.93 | 27.33 | 26.72 | 26.83 | 27.71 |
| mutable 16 MiB | 109.99 | 110.58 | 1.01× | 111.27 | 108.20 | 106.59 | 105.88 | 110.33 |
| nested | 76.48 | 76.70 | 1.00× | 76.38 | 76.66 | 104.60 | 76.28 | 77.31 |
| queens | 526.07 | 616.28 | 1.17× | 73.31 | 110.50 | 78.35 | 70.98 | 525.41 |
| repeated | 31.80 | 218.34 | 6.87× | 32.21 | 42.01 | 38.91 | 34.82 | 32.23 |

Fibonacci(37) is pure in both binaries. Compare 60.90 ms before and 59.05 ms after using the direct source. That sample shows no obvious regression. The depth sweep includes recursive work on both sides of suspension, so the gap includes capture and replay together.

## Parallel search

Median elapsed milliseconds for 73,712 solutions to 13-Queens. [Native runs](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/idiomatic/combined-samples.csv) use one process. The [explicit par runs](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/extended/native-lanes-direct.csv) split 13 columns into groups of seven and six. The separate process rows use independent worker stripes.

| Implementation | 1 CPU | 2 | 4 | 8 | Speedup |
|---|---:|---:|---:|---:|---:|
| Fixed tabulate | 532.73 | 277.95 | 176.93 | 97.21 | 5.48× |
| Fixed tabulate with handlers | 610.07 | 613.73 | 603.37 | 607.35 | 1.00× |
| Rust | 32.74 | 18.62 | 10.92 | 9.05 | 3.62× |
| Bend | 56.65 | 32.28 | 18.62 | 13.13 | 4.32× |
| Goose | 33.94 | 22.51 | 14.61 | 11.17 | 3.04× |
| Blood | 46.96 | 31.83 | 23.52 | 17.02 | 2.76× |
| Fixed par | 531.84 | 503.52 | 253.54 | 132.35 | 4.02× |
| Fixed processes, direct | 544.74 | 288.59 | 166.56 | 111.48 | 4.89× |
| Fixed processes, effects | 634.85 | 338.29 | 198.52 | 131.26 | 4.84× |

At eight CPUs, direct tabulation consumed about 5.77 CPU equivalents and handlers consumed 0.99 (median CPU divided by median elapsed time). Explicit `par` with handlers failed compilation with E113 at the column calls. The compiler reported a dependency between lanes. Each column installs its own handler. Investigate whether the compiler can prove these prompts independent and explain which value prevents distribution. The measurements alone cannot identify the cause of serial tabulation.

Fixed checks columns arithmetically while peers extract available bits. Add efficient bit operations and rerun matched search kernels before attributing absolute gaps to scheduling. See the [implementation notes](idiomatic/README.md).

## Allocation evidence and priorities

Separate instrumented builds checked the same answers at the largest serial inputs. These are runtime allocation counts, not bytes or peak live objects. See [all counters](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/counters.json).

| Workload | Direct | Handlers |
|---|---:|---:|
| abort | 2 | 2 |
| affine | 2 | 19,500,002 |
| bst | 2 | 97,520,734 |
| depth | 2 | 16,809,986 |
| fib | 2 | 2 |
| fork | 2 | 98,280,002 |
| generator | 2 | 51,200,002 |
| immutable | 3 | 5 |
| linear | 2 | 2 |
| mutable | 6 | 8 |
| nested | 2 | 2 |
| prune | 2 | 73,968,638 |
| queens | 2 | 9,349,754 |
| repeated | 2 | 4,000,002 |
| replay | 2 | 19,500,002 |

1. Preserve the linear fast path. For affine suspension, test stack storage or frame reuse when escape analysis proves a continuation stays local. Track generator and depth counts alongside elapsed time.
2. Profile fork and BST allocation sites first. Test sharing immutable frame tails and moving the last resume when ownership permits. Require identical branch digests and lower allocation counts.
3. Keep array sharing separate from frame optimization. At 16 MiB the handler version peaked at 18,580 KiB read-only and 35,068 KiB updated. Both updated implementations recorded three failed reuse tests and three additional allocations over their read-only counterparts. This is consistent with copying on writes and releasing branch-local snapshots. Verify copied bytes with instrumentation before claiming a particular copy strategy.

## Earlier comparison suites rerun

The original reports remain available. Each linked directory includes raw samples and summaries from this compiler run.

- [Examples](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/regression-1af4151e/examples/results.csv) covered 24 executables over 101 rounds. Idiomatic Fixed medians ranged from 0.50 to 0.57 ms elapsed, including launch.
- [Scale](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/regression-1af4151e/scale/results.csv) measured Fixed CPU slopes of 2.93 ns/item for recurrence, 40.07 for GCD and 66.50 for decimal conversion.
- [Memory](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/regression-1af4151e/memory/results.csv) measured 124.1 MiB for the Fixed stack and 32.5 MiB packed. See [runtime counters](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/regression-1af4151e/memory/counters.json).
- [Histogram](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/regression-1af4151e/multicore/results.csv) at 16.78 million keys went from 1,218 to 127 ms in Fixed and 57.8 to 25.1 ms in Bend with 1 to 16 workers. Fixed scaled 9.57× but finished 5.07× slower. At 4.19 million keys Bend used 15.50 ms CPU in 15.88 ms elapsed on one CPU. See the [XOR experiment and algorithm differences](../multicore/README.md).

## Reproduce

Use the [toolchains](../README.md#reproduction-and-sources) with a compiler classpath from 1af4151e in `FIXED_CP`. Follow the [core](README.md#reproduce), [extended](extended/README.md#reproduce) and [idiomatic](idiomatic/README.md) instructions with Fixed enabled. From bench/comparison run `python3 -B continuation_stats.py` after the combined runs and `python3 -B -m unittest test_fixed_results` to check saved medians, rounds and answers. Run the earlier scripts in a scratch checkout to preserve historical CSV files.
