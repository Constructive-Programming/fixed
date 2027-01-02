# Single-core scaling benchmarks

> This study is finished. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/scale) is the last with its raw data and all of its scripts. Check it out to run the commands below.

These three workloads measure how native execution time grows with input size. The [small examples](../README.md) measure whole-program launch latency. Both suites use the same toolchains and build options.

## Results

The table was measured with an earlier Fixed program, of four recursive functions. The [present one](../../programs/scalar/scale.fixed) has none: it folds over the list of the generator's numbers, and `gcd` folds over the remainders of Euclid's algorithm. On 29 December 2026 it took these user-space cycles, in millions, the least of eight runs in random order.

| Workload | Items | Recursive | Folds |
|---|---:|---:|---:|
| Recurrence | 16M | 193 | 193 |
| GCD | 1M | 166 | 170 |
| Decimal | 2M | 263 | 259 |

No list is built: each `unfold` fuses with its `fold`, and both programs peak at 13 MB. The compiler proves with the props of `Integral` that `% 65521` bounds the next number, so the generator cannot overflow. It also sees that Euclid's algorithm ends, since a remainder is below its divisor.

Median CPU time fitted across all four input sizes, in nanoseconds per item. Lower is better.

| Language | Recurrence | GCD | Decimal |
|---|---:|---:|---:|
| Fixed | 2.961 | 40.910 | 68.102 |
| Rust | 2.960 | 41.220 | 55.565 |
| Bend | 2.960 | 40.716 | 28.528 |
| Goose | 5.074 | 46.511 | 73.297 |
| Blood | 2.964 | 41.242 | 24.475 |

**Fixed and Rust were within 1% on both numeric kernels.** At full size, Fixed used 190.2 ms of CPU for 64 million recurrence steps and 164.3 ms for four million GCD pairs. The median absolute deviations were 0.3 and 0.34 ms. The numeric results give little reason to change how Fixed expresses decreasing recursion. Its generated LLVM uses loop backedges here.

**The decimal workload separates the implementations.** Fixed used 22.6% more CPU per item than Rust, 2.39 times Bend and 2.78 times Blood. It used 7.1% less than Goose. At eight million items, Fixed's median CPU time was 546.5 ms with a median absolute deviation of 12.1 ms. The generated IR calls fx_show_u64, fx_str_concat and fx_parse_int and drops both temporary strings. The [runtime](../../../compiler/src/main/resources/runtime/fixed_rt.c) formats through snprintf, then copies the digits into a Fixed string. Concatenation creates another string and copies both parts.

### Fixed formatter experiment

Changing only the unsigned formatter in a temporary runtime reduced median CPU time from **536.7 ms to 217.0 ms** for eight million decimal items (59.6% less CPU, 2.47× speedup). Both binaries used the same generated LLVM, Clang -O2 and the same string construction and parsing path. The alternative writes digits backwards into a local buffer using division and remainder. The result supports optimizing integer formatting first. It does not establish how much time is spent in allocation or parsing.

Run `BENCH_CPU=8 python3 -B bench/comparison/format_probe.py` from the repository root. The [probe](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/format_probe.py) builds two temporary runtime copies, checks zero, one, 32,760 and eight million iterations, then measures nine shuffled pairs at full size. All [18 samples](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/scale/format_probe.csv) returned 841592479. These are separate full-batch medians, excluded from the five-language table. The production compiler and runtime are unchanged. Before adopting this implementation, test formatting zero, powers of ten and the full u64 range, then rerun the comparison on multiple architectures.

## What each item does

All programs start with x = 17 and compute y = (25173 × x + 13849) mod 65521, then advance x to y. Intermediate products fit in u32. The deterministic sequence repeats after 32,760 states. It supplies varied values without loading a dataset or depending on a random number library. The iteration count arrives through stdin after compilation.

| Workload | Nonzero sizes | Output |
|---|---|---|
| Recurrence | 16M, 32M, 64M | Last state of a serial dependency chain |
| GCD | 1M, 2M, 4M | Sum of Euclidean GCDs of consecutive states, modulo 1,000,000,007 |
| Decimal | 2M, 4M, 8M | Format y in base ten, prepend the character 1, parse the resulting unsigned integer and sum modulo 1,000,000,007 |

GCD and decimal include the recurrence. The GCD implementation in Bend, and in the Fixed program that was measured, uses a 32-step bound for structural descent. Consecutive Fibonacci numbers give the worst case for Euclid, and even F25 exceeds 65520, so the bound cannot truncate these inputs. The other three use a while loop. Every decimal input is valid. Rust uses format!, Blood interpolation, Goose str, Bend append and Fixed concat. Goose and Blood parse through u64 and narrow the result. The programs use their native library paths, so the measurements include differences in temporary storage and parsing implementations.

## Reproduce

From the repository root run `BENCH_CPU=8 python3 -B bench/comparison/scale.py` on Linux with Python 3.10+ and the [five toolchains](../README.md#reproduction-and-sources). Omit BENCH_CPU to select the first allowed logical CPU. The command overwrites [raw samples](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/scale/samples.csv) and [summary statistics](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/scale/results.csv) after all checks pass. Run `cd bench/comparison && python3 -B -m unittest test_scale` to check the reference and slope calculation.

* Measured at Fixed 47040ea8 on the same Threadripper PRO 3955WX host, pinned to logical CPU 8. This run keeps the Fixed revision identical to the launch study. CPU affinity does not reserve a core or fix its clock frequency.
* The runner builds [Fixed](../../programs/scalar/scale.fixed), [Rust](../../programs/scalar/scale.rs), [Bend](../../programs/scalar/scale.bend), [Goose](../../programs/scalar/scale.goose) and [Blood](../blood/src/scale.blood) once. A single executable per language reads 10 × count + workload ID, where the IDs are 1 for recurrence, 2 for GCD and 3 for decimal. Each process prints one integer. For example, 232 runs 23 GCD pairs and prints 34.
* An independent Python reference uses unbounded integers, math.gcd and decimal strings. The runner compares every output byte for byte. It checks 1, 23 and 65,521 items plus an untimed warmup at each measured size, including zero. Seven measured rounds per workload each shuffle all 20 language and size combinations using a seeded generator. That gives 420 measured runs and 105 checks and warmups.
* The primary metric is the least-squares slope of median child CPU time against item count at four sizes, with an unconstrained intercept. CPU time is the change in Linux RUSAGE_CHILDREN user plus system time around a single launch. The secondary wall slope uses monotonic elapsed time through process exit and stdout collection. The CSV also records the fitted CPU intercept, four CPU medians, largest-size median absolute deviation and largest-size elapsed median. A negative fitted intercept can result from noise and is not a startup measurement.
* This design reduces the influence of startup. It does not isolate cache effects, CPU frequency, allocator choice or scheduling. The three workloads cover a serial arithmetic loop, data-dependent branching and short-lived strings. They cannot establish general language speed, memory footprint, GPU throughput, multicore scaling or performance on large live data structures.
