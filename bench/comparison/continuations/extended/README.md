# Continuation controls, memory and search

> This study is finished. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/extended) is the last with its raw data and all of its scripts. Check it out to run the commands below.

See the [language-specific implementations and research](../idiomatic/README.md) for native parallel N-Queens, early exits and generators.

The [original suite](../README.md) covers the **linear effect loop** (51.2 million
direct tail resumptions at full size), one-shot unwind, binary fork, mixed
pruning and two-way deep replay. This suite covers the remaining questions
and adds sweeps for depth, memory size and worker count.

[Direct Fixed](direct.fixed) and [Fixed with handlers](effects.fixed) are included in the [combined results](../FIXED-RESULTS.md). [Rust](main.rs),
[Bend](main.bend), [Goose](main.goose) and [Blood](../../blood/src/extended.blood)
implement the corresponding computations with ordinary control flow. Their
timings establish algorithm baselines. Only the paired Fixed runs can tell us
what Fixed spends on handlers, capture, replay or unwinding.

## Results

Median **elapsed milliseconds**, five timed rounds per configuration.
The original suite reports CPU time in its headline table. Use the same
metric from both CSVs for comparisons. See [measurements](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/extended/results.csv) for
CPU, wall time, wall median absolute deviation and peak RSS, and
[raw trials](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/extended/samples.csv) for outputs and per-round data.

| Workload | Input | Rust | Bend | Goose | Blood |
|---|---|---:|---:|---:|---:|
| Pure Fibonacci | fib(37) | 100.64 | 152.35 | 23.14 | 82.34 |
| Abortive loop | 2M exits after 16 steps | 99.97 | 100.24 | 101.65 | 99.43 |
| Generator | 200k × 128 yields | 78.07 | 78.13 | 78.73 | 77.82 |
| Repeated resume | 2M captures × 8 uses | 33.39 | 43.69 | 39.31 | 35.06 |
| Nested handlers | 200k × 64 inner/outer pairs | 77.62 | 77.52 | 105.61 | 77.52 |
| BST enumeration | 16 ordered keys | 151.07 | 221.68 | 34.76 | 184.01 |
| N-Queens | 13 × 13 | 74.25 | 112.60 | 79.92 | 72.98 |

Fibonacci calls both smaller problems recursively. Compare the **same direct
source** before and after the compiler change to check for regressions in
unaffected code. The abortive handler exits before any pending return-side
transforms execute. The generator resumes once per yielded word and adds that
word after the resume returns. Repeated resume invokes the same continuation
eight times with different inputs. Nested handlers install two distinct linear
effects with both handlers active while performing the inner and outer calls.

The BST recursion enumerates ordered tree shapes in preorder, choosing a node
or an empty slot. Inorder keys are implicit. It counts 35,357,670 shapes
without allocating a tree for each one. The oracle uses the Catalan formula.
N-Queens branches on placing or skipping an available square. The peer
programs use bitwise masks. Fixed tests the same masks with integer division
and remainder, so compare against direct Fixed to isolate effect overhead.

### Depth sweep

Each configuration suspends once per batch for 32,768 batches, with one
saved word per recursive level. The direct computation grows with depth too.
Subtract the matching direct time before estimating incremental capture cost.
The shortest runs are sensitive to startup.

| Levels | Rust | Bend | Goose | Blood |
|---:|---:|---:|---:|---:|
| 1 | 2.80 | 2.89 | 2.86 | 2.63 |
| 32 | 9.68 | 11.03 | 10.00 | 8.11 |
| 128 | 36.33 | 35.41 | 36.36 | 30.12 |
| 512 | 137.25 | 137.40 | 136.23 | 111.81 |

### Large immutable and mutable captures

Build one array before choosing among four branches. Each branch hashes the
whole array with a different seed. In the update case each branch also
changes one distinct element of its own snapshot. A leaked write changes
the next branch's digest. The oracle computes the base digest once and
applies a positional correction for each update.

| Input | Rust | Bend | Goose | Blood |
|---|---:|---:|---:|---:|
| 4 MiB read-only | 26.26 | 26.30 | 26.17 | 25.99 |
| 4 MiB updated | 28.99 | 28.44 | 28.29 | 27.88 |
| 16 MiB read-only | 97.17 | 99.37 | 99.36 | 97.54 |
| 16 MiB updated | 113.05 | 108.50 | 107.60 | 106.80 |

Rust uses `Arc::make_mut`. Goose, Blood and Bend explicitly copy a branch
before writing. Fixed uses functional `set` after resumption. For the 16 MiB
input, median peak RSS was 17.6–18.3 MiB read-only and 33.7–34.3 MiB
updated. Sequential branches can release their copies between scans.
Peak RSS alone cannot establish copy counts or prove copy-on-write.
Use Fixed's allocation counters and generated code for that question.

### Parallel N-Queens

The portable test gives worker i every first column j where j modulo the
worker count equals i. Each worker runs in a separate single-threaded process
pinned to one logical CPU. A separate bitset solver verifies each stripe and
the total of 73,712. The one-worker row uses the same launcher as the other
parallel rows. Start-up, scheduling, uneven stripes and result collection all
affect the elapsed times. The RSS column records the largest worker peak,
not aggregate memory. This measures process scaling, not automatic parallelism.

| Workers | Rust | Bend | Goose | Blood |
|---:|---:|---:|---:|---:|
| 1 | 76.19 | 113.93 | 79.65 | 73.97 |
| 2 | 41.69 | 60.68 | 43.63 | 40.08 |
| 4 | 26.20 | 36.95 | 26.99 | 25.65 |
| 8 | 20.25 | 30.59 | 20.38 | 19.21 |
| Speedup at 8 | 3.76× | 3.72× | 3.91× | 3.85× |

A separate [Fixed entry point](lanes.fixed.inc) uses `par` with 13 initial
columns in one process. It varies `FIXED_RT_LANES` and CPU affinity together.
Each column installs its own handler in the effects version. This tests the
Fixed scheduler without sharing a suspended continuation across lanes.

## Reproduce

Use the [original toolchains](../../README.md#reproduction-and-sources),
GNU time and util-linux taskset. The recorded run on the shared Threadripper
PRO 3955WX used logical CPU 0 for serial trials and CPUs 0 through N−1 for
parallel trials. Blood warned about its unverified Clang 23 configuration.
All 380 timed executions or worker groups and their warmups passed validation.
The [runner](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuation_extra.py) shuffles trials within each workload.
Builds and reference calculations are outside timing. The serial driver
includes GNU time and process launch. Child CPU time sums worker processes.

From the repository root, peer benchmarks and checks are independent of Fixed.

```sh
python3 -B bench/comparison/continuation_extra.py
(cd bench/comparison && python3 -B -m unittest test_continuations test_continuation_extra)
```

Set `FIXED_CP`
to a compiler classpath from the desired revision, or leave it unset to use
the current checkout. The baseline uses only the direct source.

```sh
FIXED_CP="$OLD_CP" python3 -B bench/comparison/continuation_extra.py --direct-only
python3 -B bench/comparison/continuations.py --with-fixed
python3 -B bench/comparison/continuation_extra.py --with-fixed
python3 -B bench/comparison/continuation_extra.py --fixed-lanes direct
```

The extended runner writes `baseline-*.csv`, `combined-*.csv` or
`native-lanes-direct.csv` separately. Use `--fixed-lanes effects` to reproduce E113 on 1af4151e. The input protocol is a decimal line,
100 × parameter + mode. Modes 1–10 follow the runner's CASES table.
Depth uses levels, capture uses log2 of the word count, serial queens uses
1, and worker stripes encode 100 × worker index + worker count. Parallel
CSV rows report the board size as their parameter. Inputs are benchmark
fixtures, not general-purpose solver parameters.
