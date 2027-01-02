# Memory benchmarks from four language projects

> This study is finished. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/memory) is the last with its raw data and all of its scripts. Check it out to run the commands below.

The [runner](../memory.py) fetches seven checksum-pinned files, builds the reference programs in a temporary directory, and compares them with five Fixed programs. Each comparison uses the same input and expected output within its group. The rows are paired experiments, so there is no overall language ranking.

## Results

Median of seven fresh processes. Peak RSS includes runtime, code, stacks and resident data. CPU includes user and system time. Lower is better for both.

The Fixed rows of Range, Stack packed, Histogram and Simple keys, and the text below about them, measure older programs. On 2026-12-30 the three programs became folds that need no bounds test, and the histogram took the XOR and shifts of the language. It then ran 49 million instructions in place of 4,748 million, and the packed stack 19 million in place of 33 million. The old sources are last in commit `fb3b7c71`.

| Workload | Program | CPU ms | Peak MiB | Wall ms |
|---|---|---:|---:|---:|
| Trees | Fixed | 103.94 | 9.87 | 105.29 |
| Trees | Goose | 62.39 | 7.75 | 63.38 |
| Trees | Rust Box | 830.87 | 17.80 | 841.01 |
| Trees | Rust arena | 116.41 | 8.11 | 117.75 |
| Range | Fixed | 11.42 | 32.30 | 11.71 |
| Range | Rust Vec | 11.59 | 32.42 | 12.01 |
| Stack | Fixed list | 50.58 | 123.86 | 51.10 |
| Stack | Fixed packed | 16.07 | 32.30 | 16.70 |
| Stack | Blood Vec | 11.94 | 32.18 | 12.33 |
| Histogram | Fixed | 292.46 | 17.75 | 294.50 |
| Histogram | Bend | 13.31 | 17.99 | 13.63 |
| Simple keys | Fixed | 9.02 | 17.80 | 9.22 |
| Simple keys | Bend | 9.61 | 17.93 | 9.87 |

[All observations](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/memory/samples.csv) · [Medians, CPU median absolute deviation and page faults](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/memory/results.csv) · [Separate Fixed allocation counters](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/memory/counters.json)

## Interpretation and provenance

### Goose and Rust — binary trees

[Fixed](trees.fixed) · [Goose upstream](https://github.com/aardappel/goose/blob/55c1b442f617f9d57e5a05b0d0d897b94e636b23/bench/goose/bintrees.goose) · [Rust Box](https://github.com/aardappel/goose/blob/55c1b442f617f9d57e5a05b0d0d897b94e636b23/bench/rust/bintrees_box.rs) · [Rust arena](https://github.com/aardappel/goose/blob/55c1b442f617f9d57e5a05b0d0d897b94e636b23/bench/rust/bintrees_arena.rs)

The Goose suite supplies all three reference programs. The runner changes the two Rust depth constants from 15 to Goose's 17. Each builds a depth-18 stretch tree, retains a depth-17 tree, builds and checks short-lived trees of even depths 4 through 16, then checks the retained tree. All 23 output lines must match the node-count formulas.

Fixed took 104 ms, between Goose's 62 ms and the Rust arena's 116 ms. Rust Box took 831 ms. Peak RSS was 9.9 MiB in Fixed, 7.7 MiB in Goose, 8.1 MiB in the Rust arena and 17.8 MiB in Rust Box. These representations differ materially. Fixed has a nullary leaf, Goose uses relative references, Rust Box owns separate nodes, and Rust arena retains a vector with 32-bit child indices. The benchmark includes building, reading and releasing the trees.

The instrumented Fixed build recorded 14,898,526 frame cells totaling 476,752,832 bytes and the same number freed. These bytes are cumulative. The small peak is consistent with reclaiming temporary storage between trees. Investigate compact child references and frame-cell layout before changing the ownership model.

### Rust — collecting a range

[Fixed](range.fixed) · [Rust alloc benchmark](https://github.com/rust-lang/rust/blob/1.95.0/library/alloctests/benches/vec.rs#L37-L41)

The runner extracts the range collector from Rust's do_bench_from_fn, scales it to four million elements, replaces libtest with a standalone driver and passes the vector through black_box. Both implementations consume the full vector in reverse and print 7,999,998,000,000. On this 64-bit target the payload is 30.52 MiB. Both processes peaked near 32.4 MiB and used about 11.5 ms CPU. The difference is small relative to run variation. The result supports keeping tabulate as a direct path to packed storage.

### Blood — stack push and pop

[Fixed list](stack.fixed) · [Fixed packed](packed.fixed) · [Blood BVR suite](https://github.com/anomalyco/blood/blob/5cb05eabdec6157cab7217393fd9036f4ffe2df2/bench/bvr/suite.blood#L887-L897)

The unmodified row_std_vec_push_pop function runs with its upstream four-million-item size and a standalone output driver. Its sum matches the [upstream golden](https://github.com/anomalyco/blood/blob/5cb05eabdec6157cab7217393fd9036f4ffe2df2/bench/bvr/sums.tsv). Fixed builds a linked stack in one variant and preallocates a zero-filled array in the other. The packed variant advances a logical stack pointer while popping. Blood grows its vector dynamically. They implement the same push/pop sequence with different capacity and release behavior. A sum alone cannot detect an ordering error.

Fixed's linked stack allocated four million 32-byte frame cells. Packed storage cut peak RSS by 74% and CPU by 68%. The packed build recorded four million exclusive updates and no failed runtime reuse checks. Blood still used about 26% less CPU than packed Fixed. A useful next experiment is a growable packed provider for a stack capability, with and without a size hint. Retain the list representation where programs share tails or keep old versions.

### Bend — histogram and control

[Fixed](../../programs/arrays/histogram.fixed) · [Bend runtime benchmark](https://github.com/bendlang/bend/blob/6dda2093ab084e21529e1906b3d0e55b8b5ebe50/bench/runtime/histogram/main.bend)

The upstream knobs are set to D=22, B=0 and R=1. One worker builds 4,194,304 u32 keys, counts 256 buckets and folds them in order. With one block, Fixed updates the final counts directly. Bend retains its single-row intermediate table and column reduction. The original key formula includes two xorshift rounds and returns checksum 2,193,965,948. The measured Fixed program implements word XOR arithmetically, because the language had no integer XOR then (`git show fb3b7c71:bench/comparison/memory/histogram.fixed`). The original workload was about 22 times slower in Fixed despite comparable RSS.

The control removes both xorshift rounds from both key generators, keeping the multiply, addition, low byte, materialized array, counts and final digest. Fixed then took 9.0 ms and Bend 9.6 ms. The control changes key order and distribution too, so it cannot price a single XOR instruction. Fixed recorded 4,194,304 exclusive updates for the original histogram. Prioritize direct word XOR and shifts, then rerun the original before tuning the array implementation.

## Reproduce

Use the [same five toolchains](../README.md#reproduction-and-sources), a C compiler and Linux x86-64. Network access is needed for pinned GitHub source files. The runner verifies SHA-256 before building. No external benchmark checkout or permanent replacement ports are required.

```sh
cd bench/comparison
BENCH_CPU=8 python3 -B memory.py
python3 -B memory_stats.py
python3 -B -m unittest
```

Measured on Fixed 47040ea8, AMD Ryzen Threadripper PRO 3955WX. The comparison pins all processes to logical CPU 8 and requests one Fixed lane and one Bend worker. Omit BENCH_CPU to use the first available CPU. The runners overwrite the adjacent CSV and JSON files. The [counter runner](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/memory_stats.py) uses separate ship --stats binaries and checks their output. Its counters describe Fixed runtime events, not OS allocator calls.

One warmup per program precedes seven seeded, shuffled rounds across 13 executables. The [Linux launcher](measure.c) forks from a small process, executes one binary and reads wait4 for that child, preventing Python's peak RSS from becoming the measurement floor. Time includes startup, output and exit. Page faults and whole-process RSS depend on OS and allocator behavior. No baseline is subtracted. These measurements do not establish peak live heap size or multicore throughput. The runner checks every output against independent formulas or a Python histogram implementation, outside timing.
