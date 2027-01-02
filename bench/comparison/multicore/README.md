# Does Fixed parallelize the histogram automatically?

> This study is finished. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/multicore) is the last with its raw data and all of its scripts. Check it out to run the commands below.

**Yes, for key generation.** The unmodified Fixed program uses Updating.tabulate. It is the histogram of that time, which builds XOR from arithmetic: `git show fb3b7c71:bench/comparison/memory/histogram.fixed`. The [present one](../../programs/arrays/histogram.fixed) uses the XOR of the language. The compiler emits fx_lanes for independent writes, and the [runtime](../../../compiler/src/main/resources/runtime/fixed_rt.c) samples their cost before sharing work. The histogram loop carries its bin array between iterations and remains serial. The [Bend program](https://github.com/bendlang/bend/blob/6dda2093ab084e21529e1906b3d0e55b8b5ebe50/bench/runtime/histogram/main.bend) explicitly splits generation and counting into 2,048 blocks, uses a private histogram per block, then merges columns. These are different strategies for computing the same result.

## Elapsed milliseconds per process

| Keys | Build | 1 | 2 | 4 | 8 | 16 | 16-worker speedup |
|---|---|---:|---:|---:|---:|---:|---:|
| 4.19M | Fixed | 307.526 | 163.267 | 101.817 | 74.302 | 73.834 | 4.165× |
| 4.19M | Bend | 16.453 | 17.075 | 13.293 | 10.977 | 13.234 | 1.243× |
| 4.19M | Fixed experimental XOR | 11.98 | 9.83 | 8.948 | 10.273 | 9.547 | 1.255× |
| 16.78M | Fixed | 1209.49 | 646.778 | 393.608 | 234.411 | 160.744 | 7.524× |
| 16.78M | Bend | 60.153 | 58.804 | 38.015 | 43.774 | 28.687 | 2.097× |
| 16.78M | Fixed experimental XOR | 44.489 | 37.206 | 31.81 | 32.784 | 31.847 | 1.397× |

Each speedup divides that implementation's one-worker elapsed median by its own elapsed median at the specified worker count. Bend uses fork depth 11 even at one worker here. The earlier 13 ms figure was CPU time with depth zero.

At 16,777,216 keys, Fixed gained 7.52× and Bend gained 2.10× at 16 workers. Bend still finished 5.60× sooner. The extra arithmetic in Fixed's generator makes more of its total work parallelizable. Scaling alone would be a poor way to choose the faster implementation.

The host was shared and short runs varied considerably. At 4,194,304 keys, Fixed's 16-worker median was 73.83 ms with a median absolute deviation of 39.71 ms. Do not infer a meaningful improvement over 8 workers. At 16,777,216 keys the 16-worker CPU-time to elapsed-time ratios were 7.95 in Fixed and 2.31 in Bend. These ratios reflect average CPU consumption over the entire process, including serial work and any runtime overhead. They are not thread counts. A separate clone trace showed 15 new threads in Bend and 16 in Fixed, which also starts its program on a separate thread.

### Isolating XOR

The experimental row replaces the body of fx_u_xor32 in temporary Fixed LLVM with an inline i32 xor. Everything else, including the generator, count, input and checksum, stays intact. The production compiler and runtime are unchanged. This is a more controlled comparison than changing the key distribution in the [simple-key experiment](../memory/README.md).

At 16,777,216 keys the experimental build reduced one-worker elapsed time from 1,209.49 to 44.49 ms. With 16 workers it took 31.85 ms against Bend's 28.69 ms. The latter gap is comparable to the run-to-run variability. The experiment points to native word operations as the first improvement. Then test a histogram reduction using private bins and a merge for larger inputs. Restrict such a transformation to independent updates with a valid associative merge, preserving bounds and overflow semantics.

## Independent check of the 13 ms observation

The original experiment used 2^22 keys, one block, one round, CPU 8 and one Bend worker. Eleven new trials of that executable gave **13.796 ms median CPU and 14.267 ms median wall time**. A separate rebuild gave 13.784 ms CPU. The 16 MiB key array is written once and read once, and the active 256 u32 bins occupy 1 KiB. At 13.796 ms this is about 304 million keys per CPU second. That timing includes process startup and memory initialization.

* Linux strace showed affinity [8] and no clone or clone3 calls. The executable never spawned a worker in this configuration.
* Disassembly of WL_FID_fill contains scalar shifts, XORs and 32-bit key stores. WL_FID_rows loads the materialized keys and increments indexed bins. A separate five-run perf check counted about 36.9 million user cycles and 150.7 million user instructions per process. Counter availability depends on host permissions.
* [Independent measurements](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/multicore/verification.csv) for 2^20, 2^21, 2^22, 2^23 and 2^24 keys gave median CPU times of 3.93, 7.21, 13.78, 26.78 and 52.57 ms. Eight rounds on the same buffers at 2^22 took 70.82 ms. The [independent C oracle](oracle.c) verifies the checksums without storing the keys. It is not a timing competitor.
* In the separate nine-trial sweep, one-block Bend again used 13.91 ms CPU and 14.66 ms wall at 2^22. The upstream [native C twin](https://github.com/bendlang/bend/blob/6dda2093ab084e21529e1906b3d0e55b8b5ebe50/bench/runtime/histogram/main.c) with the same one-block settings took 9.47 ms CPU and 10.14 ms wall.

## Full upstream preset

The unmodified Bend preset uses 2^24 keys, 2,048 blocks and 128 rounds per process, reusing buffers across 2,147,483,648 keys. The [separate runner](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bend_sustained.py) measured three shuffled trials per worker count, all returning the upstream checksum 122845198. Median elapsed seconds for 1, 2, 4, 8 and 16 workers were 6.439, 4.949, 3.363, 3.318, 2.308. The 16-worker speedup was 2.79×. The [15 trials](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/multicore/sustained.csv) are Bend-only. Shared-host scheduling and startup amortization both affect these results.

## Reproduction

Use the [previously documented toolchains](../README.md#reproduction-and-sources) with Linux, Clang, Python 3.10+ and 16 available logical CPUs. These runs used Fixed 47040ea8, Bend 2.0.41 at 6dda209, and the same Threadripper PRO 3955WX host. The scripts fetch and verify pinned upstream sources. GPU execution is disabled. From bench/comparison run

```sh
python3 -B multicore.py
cc -O2 multicore/oracle.c -o /tmp/hist-oracle && /tmp/hist-oracle
```

The [runner](../multicore.py) uses the [Linux wait4 launcher](../memory/measure.c) for one fresh process per trial. Each worker limit sets CPU affinity and both runtime limits, starting with CPU 8 and expanding through 15, then 0–7. There is one warmup per configuration and nine seeded shuffled measurement rounds, 306 measured trials. Checksums are 2193965948 and 3619189904. All data are process-level measurements. The [summary](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/multicore/results.csv) reports median wall, median absolute deviation, median CPU, median per-trial CPU/wall, speedup and median peak RSS. The [raw observations](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/multicore/samples.csv) retain all trials. The one-block and C rows are serial controls. The probe rows are experimental.

For tracing, keep the generated binaries by calling multicore.build with an empty scratch directory. From that directory run

```sh
BENDRTS="--threads 1 --gpu off" taskset -c 8 strace -f -e clone,clone3,sched_getaffinity ./serial22
BENDRTS="--threads 1 --gpu off" taskset -c 8 perf stat -r 5 -e cycles:u,instructions:u ./serial22
objdump -d -Mintel --disassemble=WL_FID_fill serial22
objdump -d -Mintel --disassemble=WL_FID_rows serial22
```
