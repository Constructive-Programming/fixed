# Imaging baseline, 2026-12-29, octree

The thirteen imaging kernels of `bench/imaging` (docs/plans/phase-5.1-numeric-arrays.md) in default mode, and the same algorithms in C. The first run with `octree_cast`.

- Commit: `5a729fa3`, with `octree_cast` added; the compiler is that of the commit
- Machine: Linux 6.18.68-gentoo-x86_64 x86_64, AMD Ryzen Threadripper PRO 3955WX 16-Cores
- Toolchain: clang version 23.1.6, `clang -O2` for the Fixed programs and for the C ones (`bench/imaging/c`)
- Input: each program reads its sizes (`<program>.input`, one number a line) or its generated data from standard input, shown in the Input column.
- Wall time: best of 5 runs of the plain build (`fixed ship`, no counters), measured from `main` start to end (no process start-up; reading the input is included). The C programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of 5 runs, by `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test failed (the cell is dropped, a fresh one allocated).

## C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 39.7 | 42888 | 281.5 | 116.5 |
| `components` | 2048 | 7163271324 | 62.9 | 69684 | 315.8 | 192.0 |
| `filter_chain` | 1024 | 540254352.1245956 | 30.2 | 10156 | 307.7 | 110.8 |
| `filter_grid` | 1024 | 540254352.1245956 | 29.7 | 10144 | 307.7 | 110.3 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 649.4 | 11076 | 6190.3 | 2713.4 |
| `median_filter` | 512 | 13622576.0 | 109.2 | 3880 | 592.9 | 458.5 |
| `mri_sense` | 256 | 0.002109728281475908 | 175.5 | 28240 | 1602.9 | 643.0 |
| `octree_cast` | 128 | 0.22896178482707136 | 230.6 | 20672 | 1562.5 | 965.2 |
| `phantom_cone` | 64 | 0.08455285008053402 | 258.5 | 12204 | 2731.7 | 1077.2 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 212.3 | 3360 | 1827.2 | 891.5 |
| `registration` | 256 | 0.3807645526760644 | 122.2 | 3216 | 926.8 | 511.6 |
| `sirt` | 128 | 0.14068192180317243 | 292.1 | 2828 | 2429.0 | 1229.8 |
| `walnut_fdk` | 26400640 bytes | 24.304885890021282 | 2119.1 | 100560 | 19479.3 | 8718.6 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 38.9 | 0.98 | 277.3 | 0.99 | 114.9 | 0.99 | 42764 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `components` | 56.7 | 0.90 | 346.6 | 1.10 | 169.4 | 0.88 | 71176 | 5 | 8702753 / 0 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 27.0 | 0.89 | 318.6 | 1.03 | 95.8 | 0.86 | 9768 | 14 | 1048946 / 0 / 0 | 14 | 0 | 14 | 0 |
| `filter_grid` | 26.9 | 0.91 | 303.9 | 0.99 | 94.8 | 0.86 | 10040 | 13 | 1048946 / 0 / 0 | 13 | 0 | 13 | 0 |
| `lodopab_fbp` | 689.8 | 1.06 | 6987.3 | 1.13 | 2774.3 | 1.02 | 10908 | 13 | 115 / 0 / 0 | 13 | 0 | 13 | 0 |
| `median_filter` | 116.8 | 1.07 | 617.3 | 1.04 | 466.5 | 1.02 | 3604 | 262152 | 27065431 / 0 / 0 | 262152 | 0 | 262152 | 0 |
| `mri_sense` | 336.2 | 1.91 | 5437.9 | 3.39 | 1285.8 | 2.00 | 28900 | 1165 | 369098880 / 0 / 0 | 1165 | 234 | 1383 | 0 |
| `octree_cast` | 247.5 | 1.07 | 2008.6 | 1.28 | 984.1 | 1.02 | 20396 | 71684 | 3345 / 0 / 0 | 71684 | 74900 | 146584 | 0 |
| `phantom_cone` | 295.8 | 1.14 | 3299.0 | 1.21 | 1182.5 | 1.10 | 11720 | 18 | 118 / 0 / 0 | 18 | 0 | 18 | 0 |
| `phantom_fbp` | 203.0 | 0.96 | 1954.5 | 1.07 | 824.8 | 0.93 | 3108 | 14 | 125 / 0 / 0 | 14 | 0 | 14 | 0 |
| `registration` | 137.0 | 1.12 | 1083.3 | 1.17 | 557.1 | 1.09 | 2968 | 738 | 9912432 / 0 / 0 | 738 | 0 | 738 | 0 |
| `sirt` | 277.0 | 0.95 | 2726.9 | 1.12 | 1133.6 | 0.92 | 2556 | 55 | 119 / 0 / 0 | 55 | 0 | 55 | 0 |
| `walnut_fdk` | 2393.0 | 1.13 | 22377.7 | 1.15 | 9672.7 | 1.11 | 96884 | 15 | 122 / 0 / 0 | 15 | 0 | 15 | 0 |

The machine had other work (load 10 to 35), so cycles of the programs that were there before differ from `imaging-2026-12-28-rows.md` by up to 10 % while their instructions are the same.

## `octree_cast` on several threads

Least wall time of 15 runs, load about 9. The build of the octree runs on one thread (gap 35 of `docs/feature-matrix.md`). The other programs were not run on several threads.

| Threads | Wall (ms) | Speedup |
|---:|---:|---:|
| 1 | 237.3 | 1.0 |
| 2 | 126.2 | 1.9 |
| 4 | 72.4 | 3.3 |
| 8 | 44.1 | 5.4 |
| 16 | 30.7 | 7.7 |
