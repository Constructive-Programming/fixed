# Imaging baseline, 2026-12-30, octree built in parallel

The thirteen imaging kernels of `bench/imaging` in default mode, and the same algorithms in C. The first run after `unfold` got lanes and functions were inlined by the code that runs; compare `imaging-2026-12-29-octree.md`.

- Commit: `29388a57`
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
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 41.5 | 42916 | 281.5 | 116.7 |
| `components` | 2048 | 7163271324 | 66.8 | 69676 | 315.8 | 192.5 |
| `filter_chain` | 1024 | 540254352.1245956 | 31.7 | 10172 | 307.7 | 109.7 |
| `filter_grid` | 1024 | 540254352.1245956 | 31.6 | 10108 | 307.7 | 109.6 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 651.2 | 11176 | 6190.3 | 2715.5 |
| `median_filter` | 512 | 13622576.0 | 108.7 | 4008 | 592.9 | 459.4 |
| `mri_sense` | 256 | 0.002109728281475908 | 181.6 | 28468 | 1602.9 | 642.5 |
| `octree_cast` | 128 | 0.22896178482707136 | 232.7 | 20740 | 1562.5 | 967.2 |
| `phantom_cone` | 64 | 0.08455285008053402 | 259.8 | 11992 | 2731.7 | 1077.1 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 211.5 | 3392 | 1827.2 | 890.9 |
| `registration` | 256 | 0.3807645526760644 | 121.2 | 3076 | 926.8 | 511.7 |
| `sirt` | 128 | 0.14068192180317243 | 290.4 | 2956 | 2429.0 | 1229.6 |
| `walnut_fdk` | 26400640 bytes | 24.304885890021282 | 2051.3 | 100848 | 19479.3 | 8449.6 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 39.1 | 0.94 | 277.3 | 0.99 | 114.9 | 0.99 | 42900 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `components` | 62.4 | 0.93 | 346.6 | 1.10 | 157.4 | 0.82 | 71180 | 5 | 8702753 / 0 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 26.0 | 0.82 | 318.6 | 1.03 | 95.3 | 0.87 | 9960 | 14 | 1048946 / 0 / 0 | 14 | 0 | 14 | 0 |
| `filter_grid` | 26.8 | 0.85 | 303.9 | 0.99 | 95.2 | 0.87 | 9984 | 13 | 1048946 / 0 / 0 | 13 | 0 | 13 | 0 |
| `lodopab_fbp` | 651.2 | 1.00 | 6987.3 | 1.13 | 2716.0 | 1.00 | 10668 | 13 | 115 / 0 / 0 | 13 | 0 | 13 | 0 |
| `median_filter` | 119.8 | 1.10 | 617.3 | 1.04 | 465.6 | 1.01 | 3592 | 262152 | 27065431 / 0 / 0 | 262152 | 0 | 262152 | 0 |
| `mri_sense` | 324.4 | 1.79 | 5436.7 | 3.39 | 1259.5 | 1.96 | 29032 | 1153 | 369098880 / 0 / 0 | 1153 | 178 | 1315 | 0 |
| `octree_cast` | 230.7 | 0.99 | 1934.9 | 1.24 | 950.5 | 0.98 | 20584 | 34232 | 3345 / 0 / 0 | 34232 | 0 | 34232 | 0 |
| `phantom_cone` | 285.0 | 1.10 | 3299.0 | 1.21 | 1094.7 | 1.02 | 11992 | 18 | 118 / 0 / 0 | 18 | 0 | 18 | 0 |
| `phantom_fbp` | 197.7 | 0.93 | 1953.4 | 1.07 | 826.3 | 0.93 | 3488 | 14 | 125 / 0 / 0 | 14 | 0 | 14 | 0 |
| `registration` | 133.2 | 1.10 | 1048.0 | 1.13 | 556.7 | 1.09 | 2820 | 736 | 9912432 / 0 / 0 | 736 | 0 | 736 | 0 |
| `sirt` | 269.8 | 0.93 | 2726.6 | 1.12 | 1132.9 | 0.92 | 2796 | 55 | 119 / 0 / 0 | 55 | 0 | 55 | 0 |
| `walnut_fdk` | 2148.2 | 1.05 | 22377.7 | 1.15 | 8848.2 | 1.05 | 97108 | 15 | 122 / 0 / 0 | 15 | 0 | 15 | 0 |

The machine had other work (load 7 to 11). `phantom_cone` and `walnut_fdk` execute the same instructions as on 2026-12-29, so their fewer cycles do not come from the compiler.

## `octree_cast` on several threads

Least and median wall time of 20 runs, load about 9. The octree is built in parallel too. The speedup is that of the least times. The C twin is sequential. The other programs were not run on several threads.

| Threads | Least (ms) | Median (ms) | Speedup |
|---:|---:|---:|---:|
| 1 | 230.9 | 236.1 | 1.0 |
| 2 | 119.5 | 122.9 | 1.9 |
| 4 | 63.2 | 66.5 | 3.7 |
| 8 | 35.4 | 37.1 | 6.5 |
| 16 | 22.5 | 25.5 | 10.3 |
