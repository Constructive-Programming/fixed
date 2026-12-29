# Imaging baseline, 2026-12-29, bitops

The runtime benchmarks of `bench/imaging` in each build mode, and the same algorithms in C.

- Commit: `f234e5de` (with local changes)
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
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 42.4 | 42708 | 281.5 | 116.8 |
| `components` | 2048 | 7163271324 | 68.9 | 69628 | 315.8 | 195.0 |
| `filter_chain` | 1024 | 540254352.1245956 | 32.4 | 9912 | 307.7 | 110.1 |
| `filter_grid` | 1024 | 540254352.1245956 | 32.3 | 10020 | 307.7 | 111.5 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 696.6 | 11036 | 6190.3 | 2739.6 |
| `median_filter` | 512 | 13622576.0 | 114.6 | 3788 | 592.9 | 461.0 |
| `mri_sense` | 256 | 0.002109728281475908 | 202.2 | 28304 | 1602.9 | 674.5 |
| `phantom_cone` | 64 | 0.08455285008053402 | 287.4 | 11488 | 2731.7 | 1127.8 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 219.8 | 3020 | 1827.2 | 892.0 |
| `registration` | 256 | 0.3807645526760644 | 129.9 | 3208 | 926.8 | 512.5 |
| `sirt` | 128 | 0.14068192180317243 | 310.3 | 2732 | 2429.0 | 1230.7 |
| `walnut_fdk` | 26400640 bytes | 24.304885890021282 | 2420.5 | 100288 | 19479.3 | 9367.5 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 42.0 | 0.99 | 277.4 | 0.99 | 115.9 | 0.99 | 42900 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `components` | 77.1 | 1.12 | 365.7 | 1.16 | 225.9 | 1.16 | 71432 | 5 | 8702743 / 0 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 30.9 | 0.95 | 303.3 | 0.99 | 107.9 | 0.98 | 9892 | 10 | 1048831 / 0 / 0 | 10 | 0 | 10 | 0 |
| `filter_grid` | 31.1 | 0.96 | 313.8 | 1.02 | 110.0 | 0.99 | 9672 | 9 | 1048831 / 0 / 0 | 9 | 0 | 9 | 0 |
| `lodopab_fbp` | 766.5 | 1.10 | 7124.5 | 1.15 | 3044.7 | 1.11 | 10604 | 9 | 0 / 0 / 0 | 9 | 0 | 9 | 0 |
| `median_filter` | 113.9 | 0.99 | 620.7 | 1.05 | 462.1 | 1.00 | 3724 | 262148 | 27065372 / 0 / 0 | 262148 | 0 | 262148 | 0 |
| `mri_sense` | 562.5 | 2.78 | 5996.3 | 3.74 | 2167.8 | 3.21 | 28576 | 1133 | 369098752 / 0 / 0 | 1133 | 178 | 1311 | 0 |
| `phantom_cone` | 292.0 | 1.01 | 3278.3 | 1.20 | 1154.9 | 1.02 | 11912 | 14 | 0 / 0 / 0 | 14 | 0 | 14 | 0 |
| `phantom_fbp` | 219.1 | 1.00 | 1972.9 | 1.08 | 863.1 | 0.97 | 3352 | 10 | 0 / 0 / 0 | 10 | 0 | 10 | 0 |
| `registration` | 138.4 | 1.07 | 1085.0 | 1.17 | 558.3 | 1.09 | 3228 | 734 | 9912320 / 0 / 0 | 734 | 0 | 734 | 0 |
| `sirt` | 292.7 | 0.94 | 2441.1 | 1.00 | 1196.4 | 0.97 | 2848 | 51 | 0 / 0 / 0 | 51 | 0 | 51 | 0 |
| `walnut_fdk` | 2600.1 | 1.07 | 22096.1 | 1.13 | 10330.5 | 1.10 | 96840 | 11 | 0 / 0 / 0 | 11 | 0 | 11 | 0 |
