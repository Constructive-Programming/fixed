# Imaging baseline, 2026-12-28, rows

The twelve imaging kernels of `bench/imaging` (docs/plans/phase-5.1-numeric-arrays.md) in default mode, with one thread and with 16, and the same algorithms in C. The first run with `mri_sense`, and the first where the loop that fills an array counts columns and rows.

- Commit: `972d0900`, with `backend/Rows.scala` added
- Machine: Linux 6.18.68-gentoo-x86_64 x86_64, AMD Ryzen Threadripper PRO 3955WX 16-Cores
- Toolchain: clang version 23.1.6, `clang -O2` for the Fixed programs and for the C ones (`bench/imaging/c`)
- Input: each program reads its sizes (`<program>.input`, one number a line) or its generated data from standard input, shown in the Input column.
- Wall time: best of 5 runs (3 with 16 threads) of the plain build (`fixed ship`, no counters), measured from `main` start to end (no process start-up; reading the input is included). The C programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of 5 runs, by `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test failed (the cell is dropped, a fresh one allocated).

## C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 41.8 | 43216 | 281.5 | 117.0 |
| `components` | 2048 | 7163271324 | 67.0 | 69852 | 315.7 | 195.2 |
| `filter_chain` | 1024 | 540254352.1245956 | 32.2 | 10140 | 307.7 | 110.2 |
| `filter_grid` | 1024 | 540254352.1245956 | 31.8 | 10360 | 307.7 | 110.3 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 664.4 | 11284 | 6190.3 | 2722.1 |
| `median_filter` | 512 | 13622576.0 | 110.4 | 4088 | 592.8 | 459.2 |
| `mri_sense` | 256 | 0.002109728281475908 | 185.3 | 29032 | 1602.9 | 659.5 |
| `phantom_cone` | 64 | 0.08455285008053402 | 261.3 | 12616 | 2731.7 | 1078.4 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 214.1 | 3904 | 1827.2 | 891.6 |
| `registration` | 256 | 0.3807645526760644 | 127.8 | 3784 | 926.8 | 512.7 |
| `sirt` | 128 | 0.14068192180317243 | 301.7 | 3040 | 2429.0 | 1230.0 |
| `walnut_fdk` | 26400640 bytes | 24.304885890021282 | 2108.1 | 100796 | 19479.3 | 8596.6 |

## Mode `default`, one thread

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 40.0 | 0.96 | 277.3 | 0.99 | 115.3 | 0.99 | 43236 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `components` | 61.7 | 0.92 | 346.6 | 1.10 | 156.4 | 0.80 | 71616 | 5 | 8702753 / 0 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 28.3 | 0.88 | 318.6 | 1.03 | 95.8 | 0.87 | 10228 | 14 | 1048946 / 0 / 0 | 14 | 0 | 14 | 0 |
| `filter_grid` | 29.2 | 0.92 | 303.9 | 0.99 | 95.3 | 0.86 | 10168 | 13 | 1048946 / 0 / 0 | 13 | 0 | 13 | 0 |
| `lodopab_fbp` | 656.9 | 0.99 | 6987.3 | 1.13 | 2726.1 | 1.00 | 10836 | 13 | 115 / 0 / 0 | 13 | 0 | 13 | 0 |
| `median_filter` | 107.9 | 0.98 | 617.3 | 1.04 | 451.2 | 0.98 | 3904 | 262152 | 27065431 / 0 / 0 | 262152 | 0 | 262152 | 0 |
| `mri_sense` | 333.0 | 1.80 | 5441.9 | 3.39 | 1287.4 | 1.95 | 28780 | 1137 | 369098870 / 0 / 0 | 1137 | 178 | 1315 | 0 |
| `phantom_cone` | 278.3 | 1.07 | 3299.0 | 1.21 | 1123.4 | 1.04 | 12044 | 18 | 118 / 0 / 0 | 18 | 0 | 18 | 0 |
| `phantom_fbp` | 197.8 | 0.92 | 1954.5 | 1.07 | 825.0 | 0.93 | 3632 | 14 | 125 / 0 / 0 | 14 | 0 | 14 | 0 |
| `registration` | 132.5 | 1.04 | 1083.3 | 1.17 | 555.2 | 1.08 | 3620 | 738 | 9912432 / 0 / 0 | 738 | 0 | 738 | 0 |
| `sirt` | 270.5 | 0.90 | 2726.9 | 1.12 | 1133.2 | 0.92 | 3244 | 55 | 119 / 0 / 0 | 55 | 0 | 55 | 0 |
| `walnut_fdk` | 2272.5 | 1.08 | 22377.7 | 1.15 | 9267.5 | 1.08 | 97216 | 15 | 122 / 0 / 0 | 15 | 0 | 15 | 0 |

## Mode `default`, 16 threads

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 14.5 | 0.36 | 277.9 | 0.99 | 119.2 | 1.02 | 42720 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `components` | 43.7 | 0.64 | 339.4 | 1.07 | 163.3 | 0.84 | 71568 | 5 | 8702753 / 0 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 8.7 | 0.27 | 319.5 | 1.04 | 101.8 | 0.92 | 10304 | 14 | 1048946 / 0 / 0 | 14 | 0 | 14 | 0 |
| `filter_grid` | 9.0 | 0.28 | 304.8 | 0.99 | 101.1 | 0.90 | 10180 | 13 | 1048946 / 0 / 0 | 13 | 0 | 13 | 0 |
| `lodopab_fbp` | 59.5 | 0.09 | 6997.9 | 1.13 | 2864.0 | 1.05 | 11056 | 13 | 115 / 0 / 0 | 13 | 0 | 13 | 0 |
| `median_filter` | 14.9 | 0.13 | 614.5 | 1.04 | 488.6 | 1.06 | 4284 | 262152 | 27065431 / 0 / 0 | 262152 | 0 | 262152 | 0 |
| `mri_sense` | 191.7 | 1.04 | 5528.7 | 3.45 | 1408.6 | 2.15 | 58096 | 1137 | 369098870 / 0 / 0 | 1137 | 178 | 1315 | 0 |
| `phantom_cone` | 42.0 | 0.16 | 3305.4 | 1.21 | 1206.7 | 1.11 | 11940 | 18 | 118 / 0 / 0 | 18 | 0 | 18 | 0 |
| `phantom_fbp` | 23.1 | 0.11 | 1957.5 | 1.07 | 845.8 | 0.95 | 3684 | 14 | 125 / 0 / 0 | 14 | 0 | 14 | 0 |
| `registration` | 58.9 | 0.47 | 1129.1 | 1.22 | 586.8 | 1.14 | 4100 | 738 | 9912432 / 0 / 0 | 738 | 0 | 738 | 0 |
| `sirt` | 40.8 | 0.14 | 2732.0 | 1.12 | 1168.1 | 0.95 | 3124 | 55 | 119 / 0 / 0 | 55 | 0 | 55 | 0 |
| `walnut_fdk` | 237.7 | 0.11 | 22418.1 | 1.15 | 9209.8 | 1.08 | 97364 | 15 | 122 / 0 / 0 | 15 | 0 | 15 | 0 |

## Notes

- The machine had other load during the run, so times and cycles carry noise; instructions and counts do not.
- Every kernel but `mri_sense` is between 0.80 and 1.08 times the cycles of C. Most of the C versions are one loop over the pixels that divides the position for each, as the Fixed programs are written, and `clang` keeps those divisions. So a ratio well below 1 says that Fixed no longer divides, not that C could not do the same with two loops.
- `mri_sense` is at 1.95 times the cycles of C and 3.39 times its instructions; it was at 3.9 when it was written, on 2026-12-27.
- With 16 threads the load shows most: several kernels are slower than in `imaging-2026-12-26-registration.md`. It is not the change: the build before it and this one, 15 interleaved runs each with 16 threads, are within the noise (least, ms: `phantom_cone` 36.4 and 33.9, `sirt` 31.6 and 33.9, `registration` 39.9 and 42.6, `walnut_fdk` 193.5 and 192.9), and `mri_sense` goes from 261.1 to 178.3.
