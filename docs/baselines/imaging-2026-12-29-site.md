# Imaging baseline, 2026-12-29, site

The runtime benchmarks of `bench/imaging` in each build mode, and the same algorithms in C.

- Commit: `5469326e` (with local changes)
- Machine: Linux 7.2.15-gentoo-x86_64 x86_64, AMD RYZEN AI MAX+ 395 w/ Radeon 8060S
- Toolchain: clang version 23.1.6, `clang -O2` for the Fixed programs and for the C ones (`bench/imaging/c`)
- Input: each program reads its sizes (`<program>.input`, one number a line) or its generated data from standard input, shown in the Input column.
- Wall time: best of 5 runs of the plain build (`fixed ship`, no counters), measured from `main` start to end (no process start-up; reading the input is included). The C programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of 5 runs, by `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test failed (the cell is dropped, a fresh one allocated).

## C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 19.8 | 43192 | 281.5 | 75.5 |
| `components` | 2048 | 7163271324 | 24.8 | 71456 | 315.7 | 100.5 |
| `filter_chain` | 1024 | 540254352.1245956 | 13.7 | 10124 | 307.7 | 58.1 |
| `filter_grid` | 1024 | 540254352.1245956 | 15.6 | 10224 | 307.7 | 59.6 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 409.2 | 11052 | 6190.3 | 1708.3 |
| `median_filter` | 512 | 13622576.0 | 83.4 | 3460 | 592.9 | 366.8 |
| `mri_sense` | 256 | 0.002109728281475908 | 118.9 | 28896 | 1602.1 | 444.2 |
| `phantom_cone` | 64 | 0.08455285008053402 | 203.5 | 11920 | 2731.7 | 829.1 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 139.1 | 3532 | 1827.2 | 579.1 |
| `registration` | 256 | 0.3807645526760644 | 74.2 | 3572 | 926.8 | 318.4 |
| `sirt` | 128 | 0.14068192180317243 | 182.7 | 2700 | 2429.0 | 803.1 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 20.5 | 1.03 | 277.3 | 0.99 | 75.3 | 1.00 | 45172 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `components` | 24.8 | 1.00 | 345.7 | 1.09 | 104.0 | 1.03 | 73332 | 5 | 8702753 / 0 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 13.3 | 0.97 | 318.6 | 1.03 | 52.5 | 0.90 | 9768 | 14 | 1048946 / 0 / 0 | 14 | 0 | 14 | 0 |
| `filter_grid` | 12.5 | 0.80 | 303.9 | 0.99 | 52.4 | 0.88 | 12136 | 13 | 1048946 / 0 / 0 | 13 | 0 | 13 | 0 |
| `lodopab_fbp` | 389.4 | 0.95 | 6987.3 | 1.13 | 1719.6 | 1.01 | 12740 | 13 | 115 / 0 / 0 | 13 | 0 | 13 | 0 |
| `median_filter` | 73.1 | 0.88 | 617.3 | 1.04 | 334.0 | 0.91 | 5932 | 262152 | 27065431 / 0 / 0 | 262152 | 0 | 262152 | 0 |
| `mri_sense` | 198.9 | 1.67 | 5437.2 | 3.39 | 755.2 | 1.70 | 31288 | 1165 | 369098880 / 0 / 0 | 1165 | 234 | 1383 | 0 |
| `phantom_cone` | 182.9 | 0.90 | 3299.0 | 1.21 | 828.7 | 1.00 | 12084 | 18 | 118 / 0 / 0 | 18 | 0 | 18 | 0 |
| `phantom_fbp` | 125.8 | 0.90 | 1954.5 | 1.07 | 561.6 | 0.97 | 4848 | 14 | 125 / 0 / 0 | 14 | 0 | 14 | 0 |
| `registration` | 74.6 | 1.00 | 1083.3 | 1.17 | 359.2 | 1.13 | 5664 | 738 | 9912432 / 0 / 0 | 738 | 0 | 738 | 0 |
| `sirt` | 164.6 | 0.90 | 2726.9 | 1.12 | 770.2 | 0.96 | 4628 | 55 | 119 / 0 / 0 | 55 | 0 | 55 | 0 |
