# Imaging baseline, 2027-01-02, walks

The kernels of `bench/imaging` after recursive inlining through a partner, and the same algorithms in C.

- Commit: `7eaab9cd`
- Machine: Linux 7.2.15-gentoo-x86_64 x86_64, AMD RYZEN AI MAX+ 395 w/ Radeon 8060S
- Toolchain: clang version 23.1.6, `clang -O2` for the Fixed programs and for the C ones (`bench/imaging/c`)
- Input: each program reads its sizes (`<program>.input`, one number a line) or its generated data from standard input, shown in the Input column.
- Wall time: best of 7 runs of the plain build (`fixed ship`, no counters), measured from `main` start to end (no process start-up; reading the input is included). The C programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of 7 runs, by `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test failed (the cell is dropped, a fresh one allocated).

## C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 19.4 | 43144 | 281.5 | 73.7 |
| `components` | 2048 | 7163271324 | 37.3 | 69656 | 327.9 | 127.9 |
| `filter_chain` | 1024 | 540254352.1245956 | 12.8 | 10044 | 307.7 | 58.7 |
| `filter_grid` | 1024 | 540254352.1245956 | 12.3 | 10284 | 307.7 | 58.0 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 342.0 | 11212 | 6190.3 | 1650.4 |
| `median_filter` | 512 | 13622576.0 | 70.3 | 3976 | 592.9 | 340.0 |
| `mri_sense` | 256 | 0.002109728281475908 | 102.5 | 28936 | 1602.1 | 423.7 |
| `octree_cast` | 128 | 0.22896178482707136 | 146.7 | 20780 | 1562.4 | 711.8 |
| `phantom_cone` | 64 | 0.08455285008053402 | 156.6 | 12608 | 2731.7 | 753.3 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 112.9 | 3964 | 1827.2 | 550.1 |
| `registration` | 256 | 0.3807645526760644 | 65.1 | 3556 | 926.8 | 317.7 |
| `sirt` | 128 | 0.14068192180317243 | 158.5 | 3272 | 2429.0 | 773.9 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 23.2 | 1.20 | 298.3 | 1.06 | 76.6 | 1.04 | 45488 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `components` | 33.8 | 0.90 | 325.1 | 0.99 | 113.6 | 0.89 | 73552 | 5 | 4508449 / 0 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 10.9 | 0.86 | 286.7 | 0.93 | 49.7 | 0.85 | 12340 | 14 | 1048946 / 0 / 0 | 14 | 0 | 14 | 0 |
| `filter_grid` | 11.4 | 0.93 | 303.9 | 0.99 | 52.0 | 0.90 | 12360 | 13 | 1048946 / 0 / 0 | 13 | 0 | 13 | 0 |
| `lodopab_fbp` | 352.7 | 1.03 | 6986.0 | 1.13 | 1688.2 | 1.02 | 13144 | 13 | 115 / 0 / 0 | 13 | 0 | 13 | 0 |
| `median_filter` | 67.3 | 0.96 | 617.9 | 1.04 | 324.6 | 0.95 | 6192 | 262152 | 27065431 / 0 / 0 | 262152 | 0 | 262152 | 0 |
| `mri_sense` | 104.0 | 1.01 | 1796.8 | 1.12 | 455.0 | 1.07 | 29524 | 1163 | 369098880 / 0 / 0 | 1163 | 536 | 1683 | 0 |
| `octree_cast` | 149.4 | 1.02 | 1935.1 | 1.24 | 707.9 | 0.99 | 23100 | 34232 | 3345 / 0 / 0 | 34232 | 0 | 34232 | 0 |
| `phantom_cone` | 162.6 | 1.04 | 3299.1 | 1.21 | 777.7 | 1.03 | 14732 | 18 | 118 / 0 / 0 | 18 | 0 | 18 | 0 |
| `phantom_fbp` | 113.7 | 1.01 | 1953.4 | 1.07 | 553.1 | 1.00 | 5976 | 14 | 125 / 0 / 0 | 14 | 0 | 14 | 0 |
| `registration` | 72.4 | 1.11 | 1070.3 | 1.15 | 350.8 | 1.10 | 5960 | 736 | 9912432 / 0 / 0 | 736 | 0 | 736 | 0 |
| `sirt` | 158.6 | 1.00 | 2585.6 | 1.06 | 767.2 | 0.99 | 5168 | 55 | 119 / 0 / 0 | 55 | 0 | 55 | 0 |
