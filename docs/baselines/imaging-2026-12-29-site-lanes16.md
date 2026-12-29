# Imaging baseline, 2026-12-29, site-lanes16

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
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 18.4 | 43136 | 281.5 | 72.9 |
| `components` | 2048 | 7163271324 | 23.0 | 71428 | 315.7 | 102.2 |
| `filter_chain` | 1024 | 540254352.1245956 | 12.9 | 10180 | 307.7 | 58.3 |
| `filter_grid` | 1024 | 540254352.1245956 | 12.9 | 10252 | 307.7 | 58.4 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 333.6 | 11088 | 6190.3 | 1648.8 |
| `median_filter` | 512 | 13622576.0 | 66.3 | 3748 | 592.9 | 326.9 |
| `mri_sense` | 256 | 0.002109728281475908 | 102.5 | 28348 | 1602.1 | 412.1 |
| `phantom_cone` | 64 | 0.08455285008053402 | 152.9 | 12072 | 2731.7 | 757.1 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 110.2 | 3344 | 1827.2 | 548.5 |
| `registration` | 256 | 0.3807645526760644 | 65.7 | 3548 | 926.8 | 315.9 |
| `sirt` | 128 | 0.14068192180317243 | 152.4 | 2992 | 2429.0 | 771.8 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 7.8 | 0.42 | 277.8 | 0.99 | 85.0 | 1.17 | 57644 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `components` | 21.5 | 0.93 | 337.8 | 1.07 | 114.0 | 1.12 | 89080 | 5 | 8702753 / 0 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 5.5 | 0.43 | 319.4 | 1.04 | 62.5 | 1.07 | 29056 | 14 | 1048946 / 0 / 0 | 14 | 0 | 14 | 0 |
| `filter_grid` | 6.3 | 0.49 | 304.7 | 0.99 | 68.8 | 1.18 | 27268 | 13 | 1048946 / 0 / 0 | 13 | 0 | 13 | 0 |
| `lodopab_fbp` | 34.2 | 0.10 | 6993.0 | 1.13 | 2196.4 | 1.33 | 31836 | 13 | 115 / 0 / 0 | 13 | 0 | 13 | 0 |
| `median_filter` | 6.8 | 0.10 | 613.9 | 1.03 | 393.0 | 1.20 | 20664 | 262152 | 27065431 / 0 / 0 | 262152 | 0 | 262152 | 0 |
| `mri_sense` | 89.3 | 0.87 | 5529.9 | 3.45 | 891.0 | 2.16 | 75476 | 1165 | 369098880 / 0 / 0 | 1165 | 234 | 1383 | 0 |
| `phantom_cone` | 15.8 | 0.10 | 3304.0 | 1.21 | 966.5 | 1.28 | 30964 | 18 | 118 / 0 / 0 | 18 | 0 | 18 | 0 |
| `phantom_fbp` | 10.6 | 0.09 | 1956.3 | 1.07 | 676.2 | 1.23 | 24732 | 14 | 125 / 0 / 0 | 14 | 0 | 14 | 0 |
| `registration` | 24.3 | 0.37 | 1257.5 | 1.36 | 481.8 | 1.52 | 21232 | 738 | 9912432 / 0 / 0 | 738 | 0 | 738 | 0 |
| `sirt` | 16.6 | 0.11 | 2730.8 | 1.12 | 976.1 | 1.26 | 23228 | 55 | 119 / 0 / 0 | 55 | 0 | 55 | 0 |
