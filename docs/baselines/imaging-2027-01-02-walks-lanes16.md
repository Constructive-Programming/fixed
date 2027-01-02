# Imaging baseline, 2027-01-02, walks-lanes16

The kernels of `bench/imaging` with 16 lanes, and the same algorithms in C.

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
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 23.5 | 42832 | 281.5 | 76.3 |
| `components` | 2048 | 7163271324 | 37.8 | 69420 | 327.9 | 129.0 |
| `filter_chain` | 1024 | 540254352.1245956 | 12.9 | 10056 | 307.7 | 58.6 |
| `filter_grid` | 1024 | 540254352.1245956 | 13.1 | 10040 | 307.7 | 58.9 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 328.5 | 11020 | 6190.3 | 1645.7 |
| `median_filter` | 512 | 13622576.0 | 65.4 | 3632 | 592.9 | 328.6 |
| `mri_sense` | 256 | 0.002109728281475908 | 98.7 | 28696 | 1602.1 | 416.2 |
| `octree_cast` | 128 | 0.22896178482707136 | 142.0 | 20744 | 1562.5 | 703.4 |
| `phantom_cone` | 64 | 0.08455285008053402 | 149.5 | 12408 | 2731.7 | 750.1 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 107.8 | 3460 | 1827.2 | 549.1 |
| `registration` | 256 | 0.3807645526760644 | 62.0 | 3532 | 926.8 | 315.1 |
| `sirt` | 128 | 0.14068192180317243 | 152.3 | 2704 | 2429.0 | 771.6 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 9.3 | 0.39 | 298.9 | 1.06 | 87.2 | 1.14 | 41844 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `components` | 27.7 | 0.73 | 318.6 | 0.97 | 133.1 | 1.03 | 69236 | 5 | 4508449 / 0 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 4.7 | 0.37 | 287.4 | 0.93 | 73.8 | 1.26 | 10552 | 14 | 1048946 / 0 / 0 | 14 | 0 | 14 | 0 |
| `filter_grid` | 4.9 | 0.37 | 304.7 | 0.99 | 74.1 | 1.26 | 10740 | 13 | 1048946 / 0 / 0 | 13 | 0 | 13 | 0 |
| `lodopab_fbp` | 31.5 | 0.09 | 6991.2 | 1.13 | 2093.5 | 1.27 | 9580 | 13 | 115 / 0 / 0 | 13 | 0 | 13 | 0 |
| `median_filter` | 6.1 | 0.09 | 615.0 | 1.04 | 381.3 | 1.16 | 2692 | 262152 | 27065431 / 0 / 0 | 262152 | 0 | 262152 | 0 |
| `mri_sense` | 59.3 | 0.60 | 1887.7 | 1.18 | 559.9 | 1.35 | 60176 | 1163 | 369098880 / 0 / 0 | 1163 | 536 | 1683 | 0 |
| `octree_cast` | 12.7 | 0.09 | 1940.6 | 1.24 | 783.9 | 1.11 | 21776 | 34232 | 3345 / 0 / 0 | 34232 | 0 | 34232 | 0 |
| `phantom_cone` | 15.8 | 0.10 | 3304.1 | 1.21 | 976.2 | 1.30 | 12424 | 18 | 118 / 0 / 0 | 18 | 0 | 18 | 0 |
| `phantom_fbp` | 12.0 | 0.11 | 1955.6 | 1.07 | 847.9 | 1.54 | 2472 | 14 | 125 / 0 / 0 | 14 | 0 | 14 | 0 |
| `registration` | 33.4 | 0.54 | 1206.8 | 1.30 | 482.2 | 1.53 | 2508 | 736 | 9912432 / 0 / 0 | 736 | 0 | 736 | 0 |
| `sirt` | 15.0 | 0.10 | 2589.1 | 1.07 | 988.3 | 1.28 | 4864 | 55 | 119 / 0 / 0 | 55 | 0 | 55 | 0 |
