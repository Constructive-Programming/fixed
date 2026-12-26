# Imaging baseline, 2026-12-26, registration

The eleven imaging kernels of `bench/imaging` (docs/plans/phase-5.1-numeric-arrays.md) in default mode, with one thread and with 16, and the same algorithms in C. The first run with `registration`, and the first of all kernels on this machine: compare the ratios with those of earlier files, not the times.

- Commit: `2694b806`, with the kernel `registration` added
- Machine: Linux 6.18.68-gentoo-x86_64 x86_64, AMD Ryzen Threadripper PRO 3955WX 16-Cores
- Toolchain: clang version 23.1.6, `clang -O2` for the Fixed programs and for the C ones (`bench/imaging/c`)
- Input: each program reads its sizes (`<program>.input`, one number a line) or its generated data from standard input, shown in the Input column.
- Wall time: best of 9 runs of the plain build (`fixed ship`, no counters), measured from `main` start to end (no process start-up; reading the input is included). The C programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of 9 runs, by `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test failed (the cell is dropped, a fresh one allocated).

## C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 39.7 | 43324 | 281.5 | 116.9 |
| `components` | 2048 | 7163271324 | 63.8 | 69904 | 315.7 | 190.9 |
| `filter_chain` | 1024 | 540254352.1245956 | 30.3 | 10328 | 307.7 | 109.0 |
| `filter_grid` | 1024 | 540254352.1245956 | 30.9 | 10220 | 307.7 | 109.3 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 651.7 | 11340 | 6190.3 | 2714.6 |
| `median_filter` | 512 | 13622576.0 | 109.2 | 4020 | 592.8 | 458.5 |
| `phantom_cone` | 64 | 0.08455285008053402 | 259.9 | 12596 | 2731.7 | 1076.2 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 212.4 | 3852 | 1827.2 | 891.6 |
| `registration` | 256 | 0.3807645526760644 | 121.8 | 3488 | 926.8 | 512.0 |
| `sirt` | 128 | 0.14068192180317243 | 291.5 | 3288 | 2429.0 | 1229.6 |
| `walnut_fdk` | 26400640 bytes | 24.304885890021282 | 2064.0 | 100880 | 19479.3 | 8448.2 |

## Mode `default`, one thread

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 40.8 | 1.03 | 277.4 | 0.99 | 115.7 | 0.99 | 43040 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `components` | 73.4 | 1.15 | 382.9 | 1.21 | 224.6 | 1.18 | 71532 | 5 | 0 / 8702743 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 30.5 | 1.00 | 305.4 | 0.99 | 107.8 | 0.99 | 10040 | 10 | 0 / 1048831 / 0 | 10 | 0 | 10 | 0 |
| `filter_grid` | 31.0 | 1.00 | 315.9 | 1.03 | 109.9 | 1.00 | 10048 | 10 | 2 / 1048831 / 0 | 10 | 0 | 9 | 0 |
| `lodopab_fbp` | 745.6 | 1.14 | 6994.6 | 1.13 | 2999.9 | 1.11 | 10936 | 11 | 2 / 0 / 0 | 11 | 0 | 9 | 0 |
| `median_filter` | 123.0 | 1.13 | 725.7 | 1.22 | 498.9 | 1.09 | 3876 | 262149 | 1 / 27065372 / 0 | 262149 | 0 | 262149 | 0 |
| `phantom_cone` | 311.0 | 1.20 | 3548.5 | 1.30 | 1210.9 | 1.12 | 11836 | 19 | 3 / 0 / 2 | 19 | 2 | 19 | 0 |
| `phantom_fbp` | 214.7 | 1.01 | 1998.8 | 1.09 | 859.6 | 0.96 | 3752 | 12 | 2 / 0 / 1 | 12 | 3 | 15 | 0 |
| `registration` | 136.9 | 1.12 | 1156.9 | 1.25 | 555.1 | 1.08 | 3368 | 1220 | 0 / 9912320 / 3 | 1220 | 3 | 1221 | 0 |
| `sirt` | 294.1 | 1.01 | 2500.6 | 1.03 | 1207.1 | 0.98 | 3052 | 76 | 12 / 10 / 21 | 76 | 21 | 95 | 0 |
| `walnut_fdk` | 2419.7 | 1.17 | 22285.6 | 1.14 | 9649.9 | 1.14 | 96856 | 10821 | 3124 / 1 / 3002 | 10821 | 3002 | 13461 | 0 |

## Mode `default`, 16 threads

`FIXED_RT_LANES=16`. ×C is over the C versions of that run, on one thread. The numbers of instructions and cycles are the sum over the threads.

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 14.1 | 0.30 | 277.9 | 0.99 | 119.3 | 1.02 | 42720 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `components` | 46.2 | 0.63 | 384.0 | 1.22 | 220.1 | 1.10 | 70760 | 5 | 0 / 8702743 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 8.6 | 0.25 | 306.1 | 0.99 | 113.1 | 1.02 | 9764 | 10 | 0 / 1048831 / 0 | 10 | 0 | 10 | 0 |
| `filter_grid` | 8.5 | 0.22 | 316.6 | 1.03 | 115.1 | 1.04 | 9656 | 10 | 2 / 1048831 / 0 | 10 | 0 | 9 | 0 |
| `lodopab_fbp` | 59.3 | 0.08 | 7000.9 | 1.13 | 3107.1 | 1.12 | 10644 | 11 | 2 / 0 / 0 | 11 | 0 | 9 | 0 |
| `median_filter` | 13.3 | 0.12 | 723.3 | 1.22 | 584.8 | 1.27 | 3596 | 262149 | 1 / 27065372 / 0 | 262149 | 0 | 262149 | 0 |
| `phantom_cone` | 27.8 | 0.10 | 3550.7 | 1.30 | 1243.4 | 1.15 | 11864 | 19 | 3 / 0 / 2 | 19 | 2 | 19 | 0 |
| `phantom_fbp` | 17.8 | 0.08 | 2001.0 | 1.10 | 877.9 | 0.99 | 3100 | 12 | 2 / 0 / 1 | 12 | 3 | 15 | 0 |
| `registration` | 41.6 | 0.34 | 1249.6 | 1.35 | 608.8 | 1.19 | 3120 | 1220 | 0 / 9912320 / 3 | 1220 | 3 | 1221 | 0 |
| `sirt` | 28.5 | 0.10 | 2505.2 | 1.03 | 1238.3 | 1.01 | 2748 | 76 | 12 / 10 / 21 | 76 | 21 | 95 | 0 |
| `walnut_fdk` | 210.5 | 0.10 | 22259.4 | 1.14 | 9401.0 | 1.09 | 96612 | 10821 | 3124 / 1 / 3002 | 10821 | 3002 | 13461 | 0 |

## Notes

- The machine had other load during both runs, so times and cycles carry noise; instructions and counts do not.
- `registration` asks for six lanes at a time (a `par` of six costs), so more than six threads do not help it: 541 ms on one thread, 293 on 2, 195 on 4, 130 on 6 and 142 on 16, for an image of 512 × 512.
- Every result is that of the C version, with one thread and with 16.
