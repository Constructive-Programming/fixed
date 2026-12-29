# Imaging baseline, 2026-12-29, combined

Combined recursive inlining and continuations, default native mode.

- Commit: `14a3e80f` (with local changes)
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
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 41.7 | 43128 | 281.5 | 116.8 |
| `components` | 2048 | 7163271324 | 67.2 | 69896 | 315.7 | 195.3 |
| `filter_chain` | 1024 | 540254352.1245956 | 32.2 | 10136 | 307.7 | 110.7 |
| `filter_grid` | 1024 | 540254352.1245956 | 31.6 | 10236 | 307.7 | 110.0 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 718.0 | 11188 | 6190.3 | 2748.8 |
| `median_filter` | 512 | 13622576.0 | 115.8 | 4136 | 592.8 | 459.1 |
| `mri_sense` | 256 | 0.002109728281475908 | 210.8 | 28808 | 1602.9 | 684.5 |
| `phantom_cone` | 64 | 0.08455285008053402 | 275.5 | 12180 | 2731.7 | 1092.4 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 221.5 | 3796 | 1827.2 | 891.5 |
| `registration` | 256 | 0.3807645526760644 | 129.2 | 3368 | 926.8 | 512.2 |
| `sirt` | 128 | 0.14068192180317243 | 308.5 | 3248 | 2429.0 | 1230.6 |
| `walnut_fdk` | 26400640 bytes | 24.304885890021282 | 2444.9 | 100984 | 19479.3 | 9326.2 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 40.9 | 0.98 | 277.4 | 0.99 | 115.8 | 0.99 | 43072 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `components` | 74.8 | 1.11 | 365.7 | 1.16 | 225.3 | 1.15 | 71524 | 5 | 8702743 / 0 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 31.4 | 0.98 | 303.3 | 0.99 | 108.1 | 0.98 | 10172 | 10 | 1048831 / 0 / 0 | 10 | 0 | 10 | 0 |
| `filter_grid` | 31.1 | 0.98 | 313.8 | 1.02 | 109.8 | 1.00 | 10280 | 9 | 1048831 / 0 / 0 | 9 | 0 | 9 | 0 |
| `lodopab_fbp` | 785.4 | 1.09 | 7124.5 | 1.15 | 3085.7 | 1.12 | 10968 | 9 | 0 / 0 / 0 | 9 | 0 | 9 | 0 |
| `median_filter` | 115.0 | 0.99 | 620.7 | 1.05 | 461.7 | 1.00 | 3944 | 262148 | 27065372 / 0 / 0 | 262148 | 0 | 262148 | 0 |
| `mri_sense` | 578.4 | 2.74 | 5996.3 | 3.74 | 2166.7 | 3.16 | 28900 | 1133 | 369098752 / 0 / 0 | 1133 | 178 | 1311 | 0 |
| `phantom_cone` | 294.7 | 1.07 | 3278.3 | 1.20 | 1164.4 | 1.07 | 12444 | 14 | 0 / 0 / 0 | 14 | 0 | 14 | 0 |
| `phantom_fbp` | 214.1 | 0.97 | 1972.9 | 1.08 | 859.8 | 0.96 | 3660 | 10 | 0 / 0 / 0 | 10 | 0 | 10 | 0 |
| `registration` | 139.9 | 1.08 | 1085.0 | 1.17 | 558.2 | 1.09 | 3456 | 734 | 9912320 / 0 / 0 | 734 | 0 | 734 | 0 |
| `sirt` | 302.0 | 0.98 | 2441.1 | 1.00 | 1196.9 | 0.97 | 3020 | 51 | 0 / 0 / 0 | 51 | 0 | 51 | 0 |
| `walnut_fdk` | 2636.6 | 1.08 | 22096.1 | 1.13 | 10196.6 | 1.09 | 97404 | 11 | 0 / 0 / 0 | 11 | 0 | 11 | 0 |
