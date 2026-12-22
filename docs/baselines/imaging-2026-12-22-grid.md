# Imaging baseline, 2026-12-22, grid

The imaging kernels of `bench/imaging` with `filter_grid` added, and the same algorithms in C. The compiler is that of `imaging-2026-12-22-s10.md`.

- Commit: `80acca09`
- Machine: Linux 7.2.15-gentoo-x86_64 x86_64, AMD RYZEN AI MAX+ 395 w/ Radeon 8060S
- Toolchain: clang version 23.1.6, `clang -O2` for the Fixed programs and for the C ones (`bench/imaging/c`)
- Input: each program reads its sizes (`<program>.input`, one number a line) or its generated data from standard input, shown in the Input column.
- Wall time: best of 15 runs of the plain build (`fixed ship`, no counters), measured from `main` start to end (no process start-up; reading the input is included). The C programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of 15 runs, by `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test failed (the cell is dropped, a fresh one allocated).

## C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 19.4 | 42632 | 281.5 | 72.9 |
| `filter_chain` | 1024 | 540254352.1245956 | 13.8 | 10080 | 323.9 | 60.3 |
| `filter_grid` | 1024 | 540254352.1245956 | 13.4 | 10092 | 323.9 | 59.9 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 488.1 | 11012 | 7762.8 | 2235.4 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 185.6 | 3224 | 2541.6 | 851.9 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 29.3 | 1.51 | 320.6 | 1.14 | 83.6 | 1.15 | 42892 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `filter_chain` | 14.8 | 1.07 | 344.6 | 1.06 | 59.7 | 0.99 | 10292 | 9 | 0 / 1048831 / 0 | 9 | 0 | 9 | 0 |
| `filter_grid` | 15.1 | 1.12 | 347.8 | 1.07 | 61.7 | 1.03 | 10148 | 10 | 2 / 1048831 / 0 | 10 | 0 | 9 | 0 |
| `lodopab_fbp` | 526.6 | 1.08 | 8696.8 | 1.12 | 2323.6 | 1.04 | 10156 | 11 | 2 / 0 / 0 | 11 | 0 | 9 | 0 |
| `phantom_fbp` | 180.6 | 0.97 | 2624.8 | 1.03 | 832.5 | 0.98 | 3472 | 31 | 2 / 0 / 1 | 31 | 1 | 30 | 0 |

## Mode `no-specialise`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 29.6 | 1.52 | 320.6 | 1.14 | 83.4 | 1.14 | 43116 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `filter_chain` | 14.8 | 1.07 | 344.6 | 1.06 | 60.2 | 1.00 | 10096 | 9 | 0 / 1048831 / 0 | 9 | 0 | 9 | 0 |
| `filter_grid` | 15.9 | 1.19 | 375.1 | 1.16 | 64.6 | 1.08 | 10264 | 10 | 0 / 1048833 / 0 | 10 | 0 | 9 | 0 |
| `lodopab_fbp` | 472.7 | 0.97 | 9089.2 | 1.17 | 2308.5 | 1.03 | 10928 | 11 | 0 / 2 / 0 | 11 | 0 | 9 | 0 |
| `phantom_fbp` | 181.1 | 0.98 | 2657.9 | 1.04 | 843.1 | 0.99 | 3480 | 31 | 0 / 2 / 1 | 31 | 655361 | 655390 | 655360 |

## Notes

- **Noise.** Load average between 8 and 26 on 32 hardware threads. Compare instructions first, then cycles.
- **Targets** (plan §6: wall at most 2× C, peak RSS at most 1.25× C): met by all five programs in both modes.
- **`filter_grid`** is `filter_chain` written over the prelude's `Grid`; both have the same C program. It runs 1% more instructions than the flat form in default mode and takes 1.03 times the cycles of C, 1.28 before S10 (plan, "The same program over `Grid`").
- **Without versions** (`no-specialise`) it runs 9% more instructions than the flat form and takes 1.08 times the cycles of C.
- **`beer_lambert`** shows 1.15 against 1.09: the C program took 72.9 million cycles here and 76.5 in the S10 run, with the same instructions. The Fixed program did not change (83.6 against 83.1).
- **Copies.** No kernel copies an array.
