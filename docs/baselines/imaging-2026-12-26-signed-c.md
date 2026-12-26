# Imaging baseline, 2026-12-26, signed-c

The imaging kernels of `bench/imaging` (docs/plans/phase-5.1-numeric-arrays.md) in default mode, with one thread, and the same algorithms in C. The Fixed programs are those of `imaging-2026-12-26.md`. The C versions changed: they convert between counts and `double` by `int64_t`, which x86-64 does in one instruction, where a `uint64_t` takes about five.

- Commit: `8734d6a4`
- Machine: Linux 7.2.15-gentoo-x86_64 x86_64, AMD RYZEN AI MAX+ 395 w/ Radeon 8060S
- Toolchain: clang version 23.1.6, `clang -O2` for the Fixed programs and for the C ones (`bench/imaging/c`)
- Input: each program reads its sizes (`<program>.input`, one number a line) or its generated data from standard input, shown in the Input column.
- Wall time: best of 9 runs of the plain build (`fixed ship`, no counters), measured from `main` start to end (no process start-up; reading the input is included). The C programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of 9 runs, by `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test failed (the cell is dropped, a fresh one allocated).

## C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 18.4 | 42836 | 281.5 | 72.8 |
| `components` | 2048 | 7163271324 | 22.0 | 71436 | 315.7 | 99.3 |
| `filter_chain` | 1024 | 540254352.1245956 | 12.4 | 10180 | 307.7 | 58.4 |
| `filter_grid` | 1024 | 540254352.1245956 | 12.4 | 10032 | 307.7 | 58.4 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 326.0 | 11112 | 6190.3 | 1639.6 |
| `median_filter` | 512 | 13622576.0 | 66.5 | 3704 | 592.9 | 329.1 |
| `phantom_cone` | 64 | 0.08455285008053402 | 151.0 | 12216 | 2731.7 | 747.7 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 107.8 | 3900 | 1827.2 | 547.9 |
| `sirt` | 128 | 0.14068192180317243 | 152.7 | 2984 | 2429.0 | 771.0 |
| `walnut_fdk` | 26400640 bytes | 24.304885890021282 | 933.6 | 101268 | 19479.2 | 4680.2 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 18.3 | 1.00 | 277.4 | 0.99 | 73.3 | 1.00 | 42864 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `components` | 25.7 | 1.16 | 382.0 | 1.21 | 113.7 | 1.14 | 71480 | 5 | 0 / 8702743 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 12.0 | 0.96 | 316.9 | 1.03 | 55.1 | 0.94 | 10028 | 10 | 0 / 1048831 / 0 | 10 | 0 | 10 | 0 |
| `filter_grid` | 12.0 | 0.97 | 324.3 | 1.05 | 55.5 | 0.95 | 10260 | 10 | 2 / 1048831 / 0 | 10 | 0 | 9 | 0 |
| `lodopab_fbp` | 457.1 | 1.40 | 8698.1 | 1.40 | 2269.4 | 1.38 | 11040 | 11 | 2 / 0 / 0 | 11 | 0 | 9 | 0 |
| `median_filter` | 66.6 | 1.00 | 725.7 | 1.22 | 330.0 | 1.00 | 3968 | 262149 | 1 / 27065372 / 0 | 262149 | 0 | 262149 | 0 |
| `phantom_cone` | 195.6 | 1.29 | 4232.0 | 1.55 | 978.9 | 1.31 | 12304 | 19 | 3 / 0 / 2 | 19 | 2 | 19 | 0 |
| `phantom_fbp` | 165.0 | 1.53 | 2641.4 | 1.45 | 838.6 | 1.53 | 3664 | 12 | 2 / 0 / 1 | 12 | 3 | 15 | 0 |
| `sirt` | 234.9 | 1.54 | 3766.9 | 1.55 | 1183.6 | 1.53 | 2760 | 76 | 12 / 10 / 21 | 76 | 21 | 95 | 0 |
| `walnut_fdk` | 1222.5 | 1.31 | 24859.7 | 1.28 | 6143.0 | 1.31 | 97328 | 10821 | 3124 / 1 / 3002 | 10821 | 3003 | 13462 | 0 |

## Notes

- **Noise.** Load average between 2 and 4 on 32 hardware threads.
- **C against `imaging-2026-12-26.md`.** `sirt` and `phantom_fbp` take 35 to 36% fewer cycles, `lodopab_fbp` 26%, `phantom_cone` 22% and `walnut_fdk` 19%; `filter_chain` and `filter_grid` 2%. Results are the same.
- **Fixed against C.** Those five kernels are now at 1.31 to 1.53 times the cycles of C. The Fixed programs did not change: their conversions are those of `uint64_t`. A trial by hand on their code, with a test of the sign before each conversion, brought them to within 7% of the new C versions; it was built afterwards (`imaging-2026-12-26-signed-u64.md`).
- **Targets** (plan §6: wall at most 2× C, peak RSS at most 1.25× C): met by all ten programs.
