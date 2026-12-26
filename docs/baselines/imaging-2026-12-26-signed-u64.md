# Imaging baseline, 2026-12-26, signed-u64

The imaging kernels of `bench/imaging` (docs/plans/phase-5.1-numeric-arrays.md) in default mode, with one thread, and the same algorithms in C, after slice S13: a `u64` is converted to and from a float as a signed integer, after a test of the sign or where the prover shows that it is below 2^63 (`spec/effects.md` Rule E3.6.e.10).

- Commit: `3ee24a1a`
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
| `beer_lambert` | 8388608 bytes | 4194614.298884198 | 18.2 | 43160 | 281.5 | 72.7 |
| `components` | 2048 | 7163271324 | 22.7 | 71192 | 315.7 | 100.1 |
| `filter_chain` | 1024 | 540254352.1245956 | 12.0 | 10332 | 307.7 | 58.2 |
| `filter_grid` | 1024 | 540254352.1245956 | 12.5 | 10136 | 307.7 | 57.9 |
| `lodopab_fbp` | 2576176 bytes | 28.644268780351251 | 332.4 | 11480 | 6190.3 | 1647.4 |
| `median_filter` | 512 | 13622576.0 | 65.3 | 3704 | 592.9 | 322.8 |
| `phantom_cone` | 64 | 0.08455285008053402 | 150.4 | 12504 | 2731.7 | 751.7 |
| `phantom_fbp` | 256 | 0.044688552164636665 | 108.2 | 3500 | 1827.2 | 547.6 |
| `sirt` | 128 | 0.14068192180317243 | 153.9 | 2728 | 2429.0 | 772.8 |
| `walnut_fdk` | 26400640 bytes | 24.304885890021282 | 928.1 | 101304 | 19479.2 | 4672.8 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `beer_lambert` | 18.2 | 1.00 | 277.4 | 0.99 | 73.6 | 1.01 | 42912 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `components` | 25.2 | 1.11 | 382.0 | 1.21 | 115.0 | 1.15 | 71452 | 5 | 0 / 8702743 / 0 | 5 | 0 | 5 | 0 |
| `filter_chain` | 11.9 | 0.99 | 305.4 | 0.99 | 54.6 | 0.94 | 10048 | 10 | 0 / 1048831 / 0 | 10 | 0 | 10 | 0 |
| `filter_grid` | 12.1 | 0.97 | 315.9 | 1.03 | 55.7 | 0.96 | 10260 | 10 | 2 / 1048831 / 0 | 10 | 0 | 9 | 0 |
| `lodopab_fbp` | 347.7 | 1.05 | 6994.6 | 1.13 | 1727.6 | 1.05 | 10700 | 11 | 2 / 0 / 0 | 11 | 0 | 9 | 0 |
| `median_filter` | 66.0 | 1.01 | 725.7 | 1.22 | 330.2 | 1.02 | 3708 | 262149 | 1 / 27065372 / 0 | 262149 | 0 | 262149 | 0 |
| `phantom_cone` | 155.5 | 1.03 | 3548.5 | 1.30 | 774.2 | 1.03 | 12612 | 19 | 3 / 0 / 2 | 19 | 2 | 19 | 0 |
| `phantom_fbp` | 112.4 | 1.04 | 1998.9 | 1.09 | 559.9 | 1.02 | 3516 | 12 | 2 / 0 / 1 | 12 | 3 | 15 | 0 |
| `sirt` | 152.9 | 0.99 | 2500.6 | 1.03 | 774.1 | 1.00 | 2732 | 76 | 12 / 10 / 21 | 76 | 21 | 95 | 0 |
| `walnut_fdk` | 961.0 | 1.03 | 22285.6 | 1.14 | 4832.8 | 1.03 | 97312 | 10821 | 3124 / 1 / 3002 | 10821 | 3003 | 13462 | 0 |

## Notes

- **Noise.** Load average about 6 on 32 hardware threads.
- **Against `imaging-2026-12-26-signed-c.md`.** The five reconstructions take fewer cycles: `sirt` 35%, `phantom_fbp` 33%, `lodopab_fbp` 24%, `phantom_cone` and `walnut_fdk` 21%. The other programs convert little and are the same within the noise. Results are the same.
- **Fixed against C.** Those five are at 1.00 to 1.05 times the cycles of C, where they were at 1.31 to 1.53. `components` is now the furthest, at 1.15.
- **Targets** (plan §6: wall at most 2× C, peak RSS at most 1.25× C): met by all ten programs.
