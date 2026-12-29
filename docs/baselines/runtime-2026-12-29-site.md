# Runtime baseline, 2026-12-29, site

The runtime benchmarks of `bench/runtime` in each build mode, and the same algorithms in C.

- Commit: `5469326e` (with local changes)
- Machine: Linux 7.2.15-gentoo-x86_64 x86_64, AMD RYZEN AI MAX+ 395 w/ Radeon 8060S
- Toolchain: clang version 23.1.6, `clang -O2` for the Fixed programs and for the C ones (`bench/runtime/c`)
- Input: each program reads its sizes (`<program>.input`, one number a line) or its generated data from standard input, shown in the Input column.
- Wall time: best of 5 runs of the plain build (`fixed ship`, no counters), measured from `main` start to end (no process start-up; reading the input is included). The C programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of 5 runs, by `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test failed (the cell is dropped, a fresh one allocated).

## C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `acc_loop` | 2000000 | 2235197 | 6.5 | 2512 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 25.1 | 34432 | 425.2 | 93.6 |
| `closures` | 200000 16 | 464893 | 6.1 | 2520 | 68.2 | 29.7 |
| `fail_chain` | 20 100000 | 49999629147 | 2.5 | 2508 | 22.8 | 11.9 |
| `fresh_map` | 10000 200 | 150774781 | 6.9 | 2508 | 33.2 | 32.2 |
| `generic_chain` | 10000 200 | 100301056 | 7.4 | 2508 | 66.2 | 36.6 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 7.0 | 2460 | 43.2 | 33.7 |
| `inversions` | 5000 | 6226101 | 11.1 | 2472 | 64.5 | 51.3 |
| `list_pipeline` | 10000 200 | 99998838 | 6.9 | 2508 | 34.2 | 31.3 |
| `nat_loop` | 10000 200 | 100385555 | 5.4 | 2508 | 23.2 | 26.3 |
| `pairs` | 5000 200 | 139698 | 12.5 | 2520 | 367.9 | 54.5 |
| `points` | 5000 200 | 491485 | 10.9 | 2472 | 357.8 | 50.5 |
| `rbset` | 200000 | 200000 | 43.0 | 11412 | 299.1 | 205.7 |
| `records` | 10000 100 | 2871480.000000211 | 0.6 | 2508 | 16.7 | 3.4 |
| `scratch_tree` | 6 20000 | 2660000 | 18.8 | 2472 | 442.9 | 92.0 |
| `shared_map` | 10000 200 | 150774781 | 21.8 | 2508 | 728.4 | 101.6 |
| `strings` | 1000000 | 23892 | 25.0 | 2472 | 669.3 | 122.6 |
| `temps` | 2000000 | 6000005000000 | 0.9 | 2464 | 21.2 | 4.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 41.0 | 64388 | 773.9 | 163.6 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.7 | 1.02 | 34.2 | 1.00 | 30.3 | 0.94 | 4108 | 2 | 7 / 0 / 0 | 2 | 0 | 2 | 0 |
| `bintrees` | 8.8 | 0.35 | 109.3 | 0.26 | 32.2 | 0.34 | 36584 | 4 | 9 / 0 / 0 | 4 | 0 | 4 | 0 |
| `closures` | 5.8 | 0.95 | 69.8 | 1.02 | 29.1 | 0.98 | 4128 | 51 | 6 / 0 / 0 | 51 | 0 | 35 | 0 |
| `fail_chain` | 2.8 | 1.14 | 30.1 | 1.32 | 10.6 | 0.89 | 4112 | 100003 | 11 / 0 / 0 | 100003 | 0 | 100003 | 0 |
| `fresh_map` | 6.7 | 0.98 | 40.3 | 1.21 | 32.4 | 1.00 | 4116 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_chain` | 6.7 | 0.90 | 60.2 | 0.91 | 32.9 | 0.90 | 4092 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_sum` | 7.0 | 0.99 | 47.0 | 1.09 | 33.1 | 0.98 | 4608 | 7 | 19 / 0 / 0 | 7 | 0 | 7 | 0 |
| `inversions` | 11.1 | 1.00 | 76.1 | 1.18 | 53.4 | 1.04 | 4360 | 10002 | 7 / 0 / 0 | 10002 | 4999 | 10001 | 0 |
| `list_pipeline` | 6.4 | 0.93 | 36.2 | 1.06 | 32.3 | 1.03 | 4112 | 3 | 8 / 0 / 0 | 3 | 0 | 3 | 0 |
| `nat_loop` | 6.6 | 1.22 | 32.2 | 1.39 | 33.3 | 1.27 | 4100 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `pairs` | 2.8 | 0.22 | 49.7 | 0.14 | 13.0 | 0.24 | 4288 | 3 | 6 / 0 / 0 | 3 | 0 | 3 | 0 |
| `points` | 2.0 | 0.19 | 43.4 | 0.12 | 8.6 | 0.17 | 4388 | 3 | 6 / 0 / 0 | 3 | 0 | 3 | 0 |
| `rbset` | 55.1 | 1.28 | 516.4 | 1.73 | 269.8 | 1.31 | 13316 | 3607321 | 6 / 2875720 / 0 | 3607321 | 6340195 | 6540197 | 0 |
| `records` | 0.7 | 1.09 | 18.1 | 1.08 | 3.2 | 0.94 | 3956 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `scratch_tree` | 7.5 | 0.40 | 133.2 | 0.30 | 37.6 | 0.41 | 4128 | 3 | 7 / 0 / 0 | 3 | 0 | 3 | 0 |
| `shared_map` | 8.4 | 0.38 | 92.7 | 0.13 | 41.2 | 0.41 | 4628 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `strings` | 16.7 | 0.67 | 433.2 | 0.65 | 83.0 | 0.68 | 4072 | 2000002 | 5888895 / 0 / 0 | 2000002 | 0 | 2000002 | 0 |
| `temps` | 1.7 | 1.92 | 38.2 | 1.80 | 5.6 | 1.21 | 3936 | 2 | 13 / 0 / 0 | 2 | 0 | 2 | 0 |
| `tree_twice` | 11.8 | 0.29 | 171.2 | 0.22 | 41.8 | 0.25 | 84032 | 4 | 20 / 0 / 0 | 4 | 0 | 4 | 0 |
