# Runtime baseline, 2027-01-02, walks

The runtime benchmarks of `bench/runtime` after recursive inlining through a partner, and the same algorithms in C.

- Commit: `df8a8e2a`
- Machine: Linux 7.2.15-gentoo-x86_64 x86_64, AMD RYZEN AI MAX+ 395 w/ Radeon 8060S
- Toolchain: clang version 23.1.6, `clang -O2` for the Fixed programs and for the C ones (`bench/runtime/c`)
- Input: each program reads its sizes (`<program>.input`, one number a line) or its generated data from standard input, shown in the Input column.
- Wall time: best of 11 runs of the plain build (`fixed ship`, no counters), measured from `main` start to end (no process start-up; reading the input is included). The C programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of 11 runs, by `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test failed (the cell is dropped, a fresh one allocated).

## C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `acc_loop` | 2000000 | 2235197 | 6.5 | 2556 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 24.0 | 34724 | 425.2 | 96.2 |
| `closures` | 200000 16 | 464893 | 6.0 | 2556 | 68.2 | 29.6 |
| `determinant` | 2000000 | 738911907669802476 | 4.2 | 2520 | 31.2 | 20.7 |
| `fail_chain` | 20 100000 | 49999629147 | 2.4 | 2528 | 22.8 | 12.0 |
| `fields` | 100000 | 142855 | 9.0 | 2560 | 235.2 | 43.2 |
| `folders` | 8 200 | 6620400 | 23.4 | 2956 | 468.6 | 112.0 |
| `fresh_map` | 10000 200 | 150774781 | 6.5 | 2572 | 33.2 | 32.3 |
| `generic_chain` | 10000 200 | 100301056 | 7.4 | 2556 | 66.2 | 36.6 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 6.8 | 2556 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 10.4 | 2556 | 64.5 | 51.4 |
| `list_pipeline` | 10000 200 | 99998838 | 6.3 | 2556 | 34.2 | 31.3 |
| `nat_loop` | 10000 200 | 100385555 | 5.3 | 2508 | 23.2 | 26.3 |
| `pairs` | 5000 200 | 139698 | 11.7 | 2556 | 367.9 | 55.9 |
| `points` | 5000 200 | 491485 | 10.4 | 2568 | 357.8 | 49.9 |
| `rbset` | 200000 | 200000 | 42.3 | 11440 | 299.1 | 202.1 |
| `records` | 10000 100 | 2871480.000000211 | 0.7 | 2576 | 16.8 | 3.4 |
| `scopes` | 200000 | 15999959999800000 | 12.6 | 2556 | 337.8 | 60.3 |
| `scratch_tree` | 6 20000 | 2660000 | 19.4 | 2556 | 442.9 | 92.8 |
| `shared_map` | 10000 200 | 150774781 | 22.0 | 2492 | 728.4 | 103.0 |
| `stream` | 10000 200 | 101147334 | 6.4 | 2556 | 38.2 | 31.3 |
| `stream_names` | 1000 3000 | 1499 | 12.5 | 2500 | 263.6 | 60.4 |
| `stream_search` | 10000 200 | 101147334 | 6.4 | 2556 | 38.2 | 31.3 |
| `strings` | 1000000 | 23892 | 26.6 | 2556 | 669.3 | 122.4 |
| `temps` | 2000000 | 14656068922391494016 | 0.0 | 2560 | 0.2 | 0.3 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 42.6 | 64396 | 773.9 | 165.2 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.2 | 0.95 | 34.2 | 1.00 | 30.3 | 0.94 | 4172 | 2 | 7 / 0 / 0 | 2 | 0 | 2 | 0 |
| `bintrees` | 9.5 | 0.40 | 109.3 | 0.26 | 32.4 | 0.34 | 36760 | 4 | 9 / 0 / 0 | 4 | 0 | 4 | 0 |
| `closures` | 5.8 | 0.97 | 68.2 | 1.00 | 28.5 | 0.96 | 4160 | 51 | 6 / 0 / 0 | 51 | 0 | 35 | 0 |
| `determinant` | 4.3 | 1.02 | 31.2 | 1.00 | 21.0 | 1.01 | 4112 | 2 | 18 / 0 / 0 | 2 | 0 | 2 | 0 |
| `fail_chain` | 2.0 | 0.82 | 28.0 | 1.23 | 9.7 | 0.81 | 2512 | 3 | 11 / 0 / 0 | 3 | 0 | 3 | 0 |
| `fields` | 10.2 | 1.13 | 271.7 | 1.15 | 48.3 | 1.12 | 4136 | 1900002 | 588901 / 0 / 0 | 1900002 | 0 | 1328577 | 0 |
| `folders` | 16.1 | 0.69 | 322.5 | 0.69 | 76.3 | 0.68 | 4916 | 33404 | 3487 / 0 / 0 | 33404 | 0 | 33404 | 0 |
| `fresh_map` | 6.2 | 0.95 | 38.3 | 1.15 | 30.3 | 0.94 | 4124 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_chain` | 6.3 | 0.85 | 54.2 | 0.82 | 31.0 | 0.84 | 4180 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_sum` | 6.8 | 0.99 | 47.0 | 1.09 | 33.0 | 0.98 | 4636 | 6 | 13 / 0 / 0 | 6 | 0 | 6 | 0 |
| `inversions` | 10.9 | 1.05 | 76.2 | 1.18 | 53.6 | 1.04 | 4388 | 10002 | 7 / 0 / 0 | 10002 | 4999 | 10001 | 0 |
| `list_pipeline` | 6.1 | 0.97 | 34.2 | 1.00 | 30.3 | 0.97 | 4152 | 3 | 8 / 0 / 0 | 3 | 0 | 3 | 0 |
| `nat_loop` | 4.5 | 0.85 | 20.2 | 0.87 | 22.3 | 0.85 | 4160 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `pairs` | 2.7 | 0.23 | 43.7 | 0.12 | 13.0 | 0.23 | 4416 | 3 | 6 / 0 / 0 | 3 | 0 | 3 | 0 |
| `points` | 1.8 | 0.17 | 43.5 | 0.12 | 8.7 | 0.17 | 4424 | 3 | 6 / 0 / 0 | 3 | 0 | 3 | 0 |
| `rbset` | 46.1 | 1.09 | 381.1 | 1.27 | 216.5 | 1.07 | 13608 | 200002 | 6 / 6283039 / 0 | 200002 | 0 | 200002 | 0 |
| `records` | 0.6 | 0.99 | 18.1 | 1.08 | 3.1 | 0.92 | 4112 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `scopes` | 19.3 | 1.53 | 520.8 | 1.54 | 92.2 | 1.53 | 4156 | 1200015 | 17 / 0 / 0 | 1200015 | 6400000 | 6800013 | 0 |
| `scratch_tree` | 7.8 | 0.40 | 133.2 | 0.30 | 37.6 | 0.41 | 2556 | 3 | 7 / 0 / 0 | 3 | 0 | 3 | 0 |
| `shared_map` | 8.5 | 0.38 | 88.7 | 0.12 | 41.3 | 0.40 | 2704 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `stream` | 6.0 | 0.94 | 39.2 | 1.03 | 29.6 | 0.95 | 2500 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `stream_names` | 9.4 | 0.75 | 291.7 | 1.11 | 44.5 | 0.74 | 4112 | 22503 | 30460 / 0 / 0 | 22503 | 0 | 21503 | 0 |
| `stream_search` | 6.0 | 0.94 | 39.2 | 1.03 | 29.6 | 0.95 | 4132 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `strings` | 17.6 | 0.66 | 437.2 | 0.65 | 83.9 | 0.68 | 4116 | 2000002 | 5888895 / 0 / 0 | 2000002 | 0 | 2000002 | 0 |
| `temps` | 6.1 | 368.31 | 158.2 | 813.53 | 30.0 | 117.53 | 2492 | 2 | 20 / 0 / 0 | 2 | 0 | 2 | 0 |
| `tree_twice` | 19.4 | 0.46 | 185.3 | 0.24 | 55.8 | 0.34 | 84120 | 4 | 20 / 0 / 0 | 4 | 0 | 4 | 0 |
