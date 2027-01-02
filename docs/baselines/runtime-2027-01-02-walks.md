# Runtime baseline, 2027-01-02, walks

The runtime benchmarks of `bench/runtime` after recursive inlining through a partner, and the same algorithms in C.

- Commit: `eea7af72`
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
| `acc_loop` | 2000000 | 2235197 | 7.1 | 2556 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 26.9 | 34676 | 425.2 | 94.9 |
| `closures` | 200000 16 | 464893 | 6.1 | 2512 | 68.2 | 29.6 |
| `determinant` | 2000000 | 738911907669802476 | 4.2 | 2500 | 31.2 | 20.7 |
| `fail_chain` | 20 100000 | 49999629147 | 2.4 | 2556 | 22.8 | 12.0 |
| `fields` | 100000 | 142855 | 9.0 | 2556 | 235.2 | 43.1 |
| `folders` | 8 200 | 6620400 | 23.2 | 2960 | 468.6 | 110.6 |
| `fresh_map` | 10000 200 | 150774781 | 6.7 | 2492 | 33.2 | 32.3 |
| `generic_chain` | 10000 200 | 100301056 | 7.6 | 2556 | 66.2 | 36.6 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 6.9 | 2508 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 10.4 | 2556 | 64.5 | 51.4 |
| `list_pipeline` | 10000 200 | 99998838 | 6.3 | 2556 | 34.2 | 31.3 |
| `nat_loop` | 10000 200 | 100385555 | 5.3 | 2492 | 23.2 | 26.2 |
| `pairs` | 5000 200 | 139698 | 11.6 | 2520 | 367.9 | 55.5 |
| `palindromes` | 500000 | 1499 | 18.1 | 2568 | 556.3 | 84.8 |
| `points` | 5000 200 | 491485 | 10.6 | 2520 | 357.8 | 50.0 |
| `rbset` | 200000 | 200000 | 41.7 | 11424 | 299.1 | 199.1 |
| `records` | 10000 100 | 2871480.000000211 | 0.7 | 2500 | 16.8 | 3.3 |
| `scopes` | 200000 | 15999959999800000 | 12.6 | 2556 | 337.8 | 60.7 |
| `scratch_tree` | 6 20000 | 2660000 | 19.5 | 2520 | 442.9 | 93.8 |
| `shared_map` | 10000 200 | 150774781 | 21.9 | 2572 | 728.4 | 103.1 |
| `stream` | 10000 200 | 101147334 | 6.3 | 2556 | 38.2 | 31.3 |
| `stream_names` | 1000 3000 | 1499 | 12.5 | 2556 | 263.6 | 60.6 |
| `stream_search` | 10000 200 | 101147334 | 6.3 | 2520 | 38.2 | 31.3 |
| `strings` | 1000000 | 23892 | 25.6 | 2520 | 669.3 | 123.1 |
| `temps` | 2000000 | 14656068922391494016 | 0.0 | 2500 | 0.2 | 0.3 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 42.5 | 64428 | 773.9 | 165.1 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.2 | 0.87 | 34.2 | 1.00 | 30.3 | 0.94 | 4140 | 2 | 7 / 0 / 0 | 2 | 0 | 2 | 0 |
| `bintrees` | 10.4 | 0.39 | 109.3 | 0.26 | 33.5 | 0.35 | 36960 | 4 | 9 / 0 / 0 | 4 | 0 | 4 | 0 |
| `closures` | 5.9 | 0.97 | 68.2 | 1.00 | 28.7 | 0.97 | 4124 | 51 | 6 / 0 / 0 | 51 | 0 | 35 | 0 |
| `determinant` | 4.3 | 1.01 | 31.2 | 1.00 | 21.0 | 1.01 | 4136 | 2 | 18 / 0 / 0 | 2 | 0 | 2 | 0 |
| `fail_chain` | 2.0 | 0.82 | 28.0 | 1.23 | 9.7 | 0.81 | 2556 | 3 | 11 / 0 / 0 | 3 | 0 | 3 | 0 |
| `fields` | 9.5 | 1.06 | 271.7 | 1.15 | 45.8 | 1.06 | 4156 | 1900002 | 588901 / 0 / 0 | 1900002 | 0 | 1328577 | 0 |
| `folders` | 12.8 | 0.55 | 250.5 | 0.53 | 60.9 | 0.55 | 4928 | 33404 | 3487 / 0 / 0 | 33404 | 0 | 33404 | 0 |
| `fresh_map` | 6.2 | 0.93 | 38.3 | 1.15 | 30.4 | 0.94 | 4112 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_chain` | 6.3 | 0.83 | 54.2 | 0.82 | 31.0 | 0.85 | 4132 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_sum` | 6.8 | 0.98 | 47.0 | 1.09 | 32.9 | 0.98 | 4628 | 6 | 13 / 0 / 0 | 6 | 0 | 6 | 0 |
| `inversions` | 11.0 | 1.05 | 76.2 | 1.18 | 53.5 | 1.04 | 4416 | 10002 | 7 / 0 / 0 | 10002 | 4999 | 10001 | 0 |
| `list_pipeline` | 6.2 | 0.98 | 34.2 | 1.00 | 30.3 | 0.97 | 4168 | 3 | 8 / 0 / 0 | 3 | 0 | 3 | 0 |
| `nat_loop` | 4.6 | 0.86 | 20.2 | 0.87 | 22.3 | 0.85 | 4164 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `pairs` | 3.0 | 0.26 | 43.7 | 0.12 | 13.4 | 0.24 | 2556 | 3 | 6 / 0 / 0 | 3 | 0 | 3 | 0 |
| `palindromes` | 12.5 | 0.69 | 350.0 | 0.63 | 59.5 | 0.70 | 4136 | 2 | 2888893 / 0 / 0 | 2 | 0 | 2 | 0 |
| `points` | 1.9 | 0.18 | 43.5 | 0.12 | 8.7 | 0.17 | 4404 | 3 | 6 / 0 / 0 | 3 | 0 | 3 | 0 |
| `rbset` | 46.4 | 1.11 | 381.1 | 1.27 | 217.9 | 1.09 | 13596 | 200002 | 6 / 6283039 / 0 | 200002 | 0 | 200002 | 0 |
| `records` | 0.6 | 1.00 | 18.1 | 1.08 | 3.1 | 0.93 | 4140 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `scopes` | 19.5 | 1.55 | 520.8 | 1.54 | 92.6 | 1.52 | 4160 | 1200015 | 17 / 0 / 0 | 1200015 | 6400000 | 6800013 | 0 |
| `scratch_tree` | 7.8 | 0.40 | 133.2 | 0.30 | 37.8 | 0.40 | 4116 | 3 | 7 / 0 / 0 | 3 | 0 | 3 | 0 |
| `shared_map` | 8.5 | 0.39 | 88.7 | 0.12 | 41.4 | 0.40 | 4648 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `stream` | 6.0 | 0.95 | 39.2 | 1.03 | 29.6 | 0.95 | 4112 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `stream_names` | 9.4 | 0.75 | 291.7 | 1.11 | 44.3 | 0.73 | 2524 | 22503 | 30460 / 0 / 0 | 22503 | 0 | 21503 | 0 |
| `stream_search` | 6.0 | 0.95 | 39.2 | 1.03 | 29.6 | 0.95 | 4120 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `strings` | 17.5 | 0.69 | 437.2 | 0.65 | 84.5 | 0.69 | 2560 | 2000002 | 5888895 / 0 / 0 | 2000002 | 0 | 2000002 | 0 |
| `temps` | 6.2 | 366.30 | 158.2 | 813.53 | 30.0 | 117.52 | 4172 | 2 | 20 / 0 / 0 | 2 | 0 | 2 | 0 |
| `tree_twice` | 21.8 | 0.51 | 185.3 | 0.24 | 60.6 | 0.37 | 82244 | 4 | 20 / 0 / 0 | 4 | 0 | 4 | 0 |
