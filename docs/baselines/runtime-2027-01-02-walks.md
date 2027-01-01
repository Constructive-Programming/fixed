# Runtime baseline, 2027-01-02, walks

The runtime benchmarks of `bench/runtime` after recursive inlining through a partner, and the same algorithms in C.

- Commit: `01569c92`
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
| `acc_loop` | 2000000 | 2235197 | 6.6 | 2572 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 23.3 | 34700 | 425.2 | 93.6 |
| `closures` | 200000 16 | 464893 | 6.0 | 2556 | 68.2 | 29.6 |
| `fail_chain` | 20 100000 | 49999629147 | 2.4 | 2508 | 22.8 | 12.0 |
| `fields` | 100000 | 142855 | 8.9 | 2520 | 235.2 | 43.1 |
| `folders` | 8 200 | 6620400 | 23.5 | 2952 | 474.1 | 112.8 |
| `fresh_map` | 10000 200 | 150774781 | 6.5 | 2500 | 33.2 | 32.3 |
| `generic_chain` | 10000 200 | 100301056 | 7.3 | 2568 | 66.2 | 36.6 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 6.8 | 2520 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 10.3 | 2508 | 64.5 | 51.3 |
| `list_pipeline` | 10000 200 | 99998838 | 6.3 | 2520 | 34.2 | 31.3 |
| `nat_loop` | 10000 200 | 100385555 | 5.3 | 2560 | 23.2 | 26.3 |
| `pairs` | 5000 200 | 139698 | 11.7 | 2568 | 367.9 | 56.4 |
| `points` | 5000 200 | 491485 | 10.3 | 2568 | 357.8 | 49.8 |
| `rbset` | 200000 | 200000 | 42.3 | 11408 | 299.1 | 200.2 |
| `records` | 10000 100 | 2871480.000000211 | 0.6 | 2512 | 16.8 | 3.4 |
| `scopes` | 200000 | 15999959999800000 | 12.6 | 2520 | 337.8 | 60.7 |
| `scratch_tree` | 6 20000 | 2660000 | 19.3 | 2556 | 442.9 | 93.3 |
| `shared_map` | 10000 200 | 150774781 | 21.7 | 2556 | 728.4 | 102.6 |
| `stream` | 10000 200 | 101147334 | 6.3 | 2560 | 38.2 | 31.3 |
| `stream_names` | 1000 3000 | 1499 | 12.5 | 2556 | 263.6 | 60.5 |
| `stream_search` | 10000 200 | 101147334 | 6.3 | 2520 | 38.2 | 31.3 |
| `strings` | 1000000 | 23892 | 26.1 | 2560 | 669.3 | 126.4 |
| `temps` | 2000000 | 6000005000000 | 0.9 | 2520 | 21.2 | 4.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 42.0 | 64408 | 773.9 | 165.1 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.1 | 0.93 | 34.2 | 1.00 | 30.3 | 0.94 | 4132 | 2 | 7 / 0 / 0 | 2 | 0 | 2 | 0 |
| `bintrees` | 7.9 | 0.34 | 109.3 | 0.26 | 31.1 | 0.33 | 36964 | 4 | 9 / 0 / 0 | 4 | 0 | 4 | 0 |
| `closures` | 5.9 | 0.98 | 68.2 | 1.00 | 29.1 | 0.98 | 2556 | 51 | 6 / 0 / 0 | 51 | 0 | 35 | 0 |
| `fail_chain` | 2.2 | 0.93 | 28.0 | 1.23 | 10.6 | 0.89 | 2556 | 3 | 11 / 0 / 0 | 3 | 0 | 3 | 0 |
| `fields` | 10.1 | 1.13 | 271.7 | 1.15 | 48.5 | 1.12 | 4128 | 1900002 | 588901 / 0 / 0 | 1900002 | 0 | 1328577 | 0 |
| `folders` | 15.8 | 0.67 | 322.5 | 0.68 | 75.9 | 0.67 | 4888 | 33404 | 3487 / 0 / 0 | 33404 | 0 | 33404 | 0 |
| `fresh_map` | 6.1 | 0.95 | 38.3 | 1.15 | 30.3 | 0.94 | 4156 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_chain` | 6.3 | 0.85 | 54.2 | 0.82 | 31.0 | 0.84 | 4156 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_sum` | 6.8 | 0.99 | 47.0 | 1.09 | 32.9 | 0.98 | 4624 | 6 | 13 / 0 / 0 | 6 | 0 | 6 | 0 |
| `inversions` | 11.1 | 1.08 | 76.2 | 1.18 | 53.7 | 1.05 | 4432 | 10002 | 7 / 0 / 0 | 10002 | 4999 | 10001 | 0 |
| `list_pipeline` | 6.2 | 0.98 | 34.2 | 1.00 | 30.3 | 0.97 | 4164 | 3 | 8 / 0 / 0 | 3 | 0 | 3 | 0 |
| `nat_loop` | 4.5 | 0.86 | 20.2 | 0.87 | 22.3 | 0.85 | 4120 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `pairs` | 2.7 | 0.23 | 43.7 | 0.12 | 12.9 | 0.23 | 4384 | 3 | 6 / 0 / 0 | 3 | 0 | 3 | 0 |
| `points` | 1.8 | 0.18 | 43.5 | 0.12 | 8.7 | 0.17 | 4368 | 3 | 6 / 0 / 0 | 3 | 0 | 3 | 0 |
| `rbset` | 45.7 | 1.08 | 381.1 | 1.27 | 215.7 | 1.08 | 13616 | 200002 | 6 / 6283039 / 0 | 200002 | 0 | 200002 | 0 |
| `records` | 0.7 | 1.00 | 18.1 | 1.08 | 3.1 | 0.93 | 4160 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `scopes` | 19.5 | 1.54 | 520.8 | 1.54 | 94.0 | 1.55 | 4140 | 1200015 | 17 / 0 / 0 | 1200015 | 6400000 | 6800013 | 0 |
| `scratch_tree` | 7.8 | 0.40 | 133.2 | 0.30 | 37.7 | 0.40 | 4148 | 3 | 7 / 0 / 0 | 3 | 0 | 3 | 0 |
| `shared_map` | 8.5 | 0.39 | 88.7 | 0.12 | 41.5 | 0.40 | 4680 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `stream` | 6.1 | 0.97 | 40.2 | 1.05 | 30.3 | 0.97 | 4144 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `stream_names` | 10.7 | 0.86 | 297.8 | 1.13 | 51.8 | 0.86 | 4160 | 22503 | 30460 / 0 / 0 | 22503 | 10998 | 32501 | 0 |
| `stream_search` | 6.1 | 0.97 | 40.2 | 1.05 | 30.3 | 0.97 | 4156 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `strings` | 17.5 | 0.67 | 437.2 | 0.65 | 84.4 | 0.67 | 4164 | 2000002 | 5888895 / 0 / 0 | 2000002 | 0 | 2000002 | 0 |
| `temps` | 1.2 | 1.30 | 38.2 | 1.80 | 5.6 | 1.22 | 4164 | 2 | 13 / 0 / 0 | 2 | 0 | 2 | 0 |
| `tree_twice` | 16.9 | 0.40 | 185.2 | 0.24 | 50.4 | 0.31 | 84124 | 4 | 20 / 0 / 0 | 4 | 0 | 4 | 0 |
