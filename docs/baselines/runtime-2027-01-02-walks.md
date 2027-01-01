# Runtime baseline, 2027-01-02, walks

The runtime benchmarks of `bench/runtime` after recursive inlining through a partner, and the same algorithms in C.

- Commit: `7eaab9cd`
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
| `acc_loop` | 2000000 | 2235197 | 6.6 | 2512 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 23.9 | 34716 | 425.2 | 95.5 |
| `closures` | 200000 16 | 464893 | 6.1 | 2520 | 68.2 | 29.6 |
| `fail_chain` | 20 100000 | 49999629147 | 2.4 | 2556 | 22.8 | 12.0 |
| `fresh_map` | 10000 200 | 150774781 | 6.5 | 2500 | 33.2 | 32.3 |
| `generic_chain` | 10000 200 | 100301056 | 7.4 | 2556 | 66.2 | 36.6 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 6.9 | 2520 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 10.6 | 2556 | 64.5 | 51.5 |
| `list_pipeline` | 10000 200 | 99998838 | 6.3 | 2560 | 34.2 | 31.3 |
| `nat_loop` | 10000 200 | 100385555 | 5.3 | 2520 | 23.2 | 26.2 |
| `pairs` | 5000 200 | 139698 | 11.5 | 2568 | 367.9 | 55.5 |
| `points` | 5000 200 | 491485 | 10.7 | 2492 | 357.8 | 50.0 |
| `rbset` | 200000 | 200000 | 42.9 | 11400 | 299.1 | 202.3 |
| `records` | 10000 100 | 2871480.000000211 | 0.7 | 2604 | 16.8 | 3.4 |
| `scratch_tree` | 6 20000 | 2660000 | 19.3 | 2556 | 442.9 | 92.9 |
| `shared_map` | 10000 200 | 150774781 | 22.1 | 2556 | 728.4 | 102.9 |
| `stream` | 10000 200 | 101147334 | 6.4 | 2520 | 38.2 | 31.3 |
| `stream_search` | 10000 200 | 101147334 | 6.3 | 2512 | 38.2 | 31.3 |
| `strings` | 1000000 | 23892 | 26.0 | 2556 | 669.3 | 124.3 |
| `temps` | 2000000 | 6000005000000 | 0.9 | 2576 | 21.2 | 4.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 42.1 | 64396 | 773.9 | 165.2 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.2 | 0.95 | 34.2 | 1.00 | 30.3 | 0.94 | 4152 | 2 | 7 / 0 / 0 | 2 | 0 | 2 | 0 |
| `bintrees` | 7.9 | 0.33 | 109.3 | 0.26 | 31.4 | 0.33 | 37008 | 4 | 9 / 0 / 0 | 4 | 0 | 4 | 0 |
| `closures` | 5.9 | 0.97 | 68.2 | 1.00 | 28.6 | 0.97 | 4148 | 51 | 6 / 0 / 0 | 51 | 0 | 35 | 0 |
| `fail_chain` | 2.2 | 0.92 | 28.0 | 1.23 | 9.8 | 0.82 | 4124 | 3 | 11 / 0 / 0 | 3 | 0 | 3 | 0 |
| `fresh_map` | 6.2 | 0.95 | 38.3 | 1.15 | 30.3 | 0.94 | 4112 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_chain` | 6.3 | 0.85 | 54.2 | 0.82 | 31.0 | 0.85 | 4144 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_sum` | 6.8 | 0.98 | 47.0 | 1.09 | 33.0 | 0.98 | 4632 | 6 | 13 / 0 / 0 | 6 | 0 | 6 | 0 |
| `inversions` | 11.1 | 1.05 | 76.2 | 1.18 | 53.8 | 1.04 | 4416 | 10002 | 7 / 0 / 0 | 10002 | 4999 | 10001 | 0 |
| `list_pipeline` | 6.2 | 0.98 | 34.2 | 1.00 | 30.3 | 0.97 | 4144 | 3 | 8 / 0 / 0 | 3 | 0 | 3 | 0 |
| `nat_loop` | 4.6 | 0.85 | 20.2 | 0.87 | 22.3 | 0.85 | 4168 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `pairs` | 2.7 | 0.23 | 43.7 | 0.12 | 13.0 | 0.23 | 4428 | 3 | 6 / 0 / 0 | 3 | 0 | 3 | 0 |
| `points` | 1.8 | 0.17 | 43.5 | 0.12 | 8.7 | 0.17 | 4376 | 3 | 6 / 0 / 0 | 3 | 0 | 3 | 0 |
| `rbset` | 48.4 | 1.13 | 381.1 | 1.27 | 227.5 | 1.12 | 13600 | 200002 | 6 / 6283039 / 0 | 200002 | 0 | 200002 | 0 |
| `records` | 0.7 | 1.00 | 18.1 | 1.08 | 3.1 | 0.92 | 4152 | 7 | 115 / 0 / 0 | 7 | 0 | 7 | 0 |
| `scratch_tree` | 7.8 | 0.40 | 133.2 | 0.30 | 37.6 | 0.41 | 4136 | 3 | 7 / 0 / 0 | 3 | 0 | 3 | 0 |
| `shared_map` | 8.5 | 0.39 | 88.7 | 0.12 | 41.4 | 0.40 | 4648 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `stream` | 6.2 | 0.97 | 40.2 | 1.05 | 30.3 | 0.97 | 4144 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `stream_search` | 6.2 | 0.98 | 40.2 | 1.05 | 30.3 | 0.97 | 4168 | 3 | 9 / 0 / 0 | 3 | 0 | 3 | 0 |
| `strings` | 18.0 | 0.69 | 437.2 | 0.65 | 84.3 | 0.68 | 2492 | 2000002 | 5888895 / 0 / 0 | 2000002 | 0 | 2000002 | 0 |
| `temps` | 1.2 | 1.30 | 38.2 | 1.80 | 5.5 | 1.20 | 2576 | 2 | 13 / 0 / 0 | 2 | 0 | 2 | 0 |
| `tree_twice` | 21.3 | 0.50 | 185.3 | 0.24 | 58.9 | 0.36 | 82312 | 4 | 20 / 0 / 0 | 4 | 0 | 4 | 0 |
