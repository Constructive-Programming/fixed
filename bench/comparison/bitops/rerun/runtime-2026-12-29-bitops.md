# Runtime baseline, 2026-12-29, bitops

The runtime benchmarks of `bench/runtime` in each build mode, and the same algorithms in C.

- Commit: `f234e5de` (with local changes)
- Machine: Linux 6.18.68-gentoo-x86_64 x86_64, AMD Ryzen Threadripper PRO 3955WX 16-Cores
- Toolchain: clang version 23.1.6, `clang -O2` for the Fixed programs and for the C ones (`bench/runtime/c`)
- Input: each program reads its sizes (`<program>.input`, one number a line) or its generated data from standard input, shown in the Input column.
- Wall time: best of 5 runs of the plain build (`fixed ship`, no counters), measured from `main` start to end (no process start-up; reading the input is included). The C programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of 5 runs, by `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test failed (the cell is dropped, a fresh one allocated).

## C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `acc_loop` | 2000000 | 2235197 | 8.1 | 2724 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 42.4 | 34304 | 427.3 | 136.5 |
| `closures` | 200000 16 | 464893 | 8.5 | 2800 | 68.2 | 34.6 |
| `fail_chain` | 20 100000 | 49999629147 | 3.6 | 2540 | 22.8 | 14.8 |
| `fresh_map` | 10000 200 | 150774781 | 7.9 | 2548 | 33.2 | 32.3 |
| `generic_chain` | 10000 200 | 100301056 | 9.1 | 2704 | 66.2 | 37.2 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 8.8 | 2944 | 43.2 | 34.7 |
| `inversions` | 5000 | 6226101 | 12.5 | 2548 | 64.5 | 51.2 |
| `list_pipeline` | 10000 200 | 99998838 | 7.6 | 2552 | 34.2 | 31.4 |
| `nat_loop` | 10000 200 | 100385555 | 6.5 | 2796 | 23.2 | 26.4 |
| `pairs` | 5000 200 | 139698 | 23.4 | 2688 | 368.9 | 93.2 |
| `points` | 5000 200 | 491485 | 19.9 | 2576 | 358.8 | 79.2 |
| `rbset` | 200000 | 200000 | 82.6 | 10920 | 299.5 | 324.2 |
| `records` | 10000 100 | 2871480.000000211 | 1.1 | 2544 | 16.7 | 4.6 |
| `scratch_tree` | 6 20000 | 2660000 | 34.3 | 2928 | 445.1 | 136.6 |
| `shared_map` | 10000 200 | 150774781 | 42.9 | 2792 | 730.5 | 159.6 |
| `strings` | 1000000 | 23892 | 54.2 | 2808 | 676.3 | 208.2 |
| `temps` | 2000000 | 6000005000000 | 1.3 | 2640 | 21.2 | 5.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 76.0 | 64380 | 777.9 | 234.0 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 7.6 | 0.95 | 34.2 | 1.00 | 30.6 | 0.95 | 2716 | 2 | 0 / 0 / 0 | 2 | 0 | 2 | 0 |
| `bintrees` | 19.5 | 0.46 | 109.3 | 0.25 | 50.2 | 0.37 | 34444 | 5 | 0 / 0 / 0 | 5 | 0 | 5 | 0 |
| `closures` | 9.1 | 1.06 | 69.8 | 1.02 | 36.5 | 1.05 | 2584 | 51 | 0 / 0 / 0 | 51 | 0 | 35 | 0 |
| `fail_chain` | 4.1 | 1.14 | 35.8 | 1.57 | 16.5 | 1.11 | 2940 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `fresh_map` | 8.3 | 1.05 | 40.3 | 1.21 | 33.4 | 1.03 | 2724 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_chain` | 8.3 | 0.92 | 60.2 | 0.91 | 33.5 | 0.90 | 2788 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_sum` | 10.3 | 1.17 | 46.9 | 1.09 | 41.4 | 1.19 | 2680 | 9 | 0 / 0 / 0 | 9 | 0 | 9 | 0 |
| `inversions` | 16.2 | 1.29 | 76.1 | 1.18 | 65.9 | 1.29 | 2796 | 10002 | 0 / 0 / 0 | 10002 | 4999 | 10001 | 0 |
| `list_pipeline` | 8.3 | 1.08 | 36.2 | 1.06 | 33.7 | 1.07 | 2548 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `nat_loop` | 8.3 | 1.29 | 32.2 | 1.39 | 33.5 | 1.26 | 2840 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `pairs` | 4.4 | 0.19 | 49.7 | 0.13 | 16.8 | 0.18 | 2936 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `points` | 3.2 | 0.16 | 43.4 | 0.12 | 11.6 | 0.15 | 2716 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `rbset` | 116.5 | 1.41 | 554.0 | 1.85 | 421.7 | 1.30 | 10948 | 2697985 | 199999 / 6083040 / 0 | 2697985 | 0 | 2697985 | 0 |
| `records` | 1.1 | 0.99 | 18.1 | 1.08 | 4.1 | 0.89 | 2808 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `scratch_tree` | 12.2 | 0.35 | 133.3 | 0.30 | 48.4 | 0.35 | 2812 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `shared_map` | 12.2 | 0.28 | 90.7 | 0.12 | 44.9 | 0.28 | 2684 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `strings` | 67.9 | 1.25 | 760.5 | 1.12 | 271.6 | 1.30 | 2848 | 2000002 | 0 / 0 / 0 | 2000002 | 0 | 2000002 | 0 |
| `temps` | 2.5 | 1.91 | 38.2 | 1.80 | 9.5 | 1.71 | 2720 | 2 | 0 / 0 / 0 | 2 | 0 | 2 | 0 |
| `tree_twice` | 34.9 | 0.46 | 171.2 | 0.22 | 75.0 | 0.32 | 79884 | 5 | 0 / 0 / 0 | 5 | 0 | 5 | 0 |
