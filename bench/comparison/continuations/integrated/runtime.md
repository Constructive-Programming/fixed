# Runtime baseline, 2026-12-29, combined

Combined recursive inlining and continuations, default native mode.

- Commit: `14a3e80f` (with local changes)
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
| `acc_loop` | 2000000 | 2235197 | 8.0 | 2840 | 34.2 | 32.4 |
| `bintrees` | 20 | 2097151 20 | 43.5 | 34888 | 427.3 | 137.6 |
| `closures` | 200000 16 | 464893 | 8.5 | 2740 | 68.2 | 34.6 |
| `fail_chain` | 20 100000 | 49999629147 | 3.6 | 2792 | 22.8 | 14.8 |
| `fresh_map` | 10000 200 | 150774781 | 8.0 | 2700 | 33.2 | 32.4 |
| `generic_chain` | 10000 200 | 100301056 | 9.2 | 2728 | 66.2 | 37.1 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 9.0 | 2688 | 43.2 | 34.5 |
| `inversions` | 5000 | 6226101 | 13.0 | 2596 | 64.5 | 51.1 |
| `list_pipeline` | 10000 200 | 99998838 | 7.9 | 2712 | 34.2 | 31.4 |
| `nat_loop` | 10000 200 | 100385555 | 6.5 | 2844 | 23.2 | 26.5 |
| `pairs` | 5000 200 | 139698 | 23.4 | 2728 | 368.9 | 92.9 |
| `points` | 5000 200 | 491485 | 20.4 | 2748 | 358.8 | 79.4 |
| `rbset` | 200000 | 200000 | 102.2 | 11432 | 299.5 | 378.6 |
| `records` | 10000 100 | 2871480.000000211 | 1.1 | 2844 | 16.7 | 4.7 |
| `scratch_tree` | 6 20000 | 2660000 | 36.5 | 2792 | 445.1 | 138.0 |
| `shared_map` | 10000 200 | 150774781 | 39.9 | 2792 | 730.5 | 158.5 |
| `strings` | 1000000 | 23892 | 53.7 | 2536 | 676.3 | 213.2 |
| `temps` | 2000000 | 6000005000000 | 1.3 | 2844 | 21.2 | 5.5 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 77.5 | 64576 | 777.9 | 234.6 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 8.2 | 1.02 | 34.2 | 1.00 | 30.4 | 0.94 | 2840 | 2 | 0 / 0 / 0 | 2 | 0 | 2 | 0 |
| `bintrees` | 20.6 | 0.47 | 109.3 | 0.25 | 50.2 | 0.36 | 34872 | 5 | 0 / 0 / 0 | 5 | 0 | 5 | 0 |
| `closures` | 9.3 | 1.09 | 69.8 | 1.02 | 36.4 | 1.05 | 2868 | 51 | 0 / 0 / 0 | 51 | 0 | 35 | 0 |
| `fail_chain` | 4.1 | 1.15 | 35.8 | 1.57 | 16.5 | 1.12 | 2836 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `fresh_map` | 8.3 | 1.04 | 40.2 | 1.21 | 33.5 | 1.03 | 2840 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_chain` | 8.4 | 0.92 | 60.2 | 0.91 | 33.7 | 0.91 | 2708 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_sum` | 10.8 | 1.20 | 46.9 | 1.09 | 41.4 | 1.20 | 2840 | 9 | 0 / 0 / 0 | 9 | 0 | 9 | 0 |
| `inversions` | 16.4 | 1.26 | 76.0 | 1.18 | 66.0 | 1.29 | 2796 | 10002 | 0 / 0 / 0 | 10002 | 4999 | 10001 | 0 |
| `list_pipeline` | 8.4 | 1.06 | 36.2 | 1.06 | 33.7 | 1.07 | 2580 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `nat_loop` | 8.3 | 1.27 | 32.2 | 1.39 | 33.4 | 1.26 | 2836 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `pairs` | 4.3 | 0.18 | 49.7 | 0.13 | 16.9 | 0.18 | 2672 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `points` | 3.0 | 0.15 | 43.4 | 0.12 | 11.6 | 0.14 | 2760 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `rbset` | 107.1 | 1.05 | 554.0 | 1.85 | 418.1 | 1.10 | 11496 | 2697985 | 199999 / 6083040 / 0 | 2697985 | 0 | 2697985 | 0 |
| `records` | 1.1 | 0.94 | 18.1 | 1.08 | 4.2 | 0.88 | 2840 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `scratch_tree` | 12.1 | 0.33 | 133.3 | 0.30 | 48.3 | 0.35 | 2840 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `shared_map` | 11.4 | 0.28 | 90.7 | 0.12 | 44.9 | 0.28 | 2768 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `strings` | 71.7 | 1.33 | 760.5 | 1.12 | 279.0 | 1.31 | 2544 | 2000002 | 0 / 0 / 0 | 2000002 | 0 | 2000002 | 0 |
| `temps` | 2.4 | 1.87 | 38.2 | 1.80 | 9.7 | 1.77 | 2788 | 2 | 0 / 0 / 0 | 2 | 0 | 2 | 0 |
| `tree_twice` | 34.7 | 0.45 | 171.2 | 0.22 | 75.8 | 0.32 | 80184 | 5 | 0 / 0 / 0 | 5 | 0 | 5 | 0 |
