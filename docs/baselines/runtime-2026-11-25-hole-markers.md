# Runtime baseline, 2026-11-25, hole-markers

The runtime benchmarks of `bench/runtime` in the default mode, and the same algorithms in C, after the hole marker is left out where the builder cannot abort (spec/memory_management.md §7.1), against docs/baselines/runtime-2026-11-25-holes.md.

- Commit: `45435dd`
- Machine: Linux 7.2.15-gentoo-x86_64 x86_64, AMD RYZEN AI MAX+ 395 w/ Radeon 8060S
- Toolchain: clang version 23.1.6, `clang -O2` for the Fixed programs and for the C ones (`bench/runtime/c`)
- Input: each program reads its sizes from standard input (`<program>.input`, one number a line), shown in the Input column.
- Wall time: best of 5 runs of the plain build (`fixed ship`, no counters), measured from `main` start to end (no process start-up; reading the input is included and costs microseconds). The C programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of 5 runs, by `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test failed (the cell is dropped, a fresh one allocated).

## C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `acc_loop` | 2000000 | 2235197 | 6.3 | 2508 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 23.0 | 34420 | 425.2 | 93.2 |
| `closures` | 200000 16 | 464893 | 6.1 | 2508 | 68.2 | 29.6 |
| `fail_chain` | 20 100000 | 49999629147 | 2.4 | 2552 | 22.8 | 12.0 |
| `fresh_map` | 10000 200 | 150774781 | 6.4 | 2472 | 33.2 | 32.3 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 6.7 | 2512 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 10.5 | 2520 | 64.5 | 51.4 |
| `list_pipeline` | 10000 200 | 99998838 | 6.4 | 2452 | 34.2 | 31.2 |
| `nat_loop` | 10000 200 | 100385555 | 5.2 | 2520 | 23.2 | 26.2 |
| `pairs` | 5000 200 | 139698 | 11.8 | 2528 | 367.9 | 56.0 |
| `points` | 5000 200 | 491485 | 10.5 | 2512 | 357.8 | 50.6 |
| `rbset` | 200000 | 200000 | 42.4 | 11104 | 299.1 | 203.2 |
| `records` | 10000 100 | 2871480.000000211 | 0.6 | 2464 | 16.8 | 3.4 |
| `scratch_tree` | 6 20000 | 2660000 | 18.9 | 2472 | 442.9 | 93.7 |
| `shared_map` | 10000 200 | 150774781 | 20.9 | 2508 | 728.4 | 101.2 |
| `strings` | 1000000 | 23892 | 25.3 | 2508 | 669.3 | 122.8 |
| `temps` | 2000000 | 6000005000000 | 0.9 | 2520 | 21.2 | 4.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 41.3 | 64408 | 773.9 | 163.2 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.2 | 0.99 | 44.2 | 1.29 | 30.3 | 0.94 | 2508 | 4 | 2000000 / 0 / 0 | 4 | 0 | 6 | 0 |
| `bintrees` | 15.7 | 0.68 | 203.1 | 0.48 | 54.5 | 0.58 | 34636 | 1048581 | 0 / 0 / 0 | 1048581 | 2097150 | 4194314 | 0 |
| `closures` | 7.4 | 1.23 | 145.0 | 2.13 | 35.6 | 1.21 | 2508 | 54 | 0 / 0 / 0 | 54 | 3200016 | 3400076 | 0 |
| `fail_chain` | 1.9 | 0.79 | 23.8 | 1.04 | 9.3 | 0.78 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `fresh_map` | 6.4 | 1.00 | 40.3 | 1.21 | 32.3 | 1.00 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `generic_sum` | 6.9 | 1.04 | 47.8 | 1.11 | 33.2 | 0.99 | 2508 | 20413 | 0 / 0 / 0 | 20413 | 0 | 20821 | 0 |
| `inversions` | 14.2 | 1.35 | 264.2 | 4.10 | 64.2 | 1.25 | 2508 | 15004 | 0 / 0 / 0 | 15004 | 12517500 | 12532510 | 0 |
| `list_pipeline` | 6.4 | 1.01 | 36.2 | 1.06 | 32.3 | 1.03 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `nat_loop` | 6.8 | 1.30 | 32.2 | 1.39 | 33.3 | 1.27 | 2556 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `pairs` | 4.5 | 0.38 | 132.0 | 0.36 | 21.7 | 0.39 | 2520 | 1005006 | 0 / 0 / 1000000 | 1005006 | 3000400 | 5006211 | 0 |
| `points` | 3.4 | 0.33 | 109.7 | 0.31 | 17.5 | 0.34 | 2508 | 1005006 | 0 / 0 / 1000000 | 1005006 | 2000200 | 3005811 | 0 |
| `rbset` | 69.9 | 1.65 | 865.7 | 2.89 | 332.8 | 1.64 | 11092 | 2697986 | 199999 / 6083040 / 0 | 2697986 | 17473116 | 20571105 | 0 |
| `records` | 0.6 | 0.93 | 18.1 | 1.08 | 3.1 | 0.92 | 2452 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `scratch_tree` | 10.1 | 0.54 | 219.7 | 0.50 | 51.4 | 0.55 | 2512 | 1260005 | 0 / 0 / 0 | 1260005 | 2520000 | 5140009 | 0 |
| `shared_map` | 9.0 | 0.43 | 225.5 | 0.31 | 45.1 | 0.45 | 2508 | 2010006 | 0 / 0 / 2000000 | 2010006 | 4010201 | 6020813 | 0 |
| `strings` | 35.3 | 1.39 | 864.3 | 1.29 | 175.5 | 1.43 | 2508 | 2000004 | 1000000 / 0 / 0 | 2000004 | 3976108 | 6976115 | 0 |
| `temps` | 1.0 | 1.15 | 38.2 | 1.80 | 5.5 | 1.20 | 2508 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 0 |
| `tree_twice` | 32.1 | 0.77 | 386.3 | 0.50 | 116.3 | 0.71 | 79776 | 2000006 | 0 / 0 / 1000000 | 2000006 | 6000001 | 10000017 | 0 |

## Against the holes baseline

The counters (allocations, reuses, `dup`s, `drop`s) are those of the holes baseline, except for
`records` and `temps`, which the scalar replacement changed in between
(`runtime-2026-11-25-scalar.md`). Every builder with holes in these programs is proved unable to
abort (`Aborts.total`) and writes no marker; `fail_chain`, the one program that aborts, builds no
hole. Instructions, default mode, the least of 3 runs of the counter `run.sh` takes as `PC`, before
(`b77049b`, the commit before the change) and after (`45435dd`):

| Program | Before (M) | After (M) | Change |
|---|---:|---:|---:|
| `shared_map` | 229.55 | 225.53 | −1.75% |
| `scratch_tree` | 222.22 | 219.70 | −1.13% |
| `bintrees` | 205.24 | 203.14 | −1.02% |
| `tree_twice` | 390.31 | 386.31 | −1.02% |
| `points` | 110.75 | 109.75 | −0.91% |
| `pairs` | 133.04 | 132.04 | −0.76% |
| `generic_sum` | 47.87 | 47.84 | −0.06% |
| `inversions` | 264.18 | 264.18 | −0.002% |

The other ten programs are unchanged: the same binary (`acc_loop`, `fresh_map`, `list_pipeline`
compared byte for byte) or within the spread of repeated runs of one binary (±60 instructions).
Cycles were measured under load and are not compared.
