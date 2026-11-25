# Runtime baseline, 2026-11-25, holes

The runtime benchmarks after holes (F6, decision 15): lists built in order, trees node first (spec/memory_management.md §7.1), against docs/baselines/runtime-2026-11-23-round3.md. Load average about 14 on 32 cores during the run: instructions and counts are exact, cycles and wall time carry some noise.

- Commit: `6348f9c`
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
| `acc_loop` | 2000000 | 2235197 | 6.5 | 2460 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 24.4 | 34668 | 425.2 | 93.6 |
| `closures` | 200000 16 | 464893 | 6.2 | 2508 | 68.2 | 29.6 |
| `fail_chain` | 20 100000 | 49999629147 | 2.5 | 2520 | 22.8 | 12.0 |
| `fresh_map` | 10000 200 | 150774781 | 6.8 | 2508 | 33.2 | 32.3 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 7.1 | 2508 | 43.2 | 33.7 |
| `inversions` | 5000 | 6226101 | 10.7 | 2508 | 64.5 | 51.4 |
| `list_pipeline` | 10000 200 | 99998838 | 6.6 | 2464 | 34.2 | 31.3 |
| `nat_loop` | 10000 200 | 100385555 | 5.2 | 2508 | 23.2 | 26.3 |
| `pairs` | 5000 200 | 139698 | 11.9 | 2528 | 367.9 | 57.1 |
| `points` | 5000 200 | 491485 | 11.0 | 2508 | 357.8 | 50.2 |
| `rbset` | 200000 | 200000 | 42.8 | 10860 | 299.1 | 204.1 |
| `records` | 10000 100 | 2871480.000000211 | 0.7 | 2472 | 16.8 | 3.4 |
| `scratch_tree` | 6 20000 | 2660000 | 18.8 | 2508 | 442.9 | 93.7 |
| `shared_map` | 10000 200 | 150774781 | 22.1 | 2508 | 728.4 | 104.0 |
| `strings` | 1000000 | 23892 | 25.9 | 2508 | 669.3 | 122.7 |
| `temps` | 2000000 | 6000005000000 | 0.9 | 2512 | 21.2 | 4.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 44.6 | 64120 | 773.9 | 162.5 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.3 | 0.97 | 44.2 | 1.29 | 30.3 | 0.94 | 2472 | 4 | 2000000 / 0 / 0 | 4 | 0 | 6 | 0 |
| `bintrees` | 16.0 | 0.66 | 205.2 | 0.48 | 57.1 | 0.61 | 34676 | 1048581 | 0 / 0 / 0 | 1048581 | 2097150 | 4194314 | 0 |
| `closures` | 7.6 | 1.23 | 145.0 | 2.13 | 35.8 | 1.21 | 2532 | 54 | 0 / 0 / 0 | 54 | 3200016 | 3400076 | 0 |
| `fail_chain` | 1.9 | 0.77 | 23.8 | 1.04 | 9.2 | 0.77 | 2460 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `fresh_map` | 6.7 | 0.99 | 40.3 | 1.21 | 32.3 | 1.00 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `generic_sum` | 6.7 | 0.94 | 47.9 | 1.11 | 33.2 | 0.99 | 2520 | 20413 | 0 / 0 / 0 | 20413 | 0 | 20821 | 0 |
| `inversions` | 14.2 | 1.32 | 264.2 | 4.10 | 69.5 | 1.35 | 2508 | 15004 | 0 / 0 / 0 | 15004 | 12517500 | 12532510 | 0 |
| `list_pipeline` | 6.7 | 1.00 | 36.2 | 1.06 | 32.3 | 1.03 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `nat_loop` | 6.9 | 1.32 | 32.2 | 1.39 | 33.2 | 1.27 | 2472 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `pairs` | 4.8 | 0.41 | 133.0 | 0.36 | 23.9 | 0.42 | 2508 | 1005006 | 0 / 0 / 1000000 | 1005006 | 3000400 | 5006211 | 0 |
| `points` | 3.2 | 0.29 | 110.8 | 0.31 | 15.4 | 0.31 | 2444 | 1005006 | 0 / 0 / 1000000 | 1005006 | 2000200 | 3005811 | 0 |
| `rbset` | 75.9 | 1.77 | 865.7 | 2.89 | 353.7 | 1.73 | 11400 | 2697986 | 199999 / 6083040 / 0 | 2697986 | 17473116 | 20571105 | 0 |
| `records` | 2.5 | 3.70 | 73.3 | 4.37 | 12.4 | 3.64 | 2464 | 1000005 | 1000000 / 0 / 0 | 1000005 | 2000000 | 4000009 | 0 |
| `scratch_tree` | 11.1 | 0.59 | 222.2 | 0.50 | 51.9 | 0.55 | 2508 | 1260005 | 0 / 0 / 0 | 1260005 | 2520000 | 5140009 | 0 |
| `shared_map` | 9.6 | 0.44 | 229.5 | 0.31 | 46.0 | 0.44 | 2460 | 2010006 | 0 / 0 / 2000000 | 2010006 | 4010201 | 6020813 | 0 |
| `strings` | 38.4 | 1.49 | 864.3 | 1.29 | 175.9 | 1.43 | 2508 | 2000004 | 1000000 / 0 / 0 | 2000004 | 3976108 | 6976115 | 0 |
| `temps` | 2.1 | 2.35 | 78.2 | 3.69 | 10.7 | 2.33 | 2508 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 0 |
| `tree_twice` | 35.7 | 0.80 | 390.3 | 0.50 | 115.1 | 0.71 | 79700 | 2000006 | 0 / 0 / 1000000 | 2000006 | 6000001 | 10000017 | 0 |

## Mode `no-specialise`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.2 | 0.96 | 44.2 | 1.29 | 30.3 | 0.94 | 2528 | 4 | 0 / 2000000 / 0 | 4 | 0 | 6 | 1 |
| `bintrees` | 16.1 | 0.66 | 205.2 | 0.48 | 55.1 | 0.59 | 34720 | 1048581 | 0 / 0 / 0 | 1048581 | 2097150 | 4194314 | 1 |
| `closures` | 7.6 | 1.23 | 145.0 | 2.13 | 35.8 | 1.21 | 2520 | 54 | 0 / 0 / 0 | 54 | 3200016 | 3400076 | 3200034 |
| `fail_chain` | 1.9 | 0.75 | 23.8 | 1.04 | 9.3 | 0.78 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `fresh_map` | 6.5 | 0.95 | 40.3 | 1.21 | 32.3 | 1.00 | 2452 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `generic_sum` | 23.9 | 3.35 | 492.3 | 11.40 | 109.7 | 3.26 | 2464 | 40813 | 0 / 0 / 0 | 40813 | 16000801 | 16041624 | 12040002 |
| `inversions` | 14.7 | 1.37 | 264.3 | 4.10 | 69.4 | 1.35 | 2512 | 20004 | 0 / 0 / 0 | 20004 | 12517500 | 12537511 | 12522501 |
| `list_pipeline` | 6.5 | 0.98 | 36.2 | 1.06 | 32.3 | 1.03 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `nat_loop` | 6.7 | 1.28 | 32.2 | 1.39 | 33.2 | 1.27 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `pairs` | 7.9 | 0.67 | 226.2 | 0.61 | 37.0 | 0.65 | 2528 | 1872006 | 0 / 0 / 1000000 | 1872006 | 6005400 | 9021212 | 3867002 |
| `points` | 3.5 | 0.31 | 110.8 | 0.31 | 15.5 | 0.31 | 2508 | 1010006 | 0 / 0 / 1000000 | 1010006 | 2000200 | 3010812 | 2010002 |
| `rbset` | 78.6 | 1.84 | 842.4 | 2.82 | 362.2 | 1.77 | 11096 | 2697986 | 0 / 6283039 / 0 | 2697986 | 17473116 | 20571105 | 1 |
| `records` | 2.5 | 3.64 | 73.3 | 4.37 | 12.4 | 3.65 | 2508 | 1000005 | 0 / 1000000 / 0 | 1000005 | 2000000 | 4000009 | 2 |
| `scratch_tree` | 11.1 | 0.59 | 222.2 | 0.50 | 52.1 | 0.56 | 2472 | 1260005 | 0 / 0 / 0 | 1260005 | 2520000 | 5140009 | 2 |
| `shared_map` | 9.6 | 0.44 | 227.7 | 0.31 | 45.5 | 0.44 | 2520 | 2020006 | 0 / 0 / 2000000 | 2020006 | 4010201 | 6030814 | 4030002 |
| `strings` | 39.2 | 1.51 | 869.3 | 1.30 | 181.6 | 1.48 | 2508 | 2000004 | 0 / 1000000 / 0 | 2000004 | 3976108 | 6976115 | 1 |
| `temps` | 2.2 | 2.43 | 78.2 | 3.69 | 10.7 | 2.33 | 2508 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 1 |
| `tree_twice` | 34.2 | 0.77 | 390.3 | 0.50 | 116.1 | 0.71 | 79780 | 2000006 | 0 / 0 / 1000000 | 2000006 | 6000001 | 10000017 | 3000001 |

## Holes: memory behaviour before and after

Before: commit `38cc438`; after: `6348f9c`. The same binaries side by side, `perf stat`
(user space, hardware events of the AMD RYZEN AI MAX+ 395: `cache-misses` are misses of the
last level, `L1-dcache-load-misses` of the first) and `valgrind --tool=cachegrind --cache-sim=yes`
(its simulated D1 and LL, no prefetcher). Millions; the least of 3 runs for `perf`, under the same
load as the tables above.

| Program | Instructions | Cycles | LLC misses (perf) | L1 load misses (perf) | D1 misses (cachegrind) | LL misses (cachegrind) |
|---|---:|---:|---:|---:|---:|---:|
| `bintrees` | 192.7 → 205.2 | 257.9 → 58.4 | 0.83 → 0.07 | 1.59 → 1.59 | 1.58 → 1.58 | 0.53 → 0.53 |
| `bintrees` in C | 440.1 | 93.3 | 0.02 | 1.97 | 2.11 | 0.53 |
| `tree_twice` | 387.3 → 390.3 | 235.5 → 118.2 | 0.84 → 0.32 | 3.16 → 3.16 | 3.14 → 3.14 | 1.47 → 1.47 |
| `tree_twice` in C | 770.7 | 162.7 | 0.05 | 3.68 | 3.52 | 1.01 |
| `scratch_tree` | 210.7 → 222.2 | 50.9 → 52.4 | 0.01 → 0.00 | 0.00 → 0.00 | 0.00 → 0.00 | 0.00 → 0.00 |
| `rbset` | 865.7 → 865.7 | 413.9 → 376.5 | 3.15 → 3.18 | 7.77 → 7.79 | 6.19 → 6.19 | 0.15 → 0.15 |
| `shared_map` | 289.9 → 229.6 | 56.6 → 45.3 | 0.01 → 0.01 | 3.74 → 2.96 | 3.72 → 2.94 | 0.01 → 0.01 |
| `strings` | 864.3 → 864.3 | 177.8 → 179.8 | 0.01 → 0.01 | 0.00 → 0.00 | 0.00 → 0.00 | 0.00 → 0.00 |

- **Where the misses were.** Before, `perf record -e cache-misses` put 83% of `bintrees`' misses in
  its two folds and 15% in `free_cell`; the build itself had almost none. In `tree_twice`, 50% were
  in `map`, which reads the tree `unfold` built, and 35% in the two folds. The C version's misses
  are in its traversals too, but there are about 40 times fewer of them (0.02 M against 0.83 M).
- **Why.** A tree was built children first, so a node lay after its subtrees: a fold, which reads a
  node and then its left subtree, stepped back to lower addresses. Node first, a node lies before
  its subtrees, so the fold reads in address order. Cachegrind, which models no prefetcher, counts
  the same misses before and after (the same lines are touched, in another order), while the
  hardware's last-level misses fall twelvefold: consistent with a prefetcher now following the
  reads, which these counters do not show directly. After, `perf record` puts 35% of `bintrees`'
  remaining misses in `free_cell`, which frees in its own order. `tree_twice` keeps most of its
  misses (0.32 M against C's 0.05 M), in `map` (61% after), which reads one tree and builds another.
- **Instructions.** Node first costs `bintrees` and `scratch_tree` 6.5% and 5.5% more instructions:
  two stores per node for its holes (one `movups` of zeros) and the node held in a callee-saved
  register across the two recursive calls. Cycles fall where the tree is large (`bintrees`, 2^20
  nodes, and `tree_twice`); `scratch_tree`'s trees (63 nodes) stay in cache, so its cycles are
  flat (+1% to +3%, within the noise of this load). Lists lose their reversal: `shared_map`,
  `points` and `pairs` run 20% to 23% fewer instructions, and `shared_map` 21% fewer L1 misses.
  The reuses without a test of the tables before were those of the reversals: they are gone, with
  the `dup` per cell the reversal made.
- **Noise.** `rbset` and `strings` run the same instructions before and after, and their IR
  differs only in the names of variables. Runs of one `rbset` binary at this load range from 349 M
  to 576 M cycles, so its +4% against `runtime-2026-11-23-round3.md` is most likely noise. No
  program allocates more or fewer cells.
