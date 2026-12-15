# Runtime baseline, 2026-12-15, round7

After the equality round and the fip work (the coordinator's queue, items 47, 48 and 52): fields move out of a cell a match takes apart, a branch borrows what lives after it, a static value takes no count operation, and the runtime no longer counts a dup or drop that reaches a static or frame cell. A first run of this round found two regressions against round6; both were corrected in `5caa42b` before these numbers were taken (see the notes at the end).

- Commit: `5caa42b` (the one local change is `bench/runtime/props.lock`, which the run itself regenerates)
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
| `acc_loop` | 2000000 | 2235197 | 6.3 | 2452 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 22.9 | 34684 | 425.2 | 93.5 |
| `closures` | 200000 16 | 464893 | 5.8 | 2508 | 68.2 | 29.5 |
| `fail_chain` | 20 100000 | 49999629147 | 2.3 | 2512 | 22.8 | 12.0 |
| `fresh_map` | 10000 200 | 150774781 | 6.3 | 2508 | 33.2 | 32.3 |
| `generic_chain` | 10000 200 | 100301056 | 7.1 | 2508 | 66.2 | 36.6 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 6.7 | 2520 | 43.2 | 33.7 |
| `inversions` | 5000 | 6226101 | 10.4 | 2464 | 64.5 | 51.7 |
| `list_pipeline` | 10000 200 | 99998838 | 6.1 | 2472 | 34.2 | 31.3 |
| `nat_loop` | 10000 200 | 100385555 | 5.1 | 2564 | 23.2 | 26.2 |
| `pairs` | 5000 200 | 139698 | 11.2 | 2568 | 367.9 | 56.4 |
| `points` | 5000 200 | 491485 | 10.2 | 2520 | 357.8 | 49.4 |
| `rbset` | 200000 | 200000 | 41.5 | 11120 | 299.1 | 204.3 |
| `records` | 10000 100 | 2871480.000000211 | 0.7 | 2508 | 16.8 | 3.4 |
| `scratch_tree` | 6 20000 | 2660000 | 19.1 | 2512 | 442.9 | 95.5 |
| `shared_map` | 10000 200 | 150774781 | 21.8 | 2528 | 728.4 | 100.0 |
| `strings` | 1000000 | 23892 | 25.1 | 2508 | 669.3 | 122.6 |
| `temps` | 2000000 | 6000005000000 | 0.9 | 2512 | 21.2 | 4.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 40.0 | 64336 | 773.9 | 163.8 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 5.9 | 0.94 | 44.2 | 1.29 | 30.3 | 0.94 | 2456 | 3 | 2000000 / 0 / 0 | 3 | 0 | 3 | 0 |
| `bintrees` | 13.1 | 0.57 | 153.3 | 0.36 | 45.3 | 0.48 | 34732 | 1048580 | 0 / 0 / 0 | 1048580 | 0 | 5 | 0 |
| `closures` | 7.1 | 1.23 | 145.0 | 2.13 | 35.6 | 1.21 | 2444 | 52 | 0 / 0 / 0 | 52 | 3200000 | 3200036 | 0 |
| `fail_chain` | 1.8 | 0.77 | 23.8 | 1.04 | 9.2 | 0.77 | 2232 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `fresh_map` | 6.3 | 1.00 | 40.3 | 1.21 | 32.3 | 1.00 | 2512 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_chain` | 6.4 | 0.90 | 60.2 | 0.91 | 32.9 | 0.90 | 2508 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `generic_sum` | 6.6 | 0.98 | 47.8 | 1.11 | 33.2 | 0.99 | 2472 | 20411 | 0 / 0 / 0 | 20411 | 0 | 20411 | 0 |
| `inversions` | 14.8 | 1.42 | 288.7 | 4.48 | 74.5 | 1.44 | 2528 | 15003 | 0 / 0 / 0 | 15003 | 12497500 | 12502503 | 0 |
| `list_pipeline` | 6.3 | 1.03 | 36.2 | 1.06 | 32.3 | 1.03 | 2452 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `nat_loop` | 6.5 | 1.27 | 32.2 | 1.39 | 33.5 | 1.27 | 2536 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `pairs` | 3.8 | 0.34 | 106.0 | 0.29 | 18.9 | 0.34 | 2520 | 1005004 | 0 / 0 / 1000000 | 1005004 | 2000000 | 2005004 | 0 |
| `points` | 2.6 | 0.25 | 82.7 | 0.23 | 13.1 | 0.26 | 2508 | 1005004 | 0 / 0 / 1000000 | 1005004 | 1000000 | 1005004 | 0 |
| `rbset` | 57.8 | 1.39 | 553.8 | 1.85 | 285.3 | 1.40 | 11392 | 2697985 | 199999 / 6083040 / 0 | 2697985 | 0 | 2697985 | 0 |
| `records` | 0.6 | 0.89 | 18.1 | 1.08 | 3.2 | 0.93 | 2472 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 0 |
| `scratch_tree` | 8.6 | 0.45 | 160.0 | 0.36 | 43.6 | 0.46 | 2512 | 1260003 | 0 / 0 / 0 | 1260003 | 0 | 3 | 0 |
| `shared_map` | 8.9 | 0.41 | 171.3 | 0.23 | 45.2 | 0.45 | 2508 | 2010004 | 0 / 0 / 2000000 | 2010004 | 2000001 | 2000005 | 0 |
| `strings` | 34.7 | 1.38 | 848.3 | 1.27 | 174.3 | 1.42 | 2508 | 2000003 | 1000000 / 0 / 0 | 2000003 | 2976107 | 4976110 | 0 |
| `temps` | 1.1 | 1.21 | 38.2 | 1.80 | 5.5 | 1.20 | 2472 | 2 | 0 / 0 / 0 | 2 | 0 | 2 | 0 |
| `tree_twice` | 27.8 | 0.69 | 292.3 | 0.38 | 87.7 | 0.54 | 80016 | 2000005 | 0 / 0 / 1000000 | 2000005 | 1000000 | 1000005 | 0 |

## Mode `no-specialise`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 5.9 | 0.94 | 44.2 | 1.29 | 30.3 | 0.94 | 2508 | 4 | 0 / 2000000 / 0 | 4 | 0 | 4 | 1 |
| `bintrees` | 12.6 | 0.55 | 153.3 | 0.36 | 44.4 | 0.47 | 34648 | 1048581 | 0 / 0 / 0 | 1048581 | 0 | 6 | 1 |
| `closures` | 7.0 | 1.21 | 145.0 | 2.13 | 35.6 | 1.20 | 2560 | 54 | 0 / 0 / 0 | 54 | 3200016 | 3200054 | 3200018 |
| `fail_chain` | 1.8 | 0.77 | 23.8 | 1.04 | 9.2 | 0.77 | 2452 | 5 | 0 / 0 / 0 | 5 | 0 | 5 | 2 |
| `fresh_map` | 6.3 | 1.00 | 40.3 | 1.21 | 32.3 | 1.00 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 5 | 2 |
| `generic_chain` | 6.4 | 0.90 | 60.2 | 0.91 | 32.9 | 0.90 | 2520 | 5 | 0 / 0 / 0 | 5 | 0 | 5 | 2 |
| `generic_sum` | 23.6 | 3.53 | 563.3 | 13.04 | 113.5 | 3.37 | 2508 | 40813 | 0 / 0 / 0 | 40813 | 16000001 | 16020814 | 2 |
| `inversions` | 14.5 | 1.39 | 288.8 | 4.48 | 73.3 | 1.42 | 2508 | 20004 | 0 / 0 / 0 | 20004 | 12497500 | 12502504 | 1 |
| `list_pipeline` | 6.3 | 1.02 | 36.2 | 1.06 | 32.3 | 1.03 | 2444 | 5 | 0 / 0 / 0 | 5 | 0 | 5 | 2 |
| `nat_loop` | 6.5 | 1.27 | 32.2 | 1.39 | 33.5 | 1.28 | 2444 | 5 | 0 / 0 / 0 | 5 | 0 | 5 | 2 |
| `pairs` | 3.7 | 0.33 | 107.8 | 0.29 | 18.9 | 0.33 | 2452 | 1010006 | 0 / 0 / 1000000 | 1010006 | 2000000 | 2005006 | 2 |
| `points` | 2.5 | 0.25 | 82.8 | 0.23 | 12.4 | 0.25 | 2528 | 1010006 | 0 / 0 / 1000000 | 1010006 | 1000000 | 1005006 | 2 |
| `rbset` | 58.0 | 1.39 | 512.5 | 1.71 | 283.8 | 1.39 | 11412 | 2697986 | 0 / 6283039 / 0 | 2697986 | 0 | 2697986 | 1 |
| `records` | 0.6 | 0.89 | 18.1 | 1.08 | 3.1 | 0.93 | 2472 | 5 | 0 / 0 / 0 | 5 | 0 | 5 | 2 |
| `scratch_tree` | 8.6 | 0.45 | 160.0 | 0.36 | 43.7 | 0.46 | 2472 | 1260005 | 0 / 0 / 0 | 1260005 | 0 | 5 | 2 |
| `shared_map` | 8.9 | 0.41 | 171.4 | 0.23 | 45.1 | 0.45 | 2508 | 2020006 | 0 / 0 / 2000000 | 2020006 | 2000001 | 2000007 | 2 |
| `strings` | 34.7 | 1.38 | 848.3 | 1.27 | 173.4 | 1.41 | 2508 | 2000004 | 0 / 1000000 / 0 | 2000004 | 2976107 | 4976111 | 1 |
| `temps` | 1.1 | 1.20 | 38.2 | 1.80 | 5.5 | 1.20 | 2508 | 3 | 0 / 0 / 0 | 3 | 0 | 3 | 1 |
| `tree_twice` | 27.4 | 0.68 | 292.3 | 0.38 | 86.1 | 0.52 | 80040 | 2000006 | 0 / 0 / 1000000 | 2000006 | 1000000 | 1000006 | 1 |

## Notes

Against round6 (`docs/baselines/runtime-2026-11-26-round6.md`, commit `603377a`), instructions in millions, default mode. Instructions are the same from run to run; the machine was loaded (load average 5), so wall time and cycles carry noise (the C programs' own wall times moved by up to 30% between the two rounds).

| Program | round6 | round7 | Change | Why |
|---|---:|---:|---:|---|
| `rbset` | 865.5 | 553.8 | −36% | fields moved out of the nodes a rebalance takes apart; no `dup` left (17.5 M before) |
| `scratch_tree` | 217.2 | 160.0 | −26% | the same, for a tree built and folded once |
| `points` | 109.7 | 82.7 | −25% | one `dup` a record where there were two |
| `shared_map` | 225.5 | 171.3 | −24% | half the `dup`s, a third of the `drop`s |
| `bintrees` | 201.0 | 153.3 | −24% | no `dup` left (2.1 M before), 5 `drop`s (4.2 M before) |
| `tree_twice` | 382.3 | 292.3 | −24% | 1 M `dup`s where there were 6 M |
| `pairs` | 132.0 | 106.0 | −20% | 2 M `dup`s where there were 3 M |
| `strings` | 864.3 | 848.3 | −2% | 1 M fewer `dup`s |
| `inversions` | 264.2 | 288.7 | +9% | see below |

The other ten programs keep their instructions. With `--no-specialise` the changes are the same but for `rbset` (842.2 to 512.5, −39%) and `generic_sum` (512.3 to 563.3, +10%).

**Two regressions found by the first run of this round, and corrected (`5caa42b`).** The first run, at `63357d7`, had `inversions` at 563.8 (+113%), `generic_sum` at 60.0 (+26%; 747.4, +46%, with `--no-specialise`) and `pairs` at 152.0 (+15%). `inversions` and `generic_sum` were each bisected over the 239 commits since round6; `pairs` fell with the first correction.

1. *The end of a shared cell taken apart* (from `96fd73a`). `fx_drop_moved` and `fx_reuse_moved` did, for a cell whose count is not 1, a read of the cell's reference map, a loop over it and the general `fx_drop`, where the code before made one inline `dup` and one inline `drop`. A program that walks a kept list many times (`inversions`: 12.5 M steps) paid that at every step. The shared path now duplicates the moved slots by the mask alone and decrements the count without a test for zero, and the unique path of `fx_drop_moved` is out of line, as `free_cell` is.
2. *An unused handler put the program under the abort regime* (from `fbd2e1d`). The prelude's `arithmeticOrNone` holds a `handle` of the arithmetic effects. Lowering it for the table of `Numeric` made every checked operation of the program abort to a handler (`fx_abort_arith`) and put an `fx_aborting` test after every call, also where the clones of the type axis never call the table. The regime now needs a handler in code that `main` reaches.

**What stays over round6.** `inversions` (+9%) and `generic_sum --no-specialise` (+10%) walk a shared list: each step now tests the cell's count before it duplicates the tail and releases the cell, 2 to 3 instructions a step. The same test is what frees a uniquely held cell without any count operation, which is where the gains above come from. Emitting the test inline in the generated code, or proving a borrowed list shared for the whole walk, would remove it; neither is built.
