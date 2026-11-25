# Runtime baseline, 2026-11-25, scalar

The runtime benchmarks of `bench/runtime` in each build mode, and the same algorithms in C.

- Commit: `3698622`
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
| `acc_loop` | 2000000 | 2235197 | 6.5 | 2508 | 34.2 | 32.4 |
| `bintrees` | 20 | 2097151 20 | 23.6 | 34420 | 425.2 | 93.3 |
| `closures` | 200000 16 | 464893 | 5.9 | 2508 | 68.2 | 29.7 |
| `fail_chain` | 20 100000 | 49999629147 | 2.5 | 2512 | 22.8 | 12.0 |
| `fresh_map` | 10000 200 | 150774781 | 6.6 | 2508 | 33.2 | 32.3 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 6.9 | 2460 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 10.4 | 2508 | 64.5 | 51.4 |
| `list_pipeline` | 10000 200 | 99998838 | 6.5 | 2520 | 34.2 | 31.3 |
| `nat_loop` | 10000 200 | 100385555 | 5.5 | 2508 | 23.2 | 26.3 |
| `pairs` | 5000 200 | 139698 | 11.8 | 2556 | 367.9 | 56.7 |
| `points` | 5000 200 | 491485 | 10.7 | 2512 | 357.8 | 50.8 |
| `rbset` | 200000 | 200000 | 43.8 | 11372 | 299.1 | 203.3 |
| `records` | 10000 100 | 2871480.000000211 | 0.7 | 2524 | 16.8 | 3.4 |
| `scratch_tree` | 6 20000 | 2660000 | 19.7 | 2508 | 442.9 | 94.2 |
| `shared_map` | 10000 200 | 150774781 | 21.9 | 2536 | 728.4 | 101.0 |
| `strings` | 1000000 | 23892 | 25.3 | 2508 | 669.3 | 122.0 |
| `temps` | 2000000 | 6000005000000 | 1.0 | 2460 | 21.2 | 4.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 43.1 | 64376 | 773.9 | 164.9 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.3 | 0.96 | 44.2 | 1.29 | 30.3 | 0.94 | 2524 | 4 | 2000000 / 0 / 0 | 4 | 0 | 6 | 0 |
| `bintrees` | 16.2 | 0.69 | 205.2 | 0.48 | 55.7 | 0.60 | 34124 | 1048581 | 0 / 0 / 0 | 1048581 | 2097150 | 4194314 | 0 |
| `closures` | 8.4 | 1.43 | 145.0 | 2.13 | 36.0 | 1.21 | 2456 | 54 | 0 / 0 / 0 | 54 | 3200016 | 3400076 | 0 |
| `fail_chain` | 1.9 | 0.77 | 23.8 | 1.04 | 9.3 | 0.77 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `fresh_map` | 6.7 | 1.01 | 40.3 | 1.21 | 32.3 | 1.00 | 2464 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `generic_sum` | 7.3 | 1.07 | 47.9 | 1.11 | 33.6 | 1.00 | 2472 | 20413 | 0 / 0 / 0 | 20413 | 0 | 20821 | 0 |
| `inversions` | 15.3 | 1.47 | 264.2 | 4.10 | 69.7 | 1.36 | 2508 | 15004 | 0 / 0 / 0 | 15004 | 12517500 | 12532510 | 0 |
| `list_pipeline` | 6.5 | 1.00 | 36.2 | 1.06 | 32.3 | 1.03 | 2520 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `nat_loop` | 6.9 | 1.25 | 32.2 | 1.39 | 33.3 | 1.26 | 2472 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `pairs` | 4.9 | 0.41 | 133.0 | 0.36 | 23.1 | 0.41 | 2456 | 1005006 | 0 / 0 / 1000000 | 1005006 | 3000400 | 5006211 | 0 |
| `points` | 3.3 | 0.31 | 110.8 | 0.31 | 15.9 | 0.31 | 2508 | 1005006 | 0 / 0 / 1000000 | 1005006 | 2000200 | 3005811 | 0 |
| `rbset` | 71.2 | 1.62 | 865.7 | 2.89 | 334.8 | 1.65 | 11352 | 2697986 | 199999 / 6083040 / 0 | 2697986 | 17473116 | 20571105 | 0 |
| `records` | 0.6 | 0.88 | 18.1 | 1.08 | 3.1 | 0.92 | 2464 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `scratch_tree` | 10.5 | 0.53 | 222.2 | 0.50 | 52.1 | 0.55 | 2472 | 1260005 | 0 / 0 / 0 | 1260005 | 2520000 | 5140009 | 0 |
| `shared_map` | 9.1 | 0.41 | 229.5 | 0.31 | 45.4 | 0.45 | 2512 | 2010006 | 0 / 0 / 2000000 | 2010006 | 4010201 | 6020813 | 0 |
| `strings` | 36.7 | 1.45 | 864.3 | 1.29 | 175.9 | 1.44 | 2508 | 2000004 | 1000000 / 0 / 0 | 2000004 | 3976108 | 6976115 | 0 |
| `temps` | 1.1 | 1.15 | 38.2 | 1.80 | 5.5 | 1.19 | 2508 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 0 |
| `tree_twice` | 35.8 | 0.83 | 390.3 | 0.50 | 117.6 | 0.71 | 79728 | 2000006 | 0 / 0 / 1000000 | 2000006 | 6000001 | 10000017 | 0 |

## Mode `no-specialise`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.9 | 1.05 | 44.2 | 1.29 | 30.3 | 0.93 | 2508 | 4 | 0 / 2000000 / 0 | 4 | 0 | 6 | 1 |
| `bintrees` | 16.9 | 0.71 | 205.2 | 0.48 | 57.0 | 0.61 | 34180 | 1048581 | 0 / 0 / 0 | 1048581 | 2097150 | 4194314 | 1 |
| `closures` | 7.7 | 1.31 | 145.0 | 2.13 | 35.9 | 1.21 | 2464 | 54 | 0 / 0 / 0 | 54 | 3200016 | 3400076 | 3200034 |
| `fail_chain` | 1.9 | 0.76 | 23.8 | 1.04 | 9.3 | 0.77 | 2472 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `fresh_map` | 6.8 | 1.03 | 40.3 | 1.21 | 32.4 | 1.00 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `generic_sum` | 26.4 | 3.84 | 492.3 | 11.40 | 114.3 | 3.40 | 2524 | 40813 | 0 / 0 / 0 | 40813 | 16000801 | 16041624 | 12040002 |
| `inversions` | 14.6 | 1.40 | 264.3 | 4.10 | 69.2 | 1.35 | 2452 | 20004 | 0 / 0 / 0 | 20004 | 12517500 | 12537511 | 12522501 |
| `list_pipeline` | 6.5 | 1.00 | 36.2 | 1.06 | 32.3 | 1.03 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `nat_loop` | 6.6 | 1.21 | 32.2 | 1.39 | 33.3 | 1.26 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `pairs` | 8.3 | 0.71 | 226.2 | 0.61 | 36.9 | 0.65 | 2508 | 1872006 | 0 / 0 / 1000000 | 1872006 | 6005400 | 9021212 | 3867002 |
| `points` | 3.1 | 0.29 | 110.8 | 0.31 | 15.5 | 0.30 | 2576 | 1010006 | 0 / 0 / 1000000 | 1010006 | 2000200 | 3010812 | 2010002 |
| `rbset` | 70.0 | 1.60 | 842.4 | 2.82 | 341.9 | 1.68 | 11428 | 2697986 | 0 / 6283039 / 0 | 2697986 | 17473116 | 20571105 | 1 |
| `records` | 0.6 | 0.83 | 18.1 | 1.08 | 3.1 | 0.92 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `scratch_tree` | 10.5 | 0.53 | 222.2 | 0.50 | 52.0 | 0.55 | 2508 | 1260005 | 0 / 0 / 0 | 1260005 | 2520000 | 5140009 | 2 |
| `shared_map` | 9.0 | 0.41 | 227.7 | 0.31 | 45.3 | 0.45 | 2532 | 2020006 | 0 / 0 / 2000000 | 2020006 | 4010201 | 6030814 | 4030002 |
| `strings` | 36.2 | 1.43 | 869.3 | 1.30 | 176.9 | 1.45 | 2508 | 2000004 | 0 / 1000000 / 0 | 2000004 | 3976108 | 6976115 | 1 |
| `temps` | 1.2 | 1.25 | 38.2 | 1.80 | 5.5 | 1.19 | 2508 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 1 |
| `tree_twice` | 34.6 | 0.80 | 390.3 | 0.50 | 116.6 | 0.71 | 79732 | 2000006 | 0 / 0 / 1000000 | 2000006 | 6000001 | 10000017 | 3000001 |

## Notes: values only read are not built (Rule MM3.4)

Against `runtime-2026-11-25-holes.md` (holes alone), both modes, and `runtime-2026-11-23-round3.md`.
Only `records` and `temps` change (before the rebase onto holes, the LLVM IR of the other 16 was
byte for byte the same with `Mode.scalar` true and false). Every other program has the instructions and the allocation, reuse, `dup`, `drop` and witness-call
counts of the holes run, exactly; their cycles are within load noise (load 9 to 11 on 32 threads
during this run).

| Program | Instructions (M) | Cycles (M) | ×C (cycles) | Allocations | `dup`s | `drop`s |
|---|---:|---:|---:|---:|---:|---:|
| `records`, round3 / holes | 73.3 | 12.3 / 12.4 | 3.65 / 3.64 | 1000005 | 2000000 | 4000009 |
| `records`, now | 18.1 | 3.1 | 0.92 | 5 | 0 | 9 |
| `temps`, round3 / holes | 78.2 | 11.0 / 10.7 | 2.40 / 2.33 | 3 (+ 2000000 frame cells) | 0 | 5 |
| `temps`, now | 38.2 | 5.5 | 1.19 | 3 | 0 | 5 |

`records`: before, `discount` was not inlined; each step allocated the `Order`, `discount` rebuilt
it in place (its exclusive version), the step read `price` and dropped it. `perf` of the plain
build put 69% of the cycles in `free_cell`, the rest in the loop (allocation, stores, the `dup` of
`note` and the `dup`/`drop` pair on the cell around `discount`'s branch). Now `discount` is inlined
into the fused step, the step's `Order` and the one `discount` builds are only read, and neither is
built: the loop is C's, 18.1 M instructions against 16.8 M.

`temps`: before, `make#frame` bumped the `Box3` on the loop's frame and `volume#bare0` read it.
Now `make` and `volume` are inlined and the `Box3` is not built: the frame cell cost 40.0 M
instructions and half the cycles. What is left against C (38.2 M against 21.2 M instructions) is
the checked arithmetic. Variants measured (not benchmarks), best of 7: the same program with the
record written out by hand and checked arithmetic, 38.2 M instructions, 8.3 M cycles (`+` grouped
differently); with `wrapping…` members instead, 27.2 M instructions and 8.9 M cycles, with or without
the record. The checks cost 11.0 M instructions; the wrapping variants are not faster, because
`a.wrappingAdd(b)` chains keep their written order and give clang a longer serial chain than C's
`acc +=`, which it reassociates. The checks are kept (`spec/effects.md` Rule E3.6.b).

`pairs`, `points` and `shared_map` do not move: their per-element cells are list elements, which
leave the step in the list (built through holes, which the pass treats as a use that keeps the
cell), and their small records are already immediates.
