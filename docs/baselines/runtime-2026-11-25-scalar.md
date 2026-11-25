# Runtime baseline, 2026-11-25, scalar

The runtime benchmarks of `bench/runtime` in each build mode, and the same algorithms in C.

- Commit: `831278b`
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
| `acc_loop` | 2000000 | 2235197 | 6.4 | 2508 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 25.0 | 34408 | 425.2 | 98.8 |
| `closures` | 200000 16 | 464893 | 6.2 | 2512 | 68.2 | 29.7 |
| `fail_chain` | 20 100000 | 49999629147 | 2.5 | 2508 | 22.8 | 12.2 |
| `fresh_map` | 10000 200 | 150774781 | 7.2 | 2504 | 33.2 | 32.4 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 7.1 | 2520 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 10.5 | 2508 | 64.5 | 51.6 |
| `list_pipeline` | 10000 200 | 99998838 | 6.3 | 2472 | 34.2 | 31.3 |
| `nat_loop` | 10000 200 | 100385555 | 5.4 | 2508 | 23.2 | 26.2 |
| `pairs` | 5000 200 | 139698 | 12.6 | 2508 | 367.9 | 58.1 |
| `points` | 5000 200 | 491485 | 10.9 | 2512 | 357.8 | 51.6 |
| `rbset` | 200000 | 200000 | 64.9 | 10868 | 299.1 | 286.7 |
| `records` | 10000 100 | 2871480.000000211 | 0.7 | 2472 | 16.8 | 3.4 |
| `scratch_tree` | 6 20000 | 2660000 | 21.3 | 2508 | 442.9 | 96.6 |
| `shared_map` | 10000 200 | 150774781 | 28.0 | 2464 | 728.4 | 114.1 |
| `strings` | 1000000 | 23892 | 30.7 | 2508 | 669.3 | 130.7 |
| `temps` | 2000000 | 6000005000000 | 1.0 | 2524 | 21.2 | 4.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 47.0 | 64408 | 773.9 | 172.0 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.2 | 0.97 | 44.2 | 1.29 | 30.3 | 0.94 | 2472 | 4 | 2000000 / 0 / 0 | 4 | 0 | 6 | 0 |
| `bintrees` | 62.1 | 2.48 | 192.7 | 0.45 | 256.4 | 2.60 | 34432 | 1048581 | 0 / 0 / 0 | 1048581 | 2097150 | 4194314 | 0 |
| `closures` | 7.9 | 1.27 | 145.0 | 2.13 | 37.3 | 1.25 | 2216 | 54 | 16 / 0 / 0 | 54 | 3200048 | 3400109 | 0 |
| `fail_chain` | 2.0 | 0.80 | 23.8 | 1.04 | 9.5 | 0.78 | 2520 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `fresh_map` | 6.7 | 0.94 | 40.3 | 1.21 | 32.3 | 1.00 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `generic_sum` | 7.4 | 1.04 | 48.6 | 1.12 | 33.8 | 1.00 | 2520 | 20413 | 20000 / 0 / 0 | 20413 | 20000 | 40823 | 0 |
| `inversions` | 15.4 | 1.48 | 264.4 | 4.10 | 70.5 | 1.37 | 2516 | 15004 | 5000 / 0 / 0 | 15004 | 12522500 | 12537511 | 0 |
| `list_pipeline` | 6.8 | 1.08 | 36.2 | 1.06 | 32.4 | 1.03 | 2512 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `nat_loop` | 6.9 | 1.28 | 32.2 | 1.39 | 33.3 | 1.27 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `pairs` | 5.6 | 0.45 | 166.2 | 0.45 | 27.2 | 0.47 | 2464 | 1005006 | 1005000 / 0 / 1000000 | 1005006 | 4005400 | 6011412 | 0 |
| `points` | 4.6 | 0.42 | 142.9 | 0.40 | 21.6 | 0.42 | 2508 | 1005006 | 1005000 / 0 / 1000000 | 1005006 | 3005200 | 4011012 | 0 |
| `rbset` | 84.9 | 1.31 | 865.7 | 2.89 | 368.7 | 1.29 | 11136 | 2697986 | 199999 / 6083040 / 0 | 2697986 | 17473116 | 20571105 | 0 |
| `records` | 0.7 | 1.02 | 18.1 | 1.08 | 3.1 | 0.92 | 2512 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `scratch_tree` | 10.5 | 0.49 | 210.7 | 0.47 | 51.1 | 0.53 | 2300 | 1260005 | 0 / 0 / 0 | 1260005 | 2520000 | 5140009 | 0 |
| `shared_map` | 11.9 | 0.42 | 289.9 | 0.40 | 56.5 | 0.50 | 2508 | 2010006 | 2010000 / 0 / 2000000 | 2010006 | 6020201 | 8031014 | 0 |
| `strings` | 36.8 | 1.20 | 864.3 | 1.29 | 178.0 | 1.36 | 2520 | 2000004 | 1000000 / 0 / 0 | 2000004 | 3976108 | 6976115 | 0 |
| `temps` | 1.1 | 1.15 | 38.2 | 1.80 | 5.5 | 1.19 | 2472 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 0 |
| `tree_twice` | 60.9 | 1.30 | 387.3 | 0.50 | 246.8 | 1.43 | 79704 | 2000006 | 0 / 0 / 1000000 | 2000006 | 6000001 | 10000017 | 0 |

## Mode `no-specialise`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 5.9 | 0.92 | 44.2 | 1.29 | 30.3 | 0.94 | 2456 | 4 | 0 / 2000000 / 0 | 4 | 0 | 6 | 1 |
| `bintrees` | 50.4 | 2.01 | 192.7 | 0.45 | 227.5 | 2.30 | 34668 | 1048581 | 0 / 0 / 0 | 1048581 | 2097150 | 4194314 | 1 |
| `closures` | 7.1 | 1.14 | 145.0 | 2.13 | 35.6 | 1.20 | 2472 | 54 | 0 / 16 / 0 | 54 | 3200048 | 3400109 | 3200050 |
| `fail_chain` | 1.8 | 0.71 | 23.8 | 1.04 | 9.3 | 0.76 | 2472 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `fresh_map` | 6.4 | 0.89 | 40.3 | 1.21 | 32.3 | 1.00 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `generic_sum` | 23.7 | 3.34 | 493.0 | 11.41 | 110.5 | 3.29 | 2508 | 40813 | 0 / 20000 / 0 | 40813 | 16020801 | 16061626 | 12060002 |
| `inversions` | 14.3 | 1.37 | 264.5 | 4.10 | 69.4 | 1.34 | 2472 | 20004 | 0 / 5000 / 0 | 20004 | 12522500 | 12542512 | 12527501 |
| `list_pipeline` | 6.5 | 1.03 | 36.2 | 1.06 | 32.3 | 1.03 | 2472 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `nat_loop` | 7.0 | 1.29 | 32.2 | 1.39 | 33.2 | 1.27 | 2472 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `pairs` | 9.4 | 0.75 | 284.8 | 0.77 | 46.0 | 0.79 | 2412 | 1872006 | 0 / 1005000 / 1000000 | 1872006 | 8015400 | 11031413 | 4872002 |
| `points` | 4.5 | 0.41 | 148.0 | 0.41 | 21.3 | 0.41 | 2508 | 1010006 | 0 / 1005000 / 1000000 | 1010006 | 3005200 | 4016013 | 3015002 |
| `rbset` | 70.8 | 1.09 | 842.4 | 2.82 | 340.6 | 1.19 | 11372 | 2697986 | 0 / 6283039 / 0 | 2697986 | 17473116 | 20571105 | 1 |
| `records` | 0.6 | 0.87 | 18.1 | 1.08 | 3.1 | 0.91 | 2452 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `scratch_tree` | 10.2 | 0.48 | 210.7 | 0.47 | 50.6 | 0.52 | 2512 | 1260005 | 0 / 0 / 0 | 1260005 | 2520000 | 5140009 | 2 |
| `shared_map` | 11.1 | 0.40 | 302.1 | 0.41 | 56.5 | 0.49 | 2508 | 2020006 | 0 / 2010000 / 2000000 | 2020006 | 6020201 | 8041015 | 6040002 |
| `strings` | 35.2 | 1.14 | 869.3 | 1.30 | 177.8 | 1.36 | 2524 | 2000004 | 0 / 1000000 / 0 | 2000004 | 3976108 | 6976115 | 1 |
| `temps` | 1.1 | 1.09 | 38.2 | 1.80 | 5.5 | 1.19 | 2520 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 1 |
| `tree_twice` | 58.6 | 1.25 | 387.3 | 0.50 | 244.2 | 1.42 | 79956 | 2000006 | 0 / 0 / 1000000 | 2000006 | 6000001 | 10000017 | 3000001 |

## Notes: values only read are not built (Rule MM3.4)

Against `runtime-2026-11-23-round3.md`, default mode. The LLVM IR of 16 of the 18 programs is
byte for byte the same with the pass on and off (`Backend.compile` with `Mode.scalar` true and
false); only `records` and `temps` change. The other programs' instruction counts are equal to
round3's within 0.1 M (start-up), and their allocation, reuse, `dup` and `drop` counts are equal.
Their cycle differences are load: other agents ran builds during this run (load 11 to 14 on 32
threads), which shows most in the programs with a large heap (`bintrees`, `tree_twice`).

| Program | Instructions (M) | Cycles (M) | ×C (cycles) | Allocations | `dup`s | `drop`s |
|---|---:|---:|---:|---:|---:|---:|
| `records`, round3 | 73.3 | 12.3 | 3.65 | 1000005 | 2000000 | 4000009 |
| `records`, now | 18.1 | 3.1 | 0.92 | 5 | 0 | 9 |
| `temps`, round3 | 78.2 | 11.0 | 2.40 | 3 (+ 2000000 frame cells) | 0 | 5 |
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
leave the step in the list, and their small records are already immediates.
