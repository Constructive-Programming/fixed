# Runtime baseline, 2026-11-24, layout

The runtime benchmarks of `bench/runtime` in each build mode, and the same algorithms in C, after two layout changes on branch `w-layout`: the step of a tree's `unfold` that is not fused is inlined, so a node is one cell (`d5ce680`), and instances of parameterised types at known arguments are immediates in a program that reaches no baseline version (`3cbbb3f`). Compared below with the `final` measurement of 2026-11-23 at commit `38c6852` (its numbers are in the section "Against `final`" below). Measured with a load average of about 4 to 5 on 32 threads (two other agents at work).

- Commit: `3cbbb3f`, on branch `w-layout`; on `main` the two changes are `541c7cb` (`d5ce680`) and `17503b5` (`3cbbb3f`).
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
| `acc_loop` | 2000000 | 2235197 | 6.6 | 2508 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 23.6 | 34432 | 425.2 | 93.0 |
| `closures` | 200000 16 | 464893 | 5.8 | 2508 | 68.2 | 29.5 |
| `fail_chain` | 20 100000 | 49999629147 | 2.4 | 2508 | 22.8 | 11.9 |
| `fresh_map` | 10000 200 | 150774781 | 6.3 | 2508 | 33.2 | 32.2 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 6.9 | 2508 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 10.1 | 2508 | 64.5 | 51.3 |
| `list_pipeline` | 10000 200 | 99998838 | 6.3 | 2472 | 34.2 | 31.2 |
| `nat_loop` | 10000 200 | 100385555 | 5.3 | 2516 | 23.2 | 26.2 |
| `pairs` | 5000 200 | 139698 | 11.4 | 2508 | 367.9 | 55.4 |
| `points` | 5000 200 | 491485 | 9.9 | 2512 | 357.8 | 50.4 |
| `rbset` | 200000 | 200000 | 43.6 | 11104 | 245.6 | 207.9 |
| `records` | 10000 100 | 2871480.000000211 | 0.6 | 2464 | 16.7 | 3.4 |
| `scratch_tree` | 6 20000 | 2660000 | 19.1 | 2508 | 442.9 | 92.6 |
| `shared_map` | 10000 200 | 150774781 | 20.8 | 2508 | 728.4 | 102.6 |
| `strings` | 1000000 | 23892 | 25.5 | 2508 | 669.3 | 122.6 |
| `temps` | 2000000 | 6000005000000 | 0.9 | 2508 | 21.2 | 4.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 40.5 | 64332 | 773.9 | 163.4 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 5.9 | 0.89 | 44.2 | 1.29 | 30.3 | 0.94 | 2568 | 4 | 2000000 / 0 / 0 | 4 | 0 | 6 | 0 |
| `bintrees` | 43.9 | 1.86 | 341.5 | 0.80 | 203.2 | 2.18 | 34464 | 1048581 | 0 / 0 / 0 | 1048581 | 10485751 | 12582915 | 0 |
| `closures` | 8.1 | 1.39 | 191.4 | 2.81 | 40.0 | 1.36 | 2472 | 54 | 16 / 0 / 0 | 54 | 9800065 | 10000126 | 0 |
| `fail_chain` | 1.8 | 0.76 | 23.8 | 1.04 | 9.2 | 0.77 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `fresh_map` | 21.1 | 3.36 | 546.4 | 16.46 | 104.7 | 3.25 | 2452 | 4000205 | 4000000 / 2000000 / 0 | 4000205 | 14000200 | 18001809 | 0 |
| `generic_sum` | 13.7 | 1.97 | 321.6 | 7.45 | 66.1 | 1.97 | 2512 | 40413 | 20000 / 0 / 0 | 40413 | 16040803 | 16081628 | 0 |
| `inversions` | 24.9 | 2.47 | 577.1 | 8.95 | 121.3 | 2.36 | 2520 | 20004 | 5000 / 0 / 0 | 20004 | 25030001 | 25050013 | 0 |
| `list_pipeline` | 37.2 | 5.90 | 774.4 | 22.65 | 186.6 | 5.97 | 2452 | 4000205 | 6000000 / 4000000 / 0 | 4000205 | 20000200 | 24002409 | 0 |
| `nat_loop` | 6.5 | 1.22 | 32.2 | 1.39 | 33.4 | 1.27 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `pairs` | 5.3 | 0.46 | 166.5 | 0.45 | 27.0 | 0.49 | 2452 | 1010006 | 1005000 / 0 / 1000000 | 1010006 | 7010401 | 9021414 | 0 |
| `points` | 4.4 | 0.44 | 143.2 | 0.40 | 21.2 | 0.42 | 2520 | 1010006 | 1005000 / 0 / 1000000 | 1010006 | 5010201 | 6021014 | 0 |
| `rbset` | 72.1 | 1.65 | 1189.9 | 4.84 | 340.9 | 1.64 | 11132 | 2697986 | 199999 / 6083040 / 0 | 2697986 | 39422232 | 42520221 | 0 |
| `records` | 2.5 | 3.88 | 73.3 | 4.37 | 12.3 | 3.65 | 2452 | 1000005 | 1000000 / 0 / 0 | 1000005 | 2000000 | 4000009 | 0 |
| `scratch_tree` | 15.5 | 0.81 | 390.5 | 0.88 | 74.9 | 0.81 | 2472 | 1260005 | 0 / 0 / 0 | 1260005 | 12620000 | 15240009 | 0 |
| `shared_map` | 13.2 | 0.63 | 346.6 | 0.47 | 65.7 | 0.64 | 2520 | 2020006 | 2010000 / 0 / 2000000 | 2020006 | 10040202 | 12061016 | 0 |
| `strings` | 36.4 | 1.43 | 864.3 | 1.29 | 175.5 | 1.43 | 2508 | 2000004 | 1000000 / 0 / 0 | 2000004 | 3976108 | 6976115 | 0 |
| `temps` | 2.3 | 2.63 | 78.2 | 3.69 | 11.0 | 2.41 | 2508 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 0 |
| `tree_twice` | 58.9 | 1.46 | 510.3 | 0.66 | 248.6 | 1.52 | 79960 | 2000006 | 0 / 0 / 1000000 | 2000006 | 14000001 | 18000017 | 0 |

## Mode `no-specialise`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 5.9 | 0.89 | 44.2 | 1.29 | 30.3 | 0.94 | 2556 | 4 | 0 / 2000000 / 0 | 4 | 0 | 6 | 1 |
| `bintrees` | 47.6 | 2.02 | 341.5 | 0.80 | 223.5 | 2.40 | 34648 | 1048581 | 0 / 0 / 0 | 1048581 | 10485751 | 12582915 | 1 |
| `closures` | 8.0 | 1.37 | 191.4 | 2.81 | 40.0 | 1.36 | 2508 | 54 | 0 / 16 / 0 | 54 | 9800065 | 10000126 | 3200050 |
| `fail_chain` | 2.2 | 0.89 | 23.8 | 1.04 | 9.2 | 0.77 | 2464 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `fresh_map` | 23.1 | 3.68 | 564.4 | 17.01 | 109.8 | 3.40 | 2508 | 4000205 | 0 / 6000000 / 0 | 4000205 | 14000200 | 18001809 | 12000002 |
| `generic_sum` | 22.7 | 3.27 | 493.7 | 11.43 | 112.2 | 3.34 | 2508 | 40813 | 0 / 20000 / 0 | 40813 | 16040803 | 16081628 | 12060002 |
| `inversions` | 25.3 | 2.51 | 577.1 | 8.95 | 121.2 | 2.36 | 2512 | 20004 | 0 / 5000 / 0 | 20004 | 25030001 | 25050013 | 12527501 |
| `list_pipeline` | 38.9 | 6.18 | 798.4 | 23.35 | 188.8 | 6.04 | 2512 | 4000205 | 0 / 10000000 / 0 | 4000205 | 20000200 | 24002409 | 16000002 |
| `nat_loop` | 6.5 | 1.22 | 32.2 | 1.39 | 33.5 | 1.28 | 2472 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `pairs` | 12.6 | 1.11 | 341.0 | 0.93 | 57.4 | 1.04 | 2508 | 1872006 | 0 / 1005000 / 1000000 | 1872006 | 11020401 | 14036414 | 4872002 |
| `points` | 4.6 | 0.47 | 148.2 | 0.41 | 22.5 | 0.45 | 2472 | 1010006 | 0 / 1005000 / 1000000 | 1010006 | 5010201 | 6021014 | 3015002 |
| `rbset` | 72.0 | 1.65 | 1166.8 | 4.75 | 343.9 | 1.65 | 10920 | 2697986 | 0 / 6283039 / 0 | 2697986 | 39422232 | 42520221 | 1 |
| `records` | 2.4 | 3.76 | 73.3 | 4.37 | 12.3 | 3.65 | 2460 | 1000005 | 0 / 1000000 / 0 | 1000005 | 2000000 | 4000009 | 2 |
| `scratch_tree` | 14.9 | 0.78 | 390.5 | 0.88 | 75.6 | 0.82 | 2508 | 1260005 | 0 / 0 / 0 | 1260005 | 12620000 | 15240009 | 2 |
| `shared_map` | 13.3 | 0.64 | 354.7 | 0.49 | 66.5 | 0.65 | 2512 | 2020006 | 0 / 2010000 / 2000000 | 2020006 | 10040202 | 12061016 | 6040002 |
| `strings` | 35.7 | 1.40 | 869.3 | 1.30 | 175.2 | 1.43 | 2520 | 2000004 | 0 / 1000000 / 0 | 2000004 | 3976108 | 6976115 | 1 |
| `temps` | 2.1 | 2.47 | 78.2 | 3.69 | 11.0 | 2.41 | 2508 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 1 |
| `tree_twice` | 60.5 | 1.50 | 510.3 | 0.66 | 256.5 | 1.57 | 79780 | 2000006 | 0 / 0 / 1000000 | 2000006 | 14000001 | 18000017 | 3000001 |

## Against `final`

Cycles (M), ratio to C, instructions (M) and allocations, default mode: the programs that changed, and `records`, a target that did not:

| Program | Cycles final → layout | ×C final → layout | Instructions final → layout | Allocations final → layout |
|---|---|---|---|---|
| `bintrees` | 231.7 → 203.2 | 2.47 → 2.18 | 389.8 → 341.5 | 2,097,156 → 1,048,581 |
| `pairs` | 48.1 → 27.0 | 0.87 → 0.49 | 308.2 → 166.5 | 1,872,006 → 1,010,006 |
| `records` | 12.3 → 12.3 | 3.66 → 3.65 | 73.3 → 73.3 | 1,000,005 → 1,000,005 |
| `scratch_tree` | 87.6 → 74.9 | 0.94 → 0.81 | 448.5 → 390.5 | 2,520,005 → 1,260,005 |
| `tree_twice` | 278.2 → 248.6 | 1.69 → 1.52 | 633.3 → 510.3 | 3,000,007 → 2,000,006 |

Every other program runs the same instructions as in `final` (to 0.1 M) and allocates the same; its cycles are within 1.2% (largest: `rbset` +1.2%). With `--no-specialise`, `pairs` is unchanged (its instances stay cells there) and the three tree programs gain as by default, and lose most of their witness calls (`bintrees` 2,097,151 → 1, `scratch_tree` 2,520,002 → 2, `tree_twice` 6,000,001 → 3,000,001: the inlined step is built at the tree's types); `bintrees` shows 2.5% more cycles there for 12% fewer instructions, which the run-to-run spread on this loaded machine covers.

Since `final` was measured in another session, the changed programs were also run against a build of `8388e5c` (the commit before this work) in one session, the two binaries alternated, 9 runs each, least cycles (default mode, plain build, `/var/tmp/fixed-hdr/tools/pc`; load average 3.8):

| Program | Cycles (M) before → after | Instructions (M) before → after |
|---|---|---|
| `bintrees` | 230.0 → 199.0 (−13.5%) | 389.8 → 341.5 |
| `scratch_tree` | 87.6 → 75.7 (−13.6%) | 448.5 → 390.5 |
| `tree_twice` | 280.4 → 251.2 (−10.4%) | 633.3 → 510.3 |
| `pairs` | 48.4 → 27.3 (−43.5%) | 308.2 → 166.5 |
| `records` | 12.29 → 12.28 | 73.3 → 73.3 |

## Where the cells came from

- **`bintrees`** (and `scratch_tree`, `tree_twice`): a `Node` was two cells, the layer the `unfold`'s step returned (a `Node(u64, u64)` layer: a tag and 16 bytes, too wide for an immediate) and the node built from it. The step is a lambda built in view, so it is now inlined into a recursive function that builds each node from the constructor the step returns (`Fusion.alone`, Rule 7.4.b.2): one cell per node, as C's `malloc`. The cycles fall less than the allocations; the rest is, most likely (not profiled here), the two folds over the shared tree, with 10.5 M `dup`s and 12.6 M `drop`s (at `ae288a9`, `bintrees` took 0.76 M last-level cache misses against C's 16 k, most of them on the load of a child to `dup` it in `Tree.fold`): reference-count traffic, not layout. C also allocates a node before its children; the inlined step allocates after them (post-order), as the derived `unfold` did.
- **`pairs`**: a `Tuple of (u32, u32)` per list element (5,000) and a `Maybe of u32` per mapped element (`Just` for 4,285 of 5,000 a round) were cells because a field of parameter type had no width. They are now immediates of 8 bytes (the tuple; no tag) and 5 bytes rounded to 8 (`Maybe`, tag in the low byte); what is left is the list cells, 2 × 5,000 + 1 and the fresh list of `map` each round, as in `points`.
- **`records`**: the one cell per order is the `Order` record, `(u64, f64, u64, String)`: 32 bytes with a reference, built by the fused loop, rebuilt in place by `discount` (without a test) and read once. It has no parent cell, so storing small fields inline in a parent removes nothing, and it does not fit two machine words, so two-word immediates would not take it either. C keeps the struct in registers (its loop has no allocation); the matching change would be scalar replacement of a cell that does not escape a loop step (after inlining `discount`), not a layout change. Not built.

## Boundary between clones and baseline versions

A baseline version cannot compute the layout of `Maybe of A` (the witnesses carry no width, Rule CM4.1; the accessors of Rule CM3.7 are not built), so it treats every such instance as a cell. No value is converted between the two layouts: the wide layout is kept only for a program none of whose code reached from `main` is a baseline version or takes a witness, so a baseline version never meets such a value; otherwise the whole program is lowered again with every instance a cell (`Specialise.monomorphic`). All 18 benchmarks keep the wide layout. A program where one generic function is not cloned (a clone that would remove nothing, such as `wrap(x: A) -> Maybe of A`) loses it entirely: `modes/param_imm_generic` has three (`wrap`, `isJust`, `second`). With the guard removed (a local build, not committed), it printed `0` where `200` is right, and a probe calling `isJust` crashed: the guard is what keeps the layouts apart. All 18 benchmarks keep the wide layout: none of their default builds reaches a baseline version (checked with `--explain-memory`, whose layout list shows instances only for a wide lowering).

## Not built

- Inline layout of a field wider than a word inside its parent cell: none of the three targets has such a field (the tree's cells were layers; `pairs`' values fit a word; `records`' `Order` has no parent).
- Two-word immediates: `records` needs four words with a reference, so it would not help (above).
- Scalar replacement of the `Order` cell in `records`.
- Parameterised immediates in a program that reaches generic code (see the boundary above): needs width witnesses and accessors, or clones forced for every function that holds such a value. The owner chose to wait for the witnesses and accessors (`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 13).
- An instance that holds an instance of its own data type (`Maybe of Maybe of u8`) stays a cell.
