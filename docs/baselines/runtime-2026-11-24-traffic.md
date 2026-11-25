# Runtime baseline, 2026-11-24, traffic

The runtime benchmarks of `bench/runtime` in each build mode, and the same algorithms in C, after
three changes on top of the layout and range work (`8dd8372`): `0c2815a` (borrowing in loops and
of fields of borrowed values), `0ec464f` (direct calls of a loop's known closure, `Steps`) and
`5d73ab4` (a guard against mismatched direct calls, no effect on the code). Measured at load
average 3.6 to 4.5 (other agents running); compared with the `final` measurement of 2026-11-23 (commit `3a13d86`) and with
`runtime-2026-11-24-layout.md` and `-ranges.md` (the base without these changes).

- Commit: `5d73ab4`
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
| `acc_loop` | 2000000 | 2235197 | 9.0 | 2456 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 31.0 | 34660 | 425.2 | 93.3 |
| `closures` | 200000 16 | 464893 | 8.3 | 2520 | 68.2 | 29.5 |
| `fail_chain` | 20 100000 | 49999629147 | 3.4 | 2444 | 22.8 | 11.9 |
| `fresh_map` | 10000 200 | 150774781 | 9.1 | 2520 | 33.2 | 32.3 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 9.5 | 2464 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 14.5 | 2508 | 64.5 | 51.4 |
| `list_pipeline` | 10000 200 | 99998838 | 8.7 | 2464 | 34.2 | 31.3 |
| `nat_loop` | 10000 200 | 100385555 | 7.9 | 2544 | 23.2 | 26.2 |
| `pairs` | 5000 200 | 139698 | 16.1 | 2508 | 367.9 | 55.1 |
| `points` | 5000 200 | 491485 | 14.7 | 2520 | 357.8 | 48.9 |
| `rbset` | 200000 | 200000 | 62.3 | 10828 | 245.6 | 209.9 |
| `records` | 10000 100 | 2871480.000000211 | 0.9 | 2544 | 16.7 | 3.4 |
| `scratch_tree` | 6 20000 | 2660000 | 26.5 | 2520 | 442.9 | 92.7 |
| `shared_map` | 10000 200 | 150774781 | 21.3 | 2508 | 728.4 | 100.6 |
| `strings` | 1000000 | 23892 | 25.6 | 2460 | 669.3 | 125.9 |
| `temps` | 2000000 | 6000005000000 | 0.9 | 2508 | 21.2 | 4.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 41.7 | 64412 | 773.9 | 162.7 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.1 | 0.67 | 44.2 | 1.29 | 30.3 | 0.94 | 2508 | 4 | 2000000 / 0 / 0 | 4 | 0 | 6 | 0 |
| `bintrees` | 34.0 | 1.10 | 192.6 | 0.45 | 146.3 | 1.57 | 34392 | 1048581 | 0 / 0 / 0 | 1048581 | 2097150 | 4194314 | 0 |
| `closures` | 7.8 | 0.94 | 145.0 | 2.13 | 35.7 | 1.21 | 2508 | 54 | 16 / 0 / 0 | 54 | 3200048 | 3400109 | 0 |
| `fail_chain` | 1.8 | 0.54 | 23.8 | 1.04 | 9.2 | 0.77 | 2452 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `fresh_map` | 7.3 | 0.80 | 40.2 | 1.21 | 32.3 | 1.00 | 2512 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `generic_sum` | 9.8 | 1.03 | 48.6 | 1.12 | 33.2 | 0.99 | 2508 | 20413 | 20000 / 0 / 0 | 20413 | 20000 | 40823 | 0 |
| `inversions` | 16.9 | 1.16 | 264.3 | 4.10 | 69.0 | 1.34 | 2508 | 15004 | 5000 / 0 / 0 | 15004 | 12522500 | 12537511 | 0 |
| `list_pipeline` | 8.0 | 0.91 | 36.2 | 1.06 | 32.3 | 1.03 | 2464 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `nat_loop` | 9.4 | 1.20 | 32.2 | 1.39 | 33.5 | 1.27 | 2460 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `pairs` | 5.9 | 0.37 | 166.2 | 0.45 | 27.7 | 0.50 | 2520 | 1005006 | 1005000 / 0 / 1000000 | 1005006 | 4005400 | 6011412 | 0 |
| `points` | 4.4 | 0.30 | 142.9 | 0.40 | 20.9 | 0.43 | 2576 | 1005006 | 1005000 / 0 / 1000000 | 1005006 | 3005200 | 4011012 | 0 |
| `rbset` | 71.9 | 1.15 | 865.7 | 3.52 | 338.5 | 1.61 | 11116 | 2697986 | 199999 / 6083040 / 0 | 2697986 | 17473116 | 20571105 | 0 |
| `records` | 2.5 | 2.72 | 73.3 | 4.37 | 12.3 | 3.64 | 2472 | 1000005 | 1000000 / 0 / 0 | 1000005 | 2000000 | 4000009 | 0 |
| `scratch_tree` | 14.5 | 0.55 | 210.7 | 0.47 | 50.0 | 0.54 | 2508 | 1260005 | 0 / 0 / 0 | 1260005 | 2520000 | 5140009 | 0 |
| `shared_map` | 11.4 | 0.54 | 289.9 | 0.40 | 56.5 | 0.56 | 2536 | 2010006 | 2010000 / 0 / 2000000 | 2010006 | 6020201 | 8031014 | 0 |
| `strings` | 36.2 | 1.41 | 864.3 | 1.29 | 178.1 | 1.41 | 2472 | 2000004 | 1000000 / 0 / 0 | 2000004 | 3976108 | 6976115 | 0 |
| `temps` | 2.2 | 2.51 | 78.2 | 3.69 | 11.0 | 2.41 | 2472 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 0 |
| `tree_twice` | 54.7 | 1.31 | 387.3 | 0.50 | 233.9 | 1.44 | 80008 | 2000006 | 0 / 0 / 1000000 | 2000006 | 6000001 | 10000017 | 0 |

## Mode `no-specialise`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.0 | 0.66 | 44.2 | 1.29 | 30.3 | 0.94 | 2508 | 4 | 0 / 2000000 / 0 | 4 | 0 | 6 | 1 |
| `bintrees` | 40.2 | 1.30 | 192.6 | 0.45 | 146.1 | 1.57 | 34664 | 1048581 | 0 / 0 / 0 | 1048581 | 2097150 | 4194314 | 1 |
| `closures` | 8.0 | 0.96 | 145.0 | 2.13 | 35.6 | 1.21 | 2472 | 54 | 0 / 16 / 0 | 54 | 3200048 | 3400109 | 3200050 |
| `fail_chain` | 2.1 | 0.63 | 23.8 | 1.04 | 9.2 | 0.77 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `fresh_map` | 8.7 | 0.96 | 40.2 | 1.21 | 32.3 | 1.00 | 2512 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `generic_sum` | 22.5 | 2.36 | 493.0 | 11.42 | 107.7 | 3.21 | 2508 | 40813 | 0 / 20000 / 0 | 40813 | 16020801 | 16061626 | 12060002 |
| `inversions` | 13.6 | 0.94 | 264.4 | 4.10 | 69.2 | 1.35 | 2512 | 20004 | 0 / 5000 / 0 | 20004 | 12522500 | 12542512 | 12527501 |
| `list_pipeline` | 6.3 | 0.72 | 36.2 | 1.06 | 32.3 | 1.03 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `nat_loop` | 6.5 | 0.83 | 32.2 | 1.39 | 33.5 | 1.27 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `pairs` | 9.3 | 0.58 | 284.8 | 0.77 | 45.9 | 0.83 | 2532 | 1872006 | 0 / 1005000 / 1000000 | 1872006 | 8015400 | 11031413 | 4872002 |
| `points` | 4.2 | 0.29 | 148.0 | 0.41 | 21.1 | 0.43 | 2508 | 1010006 | 0 / 1005000 / 1000000 | 1010006 | 3005200 | 4016013 | 3015002 |
| `rbset` | 68.5 | 1.10 | 842.4 | 3.43 | 340.2 | 1.62 | 11380 | 2697986 | 0 / 6283039 / 0 | 2697986 | 17473116 | 20571105 | 1 |
| `records` | 2.7 | 2.95 | 73.3 | 4.37 | 12.3 | 3.64 | 2508 | 1000005 | 0 / 1000000 / 0 | 1000005 | 2000000 | 4000009 | 2 |
| `scratch_tree` | 10.5 | 0.39 | 210.7 | 0.47 | 49.6 | 0.53 | 2492 | 1260005 | 0 / 0 / 0 | 1260005 | 2520000 | 5140009 | 2 |
| `shared_map` | 11.2 | 0.52 | 302.1 | 0.41 | 56.5 | 0.56 | 2508 | 2020006 | 0 / 2010000 / 2000000 | 2020006 | 6020201 | 8041015 | 6040002 |
| `strings` | 35.9 | 1.40 | 869.3 | 1.30 | 175.3 | 1.39 | 2508 | 2000004 | 0 / 1000000 / 0 | 2000004 | 3976108 | 6976115 | 1 |
| `temps` | 2.1 | 2.47 | 78.2 | 3.69 | 11.0 | 2.41 | 2508 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 1 |
| `tree_twice` | 57.8 | 1.39 | 387.3 | 0.50 | 244.0 | 1.50 | 79988 | 2000006 | 0 / 0 / 1000000 | 2000006 | 6000001 | 10000017 | 3000001 |

## Where the instructions went (before, at `5eceb88`)

Measured with a user-space counter of instructions, cycles, branch misses and front-end stalls
(`pc`, the counter `run.sh` uses when `perf` cannot count), the `--stats` counters and the emitted IR. `5eceb88` builds
the same code as `3a13d86`, at which the `final` measurement was taken (its numbers match).

- `generic_sum` (321.6 M instructions, 16.0 M `dup`s, 16.1 M `drop`s): the folds of `total` and
  `above` called `List.foldLeft`, which owns its list. `total` `dup`ed the list it borrows. Each
  step `dup`ed the tail, `drop`ped the cell, `dup`ed the step's closure and called it through its
  code pointer; the code `drop`ped its environment. That is 2 `dup`s, 2 `drop`s and an indirect
  call per element, over 8 M elements. Two causes: a loop (a function calling itself in tail
  position) borrowed nothing (`Consume.loops`), and a field read from a borrowed value was always
  `dup`ed.
- `rbset` (1189.9 M, 39.4 M `dup`s, 42.5 M `drop`s): `has` is such a loop; per level it `dup`ed
  both children, `drop`ped the node and then the child not taken, on a tree its caller keeps. Of
  its cycles in a separate run of the counter (348.8 M; not in the tables), 61.7 M were front-end
  stalls, with 3.5 M branch misses; removing most counts (below) did not change its cycles.
- `inversions` (577.1 M, 25.0 M `dup`s and as many `drop`s): per inner step the owned traversal
  of `rest` (`dup` tail, `drop` cell), the closure's `dup` and `drop`, and an indirect call to the
  step. `para` passes `rest` to its step as an owned argument, as every closure call does, so the
  inner fold owns it.
- `closures` (191.4 M, 9.8 M `dup`s): per application (3.2 M), a `dup` of the list cell's tail, of
  the fold's step closure and of the closure applied.
- `temps` (78.2 M) has no reference-count traffic (0 `dup`s): its cost is the `Box3` bumped on the frame per
  step, which these changes do not reach. `tree_twice` (633.3 M, 17.0 M `dup`s): the two folds of
  the kept tree and the step closures of `unfold`, `map` and the folds.

## What changed

1. **Borrowing in loops** (`0c2815a`): a counted field read from a borrowed value is borrowed too
   (`Rc.lentFields`), counted only where it is consumed; a loop borrows a parameter when every self
   call in tail position passes back a borrowed value there (`Consume.inLoop`); an argument the
   caller itself borrows counts as alive after the call, like one the caller uses later
   (`Consume.grow`); a parameter with an exclusive part stays owned.
2. **Known steps** (`0ec464f`): a loop given a closure built at the call (its code known), which it
   only calls or hands on, is specialised to that code (named `g@k:code` in the IR) and calls a
   typed copy of the lambda's body (`code@direct`) directly: clang inlines it, and the closure's
   environment is borrowed, or removed when unused. The layer a list `unfold`'s step returns then
   fits Frames' `#frame` rule and is bumped in the loop's frame (by default; with
   `--no-specialise` it holds a slot and stays on the heap). A tree's `unfold` step is already
   inlined by `Fusion` (layout work), so it has no layer; `Steps` still copies the tree's folds
   for their steps. Applies in every mode; the copies are not charged to the clone budget.

## Composition with the layout and range work (default mode)

| Program | instr: base / now (M) | cycles ×C: base / now | dups: base / now |
|---|---:|---:|---:|
| `bintrees` | 341.5 / 192.6 | 2.18 / 1.57 | 10,485,751 / 2,097,150 |
| `scratch_tree` | 390.5 / 210.7 | 0.81 / 0.54 | 12,620,000 / 2,520,000 |
| `tree_twice` | 510.3 / 387.3 | 1.52 / 1.44 | 14,000,001 / 6,000,001 |
| `pairs` | 166.5 / 166.2 | 0.49 / 0.50 | 7,010,401 / 4,005,400 |

Base is `runtime-2026-11-24-layout.md`. The tree programs gain from both: layout's inlined
`unfold` step makes one cell per node and no layer, so `Steps`' `#frame` placement has nothing to
place there (0 frame cells), while the folds of the tree are copied for their steps and borrow the
tree on its first traversal. Against `Steps` alone (measured before the rebase, at `89115b9`, not kept: 1.83, 0.57 and
1.50 × C cycles), the trees are also better: `bintrees` 1.57, `scratch_tree` 0.54, `tree_twice` 1.44.
`pairs` is equal within noise to layout alone (instructions 166.5 → 166.2, 3 M fewer `dup`s; cycles
27.0 → 27.7 M in this run). `fresh_map` and `list_pipeline` fuse after the range work (5
allocations, 1.00 and 1.03 × C, as in `runtime-2026-11-24-ranges.md`): `Steps` changes nothing there.

## Before (`final`, `3a13d86`) and after, default mode

| Program | before instr (M) | after instr (M) | before cycles ×C | after cycles ×C | before dups | after dups |
|---|---:|---:|---:|---:|---:|---:|
| `generic_sum` | 321.6 | 48.6 | 1.98 | 0.99 | 16,040,803 | 20,000 |
| `inversions` | 577.1 | 264.3 | 2.36 | 1.34 | 25,030,001 | 12,522,500 |
| `rbset` | 1189.9 | 865.7 | 1.60 | 1.61 | 39,422,232 | 17,473,116 |
| `closures` | 191.4 | 145.0 | 1.36 | 1.21 | 9,800,065 | 3,200,048 |
| `bintrees` | 389.8 | 192.6 | 2.47 | 1.57 | 13,631,477 | 2,097,150 |
| `tree_twice` | 633.3 | 387.3 | 1.69 | 1.44 | 17,000,002 | 6,000,001 |
| `scratch_tree` | 448.5 | 210.7 | 0.94 | 0.54 | 16,420,000 | 2,520,000 |
| `fresh_map` | 546.4 | 40.2 | 3.25 | 1.00 | 14,000,200 | 0 |
| `list_pipeline` | 774.4 | 36.2 | 5.97 | 1.03 | 20,000,200 | 0 |
| `temps` | 78.2 | 78.2 | 2.41 | 2.41 | 0 | 0 |

`generic_sum --no-specialise`: 493.7 →
493.0 M instructions, 3.35 → 3.21 × C cycles: its folds go through the `Folding` table (see below).
Against the `final` measurement at `3a13d86`, no program of the 18, in either mode,
regressed in instructions, allocations, `dup`s, `drop`s or witness calls. Cycles: every program is
better or within 0.01 ×C (`points` 0.42 → 0.43 and `rbset` 1.60 → 1.61 by default, `temps`
2.40 → 2.41 with `--no-specialise`); `strings` rose 175.1 → 178.1 M cycles (+1.7%) while its C
version rose too. The layout report already measured run-to-run spreads of this size, so this is
probably noise; wall times rose with the C ones under the load (`nat_loop` 6.5 → 9.4 ms, its C
5.3 → 7.9 ms).

## Not built

- **`para`'s rest borrowed** (`inversions`): 12.5 M `dup`s and as many `drop`s remain (see
  `inversions` above); through `code@direct` the parameter stays owned, because its argument, a
  field `dup`ed out of `paraUp`'s owned stack cell, dies at the call. Removing it needs a field of
  an owned cell to be borrowed while the cell is kept alive across the call, decided in `Consume`
  and `Rc` together. Estimate, not measured: 12.5 M `dup`s and 12.5 M `drop`s at 4 to 5
  instructions each, 100 to 125 M of the 264 M instructions.
- **The table convention** (`generic_sum --no-specialise`, 108 M cycles against 33 M by default):
  12.06 M witness calls, 16 M `dup`s and `drop`s (the `Folding` table entry owns the list and calls
  the step through its closure). `Steps` copies only loops called directly; a fold through a table
  entry would need the entry specialised at a known table or a borrowed table-entry convention.
  Upper bound of the win: the 75 M cycles it costs over the default build.
- **A budget for the copies**: `Steps` copies are not charged to the clone budget
  (`spec/compilation_model.md` Rule CM5.3) and have no size limit. Whether the mandatory inlining
  of steps (`spec/type_system.md` Rule 7.4.b.2) covers them, or they should be charged, is for the
  language's owner to decide. Decided on 2026-11-24: `--max-step-inline-size=N` and
  `--no-step-copies`, copies up to N not charged
  (`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 16; not built).
- **Remaining `rbset` counts** (17.5 M `dup`s): on the insertion path (`ins`, `balL`, `balR`),
  which owns the tree to reuse its cells.
