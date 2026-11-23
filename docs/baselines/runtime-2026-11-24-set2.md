# Runtime baseline, set2 (measured 2026-11-23)

The runtime benchmarks of `bench/runtime` in each build mode, and the same algorithms in C.

- Commit: `ae288a9`
- Machine: Linux 7.2.15-gentoo-x86_64 x86_64, AMD RYZEN AI MAX+ 395 w/ Radeon 8060S
- Toolchain: clang version 22.1.8, `clang -O2` for the Fixed programs and for the C ones (`bench/runtime/c`)
- Input: each program reads its sizes from standard input (`<program>.input`, one number a line), shown in the Input column.
- Wall time: best of 7 runs of the plain build (`fixed ship`, no counters), measured from `main` start to end (no process start-up; reading the input is included and costs microseconds). The C programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up, about 0.19 M instructions, included), the least of 7 runs, by `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test failed (the cell is dropped, a fresh one allocated).

## C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `acc_loop` | 2000000 | 2235197 | 6.5 | 2472 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 22.9 | 34672 | 425.2 | 93.3 |
| `closures` | 200000 16 | 464893 | 5.7 | 2520 | 68.2 | 28.9 |
| `fail_chain` | 20 100000 | 49999629147 | 2.3 | 2508 | 22.8 | 11.9 |
| `fresh_map` | 10000 200 | 150774781 | 6.5 | 2508 | 33.2 | 32.2 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 6.8 | 2508 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 11.0 | 2472 | 64.5 | 51.4 |
| `list_pipeline` | 10000 200 | 99998838 | 6.8 | 2508 | 34.2 | 31.2 |
| `nat_loop` | 10000 200 | 100385555 | 5.2 | 2508 | 23.2 | 26.2 |
| `pairs` | 5000 200 | 139698 | 11.7 | 2524 | 367.9 | 55.6 |
| `points` | 5000 200 | 491485 | 9.8 | 2520 | 357.8 | 48.9 |
| `rbset` | 200000 | 200000 | 45.0 | 11112 | 245.9 | 212.3 |
| `records` | 10000 100 | 2871480.000000211 | 0.6 | 2460 | 16.7 | 3.4 |
| `scratch_tree` | 6 20000 | 2660000 | 19.7 | 2464 | 442.9 | 93.6 |
| `shared_map` | 10000 200 | 150774781 | 21.0 | 2472 | 728.4 | 100.7 |
| `strings` | 1000000 | 23892 | 25.2 | 2472 | 669.3 | 122.8 |
| `temps` | 2000000 | 6000005000000 | 1.0 | 2508 | 23.2 | 5.0 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 42.6 | 64120 | 770.4 | 162.5 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.6 | 1.01 | 35.2 | 1.03 | 32.3 | 1.00 | 2508 | 4 | 2000000 / 0 / 0 | 4 | 0 | 6 | 0 |
| `bintrees` | 67.1 | 2.93 | 370.9 | 0.87 | 295.9 | 3.17 | 34684 | 2097156 | 0 / 0 / 0 | 2097156 | 13631477 | 17825793 | 0 |
| `closures` | 7.9 | 1.38 | 183.6 | 2.69 | 39.0 | 1.35 | 2508 | 54 | 16 / 0 / 0 | 54 | 9800065 | 10000126 | 0 |
| `fail_chain` | 1.9 | 0.82 | 27.3 | 1.20 | 9.5 | 0.80 | 2460 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `fresh_map` | 6.7 | 1.02 | 33.2 | 1.00 | 32.3 | 1.00 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `generic_sum` | 13.7 | 2.00 | 299.6 | 6.94 | 65.0 | 1.94 | 2508 | 40413 | 20000 / 0 / 0 | 40413 | 16040803 | 16081628 | 0 |
| `inversions` | 25.1 | 2.27 | 564.6 | 8.76 | 118.3 | 2.30 | 2512 | 20004 | 5000 / 0 / 0 | 20004 | 25030001 | 25050013 | 0 |
| `list_pipeline` | 6.7 | 0.97 | 37.2 | 1.09 | 32.3 | 1.03 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `nat_loop` | 5.2 | 0.99 | 23.2 | 1.00 | 26.2 | 1.00 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `pairs` | 9.5 | 0.81 | 282.4 | 0.77 | 46.1 | 0.83 | 2464 | 1872006 | 1005000 / 0 / 1000000 | 1872006 | 11020401 | 14036414 | 0 |
| `points` | 4.3 | 0.44 | 135.2 | 0.38 | 21.2 | 0.43 | 2508 | 1010006 | 1005000 / 0 / 1000000 | 1010006 | 5010201 | 6021014 | 0 |
| `rbset` | 75.1 | 1.67 | 1189.2 | 4.84 | 345.0 | 1.62 | 11400 | 2697986 | 199999 / 6083040 / 0 | 2697986 | 39422232 | 42520221 | 0 |
| `records` | 2.5 | 3.88 | 71.3 | 4.26 | 12.3 | 3.64 | 2520 | 1000005 | 1000000 / 0 / 0 | 1000005 | 2000000 | 4000009 | 0 |
| `scratch_tree` | 18.4 | 0.94 | 425.8 | 0.96 | 87.0 | 0.93 | 2508 | 2520005 | 0 / 0 / 0 | 2520005 | 16420000 | 21600009 | 0 |
| `shared_map` | 13.1 | 0.63 | 316.5 | 0.43 | 65.3 | 0.65 | 2508 | 2020006 | 2010000 / 0 / 2000000 | 2020006 | 10040202 | 12061016 | 0 |
| `strings` | 37.1 | 1.47 | 860.2 | 1.28 | 175.6 | 1.43 | 2512 | 2000004 | 1000000 / 0 / 0 | 2000004 | 3976108 | 6976115 | 0 |
| `temps` | 1.8 | 1.75 | 62.2 | 2.68 | 9.1 | 1.83 | 2528 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 0 |
| `tree_twice` | 71.3 | 1.67 | 604.3 | 0.78 | 297.4 | 1.83 | 79720 | 3000007 | 0 / 0 / 1000000 | 3000007 | 17000002 | 23000020 | 0 |

## Mode `no-specialise`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.6 | 1.01 | 35.2 | 1.03 | 32.3 | 1.00 | 2508 | 4 | 0 / 2000000 / 0 | 4 | 0 | 6 | 1 |
| `bintrees` | 59.8 | 2.61 | 370.9 | 0.87 | 282.8 | 3.03 | 34720 | 2097156 | 0 / 0 / 0 | 2097156 | 13631477 | 17825793 | 2097151 |
| `closures` | 8.1 | 1.42 | 183.6 | 2.69 | 39.1 | 1.35 | 2508 | 54 | 0 / 16 / 0 | 54 | 9800065 | 10000126 | 3200050 |
| `fail_chain` | 1.9 | 0.83 | 27.3 | 1.20 | 9.6 | 0.80 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `fresh_map` | 6.6 | 1.01 | 33.2 | 1.00 | 32.3 | 1.00 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `generic_sum` | 22.3 | 3.26 | 471.7 | 10.92 | 109.1 | 3.25 | 2528 | 40813 | 0 / 20000 / 0 | 40813 | 16040803 | 16081628 | 12060002 |
| `inversions` | 24.5 | 2.21 | 564.6 | 8.76 | 118.4 | 2.30 | 2508 | 20004 | 0 / 5000 / 0 | 20004 | 25030001 | 25050013 | 12527501 |
| `list_pipeline` | 6.3 | 0.92 | 37.2 | 1.09 | 32.3 | 1.03 | 2460 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `nat_loop` | 5.2 | 1.01 | 23.2 | 1.00 | 26.3 | 1.00 | 2464 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `pairs` | 12.6 | 1.07 | 334.5 | 0.91 | 57.3 | 1.03 | 2472 | 1872006 | 0 / 1005000 / 1000000 | 1872006 | 11020401 | 14036414 | 4872002 |
| `points` | 4.6 | 0.47 | 139.2 | 0.39 | 21.9 | 0.45 | 2508 | 1010006 | 0 / 1005000 / 1000000 | 1010006 | 5010201 | 6021014 | 3015002 |
| `rbset` | 66.8 | 1.49 | 1165.4 | 4.74 | 321.4 | 1.51 | 11404 | 2697986 | 0 / 6283039 / 0 | 2697986 | 39422232 | 42520221 | 1 |
| `records` | 2.5 | 3.91 | 71.3 | 4.26 | 12.3 | 3.64 | 2556 | 1000005 | 0 / 1000000 / 0 | 1000005 | 2000000 | 4000009 | 2 |
| `scratch_tree` | 18.3 | 0.93 | 425.8 | 0.96 | 88.7 | 0.95 | 2508 | 2520005 | 0 / 0 / 0 | 2520005 | 16420000 | 21600009 | 2520002 |
| `shared_map` | 13.2 | 0.63 | 324.6 | 0.44 | 65.8 | 0.65 | 2452 | 2020006 | 0 / 2010000 / 2000000 | 2020006 | 10040202 | 12061016 | 6040002 |
| `strings` | 36.7 | 1.46 | 864.3 | 1.29 | 176.7 | 1.44 | 2508 | 2000004 | 0 / 1000000 / 0 | 2000004 | 3976108 | 6976115 | 1 |
| `temps` | 1.9 | 1.83 | 62.2 | 2.68 | 9.1 | 1.83 | 2452 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 1 |
| `tree_twice` | 71.1 | 1.67 | 602.3 | 0.78 | 291.7 | 1.79 | 80004 | 3000007 | 0 / 0 / 1000000 | 3000007 | 17000002 | 23000020 | 6000001 |

The table was measured at `ae288a9`, on `kryptt/compiler-coverage-and-tasty` at `bfef8fe`
(internal linkage of program functions, fusion of a fold over a parameter); the machine is shared
with other agents (load average 5 to 25 during the run).

## How the sizes reach a program

Every program begins with the same eight lines: a `data Parsed of (E, A)` that satisfies the
prelude's `Result` (the prelude has the capability but no data type for it), `parse`, which is
`builtin.parseU64`, and `readSize() = parse(Console.readLine()).fold((n) -> n, (_) -> 0)`. Each line
of `<program>.input` is one size; `run.sh` and the test harness (`EmitSuite`, `FrameSuite`) feed the
file on standard input. Reading is inside the timed region (`wall_ns` runs from `main`'s start), and
costs per line one `getline`, the line's string and the `Parsed` cell (2 allocations), and with
`--no-specialise` one witness call: microseconds. The language has no command-line arguments and no
integer conversion; `points`, `pairs` and `generic_sum` count a `u64` into a `u32` once (`narrow`, a
fused `Nat` loop) outside the rounds. A line that is not a number reads as 0, so the output differs
from `.expected` and both the runner and the tests stop.

The arithmetic effects being built in parallel (`Overflow`, `DivideByZero`) will add effect rows to
these programs. No program relies on wrapping (sums are bounded, checksums are taken modulo
1,000,003, and the headers of `points` and `pairs` give the size up to which their `u32` sums fit).
Every `%` is by a nonzero constant except `i * 7919 % n` in `strings`, `inversions` and `rbset`,
which divides by the input size inside a loop that runs only when n > 0: those three will gain a
`DivideByZero` row or a proof. Rule 7.4.b.1's condition 4 asks an empty effect row of a fused step
and of every `map`, and says that integer arithmetic in a step must then be proved in range or the
site is not fused (`i + 1` in `upto`, `d - 1` in `make`): the numbers of the fused programs
(`nat_loop`, `list_pipeline`, `acc_loop`, `fail_chain`, `fresh_map`, `records`, `temps`) are the
ones to compare after that change.

## The work is done at run time

Instructions of the plain default build (`perf stat`, user space, whole process) at the committed
input, with the first line grown (doubled, or one more when it is a depth or `fail_chain`'s short
list), and with the second line doubled. Every program scales with each of its sizes.

| Program | Base input | Instructions | Line 1 grown | Instructions | Line 2 doubled | Instructions |
|---|---|---:|---|---:|---|---:|
| `acc_loop` | 2000000 | 35.2 M | 4000000 | 70.2 M | | |
| `bintrees` | 20 | 370.9 M | 21 | 741.6 M | | |
| `closures` | 200000 16 | 183.6 M | 400000 | 367.0 M | 32 | 361.2 M |
| `fail_chain` | 20 100000 | 27.3 M | 21 | 29.6 M | 200000 | 54.4 M |
| `fresh_map` | 10000 200 | 33.2 M | 20000 | 66.2 M | 400 | 66.2 M |
| `generic_sum` | 10000 200 | 299.6 M | 20000 | 598.9 M | 400 | 595.6 M |
| `inversions` | 5000 | 564.6 M | 10000 | 2254.0 M (n²) | | |
| `list_pipeline` | 10000 200 | 37.2 M | 20000 | 74.2 M | 400 | 74.2 M |
| `nat_loop` | 10000 200 | 23.2 M | 20000 | 46.2 M | 400 | 46.2 M |
| `pairs` | 5000 200 | 282.4 M | 10000 | 564.6 M | 400 | 562.9 M |
| `points` | 5000 200 | 135.2 M | 10000 | 270.2 M | 400 | 269.2 M |
| `rbset` | 200000 | 1189.2 M | 400000 | 2568.5 M (n log n) | | |
| `records` | 10000 100 | 71.3 M | 20000 | 142.2 M | 200 | 142.3 M |
| `scratch_tree` | 6 20000 | 425.8 M | 7 | 856.6 M | 40000 | 851.5 M |
| `shared_map` | 10000 200 | 316.5 M | 20000 | 632.9 M | 400 | 630.6 M |
| `strings` | 1000000 | 860.2 M | 2000000 | 1736.0 M | | |
| `temps` | 2000000 | 62.2 M | 4000000 | 124.2 M | | |
| `tree_twice` | 1000000 | 604.3 M | 2000000 | 1208.4 M | | |

Before this set, with constant sizes, `nat_loop`, `list_pipeline` and `acc_loop` ran 0.19 M
instructions at any size (`clang` computed the answer), `points` 5.7 M and `temps` 62.2 M. Sizes
at run time were not enough on their own: wherever a fused loop only adds, `clang` replaces it by
its closed form (scalar evolution), so those loops fold a checksum (`(acc * 31 + x) % 1000003`)
started at the round's index, and `fail_chain`'s abort carries its checksum to the handler (with a
constant payload, `clang` computed where the loop aborts and ran none of it).

## What each program measures now

Fusion of a fold over a parameter (`bfef8fe`) removed the structure of five programs. A program
whose point is a structure was changed so that the structure must exist; one whose point survives
in the fused loop says so in its header, and its C version is a counted loop.

| Program | Structure | Measures |
|---|---|---|
| `nat_loop`, `list_pipeline` | fused | the fused loop of a `Nat`, of a list with two `map`s (controls for fusion) |
| `acc_loop` | fused, one `Acc` | a record accumulator rebuilt in place each step |
| `temps` | fused, frame cells | a temporary placed on the loop's frame |
| `fail_chain` | fused (changed: n 20, r 100,000) | an abort every 12 steps caught by a handler; before, one abort per 10,000 elements of a list that no longer exists |
| `fresh_map` | fused (changed: no longer a list) | the fused counterpart of `shared_map`: what fusion saves; no longer a control for reuse |
| `records` | fused, an `Order` cell a step | record allocation and in-place rebuild; the list is gone, the `Order` cell is what inline layout would remove |
| `bintrees` | a tree (changed: two folds) | allocation, folding and freeing of 1 M nodes (2 M cells) |
| `scratch_tree` | a tree a step (changed: two folds) | a structure that does not outlive its step (frames, regions) |
| `tree_twice` | two trees | a `map` of a tree that stays |
| `rbset` | a tree | insertion with reuse on the path, lookups (pointer chasing) |
| `shared_map` | lists | `map` of a shared list (every reuse test fails) |
| `points`, `pairs` | lists | small values in list cells: an immediate `P` against tuples and `Maybe` |
| `closures` | a list of closures | calls through closures kept in data |
| `generic_sum` | two lists | bounded generic code at two types (clones, or tables with `--no-specialise`) |
| `inversions` | a list | `para`, a fold over a borrowed sub-list per element |
| `strings` | none | string building and comparison |

Trees built: `bintrees`, `scratch_tree`, `tree_twice`, `rbset`. Lists built: `shared_map`, `points`,
`pairs`, `closures`, `generic_sum`, `inversions`.

## Reading

The C versions (`bench/runtime/c`) build the structure where Fixed builds it and use a counted loop
where Fixed fuses; each file says where it differs. Their instructions are dominated by glibc's
`malloc` and `free` where they allocate: freeing a whole list overflows its per-thread cache (7
cells a size), and each pair then costs about 300 instructions in coalescing (`perf record` of the
earlier `fresh_map`: 85–90% of the cycles in `_int_malloc`, `free` and chunk merging). So the
instruction ratio flatters Fixed's free lists; the cycle and wall ratios are the ones to read.
Ratios below are of cycles in the default build unless said; on this shared machine cycle ratios of
the tree programs moved by up to 0.6 between runs of the set, the others by 0.1 or less.

- **Fused loops at par.** `nat_loop` 1.00, `list_pipeline` 1.03, `acc_loop` 1.00, `fresh_map` 1.00:
  the fused loop is the C loop. `fail_chain` 0.80: in both the abort is a loop exit (Fixed's handler
  and C's `attempt` are inlined into `main`); the difference is how clang shapes the same `% 1000003`
  chain (C's loop is unrolled twice). These are the controls: a regression in fusion, in its loop
  or in inlining shows here first. With internal linkage, `--no-specialise` now gives the same code
  for all of them except `acc_loop`, whose `Acc` reuse is tested there (a few instructions).
- **Record allocation.** `records` 3.64: C's loop has no allocation (scalar, unrolled twice: 3.4 M
  cycles for 1 M orders); Fixed allocates and frees an `Order` cell per order and rebuilds it in place (1 M
  reuses). Target: inline layout or scalar replacement of a record that does not escape.
- **Frames.** `temps` 1.83: the `Box3` is bumped on the loop's frame and reset, where C keeps it in
  registers; target: scalar replacement of a frame cell that does not escape.
- **Lists that must exist.** `shared_map` 0.65, `points` 0.43, `pairs` 0.83: Fixed's size-class free
  lists beat `malloc` per cell, and the more so the more cells a round frees. `pairs` against
  `points`: much the same work (`pairs` also folds its list a second time a round) with a tuple and
  a `Maybe` instead of an immediate `P` costs 1.87 M allocations instead of 1.01 M and 2.2 × the
  cycles (46.1 M against 21.2 M), 1.9 × once each is divided by its C version: the target for
  immediates in parameterised containers.
- **Trees.** `bintrees` 3.17, `scratch_tree` 0.93, `tree_twice` 1.83, `rbset` 1.62. Each `Node` is
  two cells (the layer its `unfold` step returns and the node), against one `malloc` in C, and the
  derived `unfold` and `fold` of a tree take a native frame per level with a `dup` and a `drop` per
  child (13.6 M `dup`s and 17.8 M `drop`s in `bintrees`). In `bintrees` both sides keep 1 M nodes
  alive (34.7 MB each), but Fixed takes 0.76 M last-level cache misses against C's 16 k, most on the
  load of a child to `dup` it in `Tree.fold`: the layer cells and the order in which the `unfold`
  places nodes. `scratch_tree` builds 63 nodes (126 cells) at a time and stays at par. `tree_twice` holds
  80 MB against C's 64 MB. `rbset` makes 4.8 × C's instructions: 39 M `dup`s and 43 M `drop`s for
  200,000 insertions and 600,000 lookups (borrowing in `has` and `isRed` would remove most), and a
  cell for each black node an insertion passes, 2.5 M, because `balL`/`balR` cannot take the cell
  `ins` released (reuse across a call). Targets: the layer cell, borrowing, tree-fold loops.
- **Closures in data.** `closures` 1.35 (2.7 × the instructions): the fold is inlined into `main` and
  each application is one indirect call, as in C; the difference is reference counting, an
  increment of the list cell and of the closure per call and a decrement inside each lambda (9.8 M
  `dup`s for 3.2 M calls). Target: borrowing a list folded in place and the closures in it.
- **Generic code at two types.** `generic_sum` 1.94 by default (each type's clone runs; the overhead
  is an indirect call per element to the fold's step and the per-element `dup`/`drop` of a borrowed
  list, 16 M of each), 3.25 with `--no-specialise` (12 M witness calls: the table-call convention
  costs 1.7 × the cycles of the clones). The first benchmark of plan items 1–2.
- **Para.** `inversions` 2.30 in both modes: 45 instructions per inner step against C's 5, an
  indirect call per step to the fold's step (a lambda `foldLeft` does not inline), `dup`/`drop`
  (25 M each) of the rest's cells and of the closure, and a closure allocated per element. Targets:
  specialising `fold` to a known step, borrowing in a fold over a parameter that is not consumed.
- **Strings.** `strings` 1.43: two strings per key (`show`, then `concat`) against C's one
  `snprintf`, and `<` then `==` where C compares once; most of either side is `snprintf`.

Not in the set: an effect handler that resumes (`resume` is `B005`, an operation that is not
abortive `B002`). Also not built and worked around: an abort with a scalar payload (`B005`;
`fail_chain` boxes it in a `Stop`, which is an immediate), nested constructor patterns (`B005`;
`rbset` matches one level at a time), the ascription `e is T` of Rule 5.11 (parse error;
`readSize` goes through a function's declared result), and integer conversions (`narrow`).
