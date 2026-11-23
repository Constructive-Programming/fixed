# Runtime baseline, 2026-11-23, set2

The runtime benchmarks of `bench/runtime` in each build mode, and the same algorithms in C.

- Commit: `bdbe596` (with local changes)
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
| `acc_loop` | 2000000 | 2235197 | 6.9 | 2444 | 34.2 | 32.5 |
| `bintrees` | 20 | 2097151 | 21.7 | 34676 | 401.1 | 83.2 |
| `closures` | 200000 16 | 464893 | 6.1 | 2508 | 68.2 | 28.9 |
| `fail_chain` | 10000 200 | 200 | 23.1 | 2508 | 711.0 | 105.6 |
| `fresh_map` | 10000 200 | 10050995000 | 22.9 | 2508 | 705.0 | 106.6 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 7.1 | 2452 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 10.6 | 2508 | 64.5 | 51.3 |
| `list_pipeline` | 10000 200 | 99998838 | 6.5 | 2472 | 34.2 | 31.3 |
| `nat_loop` | 10000 200 | 100385555 | 5.4 | 2520 | 23.2 | 26.2 |
| `pairs` | 5000 200 | 139698 | 11.6 | 2512 | 367.9 | 55.5 |
| `points` | 5000 200 | 491485 | 10.8 | 2508 | 357.8 | 49.7 |
| `rbset` | 200000 | 200000 | 50.0 | 11412 | 245.9 | 224.1 |
| `records` | 10000 100 | 2700000.000000466 | 11.6 | 2472 | 374.4 | 54.7 |
| `scratch_tree` | 6 20000 | 2540000 | 17.5 | 2508 | 413.7 | 80.3 |
| `shared_map` | 10000 200 | 10050995000 | 21.6 | 2508 | 704.4 | 97.8 |
| `strings` | 1000000 | 23892 | 26.9 | 2512 | 669.3 | 122.1 |
| `temps` | 2000000 | 6000005000000 | 1.0 | 2504 | 23.2 | 5.0 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 41.7 | 64376 | 770.4 | 163.2 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.8 | 0.98 | 35.2 | 1.03 | 32.3 | 0.99 | 2472 | 4 | 2000000 / 0 / 0 | 4 | 0 | 6 | 0 |
| `bintrees` | 42.4 | 1.95 | 330.0 | 0.82 | 166.7 | 2.00 | 34660 | 2097153 | 0 / 0 / 0 | 2097153 | 8388601 | 12582911 | 0 |
| `closures` | 9.0 | 1.48 | 254.6 | 3.73 | 43.5 | 1.50 | 2508 | 54 | 16 / 0 / 0 | 54 | 9800065 | 10000126 | 0 |
| `fail_chain` | 20.2 | 0.88 | 442.3 | 0.62 | 94.6 | 0.89 | 2520 | 4000405 | 2000000 / 0 / 0 | 4000405 | 7997000 | 11998209 | 0 |
| `fresh_map` | 31.3 | 1.37 | 586.4 | 0.83 | 143.6 | 1.35 | 2508 | 4000205 | 4000000 / 2000000 / 0 | 4000205 | 14000200 | 18001809 | 0 |
| `generic_sum` | 14.3 | 2.03 | 331.6 | 7.68 | 67.6 | 2.01 | 2512 | 40413 | 20000 / 0 / 0 | 40413 | 16040803 | 16081628 | 0 |
| `inversions` | 25.5 | 2.41 | 589.7 | 9.15 | 118.9 | 2.32 | 2444 | 20004 | 5000 / 0 / 0 | 20004 | 25030001 | 25050013 | 0 |
| `list_pipeline` | 7.0 | 1.07 | 37.2 | 1.09 | 32.7 | 1.04 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `nat_loop` | 5.6 | 1.03 | 23.2 | 1.00 | 26.4 | 1.00 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `pairs` | 13.2 | 1.13 | 336.6 | 0.91 | 58.6 | 1.06 | 2472 | 1872006 | 1005000 / 0 / 1000000 | 1872006 | 11020401 | 14036414 | 0 |
| `points` | 8.6 | 0.79 | 169.2 | 0.47 | 40.3 | 0.81 | 2512 | 1010006 | 1005000 / 0 / 1000000 | 1010006 | 5010201 | 6021014 | 0 |
| `rbset` | 123.4 | 2.47 | 1209.6 | 4.92 | 485.0 | 2.16 | 11168 | 2697986 | 199999 / 6083040 / 0 | 2697986 | 39422232 | 42520221 | 0 |
| `records` | 22.8 | 1.97 | 533.6 | 1.42 | 97.3 | 1.78 | 2676 | 3000105 | 2000000 / 2000000 / 0 | 3000105 | 13000100 | 17000909 | 0 |
| `scratch_tree` | 17.7 | 1.01 | 376.6 | 0.91 | 79.9 | 1.00 | 2520 | 2520005 | 0 / 0 / 0 | 2520005 | 10100000 | 15240009 | 0 |
| `shared_map` | 18.7 | 0.86 | 326.6 | 0.46 | 83.4 | 0.85 | 2508 | 2020006 | 2010000 / 0 / 2000000 | 2020006 | 10040202 | 12061016 | 0 |
| `strings` | 45.2 | 1.68 | 902.3 | 1.35 | 201.3 | 1.65 | 2512 | 2000004 | 1000000 / 0 / 0 | 2000004 | 3976108 | 6976115 | 0 |
| `temps` | 2.1 | 2.13 | 62.2 | 2.68 | 9.8 | 1.97 | 2472 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 0 |
| `tree_twice` | 146.1 | 3.50 | 648.3 | 0.84 | 370.4 | 2.27 | 79740 | 3000007 | 0 / 0 / 1000000 | 3000007 | 17000002 | 23000020 | 0 |

## Mode `no-specialise`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 7.0 | 1.01 | 102.2 | 2.99 | 31.3 | 0.96 | 2508 | 4 | 0 / 2000000 / 0 | 4 | 0 | 6 | 1 |
| `bintrees` | 63.7 | 2.93 | 355.2 | 0.88 | 160.9 | 1.93 | 34404 | 2097153 | 0 / 0 / 0 | 2097153 | 8388601 | 12582911 | 2097151 |
| `closures` | 12.2 | 2.01 | 275.4 | 4.04 | 55.3 | 1.91 | 2508 | 54 | 0 / 16 / 0 | 54 | 9800065 | 10000126 | 3200050 |
| `fail_chain` | 31.7 | 1.37 | 492.3 | 0.69 | 141.7 | 1.34 | 2508 | 4000405 | 0 / 2000000 / 0 | 4000405 | 7997000 | 11998209 | 7998602 |
| `fresh_map` | 53.3 | 2.33 | 672.4 | 0.95 | 237.1 | 2.22 | 2520 | 4000205 | 0 / 6000000 / 0 | 4000205 | 14000200 | 18001809 | 12000002 |
| `generic_sum` | 43.1 | 6.11 | 520.1 | 12.04 | 174.7 | 5.20 | 2508 | 40813 | 0 / 20000 / 0 | 40813 | 16040803 | 16081628 | 12060002 |
| `inversions` | 51.1 | 4.82 | 664.9 | 10.31 | 224.3 | 4.37 | 2520 | 20004 | 0 / 5000 / 0 | 20004 | 25030001 | 25050013 | 12527501 |
| `list_pipeline` | 7.4 | 1.13 | 37.2 | 1.09 | 33.2 | 1.06 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `nat_loop` | 6.2 | 1.13 | 23.2 | 1.00 | 27.0 | 1.03 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `pairs` | 17.5 | 1.50 | 362.7 | 0.99 | 78.2 | 1.41 | 2552 | 1872006 | 0 / 1005000 / 1000000 | 1872006 | 11020401 | 14036414 | 4872002 |
| `points` | 13.2 | 1.22 | 189.3 | 0.53 | 58.9 | 1.18 | 2452 | 1010006 | 0 / 1005000 / 1000000 | 1010006 | 5010201 | 6021014 | 3015002 |
| `rbset` | 152.6 | 3.05 | 1211.0 | 4.92 | 478.5 | 2.13 | 11384 | 2697986 | 0 / 6283039 / 0 | 2697986 | 39422232 | 42520221 | 1 |
| `records` | 29.3 | 2.53 | 576.6 | 1.54 | 125.5 | 2.30 | 2636 | 3000105 | 0 / 4000000 / 0 | 3000105 | 13000100 | 17000909 | 6000002 |
| `scratch_tree` | 19.6 | 1.12 | 405.7 | 0.98 | 86.5 | 1.08 | 2520 | 2520005 | 0 / 0 / 0 | 2520005 | 10100000 | 15240009 | 2520002 |
| `shared_map` | 29.8 | 1.38 | 366.9 | 0.52 | 117.1 | 1.20 | 2512 | 2020006 | 0 / 2010000 / 2000000 | 2020006 | 10040202 | 12061016 | 6040002 |
| `strings` | 40.9 | 1.52 | 907.3 | 1.36 | 188.4 | 1.54 | 2464 | 2000004 | 0 / 1000000 / 0 | 2000004 | 3976108 | 6976115 | 1 |
| `temps` | 2.0 | 1.95 | 62.2 | 2.68 | 9.2 | 1.83 | 2524 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 1 |
| `tree_twice` | 91.2 | 2.19 | 735.3 | 0.95 | 338.8 | 2.08 | 79720 | 3000007 | 0 / 0 / 1000000 | 3000007 | 17000002 | 23000020 | 6000001 |

## How the sizes reach a program

Every program begins with the same eight lines: a `data Parsed of (E, A)` that satisfies the
prelude's `Result` (the prelude has the capability but no data type for it), `parse`, which is
`builtin.parseU64`, and `readSize() = parse(Console.readLine()).fold((n) -> n, (_) -> 0)`. Each line
of `<program>.input` is one size; `run.sh` and the test harness (`EmitSuite`, `FrameSuite`) feed the
file on standard input. Reading is inside the timed region (`wall_ns` runs from `main`'s start), and
costs per line one `getline`, the line's string and the `Parsed` cell (2 allocations), and with
`--no-specialise` one witness call: microseconds, against runs of 2 ms and more. The language has no
command-line arguments and no integer conversion; `points`, `pairs` and `generic_sum` count a `u64`
into a `u32` once (`narrow`, a fused `Nat` loop) outside the rounds. A line that is not a number
reads as 0, so the output differs from `.expected` and both the runner and the tests stop.

## The work is done at run time

Instructions of the plain default build (`perf stat`, user space, whole process) at the committed
input, with the first line grown (doubled, or one more for a depth), and with the second line
doubled. Every program scales with each of its sizes; before this set, `nat_loop`, `list_pipeline`
and `acc_loop` ran 0.19 M instructions at any size (the answer was computed by `clang`), `points`
5.7 M and `temps` 62.2 M.

| Program | Base input | Instructions | Line 1 grown | Instructions | Line 2 doubled | Instructions |
|---|---|---:|---|---:|---|---:|
| `acc_loop` | 2000000 | 35.2 M | 4000000 | 70.2 M | | |
| `bintrees` | 20 | 330.0 M | 21 | 659.8 M | | |
| `closures` | 200000 16 | 254.6 M | 400000 | 509.0 M | 32 | 499.4 M |
| `fail_chain` | 10000 200 | 442.3 M | 20000 | 884.5 M | 400 | 884.2 M |
| `fresh_map` | 10000 200 | 586.4 M | 20000 | 1172.6 M | 400 | 1172.4 M |
| `generic_sum` | 10000 200 | 331.6 M | 20000 | 663.0 M | 400 | 659.7 M |
| `inversions` | 5000 | 589.7 M | 10000 | 2354.2 M (n²) | | |
| `list_pipeline` | 10000 200 | 37.2 M | 20000 | 74.2 M | 400 | 74.2 M |
| `nat_loop` | 10000 200 | 23.2 M | 20000 | 46.2 M | 400 | 46.2 M |
| `pairs` | 5000 200 | 336.6 M | 10000 | 672.9 M | 400 | 671.3 M |
| `points` | 5000 200 | 169.2 M | 10000 | 338.2 M | 400 | 337.2 M |
| `rbset` | 200000 | 1209.6 M | 400000 | 2610.4 M (n log n) | | |
| `records` | 10000 100 | 533.6 M | 20000 | 1067.0 M | 200 | 1066.6 M |
| `scratch_tree` | 6 20000 | 376.6 M | 7 | 757.4 M | 40000 | 752.9 M |
| `shared_map` | 10000 200 | 326.6 M | 20000 | 653.0 M | 400 | 650.6 M |
| `strings` | 1000000 | 902.3 M | 2000000 | 1820.1 M | | |
| `temps` | 2000000 | 62.2 M | 4000000 | 124.2 M | | |
| `tree_twice` | 1000000 | 648.3 M | 2000000 | 1296.4 M | | |

`nat_loop`, `list_pipeline` and `acc_loop` now fold a checksum (`(acc * 31 + x) % 1000003`) instead
of a count or a sum: with the sizes at run time `clang` still replaced an adding loop by its closed
form (scalar evolution), and the instruction count did not move with the input. The checksum of
`nat_loop` and `list_pipeline` starts at the round's index, so no round repeats another's work.
`points` now keeps its list and maps it each round (its fused loop of 5.7 instructions a point
measured no immediate); it is the counterpart of `pairs`.

## Reading

The C versions (`bench/runtime/c`) build the structure where Fixed must build it and use a counted
loop where Rule 7.4.b.1 guarantees fusion; each file says where it differs. Their instructions are
dominated by glibc's `malloc` and `free` where they allocate: freeing a whole list overflows its
per-thread cache (7 cells a size), and each pair then costs about 300 instructions in coalescing
(`perf record` of `fresh_map`: 85–90% of the cycles in `_int_malloc`, `free` and chunk merging). So the
instruction ratio flatters Fixed's free lists; the cycle and wall ratios are the ones to read.
Ratios are of cycles in the default build unless said. The machine is shared with other agents
(load average 10 to 15 during the run): cycle ratios moved by up to 0.6 between two runs of this
set for the tree programs (`rbset` 1.55 and 2.16, `tree_twice` 1.75 and 2.27), by 0.1 or less
for the others; instructions do not move.

- **Fused loops at par.** `nat_loop` 1.00 (cycles), `list_pipeline` 1.04, `acc_loop` 0.99: the fused
  loop is the C loop; `acc_loop`'s `Acc` is reused in place, and with `--no-specialise` the reuse
  goes through an `rc == 1` test, 3 × the instructions but the same cycles (the test predicts).
  These are now controls: a regression in fusion or in the loop it emits shows here.
- **Lists that must exist.** `fail_chain` 0.89, `shared_map` 0.85, `scratch_tree` 1.00, `fresh_map`
  1.35, `records` 1.78, `points` 0.81, `pairs` 1.06 (cycles). Fixed's size-class free lists beat
  `malloc` per cell; it loses where it does more passes: `map` builds in reverse and reverses in
  place (`fresh_map`, `records`: the second pass is what destination passing removes, Phase 4.2),
  and `records` allocates the `Order` as its own cell where C has it inline (inline layout).
  `pairs` against `points`: the same work with a tuple and a `Maybe` instead of an immediate `P`
  costs 1.87 M allocations instead of 1.01 M and 1.45 × the cycles: the target for immediates in
  parameterised containers.
- **Trees.** `bintrees` 2.00, `tree_twice` 2.27, `rbset` 2.16. Fewer instructions than C in the
  first two but about 2.0 × and 2.3 × the cycles: a Fixed tree cell is larger (header and descriptor) and the
  derived `unfold` and `fold` of a tree take one native frame per level with `dup`/`drop` on each
  child; peak RSS is the same as C's in `bintrees` (34 MB), and 80 MB against 64 MB in `tree_twice`. `rbset` makes 4.9 × C's
  instructions: 39 M `dup`s and 43 M `drop`s for 200,000 insertions and 600,000 lookups (borrowing
  in `has` and `isRed` would remove most), and a new cell for each black node on an insertion path,
  2.5 M, because `balL`/`balR` cannot take the cell `ins` released (reuse across a call). `bintrees`
  and `scratch_tree` are the targets of the fusion of a fold over a parameter (another agent's work,
  which will remove their trees); `tree_twice` and `rbset` keep their trees after it.
- **Closures in data.** `closures` 1.50 (cycles), 3.7 × the instructions: each application is two
  indirect calls where C makes one (the fold's step, a lambda that `foldLeft` does not inline, then
  the stored closure), and the closure cell and the list's cells are `dup`ed and `drop`ed (9.8 M
  `dup`s for 3.2 M calls). Targets: specialising `fold` to a known step, borrowing a list folded in
  place, and calling a closure without taking a reference.
- **Generic code at two types.** `generic_sum` 2.01 by default (each type's clone runs; the overhead
  is an indirect call per element to the fold's step, which `foldLeft` does not inline, and the
  per-element `dup`/`drop` of a borrowed list, 16 M of each), 5.20 with `--no-specialise`
  (12 M witness calls: the table-call convention costs 2.6 × the cycles of the clones). The first benchmark of
  plan items 1–2.
- **Para.** `inversions` 2.32 by default, 4.37 with `--no-specialise`: 47 instructions per inner
  step against C's 5: an indirect call per step to the fold's step (a lambda `foldLeft` does not
  inline, about half the samples), `dup`/`drop` (25 M each) of the rest's cells and of the closure,
  and a closure allocated per element. Targets: specialising `fold` to a known step, and borrowing
  in a fold over a parameter that is not consumed.
- **Strings.** `strings` 1.65: two strings per key (`show`, then `concat`) against C's one
  `snprintf`, and `<` then `==` where C compares once; most of either side is `snprintf`.
- **Frames.** `temps` 1.97: the `Box3` is bumped on the loop's frame and reset, where C keeps it in
  registers; target: scalar replacement of a frame cell that does not escape.

Not in the set: an effect handler that resumes (`resume` is `B005`, and an operation that is not
abortive `B002`). Also not built and worked around: nested constructor patterns (`B005`; `rbset`
matches one level at a time), the ascription `e is T` of Rule 5.11 (parse error; `readSize` goes
through a function's declared result), and integer conversions (`narrow`).
