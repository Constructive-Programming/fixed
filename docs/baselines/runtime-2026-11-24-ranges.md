# Runtime baseline, 2026-11-24, ranges

The element premise of the range prover (`spec/effects.md` Rule E3.6.d, item 4), against the
`final` report (`docs/baselines/runtime-2026-11-23-final.md`, commit `38c6852`, the arithmetic
effects as built). Produced by `NAME=ranges bench/runtime/run.sh 5` at commit `c2e6b04` (the
machine's clock read 2026-11-23). Load average 2.7 at the start, up to 5.7 during the run (other
agents at work; 16 cores, 32 threads): instructions are exact; cycles and wall time vary, most for
memory-bound programs.

## What changed

- **The mechanism.** A lambda passed as the `map` function or the left fold's step of a `List`
  whose builder is in view takes its element's range as a premise. The lists seen: `List.unfold`
  whose step builds `List.Cons(h, …)` in one place (the element is `h`, under the step's conditions), `map`
  with a lambda (the element is its body), a `let` of such a list, a call of a builder `fn`
  (its parameters equal the call's arguments). The producer's own bindings are renamed apart for
  each premise, so two elements are never taken as one value; the bindings in scope around the
  lambda are shared. Code: `typer/Ranges.scala` (`elementArg`, `lambda`, `mapped`, `built`,
  `builder`, `builderCall`, `Goal.element`).
- **What the programs write.** `list_pipeline`: `x < n` does not bound `x * 3` while `n` comes from
  the input, so `pipeline` guards it: `if n > 18446744073709551615 / 3: Overflow.overflow() else:
  …`. The guard performs `Overflow` for exactly the `n` for which `x * 3` or `x * 3 + 1` would
  overflow, only before the first element instead of at it (and its panic reports no source
  position: an operation called by name has none). `fresh_map`: `x + 1` needs no guard (`x < n`
  gives `x + 1 <= n`), but the `map` was inside `bump_sum`, over its parameter, whose elements the typer cannot see; the `map`
  now stands at the call, `checksum(upto(n).map((x) -> x + 1), i)`, and `checksum` only folds.
  Results, `.expected` files and C versions are unchanged.
- **Accumulators.** The folds' steps (`(acc * 31 + x) % 1000003`) keep their checked `*` and `+`:
  the accumulator has no range (it starts from a parameter). They do not block fusion: condition 4
  of Rule 7.4.b.1 is about the `unfold`'s step and the `map` functions only. In `fresh_map` they
  cost 7.0 M instructions: the same program with `a.wrappingMul(31).wrappingAdd(x)` in the fold
  runs 33.25 M (C: 33.2 M), against 40.24 M, at the same 32.3 M cycles (measured with
  `/var/tmp/fixed-hdr/tools/pc`, default build). In `list_pipeline` the same change costs nothing
  (36.20 M against 36.19 M): there clang's loop absorbs the checks. Dropping them needs the
  `wrapping…` members (or `a` reduced first); the benchmark keeps the checked fold.

| Program | Mode | Instr. (M) final → ranges | ×C | Cycles (M) final → ranges | ×C | Allocations |
|---|---|---:|---:|---:|---:|---:|
| `list_pipeline` | default | 774.4 → 36.2 | 22.65 → 1.06 | 186.7 → 32.3 | 5.97 → 1.03 | 4,000,205 → 5 |
| `list_pipeline` | `--no-specialise` | 798.4 → 36.2 | 23.35 → 1.06 | 188.1 → 32.3 | 6.02 → 1.03 | 4,000,205 → 5 |
| `fresh_map` | default | 546.4 → 40.2 | 16.46 → 1.21 | 104.9 → 32.3 | 3.25 → 1.00 | 4,000,205 → 5 |
| `fresh_map` | `--no-specialise` | 564.4 → 40.2 | 17.01 → 1.21 | 109.8 → 32.3 | 3.40 → 1.00 | 4,000,205 → 5 |

Against `f08fa29`, before the arithmetic effects: both are back to 32.3 M cycles; in instructions
`list_pipeline` is 1 M below (37.2 M) and `fresh_map` 7 M (21%) above (33.2 M), the accumulator's
checks.

Every other benchmark executes the same number of instructions as in `final`, in both modes, with
the same allocation, reuse, `dup` and `drop` counts. Cycles differ by more than 5% in four rows,
none of whose code changed: `bintrees`, memory-bound (231.7 → 280.6 M default, 218.1 → 274.9 M
`--no-specialise`, +21% and +26%; the arithmetic report noted ±20% between runs), `tree_twice`
default, memory-bound (278.2 → 334.7 M), and `closures` default (40.2 → 44.3 M; 40.0 M
unchanged in `--no-specialise`), load.

## Not built

- The element premise of a list other than these: a parameter, a field, a list returned by a
  function that is not a builder, a `fn` whose body is only a call of a builder (`fn f(n) =
  upto(n)` is not itself a builder), an `unfold` whose step builds `Cons` in more than one place,
  a `map` whose function is not a lambda, `foldRight` and the derived `fold`.
- A builder is seen only at calls typed after it: bodies are typed in declaration order, so a
  builder declared after its caller gives no premise (pinned by a test). The owner decided on
  2026-11-24 that typing and proving repeat until no row changes, so that a row does not depend on
  the order of declarations (`docs/decisions/P6-resolution-round-2026-11-20.md`, round of
  2026-11-24, item 7; not built).
- Refinements as premises and `E107`: still not built, as in `final`.

## Measured tables

The runtime benchmarks of `bench/runtime` in each build mode, and the same algorithms in C.

- Commit: `c2e6b04`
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
| `acc_loop` | 2000000 | 2235197 | 6.7 | 2472 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 23.9 | 34660 | 425.2 | 93.6 |
| `closures` | 200000 16 | 464893 | 6.1 | 2520 | 68.2 | 29.4 |
| `fail_chain` | 20 100000 | 49999629147 | 2.4 | 2508 | 22.8 | 11.9 |
| `fresh_map` | 10000 200 | 150774781 | 6.7 | 2460 | 33.2 | 32.3 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 7.0 | 2464 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 10.7 | 2508 | 64.5 | 51.3 |
| `list_pipeline` | 10000 200 | 99998838 | 6.6 | 2512 | 34.2 | 31.2 |
| `nat_loop` | 10000 200 | 100385555 | 5.4 | 2508 | 23.2 | 26.2 |
| `pairs` | 5000 200 | 139698 | 11.9 | 2568 | 367.9 | 57.0 |
| `points` | 5000 200 | 491485 | 10.4 | 2508 | 357.8 | 49.8 |
| `rbset` | 200000 | 200000 | 46.0 | 11136 | 245.6 | 218.0 |
| `records` | 10000 100 | 2871480.000000211 | 0.7 | 2540 | 16.7 | 3.4 |
| `scratch_tree` | 6 20000 | 2660000 | 19.6 | 2460 | 442.9 | 93.8 |
| `shared_map` | 10000 200 | 150774781 | 22.3 | 2508 | 728.4 | 100.7 |
| `strings` | 1000000 | 23892 | 25.1 | 2456 | 669.3 | 124.7 |
| `temps` | 2000000 | 6000005000000 | 0.9 | 2452 | 21.2 | 4.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 55.8 | 63072 | 773.9 | 193.4 |

## Mode `default`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.4 | 0.95 | 44.2 | 1.29 | 30.3 | 0.94 | 2528 | 4 | 2000000 / 0 / 0 | 4 | 0 | 6 | 0 |
| `bintrees` | 63.4 | 2.65 | 389.8 | 0.92 | 280.6 | 3.00 | 34696 | 2097156 | 0 / 0 / 0 | 2097156 | 13631477 | 17825793 | 0 |
| `closures` | 9.4 | 1.53 | 191.4 | 2.81 | 44.3 | 1.50 | 2464 | 54 | 16 / 0 / 0 | 54 | 9800065 | 10000126 | 0 |
| `fail_chain` | 1.9 | 0.78 | 23.8 | 1.04 | 9.2 | 0.77 | 2472 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `fresh_map` | 6.7 | 1.00 | 40.2 | 1.21 | 32.3 | 1.00 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `generic_sum` | 13.9 | 2.00 | 321.6 | 7.45 | 65.7 | 1.96 | 2508 | 40413 | 20000 / 0 / 0 | 40413 | 16040803 | 16081628 | 0 |
| `inversions` | 25.6 | 2.38 | 577.1 | 8.95 | 121.0 | 2.36 | 2328 | 20004 | 5000 / 0 / 0 | 20004 | 25030001 | 25050013 | 0 |
| `list_pipeline` | 6.7 | 1.01 | 36.2 | 1.06 | 32.3 | 1.03 | 2452 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `nat_loop` | 6.9 | 1.28 | 32.2 | 1.39 | 33.5 | 1.27 | 2520 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `pairs` | 10.4 | 0.87 | 308.2 | 0.84 | 48.3 | 0.85 | 2388 | 1872006 | 1005000 / 0 / 1000000 | 1872006 | 11020401 | 14036414 | 0 |
| `points` | 4.4 | 0.42 | 143.2 | 0.40 | 21.3 | 0.43 | 2512 | 1010006 | 1005000 / 0 / 1000000 | 1010006 | 5010201 | 6021014 | 0 |
| `rbset` | 74.0 | 1.61 | 1189.9 | 4.84 | 345.5 | 1.59 | 10892 | 2697986 | 199999 / 6083040 / 0 | 2697986 | 39422232 | 42520221 | 0 |
| `records` | 2.5 | 3.81 | 73.3 | 4.37 | 12.3 | 3.63 | 2540 | 1000005 | 1000000 / 0 / 0 | 1000005 | 2000000 | 4000009 | 0 |
| `scratch_tree` | 18.6 | 0.95 | 448.5 | 1.01 | 89.6 | 0.95 | 2520 | 2520005 | 0 / 0 / 0 | 2520005 | 16420000 | 21600009 | 0 |
| `shared_map` | 14.8 | 0.67 | 346.6 | 0.47 | 67.2 | 0.67 | 2508 | 2020006 | 2010000 / 0 / 2000000 | 2020006 | 10040202 | 12061016 | 0 |
| `strings` | 37.7 | 1.50 | 864.3 | 1.29 | 179.9 | 1.44 | 2508 | 2000004 | 1000000 / 0 / 0 | 2000004 | 3976108 | 6976115 | 0 |
| `temps` | 2.3 | 2.46 | 78.2 | 3.69 | 11.0 | 2.41 | 2464 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 0 |
| `tree_twice` | 84.2 | 1.51 | 633.3 | 0.82 | 334.7 | 1.73 | 79504 | 3000007 | 0 / 0 / 1000000 | 3000007 | 17000002 | 23000020 | 0 |

## Mode `no-specialise`

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.2 | 0.93 | 44.2 | 1.29 | 30.3 | 0.94 | 2508 | 4 | 0 / 2000000 / 0 | 4 | 0 | 6 | 1 |
| `bintrees` | 62.4 | 2.61 | 389.8 | 0.92 | 274.9 | 2.94 | 34212 | 2097156 | 0 / 0 / 0 | 2097156 | 13631477 | 17825793 | 2097151 |
| `closures` | 8.3 | 1.36 | 191.4 | 2.81 | 40.0 | 1.36 | 2528 | 54 | 0 / 16 / 0 | 54 | 9800065 | 10000126 | 3200050 |
| `fail_chain` | 1.8 | 0.76 | 23.8 | 1.04 | 9.2 | 0.77 | 2464 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `fresh_map` | 6.3 | 0.94 | 40.2 | 1.21 | 32.3 | 1.00 | 2472 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `generic_sum` | 22.7 | 3.26 | 493.7 | 11.43 | 113.6 | 3.38 | 2520 | 40813 | 0 / 20000 / 0 | 40813 | 16040803 | 16081628 | 12060002 |
| `inversions` | 25.1 | 2.34 | 577.1 | 8.95 | 121.5 | 2.37 | 2472 | 20004 | 0 / 5000 / 0 | 20004 | 25030001 | 25050013 | 12527501 |
| `list_pipeline` | 6.4 | 0.98 | 36.2 | 1.06 | 32.3 | 1.03 | 2508 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `nat_loop` | 6.5 | 1.22 | 32.2 | 1.39 | 33.5 | 1.27 | 2452 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `pairs` | 11.6 | 0.97 | 341.0 | 0.93 | 57.1 | 1.00 | 2508 | 1872006 | 0 / 1005000 / 1000000 | 1872006 | 11020401 | 14036414 | 4872002 |
| `points` | 4.4 | 0.42 | 148.2 | 0.41 | 22.3 | 0.45 | 2528 | 1010006 | 0 / 1005000 / 1000000 | 1010006 | 5010201 | 6021014 | 3015002 |
| `rbset` | 69.9 | 1.52 | 1166.8 | 4.75 | 343.5 | 1.58 | 11136 | 2697986 | 0 / 6283039 / 0 | 2697986 | 39422232 | 42520221 | 1 |
| `records` | 2.7 | 4.14 | 73.3 | 4.37 | 12.3 | 3.63 | 2508 | 1000005 | 0 / 1000000 / 0 | 1000005 | 2000000 | 4000009 | 2 |
| `scratch_tree` | 19.6 | 1.00 | 448.5 | 1.01 | 88.4 | 0.94 | 2464 | 2520005 | 0 / 0 / 0 | 2520005 | 16420000 | 21600009 | 2520002 |
| `shared_map` | 13.6 | 0.61 | 354.7 | 0.49 | 66.4 | 0.66 | 2488 | 2020006 | 0 / 2010000 / 2000000 | 2020006 | 10040202 | 12061016 | 6040002 |
| `strings` | 35.2 | 1.40 | 869.3 | 1.30 | 177.8 | 1.42 | 2512 | 2000004 | 0 / 1000000 / 0 | 2000004 | 3976108 | 6976115 | 1 |
| `temps` | 2.1 | 2.29 | 78.2 | 3.69 | 11.0 | 2.41 | 2508 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 1 |
| `tree_twice` | 69.0 | 1.24 | 631.3 | 0.81 | 284.9 | 1.47 | 79984 | 3000007 | 0 / 0 / 1000000 | 3000007 | 17000002 | 23000020 | 6000001 |
