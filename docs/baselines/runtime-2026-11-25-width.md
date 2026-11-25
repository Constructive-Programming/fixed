# Runtime baseline, 2026-11-25, width witnesses

The width witnesses and accessors of `spec/compilation_model.md` Rules CM4.1 and CM3.7 (branch
`s2-width`): a baseline version holds an instance of a parameterised type whose arguments it does not
know (`Maybe of A`) by the witnesses of those arguments, so such an instance is an immediate in clones
and baseline versions alike, and one reachable baseline version no longer makes every parameterised
instance a cell (P6, round of 2026-11-24, item 13).

- Base: `0d11b59`; new: the branch, uncommitted at measurement, same machine, same run.
- Checked again after the rebase onto `4708366` (prelude `ParseError`), base `4708366` against the
  rebased branch, for `pairs`, `generic_sum`, `points` and `acc_loop` in both modes: the same
  differences in instructions (within 15), allocations and witness calls as in the table below.
- Instructions and cycles: user space, the whole process, the least of 3 runs, by
  `/var/tmp/fixed-hdr/tools/pc`. Instructions are exact; the machine was loaded (load average 7 to
  11), so cycles carry noise of several percent: read them only where they move far. `generic_sum`
  and `pairs` with `--no-specialise` were run 5 more times, least of 5: 112.0 M to 148.7 M cycles
  and 38.6 M to 21.2 M cycles.
- Allocations and witness calls: the `--stats` build, run once. Every program prints its expected
  result in every build.

| Program | Mode | Instructions base (M) | new (M) | Cycles base (M) | new (M) | Allocations base | new | Witness calls base | new |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | no-specialise | 44.2 | 44.2 | 30.3 | 30.3 | 4 | 4 | 1 | 2 |
| `bintrees` | default | 203.1 | 203.1 | 56.6 | 56.4 | 1048581 | 1048581 | 0 | 0 |
| `bintrees` | no-specialise | 203.1 | 203.1 | 56.6 | 56.7 | 1048581 | 1048581 | 1 | 2 |
| `closures` | default | 145.0 | 145.0 | 35.7 | 36.0 | 54 | 54 | 0 | 0 |
| `closures` | no-specialise | 145.0 | 145.0 | 36.1 | 35.9 | 54 | 54 | 3200034 | 3200036 |
| `fail_chain` | default | 23.8 | 23.8 | 9.2 | 9.3 | 5 | 5 | 0 | 0 |
| `fail_chain` | no-specialise | 23.8 | 23.8 | 9.2 | 9.2 | 5 | 5 | 2 | 4 |
| `fresh_map` | default | 40.3 | 40.3 | 32.3 | 32.3 | 5 | 5 | 0 | 0 |
| `fresh_map` | no-specialise | 40.3 | 40.3 | 32.3 | 32.3 | 5 | 5 | 2 | 4 |
| `generic_sum` | default | 47.8 | 47.8 | 33.1 | 33.2 | 20413 | 20413 | 0 | 0 |
| `generic_sum` | no-specialise | 488.3 | 536.3 | 106.1 | 152.1 | 40813 | 40813 | 12040002 | 12040004 |
| `inversions` | default | 264.2 | 264.2 | 73.2 | 70.7 | 15004 | 15004 | 0 | 0 |
| `inversions` | no-specialise | 264.3 | 264.3 | 69.5 | 69.5 | 20004 | 20004 | 12522501 | 12522502 |
| `list_pipeline` | default | 36.2 | 36.2 | 32.3 | 32.3 | 5 | 5 | 0 | 0 |
| `list_pipeline` | no-specialise | 36.2 | 36.2 | 32.3 | 32.3 | 5 | 5 | 2 | 4 |
| `nat_loop` | default | 32.2 | 32.2 | 33.5 | 33.6 | 5 | 5 | 0 | 0 |
| `nat_loop` | no-specialise | 32.2 | 32.2 | 33.5 | 33.6 | 5 | 5 | 2 | 4 |
| `pairs` | default | 132.0 | 132.0 | 21.9 | 22.8 | 1005006 | 1005006 | 0 | 0 |
| `pairs` | no-specialise | 224.3 | 133.8 | 38.5 | 21.1 | 1872006 | 1010006 | 3867002 | 4867004 |
| `points` | default | 109.7 | 109.7 | 15.6 | 15.7 | 1005006 | 1005006 | 0 | 0 |
| `points` | no-specialise | 109.8 | 109.8 | 15.9 | 15.5 | 1010006 | 1010006 | 2010002 | 2010004 |
| `rbset` | default | 865.7 | 865.7 | 439.7 | 356.4 | 2697986 | 2697986 | 0 | 0 |
| `rbset` | no-specialise | 842.4 | 842.4 | 369.2 | 370.0 | 2697986 | 2697986 | 1 | 2 |
| `records` | default | 18.1 | 18.1 | 3.2 | 3.1 | 5 | 5 | 0 | 0 |
| `records` | no-specialise | 18.1 | 18.1 | 3.1 | 3.1 | 5 | 5 | 2 | 4 |
| `scratch_tree` | default | 219.7 | 219.7 | 51.1 | 51.6 | 1260005 | 1260005 | 0 | 0 |
| `scratch_tree` | no-specialise | 219.7 | 219.7 | 51.7 | 51.6 | 1260005 | 1260005 | 2 | 4 |
| `shared_map` | default | 225.5 | 225.5 | 49.0 | 50.9 | 2010006 | 2010006 | 0 | 0 |
| `shared_map` | no-specialise | 225.7 | 225.7 | 52.3 | 46.7 | 2020006 | 2020006 | 4030002 | 4030004 |
| `strings` | default | 864.3 | 864.3 | 187.2 | 178.2 | 2000004 | 2000004 | 0 | 0 |
| `strings` | no-specialise | 869.3 | 869.3 | 180.1 | 177.8 | 2000004 | 2000004 | 1 | 2 |
| `temps` | default | 38.2 | 38.2 | 5.5 | 5.5 | 3 | 3 | 0 | 0 |
| `temps` | no-specialise | 38.2 | 38.2 | 5.5 | 5.6 | 3 | 3 | 1 | 2 |
| `tree_twice` | default | 386.3 | 386.3 | 119.7 | 117.2 | 2000006 | 2000006 | 0 | 0 |
| `tree_twice` | no-specialise | 386.3 | 386.3 | 117.8 | 120.3 | 2000006 | 2000006 | 3000001 | 3000002 |

Default mode: every counter is unchanged and every program runs about 105 instructions more, a
constant (the larger runtime's start-up); no program gets worse.

`--no-specialise`:

- `pairs`: 224.3 M to 133.8 M instructions (−40%), 1,872,006 to 1,010,006 allocations, the same as the
  default mode with its 5,000 frame cells on the heap: its tuples and `Maybe`s are immediates in the
  baseline versions too. 1,000,002 witness calls more: the baseline `fold` of a `Maybe` drops it
  through its witness (200 × 5,000), and each `readSize` drops its `Parsed` through its witness.
- Every program makes 1 witness call more per line of input: `readSize`'s `Parsed of (E, A)` is held
  by its witness in the baseline `Result.fold` entry and dropped through it. Instructions do not move
  otherwise.
- `generic_sum`: 488.3 M to 536.3 M instructions (+9.8%), cycles +33%, with the same counters. The
  generated code of its hot functions is the same; the cause is the witness family: `total` and
  `above` are called at `u32` and at `u64`, which now pass two witnesses (`imm4` and `imm8`) where
  they passed one (`imm`), so `clang` no longer propagates the one constant witness into them and
  turns their `dup` and `drop` calls into calls through a pointer (`imm_keep` is 17.7% of the
  profile, from 4.0%). A test of the witness's `kind` before the call would remove those calls for
  every immediate; built since, see the last section.


## The kind test before `dup` and `drop` (owner's choice "A")

A `dup` or `drop` through a witness now loads the witness's `kind` and calls nothing for an
immediate. Base: `ba20674` (the width witnesses); new: the change, same machine, least of 3 runs.
In the default mode every program runs within 25 instructions of the base and no counter moves.
With `--no-specialise` every program runs the same instructions (within 10) except `generic_sum`,
536.3 M to 512.3 M (488.3 M before the width witnesses: the remaining 24 M are one test and branch
per immediate `dup` or `drop`, 12,040,002 of them, which clang removed whole when one constant
witness reached `total` and `above`). Witness calls now count references only: 1 or 2 per program
(the `Parsed` read from the input), `closures` 3,200,018 (its closures, references). Allocations
and reuses do not move.

## Scalar replacement of open instances (owner's choice (c))

A constructor of an open instance that its function only reads is no longer built
(`spec/memory_management.md` Rule MM3.4). `poly_recursion`: 27 to 21 allocations by default, 29 to
23 with `--no-specialise`, as before the width witnesses. No allocation or reuse counter of the 19
benchmarks moves, in either mode.

## Reuse guarded by the witness (owner's choice (a))

A constructor of an open instance pairs with a dead value by payload slots, as at known types, and
the token is taken only where the dead value's witness says cell (`fx_reuse_open`). Base `4044812`
against the change, least of 3 runs: every benchmark, `generic_chain` included, runs within 13
instructions of the base in both modes, and no counter moves. Test programs, allocations / reuses
without a test / tests passed / failed, `--no-specialise` (before the width witnesses → with them →
now): `swap` (EmitSuite) 7/0/1/0 → 8/0/0/0 → 7/0/1/0; `fold_positions` 76/0/23/0 → 99/0/0/0 →
76/0/23/0; `rose_functor` 267/1/105/20 → 283/1/89/20 → 267/1/105/20; `param_imm` 198/3/3/20 →
151/2/0/20 → 151/1/1/20; `param_imm_generic` 125/1/12/0 → 98/1/7/0 → 94/1/8/0. `stack_of_stacks`
stays at 84 (83 before): its `find`'s closure for `Optional.none` captures the witness of
`Maybe of A` and is allocated, where it was a static closure; it is not a reuse.
