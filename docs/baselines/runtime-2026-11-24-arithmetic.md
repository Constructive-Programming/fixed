# Runtime baseline, 2026-11-24: the arithmetic effects

The arithmetic effects `Overflow` and `DivideByZero` (`spec/effects.md` §3.6) as built, against the
working branch they are rebased on (`f08fa29`: the eighteen benchmarks that read their sizes from
input, with C versions).

- Commits: the effects, removal by proof and the programs; handlers, members without effects and
  removal of unused declared effects; the rebase onto `f08fa29` with stage 4 redone; this report.
  On `main`: `d2c0562`, `ee6c962`, `9c0ed0a` (this report), `3505290` (stage 4 redone, the report
  rewritten), and `38c6852` (a fork step with a checked operation is impure).
- Machine: Linux 7.2.15-gentoo-x86_64 x86_64, AMD RYZEN AI MAX+ 395 w/ Radeon 8060S; `clang -O2`.
- Both sides measured with `bench/runtime/run.sh 5` in one session: instructions and cycles in user
  space, the least of 5 runs; ×C is the Fixed number over the C one, from the same run. The C
  programs do no overflow checking: their arithmetic wraps.

## Design

**Typer** (`typer/Ranges.scala`). An operation `+`, `-`, `*`, `/`, `%` or unary `-` is decided when it
is typed, so that a lambda's row is known where the lambda is passed (a step of an `unfold`, Rule
7.4.b.1, condition 4):

- on `f32` and `f64`, no effect;
- on a bounded integer type, every operand a constant (a literal, a `let` of constants, Rule 6.3.3
  v0): no effect; the value is checked against the type once types are solved (`T025`);
- on a bounded integer type otherwise: the range goal (Rule E3.6.d: the result in range for `+`, `-`,
  `*`, negation; for `/` and `%` the divisor not zero and, signed, not `MIN` by `-1`) goes to the
  static prover (`fixed.prover`), with the premises below; a goal proved removes that effect;
- on an operand whose type is still an unsolved literal type: the goal must hold at all eight integer types; if the type is
  later solved to a type parameter, the requirement's row is added after all (`Ranges.settle`);
- on a type parameter or a capability: the requirement's row (Rule E3.6.c), `Overflow` and, for `/`
  and `%`, `DivideByZero`; an integer literal there performs `Overflow` (`fromI64`).

The decision is recorded for the backend (`Resolution.Arith`: which checks remain).

The premises of a goal: each variable (a parameter or `let` binding, by its symbol) ranges over its
type; a field read twice on the same binding (`p.x`) is one variable; any other integer expression is
a fresh variable of its type; `x % k` by a nonzero literal and `x / k` by a positive one give the bounds of their result, and
`x % y` that ran gives `y != 0` and a result nearer zero than `y`;
every operation inside the goal's operands is in its type's range (it ran, or the program aborted).
Facts: the condition of each enclosing `if` branch (negated in `else`), each `match` guard, the
equality of the scrutinee with a case's literal or binder, and its inequality with the literals of
earlier unguarded cases; each fact read in the scope where it was written (shadowing is safe). A
part of a condition that `&&` or `||` may have skipped contributes no range premise. Premises that
share no variable with the goal, transitively, are dropped. Refinements are not premises: nothing
establishes a refinement by proof yet (`E107` is not built), so a premise from one would be unsound.

**Budget and recording.** A range goal gets the prover's default budget, 100 000 steps, whatever
`--prover-steps` says: a row is part of a signature and must not depend on a flag, and a smaller
budget would make the prelude itself fail to type. Range goals are not recorded in `props.lock`:
they are proved again on each compile (the cost is below), so the file stays a record of props, the
only thing Rule P7.1.b speaks of, and a goal never goes stale against a changed body.

**Backend** (`backend/Arith.scala`, `EmitLLVM.checkedOp`). A checked operation is
`llvm.{s,u}{add,sub,mul}.with.overflow`, a compare for negation, a divisor test and the signed
`MIN / -1` test for `/` and `%`, and a narrowing test for `fromI64` (also `i64` to `u64`), each
branching to a cold call. Without a `handle` of an arithmetic effect in the program, the call is
`fx_panic_arith`, which prints `fixed: panic: arithmetic overflow at <file>:<line>:<column>` (or
`integer division by zero at …`) and exits `101`. With one, it is `fx_abort_arith`, an abort like
`Fail`'s that `backend/Aborts.scala` tests after; an abort that reaches the end of `main` prints the same panic.
The position is a string constant of the operation; a table entry (generic code with
`--no-specialise`) has none of its own, so its caller sets it (`fx_arith_at`) before the call.
Operations whose effect was removed are the plain machine operations. Arithmetic effects allocate
nothing.

## Stage 4: what the programs needed

The procedure, repeatable on new programs: compile them all; for each `T015 effect … is not declared by f`
naming `Overflow` or `DivideByZero`, add the effect to `f`'s `with` clause (`Arithmetic` for both);
for each `E081 unused declared effect Overflow|DivideByZero`, remove it; repeat to a fixed point
(`/var/tmp/fixed-v-arith/annotate.py` does it from the diagnostics; an annotation it puts on a
member of a `satisfies` body is wrong and is undone by hand). A `satisfies` body cannot declare
an effect its requirement lacks: two test programs got a guard instead (`clone_derived`,
`satisfies_bodies`). Test programs whose expected output relied on wrapping were changed to values
that fit, and the overflow itself is tested in `ArithmeticRunSuite`. The benchmarks are the natural
programs: nothing was rewritten for the prover. Three `map` functions of test programs about fusion
were bounded (`% 1000` in `fusion_params`, `% 8` in `EmitSuite`'s `map_reuse`) so that they keep
testing what they were written for.

| programs | `fn`s that declare an arithmetic effect (of which `main`) | `fn` declarations | operations | removed (constant or proved) | checked |
|---|---:|---:|---:|---:|---:|
| `bench/runtime` (18) | 49 (17) | 118 | 135 | 53 | 82 (80 `Overflow`, 2 divisors) |
| `examples` (11) | 32 (7) | 184 | 43 | 15 | 28 |
| `compiler/src/test/fixed/modes` (70) | 325 (58) | 591 | 532 | 107 | 425 |

Why the 82 checked operations of the benchmarks stay checked:

- **An accumulator or a fold's result** (55): `acc + x` in a fold, `l + r + 1` in a tree fold, the
  fields of a record accumulator (`acc_loop`'s `a.n + 1`), counters (`c + 1`), sums of folds'
  results, and the checksum `acc * 31 + x` before its `% 1000003`: the accumulator starts from
  `start`, a parameter, and the prover keeps no invariant of a fold's accumulator, so `acc < 1000003`
  is not known at the first step and not carried to the next.
- **An element of a list or a field of a record, with no bound visible** (12): `x * 3`, `x + 1` in
  `map` functions, `p.x + 1` in `points`' `shift`, `b.a + b.b * 2 + b.c` in `temps`, `v * 2 + 1` in
  `tree_twice`'s `map`.
- **A parameter or an input with no bound** (15): `i * 7919` with `i < n` and `n` read from input
  (`inversions`, `rbset`, `strings`), `3 * n`, `tree_twice`'s `2 * i + 2` with `i < n`, `closures`'
  `v + i` and `v * (i + 2)`, `temps`' `i + 1`, `fail_chain`'s `x + 9`; and two divisors, `% n` in
  `rbset` and `strings` with `n` a parameter that may be 0.

Products of two variables: `closures`' `v * (i + 2)`. In the examples, besides the same reasons:
products of two variables (`acc * x`, `head * tail`), differences that need a data invariant (`hi -
lo` in a binary search), and one operation whose type is a `Sized` size not known where it is typed.

Every step of an `unfold` in the benchmarks is proved except `tree_twice`'s (`2 * i + 2`, a real
overflow for `n` near 2^63, and its tree was never fused: two folds read it) and `inversions`' keys
(`i * 7919 % n`, likewise never fused).

## Fusion

Rule 7.4.b.1, condition 4: the step of an `unfold` and every `map` function need an empty row. The
owner's decision (2026-11-23, answer A): any effect there blocks fusion; the prover removes
`Overflow` by proving it impossible, or the function handles the effect itself and is total again.
Both ways out are built and pinned by allocation counters in both modes, for a `map` function and
for a step (`ArithmeticRunSuite`, "a map function or step with arithmetic fuses where it is proved,
handled or wrapping, else not"): `(x) -> x % 1000 * 3` (proved),
`(x) -> arithmeticOrNone(() -> x * 3).fold((v) -> v, () -> 0)` (handled: a row variable of a call
that a callback met and left empty, and that no other parameter could extend, is no effect; one
inside a data type, `Box of (() -> u64 with E)`, which the typer never joins, is not taken as empty)
and `(x) -> x.wrappingMul(3)` fuse; `(x) -> x * 3` does not.

A `let` of a builder or transformer that may abort (a checked operation, `Fusion.plain`) keeps its
site unfused, since fused it would run after the caller's earlier effects; a division whose divisor
is proved cannot abort and stays fusible (pinned by `checkedLet` and `provedLet`).

Sites that lose fusion against `f08fa29`, and why:

| site | unproved operation | why | premise that would prove it |
|---|---|---|---|
| `list_pipeline`'s `pipeline`: `upto(n).map(…).map(…).fold` | `(x) -> x * 3`, `(x) -> x + 1` | `x < n` holds in `upto`'s step, not in the `map` function; and `n` is read from input | none: with `x < n` and `n` up to 2^64 − 1, `x * 3` can overflow |
| `fresh_map`'s `bump_sum(upto(n), i)` (a consumer inlined at the call) | `(x) -> x + 1` | the `map` is in `bump_sum`, over its parameter `xs`; the element range `x < n` exists only once `upto(n)` is inlined into the fused loop | the element range of the inlined builder: `x < n` gives `x + 1 <= n` |
| `examples/01_basics`' `fibIter` | `k - 1` on `N` | generic arithmetic has the requirement's row (Rule E3.6.c) | none at a type parameter |

**Can range goals be decided in the fused loop?** Not with rows as they are. A lambda's row is part
of its type, fixed while its body is typed (and checked against the `with` clauses of the `fn`s that
pass it, `E080`); condition 4 reads that row when lowering. The element range `x < n` of
`fresh_map` appears only in the backend, after `upto`'s step and `bump_sum`'s `map` function are
inlined into one loop, two phases later. Deciding there could remove the check (emit the addition
unchecked), but not the effect from the row already given to the lambda, to `bump_sum` and to its
callers. The smallest change that would let it fuse: let the fusion pass re-decide condition 4 for
a `map` function whose only effects are `Overflow`/`DivideByZero` from operations it proves in range
inside the loop, with the step's condition as premise; that is a second prover pass on Core, after
the rows are fixed, and the row of `bump_sum` would still declare `Overflow`. Not built; the owner's
answer A keeps the rule as written.

Prover premises added for this round: the bound `x % y` gives its result for a variable `y` (where
the operation ran, `y != 0` and the result is nearer zero than `y`), beside the literal divisors and
the conditions of `if` branches already there. None of the lost sites above needs it.

## Benchmarks

Before: `f08fa29`. After: this branch. The C versions are the same in both columns of ×C (each run
measures them again); they do no overflow checking.

| Program | Build | Instr. (M) before → after | ×C before → after | Cycles (M) before → after | ×C before → after | Checked / unchecked | Fused sites |
|---|---|---:|---:|---:|---:|---:|---|
| `acc_loop` | default | 35.2 → 44.2 | 1.03 → 1.29 | 32.3 → 30.3 | 1.00 → 0.94 | 7 / 4 | unchanged |
| `acc_loop` | `--no-specialise` | 35.2 → 44.2 | 1.03 → 1.29 | 32.3 → 30.4 | 1.00 → 0.94 | 4 / 2 | unchanged |
| `bintrees` | default | 373.0 → 389.8 | 0.88 → 0.92 | 243.3 → 310.1 | 2.62 → 3.21 | 3 / 2 | unchanged |
| `bintrees` | `--no-specialise` | 373.0 → 389.8 | 0.88 → 0.92 | 221.2 → 272.0 | 2.38 → 2.82 | 3 / 2 | unchanged |
| `closures` | default | 183.6 → 191.4 | 2.69 → 2.81 | 39.1 → 40.2 | 1.33 → 1.36 | 4 / 6 | unchanged |
| `closures` | `--no-specialise` | 183.6 → 191.4 | 2.69 → 2.81 | 39.0 → 40.2 | 1.32 → 1.36 | 4 / 6 | unchanged |
| `fail_chain` | default | 27.3 → 23.8 | 1.20 → 1.04 | 9.5 → 9.2 | 0.80 → 0.77 | 4 / 3 | unchanged |
| `fail_chain` | `--no-specialise` | 27.3 → 23.8 | 1.20 → 1.04 | 9.6 → 9.3 | 0.80 → 0.78 | 4 / 3 | unchanged |
| `fresh_map` | default | 33.2 → 546.4 | 1.00 → 16.46 | 32.3 → 107.6 | 1.00 → 3.33 | 6 / 4 | lost (`map` performs `Overflow`) |
| `fresh_map` | `--no-specialise` | 33.2 → 564.4 | 1.00 → 17.01 | 32.3 → 106.8 | 1.00 → 3.31 | 6 / 4 | lost (`map` performs `Overflow`) |
| `generic_sum` | default | 299.6 → 321.6 | 6.94 → 7.45 | 61.7 → 65.0 | 1.84 → 1.93 | 12 / 11 | unchanged |
| `generic_sum` | `--no-specialise` | 467.8 → 493.7 | 10.83 → 11.43 | 106.8 → 114.7 | 3.18 → 3.40 | 24 / 19 | unchanged |
| `inversions` | default | 564.6 → 577.1 | 8.76 → 8.95 | 118.3 → 121.7 | 2.30 → 2.36 | 3 / 2 | unchanged |
| `inversions` | `--no-specialise` | 564.7 → 577.1 | 8.76 → 8.95 | 118.4 → 122.0 | 2.31 → 2.37 | 3 / 2 | unchanged |
| `list_pipeline` | default | 37.2 → 774.4 | 1.09 → 22.65 | 32.3 → 190.9 | 1.03 → 6.10 | 5 / 3 | lost (`map` performs `Overflow`) |
| `list_pipeline` | `--no-specialise` | 37.2 → 798.4 | 1.09 → 23.35 | 32.3 → 190.8 | 1.03 → 6.10 | 5 / 3 | lost (`map` performs `Overflow`) |
| `nat_loop` | default | 23.2 → 32.2 | 1.00 → 1.39 | 26.2 → 33.5 | 1.00 → 1.28 | 2 / 6 | unchanged |
| `nat_loop` | `--no-specialise` | 23.2 → 32.2 | 1.00 → 1.39 | 26.2 → 33.5 | 1.00 → 1.28 | 2 / 6 | unchanged |
| `pairs` | default | 284.4 → 308.2 | 0.77 → 0.84 | 45.3 → 49.5 | 0.81 → 0.90 | 6 / 8 | unchanged |
| `pairs` | `--no-specialise` | 336.5 → 341.0 | 0.91 → 0.93 | 57.4 → 56.6 | 1.03 → 1.03 | 6 / 8 | unchanged |
| `points` | default | 137.2 → 143.2 | 0.38 → 0.40 | 22.0 → 21.0 | 0.45 → 0.43 | 6 / 7 | unchanged |
| `points` | `--no-specialise` | 141.2 → 148.2 | 0.39 → 0.41 | 22.7 → 21.4 | 0.46 → 0.43 | 6 / 7 | unchanged |
| `rbset` | default | 1189.6 → 1189.9 | 4.84 → 4.84 | 346.1 → 351.0 | 1.65 → 1.61 | 11 / 4 | unchanged |
| `rbset` | `--no-specialise` | 1165.8 → 1166.8 | 4.75 → 4.75 | 339.6 → 357.6 | 1.62 → 1.64 | 5 / 2 | unchanged |
| `records` | default | 73.3 → 73.3 | 4.37 → 4.37 | 12.3 → 12.4 | 3.65 → 3.59 | 0 / 3 | unchanged |
| `records` | `--no-specialise` | 73.3 → 73.3 | 4.37 → 4.37 | 12.3 → 12.3 | 3.65 → 3.58 | 0 / 3 | unchanged |
| `scratch_tree` | default | 428.3 → 448.5 | 0.97 → 1.01 | 86.4 → 86.3 | 0.94 → 0.92 | 5 / 3 | unchanged |
| `scratch_tree` | `--no-specialise` | 428.3 → 448.5 | 0.97 → 1.01 | 85.1 → 87.0 | 0.92 → 0.92 | 5 / 3 | unchanged |
| `shared_map` | default | 320.6 → 346.6 | 0.44 → 0.47 | 65.4 → 67.2 | 0.64 → 0.67 | 6 / 3 | unchanged |
| `shared_map` | `--no-specialise` | 328.6 → 354.7 | 0.45 → 0.49 | 65.5 → 66.5 | 0.64 → 0.66 | 6 / 3 | unchanged |
| `strings` | default | 860.2 → 864.3 | 1.28 → 1.29 | 178.0 → 177.5 | 1.46 → 1.45 | 6 / 2 | unchanged |
| `strings` | `--no-specialise` | 864.3 → 869.3 | 1.29 → 1.30 | 176.2 → 175.9 | 1.44 → 1.44 | 4 / 1 | unchanged |
| `temps` | default | 62.2 → 78.2 | 2.94 → 3.69 | 9.1 → 10.6 | 1.99 → 2.28 | 5 / 2 | unchanged |
| `temps` | `--no-specialise` | 62.2 → 78.2 | 2.94 → 3.69 | 9.1 → 10.6 | 2.00 → 2.30 | 5 / 2 | unchanged |
| `tree_twice` | default | 610.3 → 633.3 | 0.79 → 0.82 | 276.2 → 314.3 | 1.70 → 1.83 | 8 / 2 | unchanged |
| `tree_twice` | `--no-specialise` | 608.3 → 631.3 | 0.79 → 0.81 | 276.7 → 311.9 | 1.70 → 1.81 | 8 / 2 | unchanged |

**A variant, to show the cost of each choice.** `list_pipeline` with its `map` functions written with
members without `Overflow` (`(x) -> x.wrappingMul(3)`, `(x) -> x.wrappingAdd(1)`), same input and
result, default build: 36.2 M instructions (×C 1.06), 32.4 M cycles (×C 1.04), 5 allocations: fused
again, as before this work (37.2 M, 32.3 M). The natural program, unfused under condition 4: 774.4 M
instructions, 190.9 M cycles, 4,000,205 allocations.

The Checked / unchecked column counts the integer `Prim`s of the program's final Core: checked ones,
and unchecked ones (proved or constant, and the compiler's own counters of fused loops and the
generated `length`). It counts clones, so it is not the count of source operations of stage 4.

**What the checks cost where they remain** (default build). Where the sites still fuse, checked accumulators cost
0% to 8.4% of instructions in loops that allocate (`bintrees` +4.5%, `closures` +4.2%, `generic_sum`
+7.3%, `inversions` +2.2%, `pairs` +8.4%, `points` +4.4%, `scratch_tree` +4.7%, `shared_map` +8.1%, `strings` +0.5%,
`tree_twice` +3.8%; `rbset` and `records` +0.0%), and more in tight loops that allocate nothing:
`acc_loop` +25.6% (its counter and the checksum's product and sum, checked per step) and `temps`
+25.7% (four checked additions and a checked product per step), `nat_loop` +38.8% (`acc * 31` checked in its `Nat` fold). `fail_chain` is 12.8% faster: its
builder's proved operations let `clang` simplify the fused loop. `fresh_map` and `list_pipeline` are
dominated by the loss of fusion (16.5 and 22.7 times C in instructions, against 1.0 and 1.1 before).
Cycles move less than instructions where the loop is bound by memory; `bintrees`' cycles vary by
±20% between runs on this machine.

## Compile time

Measured before the rebase, on the eleven earlier benchmarks: the typer and the static prover over
the programs, in one warm JVM, minimum of 5 rounds (`Compiler.compile`: parse, type, props,
quantities; no backend):

| programs | base | now |
|---|---:|---:|
| `examples` (11 files) | 16 ms | 29 ms |
| `bench/runtime` (11 files) | 6 ms | 22 ms |
| `compiler/src/test/fixed/modes` (69 files) | 56 ms | 164 ms |

1.2 to 1.6 ms more per program, most of it the prover's range goals (each one a separate Princess run,
the prelude's included, on every compile). That is small beside `clang`, so the goals are proved
again on each compile and not recorded. A unit in which a declared effect is unused is typed again
without it (Rule E3.6.e.3); one program of the 91 (`excl_escape`) takes a second pass.

## Tests checked against mutants

Each behaviour's tests were checked to fail with the corresponding piece of the implementation
disabled (one mutant at a time; `ArithmeticSuite` for the typer, `ArithmeticRunSuite` for the
backend, `MemorySuite` for fork sites). All 25 mutants were killed, in runs made after the last change to the implementation:

| mutant | killed by |
|---|---|
| no `Overflow` on unproved integer operations | `ArithmeticSuite`: E3.6.b, E3.6.f (×2), E3.6.d edges, skipped conditions |
| every range goal proved | E3.6.b, E3.6.f (×2), E3.6.d edges, skipped conditions, unsolved literals |
| a condition `&&`/`||` may skip gives premises | skipped conditions |
| no facts from `if` branches | E081, E3.6.d edges, E3.6.d premises, skipped conditions, E3.6.e.3 |
| no `match` premises | E3.6.d premises |
| no `T025` | T025 |
| a literal at a type parameter performs nothing | E3.6.c |
| no settling of operations typed before their type | E3.6.c |
| members keep the requirement's row on floats and unsigned `div` | floats, E081 |
| no Rule E3.6.e.3 removal | E081, E3.6.e.3 |
| effect aliases not expanded | nine of the eleven typer tests |
| `main` may not leave the arithmetic effects | `ArithmeticRunSuite`: six of seven |
| an addition's overflow flag not branched on | E3.6.j, generic position, fused fold, handler, members |
| `MIN / -1` unchecked | E3.6.j, handler |
| narrowing `fromI64` unchecked | generic position (`narrowing`, `to_unsigned`) |
| a table call sets no position | generic position |
| checks do not abort to a handler | handler, members |
| saturating members wrap | members |
| a checked `let` of a builder may run late | condition 4 (`checkedLet`) |
| an unsolved row variable counts as an effect | the map-function and step variants (handled) |
| a remainder's divisor not known nonzero | E3.6.d premises |
| a remainder that may not have run gives premises | E3.6.d premises |
| a row variable no callback can extend counts as empty | row variable in a data type |
| a remainder not bounded by its divisor | E3.6.d premises |
| a checked operation counts as pure in a fork step (Rule Q5.13) | `MemorySuite`: both fork-site tests |

## Questions for the owner

The owner answered questions 1 to 4 on 2026-11-24
(`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, items 1 to 4): 3 and 4
as built, 1 and 2 decided and not built. Question 5 is not answered.

1. **When range goals are decided** (Rule E3.6.e: right after the typer). The build decides them
   while the body is typed, so that a lambda's row is known where the lambda is passed (condition 4
   reads it). Deciding after the typer would need rows settled afterwards, and deciding in the fused
   loop would need the row to change after it is fixed (see Fusion). Amend the rule's wording?
2. **Budget and record of range goals.** A fixed budget (the prover's default), not
   `--prover-steps`, and nothing recorded: a new prover version could change a row with no visible
   diff. Write the fixed budget into Rule E3.6.e, and record removals (in `props.lock` or the
   report, as Rule E3.6.e.1 asks for removals at calls)?
3. **Rule E3.6.e.3.** As its text says, it applies to every effect, not only the arithmetic ones; the build does so.
   The build keeps the effects of `main`'s row (else `main` declaring an effect the runtime does not
   handle would no longer be `T016`) and of a unit with errors other than undeclared effects (a
   body that failed to type would lose effects it performs). Confirm both.
4. **`List.length`.** Taken as the generated member of Rule E3.6.g (pure); the prelude's written
   body counts with `n + 1` and performs `Overflow`, and `spec/stdlib.md` §4.14 expects Rule E3.6.e.1
   to remove it at calls. Which reading?
5. **`checked…` members.** Ship without them until the backend compiles capability default bodies?

## Not built

- `widen` (Rule E3.6.h) and `T026`: not built.
- `checked…` members (Rule E3.6.i): the backend does not compile capability default bodies.
- Refinements as premises and `E107`; data invariants and props as premises; removal at a call
  (Rule E3.6.e.1).
- The branch straight to a known handler (§3.6, "Compilation"): a program with any `handle` of an
  arithmetic effect aborts every failed check to the nearest handler and tests after each call;
  no benchmark has such a handler, so that cost is not measured.
- Rule E3.6.j's hidden argument: a table entry's position travels in a global its caller sets.
- The prop body exception of Rule E3.6.g: props are not typed by the typer, and the prover already
  treats an operation out of range in a prop as a counterexample.
- A `pub` function's exported row keeps an unused declared effect (Rule E3.6.e.3): there is no `pub`.
- Precision: an operation whose type is a literal's variable at typing time and is solved to a float
  later, through a lambda's parameter (`(acc, x) -> acc + 1` folded into an `f64`), keeps `Overflow`
  in the lambda's row.
