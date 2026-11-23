# Runtime baseline, 2026-11-24: the arithmetic effects

The arithmetic effects `Overflow` and `DivideByZero` (`spec/effects.md` §3.6) as built, against the
baseline after fusion (`/var/tmp/fixed-bench/z.txt`, commit `bdbe596`).

- Commits: `1abee2a` (the effects, removal by proof, the programs), `f5999c0` (handlers, members
  without effects, removal of unused declared effects), and this report.
- Machine: Linux 7.2.15-gentoo-x86_64 x86_64, AMD RYZEN AI MAX+ 395 w/ Radeon 8060S; `clang -O2`.
- Instructions: one run (repeat runs differ by a few dozen instructions). Cycles: minimum of 5 runs, read from the CPU's
  counters (`/var/tmp/fixed-hdr/tools/pc`). Allocations: `FIXED_RT_STATS=1` on a `--stats` build of the default mode only (— elsewhere). The
  base numbers are those of `z.txt`, measured in an earlier session: compare instructions, and take
  cycles as indicative only.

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
a fresh variable of its type; `x % k` by a nonzero literal and `x / k` by a positive one give the bounds of their result;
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
that fit, and the overflow itself is now tested in `EmitSuite`.

| programs | `fn`s that declare an arithmetic effect (of which `main`) | `fn` declarations | operations | removed (constant or proved) | checked |
|---|---:|---:|---:|---:|---:|
| `bench/runtime` (11) | 24 (10) | 43 | 56 | 20 | 36 |
| `examples` (11) | 32 (7) | 184 | 43 | 15 | 28 |
| `compiler/src/test/fixed/modes` (69) | 302 (57) | 564 | 487 | 100 | 387 |

Why the 36 operations of the benchmarks stay checked:

- **An accumulator** (25): `acc + x` in a fold, `l + r + 1` in a tree fold, the fields of a record
  accumulator (`acc_loop`'s `a.n + 1`, `a.s + i`) and the sums of folds' results. A sum over a list
  is bounded by nothing the prover sees.
- **An element of a list or a field of a record, with no bound visible** (10): `x * 3` and `x + 1` in
  `map` functions, `p.x + 1` in `points`' `shift`, `b.a + b.b * 2 + b.c` in `temps`. The value
  comes from a list built elsewhere (`x < n` holds in `upto`'s step, not where the element is used).
- **A parameter with no bound** (1): `temps`' `make(i)` computes `i + 1`.

No benchmark multiplies two variables. In the examples the same three reasons cover every case except three: products
of two variables (`acc * x`, `head * tail`), differences that need a data invariant (`hi - lo` in a
binary search), and one operation whose type is a `Sized` size not known where it is typed.

Every loop the benchmarks build is proved: `upto(n)`'s `i + 1` under `i >= n` false, `points` and
`records`' `i % 7` and `i + 1`, the trees' `d - 1` under `d == 0` false, `nat_loop`'s `k - 1`. Every
fused site of the benchmarks depends on such a proof.

## Fusion

Rule 7.4.b.1, condition 4, requires an empty row for the step of an `unfold` and for every `map`
function. Proved steps keep their sites fused. Two benchmarks lose fusion because a `map` function
performs `Overflow`: `list_pipeline` (`map((x) -> x * 3).map((x) -> x + 1)`) and `points`
(`map((p) -> shift(p))`). `examples/01_basics`' `fibIter` is no longer fused either: its step
`k - 1` is on a type parameter, so it performs `Overflow` whatever the instance (Rule E3.6.c). The
fold's own functions may have effects, so accumulators do not block fusion. `EmitSuite` pins both
cases ("a step proved in range is fused, one that may overflow is not").

## Benchmarks

| program | build | instructions base | instructions now | Δ | min cycles base | min cycles now | allocations base → now | checked / unchecked operations |
|---|---|---:|---:|---:|---:|---:|---|---|
| bintrees | plain | 330,008,017 | 339,444,813 | +2.9% | 170,731,864 | 149,951,254 | 2097151 → 2097151 | 2 / 2 |
| bintrees | `--no-specialise` | 355,173,775 | 364,610,626 | +2.7% | 186,661,963 | 182,112,140 | — | 2 / 2 |
| nat_loop | plain | 187,212 | 186,950 | −0.1% | 282,296 | 238,094 | 1 → 1 | 2 / 4 |
| nat_loop | `--no-specialise` | 187,213 | 186,947 | −0.1% | 258,539 | 238,854 | — | 2 / 4 |
| list_pipeline | plain | 187,280 | 800,405,338 | unfused | 266,996 | 195,950,204 | 1 → 4000201 | 4 / 2 |
| list_pipeline | `--no-specialise` | 187,278 | 922,415,980 | unfused | 263,692 | 296,461,512 | — | 4 / 2 |
| records | plain | 533,615,974 | 533,615,693 | −0.0% | 94,801,571 | 92,188,713 | 3000101 → 3000101 | 0 / 3 |
| records | `--no-specialise` | 576,620,813 | 576,620,487 | −0.0% | 109,140,515 | 108,638,563 | — | 0 / 3 |
| fail_chain | plain | 416,302,577 | 430,291,307 | +3.4% | 93,176,222 | 92,429,959 | 4000201 → 4000201 | 2 / 2 |
| fail_chain | `--no-specialise` | 466,303,481 | 480,292,130 | +3.0% | 130,003,962 | 127,347,106 | — | 2 / 2 |
| shared_map | plain | 326,594,263 | 346,664,204 | +6.1% | 78,064,701 | 78,200,215 | 2020002 → 2020002 | 5 / 2 |
| shared_map | `--no-specialise` | 366,858,327 | 386,928,460 | +5.5% | 108,468,725 | 108,993,625 | — | 5 / 2 |
| fresh_map | plain | 586,394,764 | 606,439,928 | +3.4% | 144,193,623 | 144,411,453 | 4000201 → 4000201 | 5 / 3 |
| fresh_map | `--no-specialise` | 672,402,115 | 692,447,150 | +3.0% | 220,110,384 | 217,275,337 | — | 5 / 3 |
| acc_loop | plain | 187,371 | 72,187,126 | loop kept | 270,942 | 12,283,498 | 2 → 2 | 5 / 2 |
| acc_loop | `--no-specialise` | 76,187,411 | 84,187,130 | +10.5% | 40,218,212 | 16,262,407 | — | 3 / 1 |
| points | plain | 5,690,273 | 329,309,554 | unfused | 1,628,242 | 72,896,027 | 1 → 2000201 | 5 / 3 |
| points | `--no-specialise` | 5,690,270 | 372,318,739 | unfused | 1,630,431 | 106,204,489 | — | 5 / 3 |
| temps | plain | 62,187,339 | 78,187,092 | +25.7% | 9,165,596 | 10,406,689 | 1 → 1 | 5 / 2 |
| temps | `--no-specialise` | 62,187,342 | 78,187,100 | +25.7% | 9,137,215 | 10,870,994 | — | 5 / 2 |
| scratch_tree | plain | 377,808,419 | 389,168,121 | +3.0% | 73,593,340 | 72,656,003 | 2520001 → 2520001 | 3 / 3 |
| scratch_tree | `--no-specialise` | 406,928,383 | 418,288,123 | +2.8% | 80,285,237 | 79,523,308 | — | 3 / 3 |

The operation counts are the integer `Prim`s of the program's final Core: checked ones, and
unchecked ones (those proved or constant, and the compiler's own counters of fused loops and the
generated `length`). They count clones: `acc_loop`'s 5 in the default build are its 3 source
operations, two of them also in a clone.

**What the checks cost where they remain.** Where an accumulator is checked inside a loop that
allocates, the cost is 2.7% to 6.1% of instructions (`bintrees`, `fail_chain`, `shared_map`,
`fresh_map`, `scratch_tree`): a flag test per step, and in `shared_map` and `fresh_map` the checked
`x + 1` of their `map`, on a path dominated by allocation and counting.
In a loop that allocates nothing it is larger: `temps` +25.7% (four checked additions and a
checked product per step), and `acc_loop`, whose whole loop `clang` used to fold away (187 thousand
instructions in all), now runs its 2,000,000 steps (72 million instructions, 12 million cycles),
because a checked addition cannot be summed in closed form. `list_pipeline` and `points` are
dominated by the loss of fusion, not by the checks: each round builds and maps its list (4,000,201
and 2,000,201 allocations). `records` and `nat_loop` are unchanged: their arithmetic is proved.

## Compile time

The typer and the static prover over the programs, in one warm JVM, minimum of 5 rounds
(`Compiler.compile`: parse, type, props, quantities; no backend):

| programs | base | now |
|---|---:|---:|
| `examples` (11 files) | 16 ms | 29 ms |
| `bench/runtime` (11 files) | 6 ms | 22 ms |
| `compiler/src/test/fixed/modes` (69 files) | 56 ms | 164 ms |

1.2 to 1.6 ms more per program, most of it the prover's range goals (each one a separate Princess run,
the prelude's included, on every compile). That is small beside `clang`, so the goals are proved
again on each compile and not recorded. A unit in which a declared effect is unused is typed again
without it (Rule E3.6.e.3); one program of the 91 (`excl_escape`) takes a second pass.

## Questions for the owner

1. **Fusion and the arithmetic effects.** Rule 7.4.b.1, condition 4, as written, leaves
   `list_pipeline`, `points` and `01_basics`' `fibIter` unfused, at the cost in the table above
   (`list_pipeline`: 187 thousand to 800 million instructions, 1 to 4,000,201 allocations). Accept
   it; or fuse where the step or `map` function performs only the abortive arithmetic effects and
   the fold's functions are pure (the only difference fusion would make is which of two failing
   operations reports first); or rewrite the benchmarks so their ranges are visible?
2. **When range goals are decided** (Rule E3.6.e: right after the typer). The build decides them
   while the body is typed, so that a lambda's row is known where the lambda is passed (condition 4
   reads it). Amend the rule's wording, or ask for the post-typer order with lambda rows settled
   afterwards?
3. **Budget and record of range goals.** A fixed budget (the prover's default), not
   `--prover-steps`, and nothing recorded: a new prover version could change a row with no visible
   diff. Write the fixed budget into Rule E3.6.e, and record removals (in `props.lock` or the
   report, as Rule E3.6.e.1 asks for removals at calls)?
4. **Rule E3.6.e.3.** As its text says, it applies to every effect, not only the arithmetic ones; the build does so.
   The build keeps the effects of `main`'s row (else `main` declaring an effect the runtime does not
   handle would no longer be `T016`) and of a unit with errors other than undeclared effects (a
   body that failed to type would lose effects it performs). Confirm both.
5. **`List.length`.** Taken as the generated member of Rule E3.6.g (pure); the prelude's written
   body counts with `n + 1` and performs `Overflow`, and `spec/stdlib.md` §4.14 expects Rule E3.6.e.1
   to remove it at calls. Which reading?
6. **`checked…` members.** Ship without them until the backend compiles capability default bodies?

## Not built

- `widen` (Rule E3.6.h) and `T026`: not built.
- `checked…` members (Rule E3.6.i): the backend does not compile capability default bodies;
  `arithmeticOrNone` gives the same value.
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
