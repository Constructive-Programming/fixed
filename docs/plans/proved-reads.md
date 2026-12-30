# A proved read performs nothing

**Status:** 2026-12-30. Approved by the owner. Stages 1 (`typer/OwnSizes.scala`) and 2 (`typer/Reads.scala`) are built; stage 3 is to be decided.

## The problem

A `+` that the prover shows in range performs no `Overflow`. A read that it shows in range has no test, but still
performs `OutOfBounds` (`spec/stdlib.md` Rule S4.16.e). So `root` in `bench/imaging/components.fixed` declares an effect
that it cannot perform, and so does each function that calls it:

```fixed
fn root(parent: is RandomAccess of (u64, u64), i: u64 is within(parent)) -> u64 is within(parent) with OutOfBounds
```

The rule has a reason. `parent` may be of any type that satisfies `RandomAccess`. `at` is `get`, and an abort where `get`
gives none. That `get` has a value at each position below the size is the law `validIndex` of `DenseIndexed`, and today
a satisfaction may leave it open (`W116`). Then a proved position proves nothing about the read.

## The rule

`a.at(i)` performs no `OutOfBounds` where the prover shows `0 <= i && i < a.size()`, for `a` of any type. Three things
make this true of every type:

1. **`validIndex` has to be shown.** It joins the laws that code relies on (`spec/properties.md` Rule P3.1.b): `E102`
   where refuted, `E112` until it is proved or the satisfaction writes `assume prop validIndex`. Today an open one is
   `W116`.
2. **An `at` that a type writes itself keeps the promise.** Its body is checked once more with the position in range as
   a premise, and must then not perform `OutOfBounds`. The same check covers `at` of a `Grid`, which has no default
   body: with `x < g.width() && y < g.height()`, the branch of `Raster.at` that aborts is not reached.
3. **The proof takes no law that does not exist.** A proof that rests on the positions that `tabulate` passes, or on the
   sides of what `Grid.tabulate` builds, holds of the built-in types alone. On another type the row keeps the effect, as
   `E107` is refused there today.

A false `assume prop validIndex` makes the row wrong, as any assumed claim does (Rule P7.8.a). The read stays safe: only
the built-in array reads without a test, and it does not rest on a program's laws.

## What does not change

- Which reads compile without a test (Rules S4.16.e to S4.16.h).
- `u16Le` and `f32Le` keep the effect on a type that is not known: `LittleEndian` has no size and no law. On the
  built-in array a proved one performs nothing.
- A read that only the caller can prove (Rule S4.16.g) keeps the effect in the callee's row in stage 1.

## Stages

1. **The laws.** Done: points 1 and 2. The compiler now shows `validIndex` of the bodies of `get` and `size`, so a type
   around an array does not have to assume it. No program of `modes/` had to change. Three that got `W116`
   (`array_callers`, `array_in_range`, `grid_own_updating`) are proved. One type of a test (`Framed` in
   `MemberRefinementSuite`) had a height that its `at` did not respect, and was corrected.
2. **The row.** The effect leaves the row where `Ranges.read` has a proof, as `Overflow` does. Then a function that
   declares `with OutOfBounds` and cannot perform it is told so (`spec/effects.md` Rule E3.6.e.3). 61 programs in
   `examples/`, `bench/` and the tests name the effect; those whose reads are all proved lose it from their signatures.
3. **The caller.** A read proved at a call leaves the caller's row, by the table that does this for `Overflow` (Rule
   E3.6.e.4). To be decided after stage 2 shows how many programs still name the effect for this reason alone.

The step of `root` then has an empty row, so the exception that fuses a step with proved reads (`spec/type_system.md`
Rule 7.4.b.1) is no longer needed for it, and goes if no other program needs it.

## Cost to a program

A type that satisfies `DenseIndexed` and leaves `validIndex` open compiles with a warning today. It would be an error
until its author proves the law or writes `assume`. This is what `Updating` and `Grid` ask for their laws already.
