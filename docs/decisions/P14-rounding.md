# P14 — `Rounding`: a mark on results that are not exact, and groups of effects

**Status:** Built on 2026-12-31. The owner decided §2. Sections 3 to 6 are the author's design.
**Specified in:** `spec/effects.md` Rules E3.6.k and E4.5.f, `spec/type_system.md` Rule 6.5.5.a, `spec/stdlib.md` §4.9,
§4.13, §4.15 and §4.20.

## 1. Problem

`Decimal64` keeps sixteen digits and `BigDecimal` keeps all, and both are a `Decimal`. The manifesto asks a program to
choose between candidates that give different results. The compiler knew of one such pair, by the names `Decimal` and
`ExactDecimal`. A program could not say the same of its own types, and nothing told a reader that a function on `f64`
gives a value that may not be the exact one.

## 2. Decided by the owner

- "The marker should be an effect `Rounding` and f32 and f64 can then also implement it."
- No special case beside the tables of what a body performs: "We should instead be more fine grained there."
- Every operation that rounds performs it, the operators on floats and the conversions included, and generic code over
  `Numeric` declares it too (option A of four). The other options left the operators of floats out, or asked for the
  mark only where a type is chosen.
- "Have a hierarchy of these marker effects, so code doesn't get too verbose."

## 3. The mark

`effect Rounding` has no operation. Nothing aborts by it, no handler names it and no evidence is passed for it.
Rule E3.6.k lists what performs it. Two functions of the prelude work on it: `rounded(x)` marks a value of the
program's own, and `nearest(() -> …)` gives a value without the mark, where the nearest one is what the program wants.

These do not perform it, since their name or their result says what the value is: `%`, negation, comparisons, `abs`,
`floor`, the truncations, `show`, literals at a known type, and the `wrapping…` and `saturating…` members.

It counts for nothing where no caller gets a value: in a prop, in an invariant, in the equivalence of a `merge`. It
keeps nothing out of a parallel lane, a fused loop or a constant.

## 4. The hierarchy is a group

`Arithmetic` was a name for `Overflow + DivideByZero`. It now has `Rounding` too, and a `with` clause that names an
alias of several effects is a **group** (Rule E4.5.f): the function may perform any part of it. `W081` is given where
it performs none, once, with the name of the group. A program makes wider groups in the same way:
`type Kernel = Arithmetic + OutOfBounds`.

So numeric code writes one name, and there is no new syntax. The form `effect Rounding extends Arithmetic` was weighed
and not taken: it says no more in a row, and a handler clause names one effect in either form (OQ-E3).

The price: a function that declares a group tells its callers of effects that it may never perform. A function that
wants to be exact about it names the effects.

## 5. What it decides

A candidate rounds in a capability where a member that gives a `Self` is declared `with Rounding` and the candidate's
body performs it. Several candidates, one of which rounds, give different results, so the program chooses or the choice
point is `E064`. This holds for every capability. The names `Decimal` and `ExactDecimal` are gone from the compiler's
rule. The interface of a package says of each satisfaction whether it rounds.

One consequence is new. A program with its own `Numeric` type, and a function whose result is an anonymous
`is Numeric`, had its type chosen by a score over `Decimal64`. It is `E064` now.

## 6. Limits

- An operation on two floats or decimals of which nothing is known performs `Rounding`. Until 2027-01-01 every operation
  did, whatever its values. Since then (plan item 65) the prover shows that one is exact where it reads the operands as
  integers times a power of the radix, `n.toF64() * 0.5`, or where a power of the radix only moves the digits of a float
  that conditions bound, `x * 2.0`. With no bound on `x` that one keeps the mark, and it must: `1e308 * 2.0` is an
  infinity. Since 2027-01-01 (plan item 66) a divisor of any kind, `roundTo` and `parse` have such proofs too, and what is
  exact performs no `Overflow` either. For an integer that becomes a float or a `Decimal64` the value decides, where the prover can
  show it (since 2027-01-01, plan item 64): `n.toF64()` performs nothing with `n: u64 is below(1000)`, nor does a call of
  a function that calls `rounded` under a condition which does not hold there. Before, the type of `n` decided alone.
- A row does not depend on a type argument, so generic code over `Integral` declares `Rounding`, though no integer type
  rounds (Rule E3.6.c).
- A call through a bound of `ExactDecimal` keeps the mark, since `ExactDecimal` cannot declare the members of `Decimal`
  again with a smaller row.

## 7. Checked

The LLVM code of 328 programs (the tests' `modes`, the benchmarks and the examples that build) is the same as before the
effect, but for the numbers in names. 79 programs of the repository needed a longer row.
