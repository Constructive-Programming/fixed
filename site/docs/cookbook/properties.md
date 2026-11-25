# Properties

A `prop` declaration states an invariant next to the capability or
data type it governs ([`properties.md`](../properties.md)). The
specification checks a prop with the static prover where it can, and
with property-based testing in a separate test build (`fixed verify`)
otherwise.

What is built: the compiler sends a prop to the static prover when
its body is integer and `bool` arithmetic over `forall` binders of
the integer types and `bool`. Such a prop is `proved`, fails with
`error[E102]` and a counterexample, or stays open; every other prop
stays open. The statuses are written to `props.lock` beside the
source, with the range goals of integer operations (whether an
operation stays in its type's range, so that it performs no
`Overflow`) and the budget the compile used: `--prover-steps=N` sets
it, else the lock's value is kept, else 100 000 steps. The compiler
trusts the lock: keep it under version control and review its
changes, since a line changed by hand to `proved` removes a check. There is no property-based testing yet, and no
refinement is checked.

Every sample on this page is taken from
`examples/11_properties.fixed`, which does not compile yet (README,
"Status"). The samples are **specified, not built** unless a sample
says otherwise.

## Properties on capabilities

The invariant belongs to the capability, so a value typed
`C is Sorted` is sorted:

```fixed
cap Sorted of (Part is Ord) extends Sequencing:
    prop sorted: fold(true, (acc, prev, curr) -> acc && prev <= curr)

cap NonEmpty extends Sequencing + Sized:
    prop nonEmpty: size > 0
```

`forall` quantifies over values, and `suchThat` restricts them:

```fixed
cap Stack extends Sequencing + Sized:
    fn push(value: Part) -> Self
    fn pop -> Self

    prop pushIncrements: forall (s: Self, x: Part) ->
        s.push(x).size == s.size + 1

    prop popDecrements: forall (s: Self) suchThat s.size > 0 ->
        s.pop().size == s.size - 1

    prop pushPopIdentity: forall (s: Self, x: Part) ->
        s.push(x).pop == s
```

These declarations type-check, and their props stay open: they are
outside the fragment of the static prover.

A function whose result is `C is Sorted` takes on the obligation of
`sorted` for its result:

```fixed
fn sort(collection: C is Sequencing + Sized of (A is Ord)) -> C is Sorted =
    collection.foldRight(C.empty, (x, acc) -> insertSorted(acc, x))
```

## Impossible cases

A satisfaction can mark a constructor of the capability `impossible`:
the data type never provides it.

```fixed
data NonEmptyList of A (head: A, tail: List of A)

cap Pushed:
    Self.fn pushOn(top: Part, rest: List of Part) -> Self
    Self.fn empty -> Self
    fn top -> Part

NonEmptyList satisfies Pushed:
    NonEmptyList as pushOn
    impossible as empty
    fn top = self.head
```

`NonEmptyList` provides `pushOn` and `top`, and has no `empty`.

## Refinement types

A function can return a capability (`-> cap of N`). Used in a bound,
it refines a type with a prop:

```fixed
fn between(min: N is Ord, max: N) -> cap of N =
    prop inRange: min <= Self && Self <= max

type Port = u16 + between(1, 65535)

fn validateAge(age: N is Numeric + between(0, 150)) -> N =
    age
```

The arguments of a refinement are constants
([`type_system.md`](../type_system.md) Rule 6.3.3). A refinement
costs nothing at run time: nothing wraps the value. `cap Between(min:
N is Ord, max: N) of N` is sugar for the function `between`.

A `data` type can take value parameters in its `of` clause. Different
bounds then give different types:

```
data Bounded of (N is Numeric + Ord, lo: N = 16, hi: N = 24):
    Bounded(value: N)

    prop inRange: forall (b: Self) ->
        b.lo <= b.value && b.value <= b.hi
```

`Bounded of (i64, 0, 10)` and `Bounded of (i64, 16, 24)` are distinct
types. Unlike a refinement, `Bounded` wraps its value in a variant.

> Source: [`examples/11_properties.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/examples/11_properties.fixed)
