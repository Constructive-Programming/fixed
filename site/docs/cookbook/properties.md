# Properties

A `prop` declaration states an invariant next to the capability or
data type it governs ([`properties.md`](../properties.md)). The
specification checks a prop with the static prover where it can; a
prop it leaves open stays open. The falsifier `fixed falsify` is
specified to search open and assumed props for counterexamples with
generators the compiler derives, without giving them a status; it is
not built yet.

What is built: the compiler types every prop body and sends a prop
to the static prover when its body is integer and `bool` arithmetic
over `forall` binders of the integer types, `bool`, `Self`, `data`
types and functions without effects: `+`, `-`, `*` by a constant, `/`, `%`, `if`, `let`, `implies`,
`suchThat`, constructors, fields, `match`, and calls, with arithmetic
over them. The prover reads the body of a function of the file, and of
a member that one satisfaction of the file or of the prelude writes for the type: with
`fn top(a: u64, b: u64) -> u64 = if a < b: b else: a`, the prop
`forall (a: u64, b: u64) -> a <= top(a, b)` is proved. A call whose
body it cannot read still has the range of its declared integer type
([`properties.md` Rule P4.2.b](../properties.md)). The other props of the declaration, of the capabilities
it extends and of the data types it names are its premises, once they
are `proved` or `assumed`; a proof keeps only the premises it needs (as far as its budget
allows),
and a prop proved from an `assumed` one is `assumed` itself. Props never
conflict: a prop is its capability and its name, so two parents' props
of one name are two props, `A.p` and `B.p`, both premises of the child. Such a prop is `proved`,
fails with `error[E102]` and a counterexample, or stays open; every
other prop stays open. A prop written `assume prop` is `assumed`
unless the prover proves it (`warning[W108]`) or refutes it: a
counterexample is `error[E102]` and the prop is `failed`, as for any
prop. `--require-proved` makes
every assumed or open prop `error[E106]`, and each build reports
`props: P proved, A assumed, O open, F failed`. A prop that says which
values a refinement has (`prop inRange: Self < n` in a `fn -> cap`) is
a condition and no claim, so neither concerns it. A prop body never
runs, but its arithmetic has its type's meaning, as in code: every
`+`, `-`, `*`, `/`, `%` and unary `-` in it must be shown free of
`Overflow` and `DivideByZero` from what holds where it stands (the
left side of an `implies`, a `suchThat`, an `if` condition, a `match`
case, the guard of an earlier case that did not hold (`E(v) if v == 0
=> 0` then `E(v) => 10 / v`), the ranges of binders, fields and
calls), or the prop is
`error[E103]` and reaches no verdict. `forall (x: u8) -> x + 1 > x`
is `E103`; `forall (x: u8) -> x < 255 implies x + 1 > x` is proved.
Arithmetic on a type parameter (`a + b` with `N is Numeric`) is
`E103` too: state such a prop with `wrappingAdd` or `saturatingAdd`,
or over `Integral`, as the next section does.
Nothing in a prop may abort: a call whose function may perform
`Overflow` or `DivideByZero` is `E103` too, unless the prover shows
from what holds there that this call cannot. With
`fn double(x: u8) -> u8 with Overflow = x + x`,
`forall (x: u8) -> double(x) >= x` is `E103` and
`forall (x: u8) -> x < 128 implies double(x) >= x` is accepted;
`x.add(y)` is checked as `x + y` is.
A literal at a type parameter in a prop (`a.wrappingAdd(300) != a`
over `N is Numeric`) is a condition of the prop: where the program
writes the capability at an integer type it must fit, so `Sum of u8`
is `error[T023]` there.
A small finite domain, at most 1 024 cases, may be decided by trying every case;
each case is one step of the prover's budget. The statuses are written to `props.lock` beside the
source as versioned JSON Lines (a header, then sorted `prop`, `goal` and `budget` records with
separate JSON strings for the exact filename and qualified name, `dependencies` arrays and
`reason` fields, and for an open prop what `W121` says as `explanation`), with the range goals of integer operations (whether an
operation stays in its type's range, so that it performs no
`Overflow`) and the budget the compile used: `--prover-steps=N` sets
it, else the lock's value is kept (per exact filename), else 100 000 steps. The compiler
reads back every record of an unchanged file with no failed prop, so
it does not call the prover for it (a failed prop proves the file
again, so its error is reported each time). A range goal is found by what it
states, with its variables numbered, so an edit of one function leaves
the records of the others' goals valid. Malformed or duplicate
records are never reused, the lines of other files are kept as they are, updates are serialized under a sibling
`props.lock.lock` and written atomically.

When a prop at the top level stays open, `warning[W121]` says what the
prover did with it ([`properties.md` Rule P7.6.a](../properties.md)): whether the budget
ran out or the search ended first, and of the induction that got
furthest the first case it did not show, with the goal, the lemmas
that case was given, and each call that nothing was given of. Such a
call is where a lemma is missing: write a prop that states what the
call is, and the next compile gives it there. A larger
`--prover-steps` only helps where the message says that the budget ran
out. `props.lock` keeps the text, so the next compile says the same
without proving again, and `--require-proved` gives it as the hint of
`error[E106]`.

Each record ends with `check`, a hash of its other fields. A record
edited by hand or damaged by a merge no longer fits its hash, and is
proved again. The hash is no secret, so it does not stop someone who
forges a record on purpose, and a forged `proved` removes a check from
the program. Keep the lock under version control and review its
changes, and use `--no-prop-cache` in CI and for code you did not
write: it proves every prop and range goal without the lock, then
rewrites it. A package you depend on is not proved again with yours;
compile it with the flag too. The goals of the prelude are not in
your lock: their results come with the compiler, whose tests prove
them again.

The falsifier is not built yet. The compiler is ready for it: a `counterexample` record holds the inputs
with which `fixed falsify` broke a prop, and every compile of the same code then fails with
`error[E102]`, `assume` or not. Changing the code lifts the error (a comment does not), and the
record stays, so that the next `fixed falsify` tries those inputs first. A `counterexample` record
that was edited blocks its prop until you restore it. Of
the refinements, those on the parameters and results of top-level
functions, on the parameters and results of a capability's methods, and
on the parameters of function types are checked ([Refined integer
parameters](#refined-integer-parameters), [Facts in a
signature](#facts-in-a-signature)).

A function's arithmetic effect can also leave a call. For each function
the compiler keeps the range goals it could not prove in the body, and
the conditions that lead to an `Overflow.overflow()` written by name:
its effect summary table. At a call the prover tries them with what the
caller knows, so with `fn triple(n: u64) -> u64 with Overflow = n * 3`,
`triple(5)` and `if n < 1000: triple(n) else: 0` perform nothing and
need no `with Overflow`; `triple(n)` does. The callee keeps its checks.
The same holds for a call of a member, `One.One.step(i, n)`, where the
type is known and the program holds the one body that runs. Through a
bound, `x: is Step`, any body may run, so its effects stay.

A nested function, or a lambda with a name, that is only ever called runs
only from those calls, so it knows what holds at each of them. And the
code after an `if` that stops knows that it did not stop:

```fixed
fn shift(a: Array of u64, i: u64, n: u64) -> u64 with OutOfBounds =
    let next = (k: u64) -> a.at(k + 1)
    if i < n && n < a.size(): next(i) else: 0

fn after(i: u64, n: u64) -> u64 with Fail of u64 =
    let _ = if i < n: 0 else: Fail.fail(i)
    i + 1
```

Neither performs `Overflow`, and the read in `next` has no test. A name
that is passed on, as in `xs.map(next)`, may be called from anywhere, so
its code then knows only what its own place says ([`effects.md` Rule
E3.6.e.14](../effects.md)).

A lambda given to the derived `fold` knows the invariants of the value
it takes the fields of, as a case of a `match` does: with
`prop ok: forall (w: Self) -> 0 < w.i`, `w.fold((i, k) -> k / i)` divides
without `DivideByZero`.

An equality says what the fields are. The `==` that the compiler derives
for a data type states that each field is equal, so with
`data Key: Key(i: u64)` the branch `if 0 < i && k == Key.Key(i): n / k.i`
divides without `DivideByZero`. An `eq` that you write may leave out a
field, so you say what may be used:
`prop same: forall (a: Key, b: Key) -> a == b implies a.i == b.i`. The
JSON report of the props lists what the derived ones state, under
`derived`.

`fixed compile <file> --explain-effects` prints each function's table on
the standard output, and the diagnostics on the standard error.

Most samples come from `examples/11_properties.fixed` or the compiler's
tests; the example as a whole still has type errors
([implementation plan](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md),
Phase status). What the compiler checks today is summarized under What
is built above and in the sections marked **Built**; other samples
illustrate the wider specified language.

## A law of your own

A prop may stand at the top level. `Integral` is `Numeric` and `Ord`
with the laws of the integers
([`stdlib.md` §4.9](../stdlib.md)), so a prop over it can use `+`, `-`,
`*`, `/` and `%`:

```fixed
prop rowFits: forall (y: N is Integral, h: N, z: N, d: N) ->
    y < h && z < d && 0 <= h implies z * h + y < d * h
```

The prover shows it from the laws. It is algebra: it says how the
operations relate where they have a value, and nothing of overflow.
Whether `z * h + y` fits a `u64` is decided where the code runs it.
Without `0 <= h` the prop stays open, since it is false for negative
numbers. A prop with `/` or `%` needs a divisor that is not zero, as in
`0 <= x && 0 < y implies x / y * y <= x`. Literals other than 0 and 1
have no law yet. What the prover knows of products and quotients are
laws and props like this one in the prelude
([`stdlib.md`](../stdlib.md) Rule S4.9.k.1).

The built-in integer types are `Integral`; floats are not. A type of
your own writes `T satisfies Integral` and an `assume prop` for each
law, which the prover cannot show of its operators.

A law says what a result is, not that there is one. So `Integral` removes
no effect: in generic code `i + 1` performs `Overflow` whatever you test
before it, because nothing says which integers `N` has. At a type you name,
the prover knows the range:

```fixed
fn next(i: N is Integral, n: N) -> N with Overflow = if i < n: i + 1 else: i

fn next8(i: u8, n: u8) -> u8 = if i < n: i + 1 else: i
```

The prover uses every prop of the file that is proved or assumed when it
decides whether an operation or a read needs a check. You do not name it
where you use it:

```fixed
fn voxel(v: Volume, x: u64, y: u64, z: u64) -> f64 with Overflow + OutOfBounds =
    if x < v.width && y < v.height && z < v.depth:
        v.cells.at((z * v.height + y) * v.width + x)
    else:
        OutOfBounds.outOfBounds()
```

With `rowFits` in the file, and invariants of `Volume` that give the number
of its cells, nothing of that position is checked at run time. `rowFits` is
used twice: for the row `z * v.height + y`, and for the cell in it. A prop
may also rest on those written before it.

An instance is found by its operations, so write the prop with the shape of
the code, `z * h + y < d * h`. An `assume prop` is used as a proved one is:
if it is false, a check that was needed is gone.

## Properties on capabilities

The invariant belongs to the capability, so a value typed
`C is Sorted` is sorted:

```fixed
cap Sorted of (Part is Ord) extends Sequencing:
    prop sorted: fold(true, (acc, prev, curr) -> acc && prev <= curr)

cap NonEmpty extends Sequencing + Sized:
    prop nonEmpty: size > 0
```

A prop about the members removes checks where they are called. The
compiler shows it for each satisfaction, from the bodies that run there:

```fixed
data One:
    One

cap Mk:
    fn mk(i: u64) -> u64
    prop big: forall (x: Self, i: u64) -> 0 < x.mk(i)

One satisfies Mk:
    fn mk(i: u64) -> u64 = if i < 5: 5 else: i

fn share(x: is Mk, i: u64, n: u64) -> u64 = n / x.mk(i)
```

`share` declares no `DivideByZero`. A satisfaction with a body that
returns 0 for some `i` is `error[E102]`, with that `i`. Where the compiler
can neither show the prop nor find such a value, the satisfaction gets
`warning[W116]`: the prop is then open, and only calls on the types that
uphold it use it. Where you have tested it, write `assume prop big` in the
satisfaction: that trusts the prop for this type, and the others are still
checked. In the capability, `assume prop` trusts it for every type. To make
an open prop an error, refine the result:
`fn mk(i: u64) -> u64 is positive()`
([`properties.md` Rule P3.1.a](../properties.md)).

A capability may take a value in its `of` clause, and its props may name
it. Each satisfaction is then checked with its own value:

```fixed
cap Fix of (n: u64, A):
    fn count -> u64
    prop exact: forall (c: Self) -> c.count() == n

One satisfies Fix of (3, u8):
    fn count = 3
```

With `fn count = 4` this is `error[E102]`, and the counterexample says `n = 3`.

A condition on a result belongs in a refinement, not in the capability. `cap Above(n: u64)`
is a function that generates a refinement, and no type satisfies a refinement:
`One satisfies Above(5)` is `error[T010]`
([`type_system.md` Rule 6.3.4](../type_system.md)).
A capability that takes a value and that types satisfy, `cap Row(s: Schema)`, is planned and not built.

The laws of the prelude's capabilities, and of those you import from another
package, are checked in the same way for each type of yours that satisfies one. Where the warning names such a law, test
it, and write `assume prop` with its name in the satisfaction to trust it.
The laws of `Integral`, `Monoid`, `Updating`, `Grid` and the orders ask for
more: a type that does not show one is refused.

`forall` quantifies over values, and `suchThat` restricts them:

```fixed
cap Stack extends Sequencing + Sized:
    fn push(value: Part) -> Self
    fn pop -> Self

    prop pushIncrements: forall (s: Self, x: Part) ->
        s.size < 18446744073709551615 implies s.push(x).size == s.size + 1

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

## Laws of equality and order

`Eq` and the three tiers of order, `StrictPartialOrd` (`<`, `>`),
`PartialOrd` (`<=`, `>=`) and `Ord` (`compare`), carry their laws as
props:

```fixed
cap Eq:
    fn eq(other: Self) -> bool
    prop reflexive: forall (a: Self) -> a == a
    prop symmetric: forall (a: Self, b: Self) -> a == b implies b == a
    prop transitive: forall (a: Self, b: Self, c: Self) -> a == b && b == c implies a == c

cap StrictPartialOrd:
    fn lt(other: Self) -> bool
    prop irreflexive: forall (a: Self) -> !(a < a)
    prop transitive: forall (a: Self, b: Self, c: Self) -> a < b && b < c implies a < c

cap PartialOrd extends StrictPartialOrd + Eq:
    fn le(other: Self) -> bool
    prop nonStrict: forall (a: Self, b: Self) -> (a <= b) == (a < b || a == b)
    prop congruent: forall (a: Self, b: Self, c: Self) -> a == b && b < c implies a < c
    prop congruentRight: forall (a: Self, b: Self, c: Self) -> a == b && c < a implies c < b

cap Ord extends PartialOrd:
    fn compare(other: Self) -> is Ordering
    prop total: forall (a: Self, b: Self) -> a <= b || b <= a
    prop consistent: forall (a: Self, b: Self) -> a.compare(b).fold(() -> a < b, () -> a == b, () -> b < a)
```

`consistent` ties `compare` to `<` and `==`: a type that writes a
correct `lt` and `le` beside `compare = Order.Less` is
`error[E102]: prop failed: R.Ord.consistent`, so what `compare` says
and what `<` says agree on every type whose laws hold.

**Built.** Where a prop speaks of a type parameter bounded by `Ord`,
the prover uses the laws as premises, so this prop is proved and
rests on `StrictPartialOrd.transitive[N]`:

```fixed
cap Ranked of (N is Ord):
    fn rank -> N
    prop trans: forall (a: N, b: N, c: N) -> a < b && b < c implies a < c
```

The reflexivity, antisymmetry and transitivity of `<=` are not laws of
their own: the prover derives them from these. No law below `Ord`
forces totality, so a componentwise order on a pair is a `PartialOrd`
whose laws are all proved:

```fixed
data P:
    P(x: u8, y: u8)

P satisfies Eq:
    fn eq(other: P) = self.x == other.x && self.y == other.y

P satisfies PartialOrd:
    fn lt(other: P) = self.x <= other.x && self.y <= other.y && !(self.x == other.x && self.y == other.y)
    fn le(other: P) = self.x <= other.x && self.y <= other.y
```

It has no `Ord`, so `compare` on it is `error[T010]`, and
`forall (a: P, b: P) -> a <= b || b <= a` is refuted at `P(0, 1)` and
`P(1, 0)` ([`stdlib.md`](../stdlib.md) §4.8).

Each satisfaction discharges the laws once. A data type that writes
its own `compare` gets them as props of its own (`Rev.Ord.total`),
which the prover decides from the body of `compare`
([`stdlib.md`](../stdlib.md) Rule S4.8.a):

```fixed
data Rev:
    Rev(n: u8)
Rev satisfies Ord:
    fn compare(other: Rev) = Order.Less
```

is `error[E102]: prop failed: Rev.StrictPartialOrd.irreflexive;
counterexample: a = Rev(0)`. A law the prover can neither
prove nor refute is `error[E112]` until the satisfaction writes
`assume prop transitive` for it (`assume prop StrictPartialOrd.transitive`
where the type discharges the laws of `Eq` too, whose `transitive` has
the same name). A `compare` may call itself on the parts of a value: the
prover shows its laws by induction ([Induction](#induction)). A written `eq` discharges the laws
of `Eq` the same way: `fn eq(other: Odd) = self.n < other.n` is
refuted as neither reflexive nor symmetric. Once proved or assumed, the laws
of `Rev` are premises of a prop whose `Self` or binder is a `Rev`, and a
proof that rests on an assumed one is itself `assumed`.

The prover reads the bodies by what each member is, not by the block
it sits in: a `compare` written in a block of `cap MyOrd extends Ord`
decides the same laws as in a block of `Ord`, with `<` and `<=` read
from it, and a `le` that `MyOrd` gives a default body, or that the
block writes, is read in place of the one derived from `compare`.

A type that writes its own `eq` derives no order, nor does a type
with such a field: an order stands beside the `==` it was written
for. `a < b` on it is `error[T010]`, with the hint to write its
`PartialOrd` or `Ord`
([`stdlib.md`](../stdlib.md) §4.8). A type that writes `lt` alone, in
`satisfies StrictPartialOrd`, has `<` and `>` and no `<=`: its derived
`le` and `compare` would not be its `lt`'s. A type that writes `lt` and
no `le` (in `satisfies PartialOrd`, beside `compare` in `satisfies
Ord`, or in a `satisfies StrictPartialOrd` of its own with an empty
`satisfies PartialOrd`) gets `le` as `a == b || a < b`, the equality
first; writing `le` too is allowed, for a value compared in one pass,
and then `nonStrict` is checked.

The laws of `BigDecimal`'s order, whose `compare` the prover does not
read, are premises too, recorded `assumed` with that as their reason
after a test over hostile texts (`modes/decimal_laws`;
[`stdlib.md`](../stdlib.md) Rule S4.15.d).

A float has no `Eq` and no order above `<`. A program may give it one,
`f64 satisfies Eq` with `fn eq(other: f64) -> bool = self.ieeeEq(other)`,
and then its laws are obligations as for a data type: the prover does
not model floats, so each is `error[E112]` until the block writes
`assume prop` for it, and an assumed law of a float is false at NaN.
What the block writes is what `<` and `>` run on the float (and `==`,
`!=` once it gives `Eq`, `<=`, `>=` once it gives `PartialOrd`; without
such a block those four are `error[T010]`, literals included), what every
comparison through a bound runs, and what a data type with a float
field compares by. The block
is always `warning[W112]`: the float has the capability in the whole
program. A block that gives a float `Substitutive` is `error[E109]`
instead: `1.0 / -0.0` and `1.0 / 0.0` differ though the two zeros are
equal. A capability's default `eq` that would reach a float counts, and runs,
as written; on an integer or `String` it is `error[E066]`. `x.ordered()` or a
wrapper `data` type is the lawful way
([`stdlib.md`](../stdlib.md) Rule S4.9.f).

The same holds for the other members a primitive or a prelude type has
built in. A program's `cap Loud extends Show: fn show -> String =
"loud"` with `u8 satisfies Loud` makes `"loud"` what `show` gives on
`u8` everywhere: a direct call, a bound, and the derived `show` of a
data type with a `u8` field. The block is `warning[W113]`; a wrapper
`data` type keeps the prelude's `show`. The arithmetic of `Numeric`, the
bounds of `Limits`, the conversions of `ToInteger`, the bit operations of
`Bits`/`SignedBits`/`BitSize`/`BitComposition`/`BitRotation` and the members of
`Float` cannot be replaced on a primitive, since the prover, constant folding
and the laws of `Ordered` read them as what they are: `error[E066]`
([`stdlib.md`](../stdlib.md) §5).

## Induction

A prop about a function that calls itself is shown by induction, without
a word from you. The prover takes one variable, assumes the prop for its
smaller values, and shows it of the value itself:

```fixed
data L:
    N
    C(h: u64, t: L)

rec fn most(a: L, n: u64) -> bool = match a:
    L.N => true
    L.C(h, t) => h <= n && most(t, n)

rec fn even(n: u64) -> bool = if n == 0: true else: !even(n - 1)

prop more: forall (a: L, n: u64, m: u64) -> most(a, n) && n <= m implies most(a, m)
prop evens: forall (n: u64) -> even(n) == (n % 2 == 0)
```

Smaller is the tail of a list, a branch of a tree, or an integer nearer
to an end of its type. The order that a recursive `compare` gives a list
or a tree is shown to be one in the same way.

So are the laws of a `Monoid` whose `combine` walks a list, and any
equation of functions that return a list or a tree. A claim that does
not hold gets a counterexample:

```fixed
L satisfies Monoid:
    Self.fn zero = L.N
    rec fn combine(o: L) = match self:
        L.N => o
        L.C(h, t) => L.C(h, t.combine(o))

rec fn back(a: L) -> L = match a:
    L.N => L.N
    L.C(h, t) => back(t).combine(L.C(h, L.N))

prop over: forall (a: L, b: L) -> back(a.combine(b)) == back(b).combine(back(a))
prop twice: forall (a: L) -> back(back(a)) == a
```

`twice` is proved with the help of `over`: without that line it is open.

Several values may get smaller in turn, as when two sorted lists are
merged. The prover orders them: the first gets smaller, or it stays and
the next does. With `lows` as a help, `order` is proved:

```fixed
rec fn merge(a: L, b: L) -> L = match a:
    L.N => b
    L.C(h, t) => match b:
        L.N => a
        L.C(k, u) => if h <= k: L.C(h, merge(t, b)) else: L.C(k, merge(a, u))

fn low(a: L, n: u64) -> bool = match a:
    L.N => true
    L.C(h, _) => n <= h

rec fn sorted(a: L) -> bool = match a:
    L.N => true
    L.C(h, t) => low(t, h) && sorted(t)

prop lows: forall (a: L, b: L, n: u64) -> low(a, n) && low(b, n) implies low(merge(a, b), n)
prop order: forall (a: L, b: L) -> sorted(a) && sorted(b) implies sorted(merge(a, b))
```

Where a proof needs another fact, write that fact as a prop of its own.
With `evens` in the file, a function that counts down by two can be shown
equal to `even`; without it, the prop stays open
([`properties.md`](../properties.md) Rule P7.2.d).

### Functions in props

A call may be given a function, also where what it calls is recursive.
`forall` can bind one: the prop then speaks of every function of that
type.

```fixed
data T:
    Leaf
    Node(l: T, k: u64, r: T)

fn flip(t: T) -> T = t.fold(() -> T.Leaf, (l, k, r) -> T.Node(r, k, l))

prop flips: forall (t: T) -> flip(flip(t)) == t
prop fused: forall (a: List of u64, f: u64 -> u64, g: u64 -> u64) ->
    a.map(f).map(g) == a.map((x) -> g(f(x)))
```

Both are proved. The derived `fold`, `para` and `map` and the prelude's
own `fold`, `foldRight` and `map` need no lemma of yours. The bound
function has no effects: `f: u64 -> u64 with Overflow` is
`error[E100]`. A law about a size is proved too:
`a.map(f).size == a.size`
([`properties.md`](../properties.md) Rule P4.2.c).

Every call in a prop must be shown to return. Bound the arguments with
`implies`, or write the operation that cannot fail, such as
`wrappingAdd`.

A prop of any function also helps to prove props of one function, as a
lemma.

## Substitution

`Substitutive` says that equal values cannot be told apart. A type
whose `Eq` is derived has it; the prover then reads `a == b` as one
value, so `a == b implies a.x == b.x` is proved for `data Pt(x: u8,
y: u8)`. A type that declares its own `Eq` may satisfy it, with a prop
for each function that reads its structure:

```fixed
Angle satisfies Substitutive:
    assume prop turn: forall (a: Angle, b: Angle) -> a == b implies turn(a) == turn(b)
```

Every read of the structure counts, wherever it stands: one that is
not on a parameter of the function it is in (a call's result, a value
inside a lambda, a field of a holder) is `error[E109]` at the read,
with the hint to write a reader with its prop and call it. A member
of a capability that a field serves without a body
(`Ratio satisfies HasNum` with a field `num`) is a reader too, since
generic code reads the field through it. A reader without its prop is
`error[E109]`. A prop covers the one member its call resolves to, not
another member of the same name, and the reader's result must itself
be `Substitutive`: a reader into a type that is not (a declared `Eq`
alone is not enough) says nothing, and is `E109` with the type named
([`stdlib.md`](../stdlib.md) Rule S4.7.b).
Its own `eq`, and its `lt`, `le` and `compare` where it satisfies
`PartialOrd`, read the structure freely: the laws of the order it
discharges (`congruent`, `nonStrict`, `consistent`) give their
substitution, so an `lt` that tells apart values its `eq` equates is
refuted there, not here.
The prover proves `turn`'s prop from the written `eq`, so `assume` is
not needed there, and uses it as a premise of other props
(Rule S4.7.c).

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

The arguments of a refinement are constants, or parameters of the
signature it stands in
([`type_system.md`](../type_system.md) Rule 6.3.3). The compiler
proves it at each call: `validateAge(29)` compiles, and
`validateAge(2999)` is `E107`. A generic caller can only pass on a
parameter that has the same refinement. A refinement
costs nothing at run time: nothing wraps the value. `cap Between(min:
N is Ord, max: N) of N` is sugar for the function `between`.

A generator may be made of others, joined with `+`, after its own props if
it has any ([`properties.md`](../properties.md) Rule P3.4):

```fixed
fn from(low: u64) -> cap of u64 =
    prop above: low <= Self

fn upto(high: u64) -> cap of u64 =
    prop under: Self <= high

fn percent() -> cap of u64 = from(1) + upto(100)

fn share(p: u64 is percent()) -> u64 = 100 / p
```

A `data` type can take value parameters in its `of` clause. Different
bounds then give different types:

```fixed
data Bounded of (N is Numeric + Ord, lo: N = 16, hi: N = 24):
    Bounded(value: N)

    prop inRange: forall (b: Self) ->
        b.lo <= b.value && b.value <= b.hi

fn clamp(n: i64) -> Bounded of (i64, 0, 10) =
    if n < 0: Bounded.Bounded(0)
    else if n > 10: Bounded.Bounded(10)
    else: Bounded.Bounded(n)

fn left(b: Bounded of (i64, 0, 10)) -> i64 = b.hi - b.value
```

`Bounded of (i64, 0, 10)` and `Bounded of i64`, which has the defaults
16 and 24, are distinct types. A constructor call takes the values from
the type expected of it, else the defaults. `b.hi` is the 10 of the type
of `b`: no value stores it, and the prover knows it, so `left` performs
no `Overflow`. Unlike a refinement, `Bounded` wraps its value in a
variant.

## Data invariants

**Built.** A prop of a `data` body that speaks of a value of the type
(`self`, or a `forall` binder of type `Self`) is an invariant, checked
wherever a value is built ([`properties.md`](../properties.md) Rule
P3.2.a): at each constructor call, from what the caller knows, as a
refinement is at a call.

```fixed
data Pos:
    Pos(k: u8)
    prop pos: self.k > 0

fn make(n: u8) -> Pos = if n > 0: Pos.Pos(n) else: Pos.Pos(1)
// Pos.Pos(0) is error[E111]: prop Pos.pos does not hold for this value:
//     counterexample: k = 0
```

A site the prover neither proves nor refutes is `E111` too, with a hint
that names the three ways out: a branch that states the condition, a
refinement of the parameter, or `assume prop` on the data type. Under `assume prop` a site is an error only where no value of it can
satisfy the prop (`Pos.Pos(0)`, or `Pos.Pos(n)` under `if n == 0`);
`Pos.Pos(n)` with an unknown `n` passes on the program's word. Once the
package compiles, an invariant is `proved` (or `assumed`), a premise of
the props that name the type (in either form, `self` or `forall`), and
a fact wherever a field of a value is
read: `fn f(d: Pos) -> u8 = 10 / d.k` performs no `DivideByZero`. The
value needs no name, so `10 / make(n).k` performs none either. For a
type with parameters the invariant holds at every list of arguments: with
`prop pos: self.n > 0` in `data Box of T`, the prop
`forall (b: Box of u64) -> b.n > 0` is `proved`. At the head of a list
the invariant holds in the case where the list has one, and says nothing
of an empty list. A `Variant as ctor` mapping is a site
too: the invariant must hold there for every value of the fields.

An invariant may be a call of a top-level `fn` that gives a `bool` and
performs nothing ([`properties.md`](../properties.md) Rule P3.2.c). An
`if` on the same call then proves it, also where the prover cannot read
the body, as here, where it folds a list:

```fixed
fn small(ds: List of u8, e: i64) -> bool = ds.fold((d, rest) -> d <= 9 && rest, () -> true) && e >= 0

data Digits:
    Digits(ds: List of u8, e: i64)
    prop small: forall (d: Self) -> match d:
        Digits.Digits(ds, e) => small(ds, e)

fn digitsOf(ds: List of u8, e: i64) -> is Optional of Digits =
    if small(ds, e): Optional.some(Digits.Digits(ds, e)) else: Optional.none
```

## Refined integer parameters

**Built.** A parameter of a top-level function can refine its integer
type. Inside the function the refinement is a premise of the static
prover, so `n * 3` below cannot overflow and performs nothing:

```fixed
fn between(min: N is Ord, max: N) -> cap of N =
    prop inRange: min <= Self && Self <= max

fn triple(n: u64 is between(0, 1000)) -> u64 = n * 3

fn clamped(m: u64) -> u64 = if m <= 1000: triple(m) else: triple(1000)

fn small(k: u64 is between(1, 9)) -> u64 = triple(k)
```

Each call must prove the refinement from what the caller knows: a
literal (`triple(1000)`), the condition of an enclosing `if`
(`clamped`), the caller's own refinement (`small`), or the elements of
a list it builds. Nothing is checked at run time and nothing is taken
on trust ([`effects.md`](../effects.md) Rule E3.6.e). A call the prover
does not prove is an error, and the compile exits with class 11:

```fixed
fn h(m: u64, k: u64) -> u64 = if m < k && k < 3000: triple(m) else: 0
// error[E107]: refinement between(0, 1000) on u64 is not proved here:
//   counterexample: the argument may be 2998
//   hint: known here: m < k, k < 3000; test the argument with an `if`
//   whose condition the prover reads
```

A goal that runs out of the prover's budget says `not proved within
the budget of <N> steps` instead. A function with a refined parameter
is called by name only: `let q = triple` and `xs.map(triple)` are
`E107`, since the calls of the value would prove nothing. A refinement
written on a field or on a lambda's parameter is `E107` too, until the
compiler establishes it there. So is one on a parameter of a `pub fn` in
a package: a caller in another package does not see it.

The other way to bound an input is a guard that performs the effect
itself, which the prover then reads as a condition:

```fixed
fn scaled(n: u64) -> u64 with Overflow =
    if n > u64.max / 3: Overflow.overflow() else: n * 3
```

`n * 3` performs nothing there, and the caller handles or declares
`Overflow` instead of proving a bound.

## Refined elements of an array

**Built.** `Array of u8 is ascii()` says that each element of the array has
the refinement ([`effects.md`](../effects.md) Rule E3.6.e.11). The prelude's
`ascii()` is a `u8` below 128. The compiler proves it where the elements come
from: what the function of a `tabulate` returns, the value of a `set`, and
the parameters and results that say so. In return it knows it of each
element that `a.at(i)` gives, or that a `map` or a `fold` takes:

```fixed
fn low() -> cap of u64 =
    prop under: Self < 5

fn total(a: Array of u64 is low()) -> u64 =
    a.fold(0, (sum, x) -> sum.wrappingAdd(x * 2))

fn remainders(n: u64) -> u64 = total(Updating.tabulate(n, (i) -> i % 5))
```

Text can so be made of bytes without a test at run time, and without a
function that trusts its caller: `String.fromUtf8` performs `Decode`, and
loses it where the bytes are shown to be ASCII
([`stdlib.md`](../stdlib.md) Rule S3.7.c). `text.bytes()` goes the
other way: it gives the UTF-8 bytes of a `String` as `Bytes`, without a copy.

```fixed
fn digit(n: u64) -> u8 is ascii() = 48 + (n % 10).toU8()

fn digits() -> String = String.fromUtf8(Updating.tabulate(10, digit))

fn starred(a: Array of u8 is ascii(), at: u64) -> Array of u8 is ascii() =
    if at < a.size(): a.set(at, 42) else: a

fn stars() -> String = String.fromUtf8(starred(Updating.tabulate(3, digit), 1))
```

## Facts in a signature

**Built.** The argument of a refinement may be a parameter written before
it, and a refinement may stand on a result and on a parameter of a
function type. A signature then says how its values relate:

```fixed
fn below(n: N is Ord) -> cap of N =
    prop under: Self < n

fn last(n: u64, f: (u64 is below(n)) -> u64) -> u64 =
    if n == 0: 0 else: f(n - 1)

fn capped(n: u64) -> u64 is below(n) =
    if n == 0: unreachable("no number is below 0")
    else if n > 5: 5
    else: n - 1

fn g(m: u64) -> u64 = last(m, (i) -> m - i)

fn h(m: u64) -> u64 = m - capped(m)
```

`last` must prove that `n - 1` is below `n` where it calls `f`; in the
lambda, `m - i` needs no check for it. `capped` must prove its result of
each value it returns, and `h` knows it of the call.

The parameters of a function type may have names, so that one may
speak of another:

```fixed
fn pairs(n: u64, f: (k: u64 is below(n), i: u64 is below(k)) -> u64) -> u64 =
    if n < 2: 0 else: f(n - 1, n - 2)

fn p(m: u64) -> u64 = pairs(m, (k, i) -> k - i)
```

The names are no part of the type: a lambda names its parameters as it
likes.

A refinement of a data type speaks of its fields:

```fixed
data Image:
    Image(width: u64, cells: Array of f64)

fn column(v: Image) -> cap of u64 =
    prop inside: Self < v.width

fn like(v: Image) -> cap of Image =
    prop same: Self.width == v.width

fn left(v: Image, x: u64 is column(v)) -> u64 = v.width - x

fn both(v: Image, w: Image is like(v), x: u64 is column(v)) -> u64 with Overflow =
    left(v, x) + left(w, x)
```

A `let` keeps what is known of a value: after `let u = v`, `left(u, x)`
is accepted as `left(v, x)` is.

`left(w, x)` is accepted because `w` is as wide as `v`; without
`is like(v)` it is `E107`. None of this exists at run time.
`bench/imaging/walnut_fdk.fixed` reconstructs a volume of three sides
this way, without a check in the loops that do it.

A value known by a bound is refined by its size, or by its sides if it
is a grid:

```fixed
type Line = RandomAccess of (f64, u64)

fn sameSizeAs(a: Line) -> cap of Line =
    prop long: Self.size() == a.size()

fn dot(a: Line, b: is Line + sameSizeAs(a)) -> f64 =
    upto(a.size()).fold(0.0, (s, i) -> s + a.at(i) * b.at(i))
```

`dot` reads both arrays at each position of `a` and performs no
`OutOfBounds`. A caller shows that the sizes are equal, by how it built
the arrays or by a test, `if a.size() == b.size(): dot(a, b) else: 0.0`;
otherwise the call is `E107`.

A member that builds a value may say this of its result. `Grid` does, so
a caller of `Grid.tabulate(n, n, f)` has a square grid on every type:

```fixed
Self.fn tabulate(width: u64, height: u64, f: (u64 is indexBelow(width), u64 is indexBelow(height)) -> A)
    -> Self is ofSides(width, height) with Overflow
```

Each type that satisfies the capability proves it in its own body, or the
body is `E107`.

For any value with a `size`, the prelude has `ofSize`. This function gives
256 counts, and its callers may read each of them without `OutOfBounds`:

```fixed
fn zeros() -> is Counts + ofSize(256) = Updating.tabulate(256, (_i) -> 0)
```

A refinement of a data value reads the sizes of its fields the same way:

```fixed
data Wave:
    Wave(re: Image, im: Image)

fn squares(n: u64) -> cap of Wave =
    prop real: Self.re.width == n && Self.re.height == n
    prop imaginary: Self.im.width == n && Self.im.height == n
```

With `else` and an effect, a call that does not prove the requirement
tests it, and performs the effect if the test fails:

```fixed
fn dot(a: Line, b: is Line + sameSizeAs(a) else OutOfBounds) -> f64 =
    upto(a.size()).fold(0.0, (s, i) -> s + a.at(i) * b.at(i))

fn norm(a: Line) -> f64 = dot(a, a)

fn both(a: Line, b: Line) -> f64 with OutOfBounds = dot(a, b)
```

`norm` proves it: no test, no effect. `both` cannot, so the sizes are
compared once, before `dot` starts, and its row says so. Without
`with OutOfBounds`, `both` is `E080`.

A method of a capability may refine its parameters and its result too,
by an earlier parameter or by `self`, the receiver. Each satisfaction
proves the result, and each call may use it. The prelude's `Updating` does so
with the generators `within`, whose values are the positions of `c`, and
`indexBelow`, whose values are the positions of what has `n` of them:

```fixed
fn within(c: C is Sized of (A, I)) -> cap of (I is Integral) =
    prop inside: 0 <= Self && Self < c.size()

fn indexBelow(n: N is Integral) -> cap of N =
    prop inside: 0 <= Self && Self < n

cap Updating of (A, I is Integral) extends DenseIndexed of (A, I):
    Self.fn tabulate(size: I, f: (I is indexBelow(size)) -> A) -> Self
    fn set(index: I is within(self), value: A) -> Self
    prop built: forall (n: I, f: I -> A) -> 0 <= n implies Self.tabulate(n, f).size() == n
    prop kept: forall (c: Self, i: I, v: A) -> 0 <= i && i < c.size() implies c.set(i, v).size() == c.size()
    prop ended: forall (c: Self, i: I) -> i < 0 || c.size() <= i implies c.get(i).fold((_) -> false, () -> true)
```

Each call of `set` proves its index. A function that receives an index
can ask the same of its own callers, `i: u64 is within(a)`, and promise
it of its result, as `root` in `bench/imaging/components.fixed` does.
`tabulate` promises its function a position at each call, and each type
that writes a `tabulate` proves it.

The three laws say what a size is, so a proof can use them. After
`let b = a.set(i, v)`, an index of `a` is one of `b`, and what a `fold`
passes from step to step keeps its size where each step keeps it:

```fixed
fn ones(a: is Updating of (u64, u64)) -> is Updating of (u64, u64) =
    upto(a.size()).fold(a, (b, i) -> b.set(i, 1))
```

A type of your own that satisfies `Updating` keeps the laws too. The
compiler shows them from the bodies where it can, and is `E112` where it
cannot, until the satisfaction writes `assume prop kept`
([`stdlib.md` Rule S4.16.i](../stdlib.md)).

> Source: [`examples/11_properties.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/examples/11_properties.fixed)
