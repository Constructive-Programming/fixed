# Capabilities, not data

Functions in Fixed declare what their arguments can *do*, not which
container holds them. The signature names capabilities, and the
compiler is to choose the representation
([`type_system.md` §6](../type_system.md)). Representation selection is
built in part: source builds and package linking can apply selected
representations; full rebinding in precompiled packages, link-time type
tables, release clones and source-level cost inference remain open
([README, Status](https://github.com/Constructive-Programming/fixed/blob/main/README.md#status)).

## Ask for the capability

A bound `is Folding of (N is Numeric)` admits any collection that can
be folded:

```fixed
fn sum(numbers: is Folding of (N is Numeric)) -> N with Arithmetic =
    numbers.fold(0, (acc, x) -> acc + x)
```

This compiles. Called on `[1, 2, 3]` it gives `6`, and on
`[1.5, 2.0]` it gives `3.5`. Integer `+` performs the effect
`Overflow` when the result leaves the range of the type, and `+` on
floats performs `Rounding`, since the result is the nearest value of
the type ([`effects.md` §3.6](../effects.md)). Generic code over
`N is Numeric` may do either, so it declares both. `Arithmetic` is the
name of `Overflow`, `DivideByZero` and `Rounding` together, and a
function that declares it may perform any of the three.

A capability can declare constructors with `Self.fn`, so code can
build values of it as well as read them. These two declarations are
taken from `examples/02_collections.fixed`, which type-checks; the
backend does not compile that example yet:

```fixed
cap Sequencing:
    fn head -> is Optional of Part
    fn init -> Self
    fn tail -> Self
    fn last -> is Optional of Part
    Self.fn cons(h: Part, t: Self) -> Self

cap Optional extends Functor + Folding:
    Self.fn some(value: Part) -> Self
    Self.fn none -> Self
    fn fold(onSome: Part -> R, onNone: () -> R) -> R
    fn isDefined -> Boolean
    fn orElse(e: Self) -> Self
```

A call such as `Optional.some(x)` builds a value of a data type that
provides the capability through `satisfies`; see
[Error handling](error-handling.md). Generic code calls a static
member on a type parameter (`T.make()` for `x: T is Make`), and a
default body or a `satisfies` block, a primitive's too, calls another
on `Self` (`Self.fromN(9)`, `Self.parse(s)`).

`Part` is the element type. In a capability without an `of` clause,
such as these, it is the satisfying type's last argument, so a type
without arguments cannot satisfy them. In a capability with an `of`
clause, `Part` is the first parameter its members use: in
`cap Coll of A: fn get -> A; fn same(d: Part) -> Part`, `Part` is `A`,
and `Two satisfies Coll of u8` makes it `u8`, at a bound
`C is Coll of A` too. With no parameter used, a clause's only type
parameter is `Part`; one with two unused, or only value parameters,
has no `Part` (`T034`).

## Bundle capabilities

A `type` alias names a bundle of capabilities. It is an alias only:
it creates no new type and no wrapper. It is a bound, so a type does
not satisfy it (`error[T010]`): write one `satisfies` for each of its
capabilities, or declare `cap Whole extends Ca + Cb` and satisfy that.
From `examples/02_collections.fixed`:

```fixed
type ArrayLike = Sequencing + RandomAccess + Sized + Empty
type Collection = Sequencing + Functor + Folding + Filtering + Empty
```

In that example, `binarySearch` takes `sorted: C is ArrayLike of (A is Ord)`.
The specification lets the capability set narrow the representation:
with `Sequencing + Folding` the compiler may choose a linked list, and
with `RandomAccess + Sized` it should choose a contiguous array
([`type_system.md` §6.5](../type_system.md)). Source lowering and
package linking apply part of this; the full general selector remains
open. The weakest bound admits the most representations.

The prelude's `RandomAccess of (A, I)` adds no member to
`DenseIndexed of (A, I)`. It is a promise that `get` takes constant time
([`stdlib.md` Rule S4.16.a](../stdlib.md)), so a list whose `get` walks
its cells should not claim it. The compiler does not check the promise:
cost props are planned for a future release. The example above declares
its own `RandomAccess`, which hides the prelude's.

The prelude's built-in packed array satisfies `RandomAccess` and
`Updating` for elements of every type but a resource: numbers, records,
strings, other arrays. A record lies in the array itself, not behind a
pointer, so a loop over its fields reads memory in order. A bound of the two
selects the array ([`stdlib.md` Rule S4.16.c](../stdlib.md)):

```fixed
fn ramp(n: u64) -> is RandomAccess of (f32, u64) + Updating of (f32, u64) with Rounding =
    Updating.tabulate(n, (i) -> i.toF32() * 0.5)
```

`ramp(4).at(1)` is `0.5`, and `ramp(4).set(1, 10.0)` writes in place
when nothing else holds the array.

The array satisfies `Sequencing` too, for the same elements. `cons` and
`tail` each build one new array and copy the elements into it, so a loop
that takes an array apart with `tail` does quadratic work: read it by
position instead. A bound of `Sequencing` alone still selects the list,
where both take one step
([`stdlib.md` Rule S4.14.c](../stdlib.md)).

To loop over the numbers below `n`, ask for a sequence that can be folded:

```fixed
fn total(a: Array of u64) -> u64 =
    FoldingSequence.indices(a.size()).fold(0, (sum, i) -> sum.wrappingAdd(a.at(i)))
```

The program names no list, and none is built. The compiler knows that
each `i` is below `a.size()`, so the reads need no test and `total` has no
`OutOfBounds` in its row
([`stdlib.md` Rule S4.14.e](../stdlib.md)).

`set` has no failure: its index is refined, `index: I is within(self)`,
so the compiler must be shown that it is a position of the array. A
test shows it, and so does a read at the same index:

```fixed
fn stored(a: is Updating of (u64, u64), i: u64) -> is Updating of (u64, u64) =
    if i < a.size(): a.set(i, 7) else: a

fn bumped(a: is Updating of (u64, u64), i: u64) -> is Updating of (u64, u64) with Overflow + OutOfBounds =
    a.set(i, a.at(i) + 1)
```

Without either it is `E107`
([refinement types](properties.md#facts-in-a-signature)).

A type around an array needs no test in its own `set`: the compiler reads
the size from the body of `size`, and the index is proved by the caller:

```fixed
data Boxed:
    Boxed(cells: Array of u64)

Boxed satisfies Updating of (u64, u64):
    fn size = self.cells.size()
    fn get(i: u64) = self.cells.get(i)
    Self.fn tabulate(n: u64, f: u64 -> u64) = Boxed.Boxed(Updating.tabulate(n, f))
    fn set(i: u64, v: u64) = Boxed.Boxed(self.cells.set(i, v))
```

`validIndex` is the law of `DenseIndexed`: `get` has a value at every
position below the size. The compiler reads that from the bodies of `get`
and `size` here. Where it cannot, the type gets `error[E112]`: write
`assume prop validIndex` once you have checked the law yourself. A type
that writes its own `at` has to give a value at each position too.

`at` aborts with `OutOfBounds` when the position is outside the array.
Where the compiler proves that it is inside, the read has no such
effect, on any type, and the packed array reads with no test
([`stdlib.md` Rule S4.16.e](../stdlib.md)):

```fixed
fn total(a: is RandomAccess of (u64, u64)) -> u64 =
    if 1 < a.size(): a.at(0).wrappingAdd(a.at(1)) else: 0
```

A position that `tabulate` passes is proved too, whatever type is built:
its signature says that `f` gets positions only, and a type that writes
its own `tabulate` has to prove that of each call of `f`:

```fixed
fn doubled(a: is RandomAccess of (f32, u64) + Updating of (f32, u64)) -> is RandomAccess of (f32, u64) + Updating of (f32, u64) with Rounding =
    Updating.tabulate(a.size(), (i) -> a.at(i) * 2.0)
```

The proof uses the conditions around the read, the size a `tabulate`
was given, and the bounds of a list built in view. It may also use
what a caller knows: if a call shows that `x < n`, `y < n` and
`img.size() == n * n`, that call runs a version of the function where
`img.at(y * n + x)` has no test. Any other call keeps the test. The
same holds of a member whose body is known at the call.

For values by column and row, the prelude has `Grid`
([`stdlib.md` Rule S4.16.f](../stdlib.md)):

```fixed
type Image = Grid of f32

fn mirrored(img: Image) -> Image with Overflow =
    Grid.tabulate(img.width, img.height, (x, y) -> img.at(img.width - 1 - x, y))
```

`at(x, y)` tests the column against the width and the row against the
height, and makes neither test where the compiler proves both, as in
`mirrored`. On a flat array, a column past the edge reads the next row
instead. `set(x, y, v)` tests nothing: as for an array, each call shows that
both coordinates are inside. `img.pixels` is the same values as a flat `RandomAccess`, row
after row, without a copy. The prelude's `Raster`, the type a `Grid`
bound selects, is an ordinary data type over the packed array: a
program can write its own the same way, generic over the element. Its
constructor is checked: `Raster.Raster(2, 2, cells)` compiles only
where `cells` is known to hold four values.

The prelude's `U16s` and `F32s` are such types too. They read the bytes of
an array as little-endian numbers, by position and without a copy:
`U16s.U16s(Console.readAll())` is a `RandomAccess of (u16, u64)`, so
`counts.at(i)` needs no byte offset.

The prelude's `Bytes` is such a bound with a name, not a type:

```fixed
type Bytes = RandomAccess of (u8, u64) + Sequencing of u8 + Eq + Ord + LittleEndian
```

Written bare it is its bound, so `fn first(b: Bytes) -> u16 with OutOfBounds =
b.u16Le(0)` takes any value that has all five, and `Bytes.empty()` builds
one ([`type_system.md` Rule 5.8.a](../type_system.md)). Only the packed
array of `u8` has them all. A value built with no expected type, as in
`let b = Bytes.empty()`, also takes the bounds its uses ask for, so a
type that lacks one of them is never chosen for it. A use is a function
it is passed to, or a member called on it: after
`let c = Updating.tabulate(n, f)`, the call `c.u16Le(0)` adds
`LittleEndian`. The uses fix the types of literals too:
`Updating.tabulate(8, (_i) -> 9)` passed where
`is RandomAccess of (u8, u64)` is wanted holds `u8`s. The call may be
the argument itself: `doubled(Updating.tabulate(3, (i) -> i.toF32()))`
needs no `let`
([`type_system.md` §6.5.1](../type_system.md)).

## Sets of small numbers

A set such as the columns that queens attack fits in a word, with a bit for
each place. `BitSet` lets the program speak of places, and name the word
only where it makes the first set:

```fixed
// The squares of the next row that no queen attacks.
fn free(all: S is BitSet, cols: S, left: S, right: S, queen: S) -> S =
    let c = cols.union(queen)
    let l = left.union(queen).up(all)
    let r = right.union(queen).down()
    all.minus(c).minus(l).minus(r)

fn afterCorner(n: u64) -> u32 with Overflow =
    let all = u32.upTo(n)
    let none = all.minus(all)
    free(all, none, none, none, u32.single(0))
```

`u32` has 32 places, `u64` has 64, and `BitArray`, an array of words, has
any number, at the cost of an array for each new set. All give the same
answers. `u32.upTo(40)` performs `Overflow`: a set that does not fit never
loses a place. `up` takes the set to stay within, and there is no complement,
because the width of the word would show in both
([`stdlib.md`](../stdlib.md) Rule S4.9.n).

A type of your own can satisfy `BitSet`. The compiler checks its bodies
against the six laws: one that breaks a law is an error with the values that
show it, and a law the compiler cannot decide is `warning[W116]`
([properties](properties.md)).

## Tables that never change

A `let` at the top level is a constant. It asks for capabilities too, so a table
says what you do with it and not how it is stored:

```fixed
data Ellipse:
    Ellipse(value: f64, a: f64, b: f64, cos: f64, sin: f64)

fn ellipse(value: f64, a: f64, b: f64, degrees: f64) -> Ellipse with Rounding =
    let t = degrees * f64.pi / 180.0
    Ellipse.Ellipse(value, a, b, t.cos(), t.sin())

let head: is Sequencing + Folding of Ellipse = [
    ellipse(2.0, 0.69, 0.92, 0.0),
    ellipse(-0.02, 0.11, 0.31, -18.0)
]

let width: u64 = 64 * 4
let pixels: u64 = width * width

fn total() -> f64 with Rounding = head.fold(0.0, (sum, e) -> sum + e.value)
```

You write the type. The compiler
computes it, the cosines included, and puts the result in the
executable as read-only data: `total` allocates nothing, and lanes read
the table without copying it. If the compiler cannot compute a
constant, `W115` says why, and each use computes it.

The type may be any bound: `let limit: is Show = 120` is a number that
the program may only show. The value decides what it is.

The value may come from code that can overflow, divide by zero, read out
of bounds or run forever: the compiler runs it, so it sees whether that
happens. If it does, the program does not compile (`E114`), and using
the constant performs no effect:

```fixed
rec fn gcd(a: u64, b: u64) -> u64 with Diverge + DivideByZero =
    if b == 0: a else: gcd(b, a % b)

let step: u64 = gcd(48, 36)
```

It stops after 5,000,000 steps; `--constant-steps=N` changes that. Any
other effect, such as `Console`, is an error.

A constant that is a number is that number to the prover too, however it
was computed: `fn cell(i: u64 is below(step)) -> u64` works, with
`below` a generator of your own. `pub let` exports a constant from a package
([`type_system.md` Rule 5.13](../type_system.md),
[`compilation_model.md` Rule CM5.9](../compilation_model.md)).

## Two capabilities, one member name

A sum of capabilities is symmetric: `Stack + TaskQueue` and
`TaskQueue + Stack` are one bound, and a member reached through two
`extends` paths is one member
([`type_system.md` Rule 6.2](../type_system.md)). Two capabilities
may each declare a member of one name; the bound keeps both, and the
arguments of a call choose:

```fixed
cap Stack:
    fn push(v: u8) -> Self
    fn top -> u8

cap TaskQueue:
    fn push(v: String) -> Self
    fn front -> u8

fn f(x: is Stack + TaskQueue) -> u8 = x.push(1).top
```

Here `x.push(1)` is `Stack.push`, since only it takes a `u8`. Only the
argument types count, never the type expected of the result. Where the
arguments accept both members, the call is `error[E067]`, whose help
names the ways out. One is a qualified call, which names the
capability and passes the receiver first: `Stack.push(x, 1)` and
`TaskQueue.push(x, 1)` are the two members, in code and in a `prop`.
Another is a block in the bound, which renames or hides members
through that bound only:

```fixed
fn f(x: is Stack + {TaskQueue push -> enqueue, -front}) -> u8 =
    x.enqueue(9).top
```

Here `x.push` is `Stack.push`, `x.enqueue` is `TaskQueue.push`, and
`front` has no name. The value still satisfies all of `TaskQueue` and
passes where a `TaskQueue` is wanted. A qualified call still reaches a
hidden member, `TaskQueue.front(x)`, with `warning[W062]`: drop the
exclusion, or drop the call. A block may stand wherever a sum
does: in `extends`, and in a `type` alias. For a capability with one
instance method, own or inherited (static members do not count),
`{One -> single}` renames it. A child capability that declares a member of its
parent's name with the same signature restates it, and the two are one
member.

Where the two members mean the same thing, the bound may say so with a
merge item, and the use compiles:

```fixed
fn total(x: is Sized + {Buffer size == Sized.size}) -> u64 = x.size

Ring satisfies Buffer:
    fn size = self.n
    prop size == Sized.size
```

Every type passed to `total` must state that its two bodies agree: the
short form `prop size == Sized.size` (or the same prop written out with
`forall`), which the static prover proves from the two bodies or which
`assume prop` takes on trust, or a body that delegates,
`fn size = Sized.size(self)`. A type without it is `error[E108]` where
it is passed. The members must have one signature and a result whose
equality is structural (an integer, `String`, a data type with a
derived `Eq` of such fields), since the compiler may run either body.
A type that gets two bodies for one restated member needs the same
proof (`error[E068]` without it).

`Optional` extends `Folding`, and its `fold(onSome, onNone)` is another
member than `Folding`'s `fold(init, f)`: `o.fold((x) -> x, () -> 0)` is
`Optional`'s and `o.fold(0, (a, x) -> a + x)` is `Folding`'s. A data
type that satisfies `Optional` defines `Folding`'s members in a
`satisfies Folding` declaration of its own, as
`examples/03_option_result.fixed` does.

## Capabilities vs data

Use `data` when you need a closed set of variants that you can match,
such as a JSON tree or an expression tree. A `data` type gets a
derived `fold`; use `match` where the shape of a value matters.
[Working with JSON](working-with-json.md) shows both in one program.

### A wrapper costs nothing

Give a number a type of its own where a mix-up would be an error:

```fixed
data Meters:
    Meters(n: f64)

data Feet:
    Feet(n: f64)

fn toFeet(m: Meters) -> Feet with Rounding = Feet.Feet(m.n * 3.28084)
```

`Meters` and `Feet` are different types: passing one for the other does
not compile, and each can satisfy its own capabilities. In memory both are
the `f64` they hold. Structure alone decides how a value is laid out, not
the names in it, so a type that wraps one field takes the room of that
field and no more, in a list, in another record and in generic code too.
Two records with the same fields in the same order have one layout as
well. The [model](../proofs.md) proves this for a wrapper of any type;
[Rule CM3.9](../compilation_model.md) has the details.

## Asking only for what a function needs (`W119`)

When a private function asks for a capability intersection (directly or through
a `type` alias) with an unused capability, or fixes a primitive parameter used
solely through capability members, the compiler emits an advisory
`warning[W119]` with a verified replacement signature:

```fixed
fn greater(a: f64, b: f64) -> f64 = if a.ieeeLt(b): b else: a
// warning[W119]: greater fixes a and b to f64 but only requires Float
//   suggested signature: fn greater(a: N is Float, b: N) -> N
```

Every suggestion is rechecked in isolation against the function and its callers
before reporting, so inferred literal types, effects, totality, refinements,
props and ownership remain unchanged. The warning never rewrites code or alters
code generation. To keep an intentional concrete representation in a body, pin
it with an explicit ascription (`let x = x is u32`); on the command line,
`--no-warn-parameter-specificity` (or `--warn-parameter-specificity=off`)
disables `W119`, and `--warn-parameter-specificity=all` opts into reviewing
`pub` functions and uncalled private helpers ([`reports.md` Rule RP5.5](../reports.md)).

> Source: [`examples/02_collections.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/examples/02_collections.fixed),
> [`examples/01_basics.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/examples/01_basics.fixed)
