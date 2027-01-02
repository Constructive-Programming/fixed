# Recursion schemes

Functions in Fixed are **total** unless they declare `Diverge`.
Recursion goes through the data type's derived `fold`, `unfold` and
`para` ([`type_system.md` §7.4](../type_system.md)), or it is
structural: each call around the cycle passes a strict sub-value bound
by a `match` on a parameter, or the parameter whole, and every way round
has at least one call that passes something smaller. A smaller integer
counts too ([below](#recursion-on-an-integer)), and so does a
[smaller list or tree](#a-smaller-value-that-is-no-part). So `fn left = via(self)` in a satisfaction,
with `via` matching its tree and calling `l.left()` on a branch, is
structural.
Other recursion between functions needs `with Diverge`; without it,
it is the error `T027`. A recursive function is written `rec fn`, and the
compiler warns of it ([below](#recursion-is-marked-and-discouraged)). A capability's default bodies may not recurse
through `self` at all (`T028`). A call through a bound, `x.sz()`
with `x: T is Sz`, runs the body of each type that callers pass for
`T`, through generic callers too: `W satisfies Sz: fn sz = size(self)`
with `fn size(x: T is Sz) -> u64 = x.sz()` is `T027`, while
`fn sz = size(self.w)` on a `W` field is fine: a field read is a
part of `self`, as a variable a pattern binds is. One helper used at
several levels of your types, `bracket(self.body)` in one type's
`show` and `bracket(self.first)` in another's, is fine too: each type
the helper is called at is checked on its own, and so is each type
passed to a function's anonymous bound (`a: is Numeric`), a nested
function's as a top-level one's. Where the type is not
known (a function passed as a value, or a forwarding chain past the
compiler's finite inference bound), the call may run every body of
the member. A call on a field whose type is the data type's own
parameter is followed through the concrete type arguments calls pass
and constructors build: `Box.Box(self).sz()`, where `Box.sz` calls
`sz` on its field, is `T027` when `self` is a `W` whose `sz` loops,
and so is `hide(self).read()` behind a nested `hide` or a chain of
forwarding calls. Limits: a generic construction whose type argument
is not yet known stays unknown and reaches every body of the member,
and inference through forwarding calls is depth-bounded; a cycle
across a package boundary where only a downstream package instantiates
the generic body, or through a data type that holds a function of
itself, is not seen. An operator
counts as the member it stands for: `a + b` on a value bounded by
`Numeric` is a call of `add`. A default body that a type runs
is that type's body too, so a written body that calls a default
that calls it back is `T027`, and so is one through a function
nested in that default. A member that a data type derives
from its fields (`show`, `==`, the order) calls the member on each
field, so `T.compare` written as `W.W(self) < W.W(other)`, with
`data W: W(t: T)`, calls itself too. Wrapping a strict sub-value
still descends: on a list's tail `t`, `W.W(t).show()` or
`(t, t).show()` inside `show` is structural, but `(t, self).show()`
is not. A struct literal reads as its constructor: `W { a: self }.show()`
calls itself.

Every sample on this page compiles with the compiler at the head of
`main`, except the rejected `meet` loop shown under [When you need a
loop](#when-you-need-a-loop). The `para` sample and the `factorial` sample come from
`examples/07_recursive_data.fixed`; that example as a whole still has
type errors on names the prelude does not provide yet.

## Fold (catamorphism)

`fold` collapses a structure bottom-up: each variant gets a function,
and recursive positions arrive **already folded** to the result type.
`fold` is derived from the shape of the `data` type:

```fixed
data Expr:
    Lit(value: f64)
    Add(left: Expr, right: Expr)
    Mul(left: Expr, right: Expr)
    Neg(inner: Expr)

// `fold` is derived from the shape of `Expr`: one function per variant,
// and each recursive field arrives already evaluated.
fn eval(e: Expr) -> f64 with Rounding =
    e.fold(
        (v) -> v,
        (l, r) -> l + r,
        (l, r) -> l * r,
        (x) -> -x,
    )
```

`eval(Expr.Add(Expr.Lit(1.5), Expr.Mul(Expr.Lit(2.0), Expr.Neg(Expr.Lit(3.0)))))`
is `-4.5`.

## Unfold (anamorphism)

The dual: build a structure top-down from a seed. The step takes the
seed and `build`, and calls `build` with another seed where the part
made from that seed goes. A branch that does not call `build` ends the
structure:

```fixed
fn toNat(n: u64) -> Nat =
    Nat.unfold(
        n,
        (remaining, build) ->
            if remaining == 0:
                Nat.Zero
            else:
                Nat.Succ(build(remaining - 1))
    )
```

`build` is an ordinary function, so a step may do more with it. It
skips an element by returning `build(…)` alone, and ends in a value that
already exists by returning that value:

```fixed
fn oddsOnto(n: u64, old: List of u64) -> List of u64 =
    List.unfold(n, (k, build) ->
        if k == 0: old
        else: if k % 2 == 0: build(k - 1)
        else: List.Cons(k, build(k - 1)))
```

`oddsOnto(5, [100])` is `[5, 3, 1, 100]`. An `unfold` ends if the
compiler sees each seed run out, as `k - 1` does here, by the rules for
[recursive functions](#structural-recursion); otherwise it
performs `Diverge`. `unfoldN(limit, seed, end, step)` needs no such
proof: `build` gives `end` at depth `limit`.

A remainder is below its divisor, so Euclid's algorithm needs no
`Diverge` either. The greatest common divisor is the last remainder
that is not 0:

```fixed
fn remainders(a: u32, b: u32) -> List of u32 =
    List.unfold((a, b), (pair, build) ->
        let (x, y) = pair
        if y == 0: List.Nil else: List.Cons(y, build((y, x % y))))

fn gcd(a: u32, b: u32) -> u32 = remainders(a, b).fold(a, (_, r) -> r)
```

The test may also state the step itself. Below, nothing is known of
`parent`, but the walk goes on only to a smaller number:

```fixed
fn path(parent: u64 -> u64, from: u64) -> List of u64 =
    List.unfold(from, (i, build) ->
        let p = parent(i)
        List.Cons(i, if p < i: build(p) else: List.Nil))
```

Unfold followed by fold is a **hylomorphism**. Factorial as a
hylomorphism:

```fixed
data ListF of A:
    Nil
    Cons(head: A, tail: ListF of A)

fn factorial(n: u64) -> u64 with Overflow =
    let sequence = ListF.unfold(
        n,
        (remaining, build) ->
            if remaining == 0:
                ListF.Nil
            else:
                ListF.Cons(remaining, build(remaining - 1))
    )
    sequence.fold(
        () -> 1,
        (head, tail) -> head * tail
    )
```

`factorial(5)` is `120`. Integer `*` performs `Overflow` when the
result leaves `u64`, so `factorial` declares it.

What the backend builds today (`--no-fusion` turns fusion off, for
measurement):

- A derived `unfold` or `unfoldN`, possibly followed by derived
  `map`s, whose result one derived `fold` or list left fold consumes,
  is fused into loops over the seed that build no structure. Fusion
  needs each intermediate value to occur once in the function, and the
  step and `map` functions to have an empty effect row; integer
  arithmetic in the step performs `Overflow` and blocks fusion unless
  the static prover removes the effect, float arithmetic performs only
  `Rounding`, a mark that blocks nothing, and an `unfold` whose
  termination is not established performs `Diverge` and is not fused.
  A step that reads an array is fused where the prover shows every
  position in range, since such a read has no effect: in a walk
  that goes on only while `p < i`, each `i` is at most the first one.
  The result of the `fold` can promise a refinement too, `-> u64 is
  within(parent)`: the compiler proves it of each leaf the step returns
  and of each function of the `fold`. `root` in
  `bench/programs/arrays/components.fixed` is such a walk.
  A step that returns `build(…)` alone is fused too; one that returns a
  finished value, or looks at what `build` returns, is not.
  `unfoldN(limit, seed, end, step)` bounds the unfolding depth without
  adding `Diverge` of its own (while preserving any effects `step`
  performs). A right fold of a list, `para`, and effectful steps are
  not fused.
- A `fold` with a function for each variant, or a `foldRight`, of a short
  list that the same function writes out may build no list: only the calls
  of its functions are left (`spec/compilation_model.md` Rule CM5.5). This
  is no guarantee, and a left fold of such a list stays a loop.
- The fold may be in another function the structure is passed to (a
  consumer, `fn total(xs: List of N is Numeric, z: N) -> N`), and the
  `map`s in functions between (transformers, `fn twice(xs) =
  bumped(bumped(xs))`), generic ones included: each is inlined as its
  clone for the call's types, which is built in every mode. A fold of
  a fresh structure that is left unfused is listed, with why, under
  `unfused` in `fixed compile <file> --explain-memory`.
- The functions may be in different packages. A release link fuses
  them, where it can compile the program as one
  ([`compilation_model.md`](../compilation_model.md) Rule CM8.7). The
  compile of a package does so only with `--fuse-imports` (Rule CM7.3.a),
  and a `--dev` link then has the loop too. This is no guarantee: a
  library may ship no bodies, and the structure is then built, with the
  same result.
- Derived `fold`, `para`, `unfold` and `map` of lists and `Nat` run in
  bounded native stack ([`type_system.md`](../type_system.md)
  Rule 7.4.b.3), with a step that gives `build(…)` as the last field,
  returns it alone, or returns a finished value. Trees still take one
  native frame per level, and so does an `unfold` whose step does
  anything else with `build`; `--explain-memory` lists those under
  `unfolds`, with the reason. In a step with effects, bind a value that
  a call computes with `let` before the constructor: as an argument
  after `build(…)` it has to run after that child is built.
- An unfused `unfold` of a tree whose step is a closure built in view
  has its step inlined, so it builds each node directly, with no layer
  cell in between.
- Known lambdas and statically known functions passed to a derived
  `fold` (including a list's `fold`), `unfold` or `unfoldN` of a
  statically known data type never allocate a callback closure or make
  an indirect callback call at the site: captures are passed explicitly
  to a specialised direct helper, including through aliases, forwarded
  arguments, recursive copies, concrete clones, and non-escaping
  wrapper lambdas that capture a known closure (including a wrapper
  body beyond a plain call and a captured closure with known captures
  of its own), in every build mode and with fusion on or off. Nested
  capture propagation stops at a repeated closure code or
  `Steps.maxCaptureDepth` levels, where the nested closure is passed as
  a value, so recursive wrapping terminates; a closure that escapes or
  is loaded from data remains a value. It is a cell of its
  captures, and its call a `match` on which closure it is, with a direct
  call in a branch for each closure that can reach it ([`memory_management.md`](../memory_management.md)
  Rule PR5.6.a). The calls in a package are written when the
  application is linked.

## Para (paramorphism)

A plain `fold` gives you the folded children with no way back to the
originals. When a step must *keep* one subtree as it was (inserting
into a binary search tree rebuilds the descent path and keeps the
other branch), use the derived `para`, which provides each recursive
position as the original and a function that folds it. A subtree whose
function is not called is not folded, so a search takes one path
([`type_system.md` Rule 7.4.g](../type_system.md)):

```fixed
data Tree of A:
    Leaf(value: A)
    Branch(left: Tree of A, value: A, right: Tree of A)
    Empty

fn insert(tree: Tree of (A is Ord), value: A) -> Tree of A =
    tree.para(
        // Leaf(v): no recursive subtrees.
        (v) ->
            value.compare(v).fold(
                () -> Tree.Branch(Tree.Leaf(value), v, Tree.Empty),  // lt
                () -> Tree.Leaf(v),                                   // eq — no duplicates
                () -> Tree.Branch(Tree.Empty, v, Tree.Leaf(value)),  // gt
            ),
        // Branch: each recursive field is itself, then the function that inserts into it.
        (left, leftIns, v, right, rightIns) ->
            value.compare(v).fold(
                () -> Tree.Branch(leftIns(), v, right),  // lt: rebuild left, keep right verbatim
                () -> Tree.Branch(left, v, right),        // eq: no change
                () -> Tree.Branch(left, v, rightIns()),  // gt: keep left verbatim, rebuild right
            ),
        () -> Tree.Leaf(value),                            // Empty
    )
```

`insert(insert(insert(Tree.Empty, 5), 2), 8).show()` is
`Branch(Leaf(2), 5, Leaf(8))`.

With its callbacks written at the call, `para` costs what the same function
written with recursion does, and what `fold` does where every subtree is folded.
Where a callback is a value that is chosen at run time, or keeps the function of a
subtree, each step builds a function for each subtree. That is several times as slow.
`fixed compile <file> --explain-memory` lists such calls under `paras`, with the reason.

## Derivations over the fields

`fold` has one callback per variant, so it is written for one type. To say
how a member is made for *any* data type, give the capability a default
body with `self.foldFields` (one value) or `self.foldFieldsWith` (two)
([`type_system.md` Rule 7.4.k](../type_system.md)):

```fixed
cap Print:
    fn print -> String =
        fn field(i: u64, name: String, a: F is Print, rest: () -> String) -> String =
            (if i == 0: "" else: ", ").concat(name).concat(": ").concat(a.print()).concat(rest())
        self.foldFields(field, () -> "", (name, n, fields) ->
            if n == 0: name else: name.concat("(").concat(fields()).concat(")"))

u64 satisfies Print:
    fn print = self.show()

data Point:
    Point(x: u64, y: u64)
Point satisfies Print
```

`Point.Point(1, 2).print()` is `Point(x: 1, y: 2)`. The step gets each
field and `rest`, the fold of the fields after it. A step that does not
call `rest` stops there. A field whose type does not satisfy `Print` is
an error at `Point satisfies Print`.

A step with a name can have props, with an unknown for what `rest` gives.
The prelude states the laws of `==` so, once for its step `sameField`
([`stdlib.md` Rule S4.7.d](../stdlib.md)), and those of `compare` for
`orderField` ([Rule S4.8.b](../stdlib.md)). You can write such props for a
step of your own: the compiler reads its body to prove them.

The derived `==`, `compare` and `show` are written this way too, in the
prelude ([Rule S4.7.e](../stdlib.md)). You need not ask for those: a type
has them where its fields do. The elements of an array are its fields, so an
`Array of A` has them where `A` does ([Rule S4.7.f](../stdlib.md)). Its `show`
is `Array(1, 2, 3)`, and an array comes before a longer one that it begins.

Text that grows at its end is cheap: `s.concat(x)` adds to `s` in place when
nothing else holds `s`, so a loop that hands on `s.concat(x)` is linear. The
digits of a `u32` in `s.concat(n.show())` go there directly, with no text for
`n.show()` alone. A step that puts text *before* `rest()`, as `Print` does
above, copies what `rest()` gave once for each field. The derived `show` does
not.

## Folding over the parts

The derived `fold` has a function for each variant. To go over the
*elements* of your own type, as over those of a list, ask for `Folding`
([`type_system.md` Rule 7.4.l](../type_system.md)). A satisfaction without
a body asks for it:

```fixed
data Rose of A:
    Rose(value: A, kids: List of (Rose of A))
Rose satisfies Folding

data Sum:
    Sum(n: u64)
Sum satisfies Monoid:
    Self.fn zero = Sum.Sum(0)
    fn combine(other: Sum) = Sum.Sum(self.n.wrappingAdd(other.n))
```

Now `r.fold(0, (n, x) -> n + x)`, `foldRight`, `find` and `foldMap` go
over each element, the fields from first to last and through the list.
On a type with the shape of a list both `fold` and `foldRight` run in
bounded stack, however long the value is; on a tree they take a frame for
each level.
`foldMap` turns each element into a value of a
[`Monoid`](../stdlib.md) and combines them: `r.foldMap((x) -> x.show())`
joins text, since `String` is a monoid, and
`r.foldMap((x) -> Sum.Sum(x)).n` adds. `combine` has no effects, so a sum
says what it does at the limit of `u64`; this one wraps.

A monoid owes three laws: grouping does not matter, and `zero` changes
nothing on either side. The compiler reads the bodies of `zero` and
`combine` and proves the laws, as it does here. A law that is false is
`error[E102]` with values that break it: a `combine` that takes the mean
of two numbers gets one. A law it cannot decide is `error[E112]` until the
satisfaction says `assume prop`. That is so for a `combine` that calls
itself, and for one over `wrappingSub`, whose laws are in fact false: an
assumed law is your word, so check it first. The law statuses are
described under [Properties](properties.md).

## Functions that work for any type, as values

A type that only the parameters of a function type speak of is chosen by
each call of that function
([`type_system.md` Rule 5.1.4](../type_system.md)). So `both` below calls
`f` with a number and with text:

```fixed
fn both(f: (is Show) -> String) -> String = f(1).concat(f("a"))

fn boxed(pre: String) -> (is Show) -> String = (a) -> pre.concat(a.show())
```

`both((a) -> a.show())` is `1a`, and `both(boxed("<"))` is `<1<a`. The
lambda knows `a` by its bound only. A lambda with a bound in its own
annotation can be named and called at several types:
`let f = (a: is Show) -> a.show()`.

If another part of the signature speaks of the type, the caller of the
outer function chooses it, once: in
`fn apply(f: (T is Show) -> String, x: T) -> String`, `f` takes what `x`
is. Such a function cannot be kept in a field of a `data` type yet
(`T005`).

## Recursion is marked, and discouraged

A function that calls itself, alone or through others, is written
`rec fn`, also in a `satisfies` block. Without `rec` it is the error
`T035`. With it, the compiler warns:

```text
warning[W117]: `size` calls itself: recursion is discouraged in Fixed, and a future version may not allow recursive calls at all
```

The hint shows how to write the function with `fold`, `para` or
`unfold`. Prefer that: a fold ends by its form, runs in bounded stack on
a list, fuses with what makes the list, and is simple for the prover. A
derivation over the fields ([above](#derivations-over-the-fields)) needs
no mark, though it comes back to a type that contains itself.
([`type_system.md` Rule 7.4.h.2](../type_system.md))

The rest of this page says which recursion is accepted.

## Structural recursion

A function may call itself on a strict part of a parameter, bound by a
`match` on that parameter:

```fixed
rec fn size(tree: Tree of A) -> u64 with Overflow =
    match tree:
        Tree.Leaf(_) => 1
        Tree.Branch(left, _, right) => size(left) + 1 + size(right)
        Tree.Empty => 0
```

Each call may take a part of another parameter, as long as none is set
back:

```fixed
rec fn merge(xs: List of u64, ys: List of u64) -> List of u64 =
    match xs:
        List.Nil => ys
        List.Cons(x, t) => match ys:
            List.Nil => xs
            List.Cons(y, u) => if x < y: List.Cons(x, merge(t, ys)) else: List.Cons(y, merge(xs, u))
```

## A smaller value that is no part

A quicksort calls itself with lists that are no parts of its parameter,
but lists that `filter` makes:

```fixed
rec fn sorted(xs: List of u64) -> List of u64 =
    match xs:
        List.Nil => List.Nil
        List.Cons(h, t) =>
            let above = sorted(t.filter((x) -> x >= h))
            sorted(t.filter((x) -> x < h)).foldRight(List.Cons(h, above), (x, r) -> List.Cons(x, r))
```

The compiler counts constructors. `filter` keeps some of the elements of
`t`, so its list is no longer than `t`, which is shorter than `xs`. It
reads this from the body of `filter`, as it would from that of your own
function: `t.map(f)`, a function that drops the first elements, or a list
of trees still to visit serve in the same way.

```fixed
rec fn sum(todo: List of (Tree of u64), total: u64) -> u64 with Overflow =
    match todo:
        List.Nil => total
        List.Cons(Tree.Branch(left, x, right), rest) =>
            sum(List.Cons(left, List.Cons(right, rest)), total + x)
        List.Cons(Tree.Leaf(x), rest) => sum(rest, total + x)
        List.Cons(Tree.Empty, rest) => sum(rest, total)
```

## Recursion on an integer

A function may also call itself with a smaller integer. The compiler
must be able to prove that the argument is less than the parameter at
every call:

```fixed
rec fn gcd(a: u64, b: u64) -> u64 =
    if b == 0: a else: gcd(b, a % b)
```

The proof uses what the program tests (`b == 0`), the refinements of the
parameters and the props in scope. `gcd` needs only the test of `b`: a
law of `Integral` says that a remainder is below its divisor.

An integer type has a least value, so an integer that only falls cannot
fall for ever. Below that value the subtraction performs `Overflow`,
which aborts. So a countdown on an `i64` that tests `n == 0` is accepted
with `Overflow` in its row, although `n` may start below 0. With the test
`n <= 0` the prover shows that `n - 1` fits, and the effect is gone.

## Counting up

An integer that only rises ends the calls too:

```fixed
rec fn countup(i: u64, n: u64) -> u64 with Overflow =
    if i >= n: i else: countup(i + 1, n)

rec fn search(low: u64, high: u64, target: u64) -> u64 with Overflow =
    if low >= high: low
    else:
        let middle = low + (high - low) / 2
        if middle < target: search(middle + 1, high, target) else: search(low, middle, target)
```

In `countup` the parameter `i` rises at every call. In `search` neither
`low` nor `high` moves at every call. There the compiler takes the
comparison that the function tests, `low >= high`, and proves that the
distance between its two sides falls. The sides are made of parameters,
`let`s, constants, sizes, `+`, `-` and `*`.

The bound of a counter may be anything, also what an effect gives. A
counter may also be a field of a record or an element of a tuple:

```fixed
rec fn squares(a: Array of u64, i: u64) -> Array of u64 with Overflow =
    if i < a.size(): squares(a.set(i, i * i), i + 1) else: a

data Fib:
    Fib(left: u64, now: u64, next: u64)

rec fn fib(at: Fib) -> u64 with Overflow =
    if at.left == 0: at.now else: fib(Fib.Fib(at.left - 1, at.next, at.now + at.next))
```

A generic function is judged at each type it is called with, since a
bound like `Integral` gives laws and no range:

```fixed
rec fn up(i: N is Integral + Ord, n: N) -> N with Overflow + Rounding =
    if i < n: up(i + 1, n) else: i
```

A `pub fn` may be called at any type by another package, so there such a
counter needs `with Diverge`.

A function may have several counters, and several functions may count
together:

```fixed
rec fn scan(x: u64, y: u64, width: u64, height: u64) -> u64 with Overflow =
    if y >= height: 0
    else if x >= width: scan(0, y + 1, width, height)
    else: 1 + scan(x + 1, y, width, height)

rec fn even(i: u64) -> u64 with Overflow = if i > 9: 0 else: odd(i + 1)
rec fn odd(i: u64) -> u64 with Overflow = even(i + 1)
```

In `scan` the counter `y` rises at one call and stays at the other,
where `x` rises. A counter may be set back only where one before it moves on. A list and a counter
go together in the same way.

A call of a function to itself in tail position, as in `countup`, is a jump and takes no stack.

## When you need a loop

A counter that may stand still is rejected:

```fixed
rec fn climb(i: u64, n: u64, step: u64) -> u64 with Overflow =
    if i >= n: i else: climb(i + step, n, step)
```

The compiler reports:

```text
error[T027]: `climb` calls itself
  hint: `climb` does not recurse on a part of a parameter, and the prover does not show that an integer it passes is less than the parameter in that position at every call, or greater at every call: test it with an `if` whose condition the prover reads, or declare `with Diverge` in its row (and its callers') if it may not return. Other ways out: `fold`, `para`, a `match` on the parameter, `unfold`
```

With a `step` of 0, `i` never reaches `n`. Test it, `if i >= n || step == 0`,
or bound the loop by folding a `Nat` unfolded from an iteration count, as
`fibIter` in `examples/01_basics.fixed` does, or declare `with Diverge`
on the function and on its callers:

```fixed
rec fn climb(i: u64, n: u64, step: u64) -> u64 with Diverge + Overflow =
    if i >= n: i else: climb(i + step, n, step)
```

That a function ends does not say when. This one misses its end where
`i` starts above `n`, and then counts up to the largest `u64`, where it
aborts:

```fixed
rec fn meet(i: u64, n: u64) -> u64 with Overflow =
    if i == n: i else: meet(i + 1, n)
```

Its row says so: `Overflow` is there because the prover does not show
that `i + 1` fits. With the test `i >= n` it does, and the row is empty.

A function can also run for ever without calling itself by name: it takes
a function out of a value, and gives it that value.

```fixed
data F:
    F(f: F -> u64 with Diverge)

fn app(x: F) -> u64 with Diverge =
    match x:
        F.F(f) => f(x)
```

To take `f` out performs `Diverge`, so the row of `app` says so. Without
it:

```text
error[E080]: effect Diverge is not declared by app
  hint: what uses `F.f` performs `Diverge`: a function can be given itself there
```

The same holds for an effect whose operation gives a function that
performs that effect. A function under the result of a field,
`children: u64 -> Tree`, is no such case.

`Diverge` has no handler, so it reaches `main`'s row.

## Streams: `codata`

A `data` type says how its values are built. A `codata` type says what
you can ask of a value, and each answer is computed when you ask. So a
value can stand for something that has no end:

```fixed
data Step of (E, A):
    Done
    Skip(rest: Stream of (E, A))
    Emit(head: A, rest: Stream of (E, A))

codata Stream of (E, A):
    step: Step of (E, A) with E

fn from(start: u64) -> Stream of (E, u64) =
    Stream.unfold(start, (i, build) -> Step.Emit(i, build(i.wrappingAdd(1))))

fn filtered(s: Stream of (E, A), keep: A -> bool with E) -> Stream of (E, A) =
    Stream.unfold(s, (t, build) ->
        match t.step:
            Step.Done => Step.Done
            Step.Skip(r) => Step.Skip(build(r))
            Step.Emit(a, r) => if keep(a): Step.Emit(a, build(r)) else: Step.Skip(build(r)))

fn mapped(s: Stream of (E, A), f: A -> B with E) -> Stream of (E, B) =
    Stream.unfold(s, (t, build) ->
        match t.step:
            Step.Done => Step.Done
            Step.Skip(r) => Step.Skip(build(r))
            Step.Emit(a, r) => Step.Emit(f(a), build(r)))

fn take(s: Stream of (E, A), n: u64) -> Stream of (E, A) =
    Stream.unfold((n, s), (p, build) ->
        let (left, t) = p
        if left == 0: Step.Done
        else:
            match t.step:
                Step.Done => Step.Done
                Step.Skip(r) => Step.Skip(build((left, r)))
                Step.Emit(a, r) => Step.Emit(a, build((left.wrappingSub(1), r))))

rec fn total(s: Stream of (E, u64), acc: u64) -> u64 with E + Diverge =
    match s.step:
        Step.Done => acc
        Step.Skip(r) => total(r, acc)
        Step.Emit(a, r) => total(r, acc.wrappingAdd(a))

fn main() -> () with Console + Diverge =
    let sum = from(1) |> filtered((x) -> x.and(1) == 1) |> mapped((x) -> x.wrappingMul(3)) |> take(5) |> total(0)
    Console.printLine(sum.show())
```

This prints `75`. `unfold` makes a stream from a seed and a step; the step
runs when `s.step` is read, and `build(next)` stands for the stream from
the next seed. `E` is the row of effects that a read performs, so the
function you give to `mapped` may print or fail, and the row of `total`
says so.

`build` may stand only in the result of the step. This step reads the
stream it has not made yet:

```fixed
codata Numbers:
    next: u64

fn wrong(n: u64) -> Numbers = Numbers.unfold(n, (i, build) -> build(i).next)
```

```text
error[T036]: `build` is used before the observation has a result, which may then never come
```

**The library.** You do not have to write these stages: the module
`std.stream` has them, with `Stream` and `Step`.

```fixed
use std.io.Console
use std.stream.{iterate, filter, map, take, fold}

fn main() -> () with Console + Diverge =
    let odds = iterate(1, (i) -> i.wrappingAdd(1)) |> filter((x) -> x.and(1) == 1) |> map((x) -> x.wrappingMul(3)) |> take(5)
    Console.printLine(fold(odds, 0, (acc, x) -> acc.wrappingAdd(x)).show())
```

This prints `75` too. The names are in scope only where you `use` them, so
your own `map` or `take` does not clash. [`stdlib.md` §4.19](../stdlib.md)
lists all of them.

**What it costs.** Where the compiler knows the stages, as here, it makes
one loop out of them: no closure and no cell for an element. Stages that
you write fuse as well as any others. Where it does not know them, for
instance because a `fold` over a list adds them at run time or because
they come from another package, a stream is a closure, and
`fixed compile <file> --explain-memory` names it under `unfused` with the
reason. See the
[measurements](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/streams-2026-12-31.md).

A stream made of known stages takes the time of the same loop in C.

`s.concat(t)` is `append(s, t)`, since `Stream` satisfies `Concat`, so a function
that takes an `is Concat` takes a stream too.

**On several threads.** A `fold` of such a stream runs in parallel by itself
where its operation is associative, as `wrappingAdd` is, and where the
positions of the elements are known before they are read: `range`, `map`,
`filter`, `take`, `drop`, `zipWith`, `append`, `flatMap`, and `iterate` by a
constant step. `parFoldMap` asks for it, and does not compile where it cannot:

```fixed
use std.io.Console
use std.stream.{range, map, parFoldMap}

data Sum: Sum(n: u64)
Sum satisfies Monoid:
    Self.fn zero = Sum.Sum(0)
    fn combine(other: Self) = Sum.Sum(self.n.wrappingAdd(other.n))

fn main() -> () with Console + Diverge =
    let total = range(0, 1000) |> map((x) -> x.wrappingMul(x)) |> parFoldMap((x) -> Sum.Sum(x))
    Console.printLine(total.n.show())
```

This prints `332833500`. With a `filter` and then a `take` in the pipeline it
is an error, since no thread can know where its part begins:

```text
error[E113]: a lane of this call cannot run in parallel: its elements have no positions that are known before they are read, so there is nothing to cut
```

**Without `Skip`.** `Step` can do with `Done` and `Emit`. A stage that
drops elements then looks for the next one itself:

```fixed
data Step of (E, A):
    Done
    Emit(head: A, rest: Stream of (E, A))

codata Stream of (E, A):
    step: Step of (E, A) with E + Diverge

rec fn sought(s: Stream of (E, A), keep: A -> bool with E) -> Step of (E, A) with E + Diverge =
    match s.step:
        Step.Done => Step.Done
        Step.Emit(a, r) => if keep(a): Step.Emit(a, r) else: sought(r, keep)

fn filtered(s: Stream of (E, A), keep: A -> bool with E) -> Stream of (E, A) =
    Stream.unfold(s, (t, build) ->
        match sought(t, keep):
            Step.Done => Step.Done
            Step.Emit(a, r) => Step.Emit(a, build(r)))
```

It fuses to the same loop. The search may never find an element, so
`step` has `Diverge`; with `Skip`, a single read always ends.

A function that reads a stream to its end has `Diverge`, since the stream
may have none. The compiler also gives the warning for recursion there
(`W117`), although no `fold` can take its place.

> Source: [`examples/07_recursive_data.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/examples/07_recursive_data.fixed)
