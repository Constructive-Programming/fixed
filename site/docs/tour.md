{%
laika.excludeFromNavigation = false
%}

# A tour of Fixed

What the compiler does today, in short programs. Each one is complete:
save it, run `fixed ship file.fixed -o program`, and it prints what is
shown. The compiler's tests build and run every program on this page, so
what you read here is what it does.

## Ask for what you need

A function says what it does with a value, not which container holds it.
`total` takes anything that can be folded:

```fixed
use std.io.Console

fn total(numbers: is Folding of u64) -> u64 with Overflow =
    numbers.fold(0, (sum, n) -> sum + n)

fn main() -> () with Console + Overflow =
    Console.printLine(total([3, 4, 5]).show())
```

```text
12
```

Integer `+` may overflow, and the type says so: `with Overflow`. A
program that may fail in a way its type does not name is refused.

More: [Capabilities, not data](cookbook/capabilities-not-data.md).

## Data comes with its operations

Declare the shape. The compiler derives `fold`, `unfold`, `map`, `==`,
`compare` and `show` from it:

```fixed
use std.io.Console

data Tree:
    Leaf
    Node(left: Tree, value: u64, right: Tree)

fn balanced(depth: u64) -> Tree =
    Tree.unfold(depth, (d, build) ->
        if d == 0: Tree.Leaf
        else: Tree.Node(build(d - 1), d, build(d - 1))
    )

fn main() -> () with Console + Overflow =
    let tree = balanced(3)
    Console.printLine(tree.fold(() -> 0, (l, v, r) -> l + v + r).show())
    Console.printLine((tree == balanced(3)).show())
    Console.printLine(balanced(1).show())
```

```text
11
true
Node(Leaf, 1, Leaf)
```

An `unfold` that a `fold` reads at once is fused into one loop, and the
structure between them is never built. This is guaranteed by a rule, not
left to an optimizer: a list used only to count costs nothing.

More: [Recursion schemes](cookbook/recursion-schemes.md).

## State a law and have it proved

A `prop` stands beside the code it is about. The compiler proves these
two, by induction over both lists, when it checks the file:

```fixed
use std.io.Console

data L:
    N
    C(h: u64, t: L)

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

fn main() -> () with Console =
    let m = merge(L.C(1, L.C(4, L.N)), L.C(2, L.N))
    Console.printLine(sorted(m).show())
```

```text
true
```

A law that does not hold is a compile error, with values that break
it:

```fixed
data L:
    N
    C(h: u64, t: L)

rec fn join(a: L, b: L) -> L = match a:
    L.N => b
    L.C(h, t) => L.C(h, join(t, b))

prop swap: forall (a: L, b: L) -> join(a, b) == join(b, a)
```

```text
error[E102]: prop failed: swap; counterexample: a = C(0, N), b = C(0, C(1, N))
```

`rec` marks a function that calls itself; the compiler warns there and
shows the fold to write instead. A law the prover can neither prove nor break stays *open*, and the
compiler counts it as open.

More: [Properties](cookbook/properties.md).

## Checks that leave no code behind

A parameter may say which values it takes. Each call must show that it
passes one, and the multiplication then needs no overflow check:

```fixed
use std.io.Console

fn between(min: N is Ord, max: N) -> cap of N =
    prop inRange: min <= Self && Self <= max

fn triple(n: u64 is between(0, 1000)) -> u64 = n * 3

fn clamped(m: u64) -> u64 =
    if m <= 1000: triple(m) else: triple(1000)

fn main() -> () with Console =
    Console.printLine(clamped(5000).show())
```

```text
3000
```

A call that does not show it is refused, with a value that breaks it:

```fixed
fn between(min: N is Ord, max: N) -> cap of N =
    prop inRange: min <= Self && Self <= max

fn triple(n: u64 is between(0, 1000)) -> u64 = n * 3

fn wrong(m: u64) -> u64 =
    if m < 3000: triple(m) else: 0
```

```text
error[E107]: refinement between(0, 1000) on u64 is not proved here: counterexample: the argument may be 2999
```

Array indices work the same way. The [imaging
kernels](benchmarks.md#imaging-kernels) that state their index facts
run their inner loops without a bounds check.

More: [Refined integer parameters](cookbook/properties.md#refined-integer-parameters)
and [Facts in a signature](cookbook/properties.md#facts-in-a-signature).

## Effects in the type

Input, output and failure are effects. A function lists the ones it may
perform, and a handler takes one away:

```fixed
use std.io.Console

fn ratio(a: u64, b: u64) -> u64 with Fail of String =
    if b == 0: Fail.fail("nothing to divide by") else: a / b

fn main() -> () with Console =
    handle Console.printLine(ratio(12, 4).show()):
        Fail.fail(why) => Console.printLine(why)
        return(v) => v
    handle Console.printLine(ratio(12, 0).show()):
        Fail.fail(why) => Console.printLine(why)
        return(v) => v
```

```text
3
nothing to divide by
```

Handlers that abort, and handlers that resume once as their last step,
compile to direct code. Handlers that keep a continuation, or resume it
several times, are specified and **not built** yet.

More: [Effects and handlers](cookbook/effects-and-handlers.md).

## Resources that close themselves

A type says how it is released. The compiler releases each value once,
where its owner ends, and refuses a use after that:

```fixed
use std.io.Console

data Door:
    Door(name: String)

Door satisfies Resource of Console:
    fn release = Console.printLine("closed ".concat(self.name))

fn visit(consume door: Door) -> () with Console =
    Console.printLine("inside")

fn main() -> () with Console = visit(Door.Door("the vault"))
```

```text
inside
closed the vault
```

More: [Resources and cleanup rows](cookbook/effects-and-handlers.md#resources-and-cleanup-rows).

## Several cores, same result

`tabulate` fills an array. Where the elements do not depend on each
other, the compiler fills it on several threads. The program does not ask
for them, and prints the same with one thread as with sixteen:

```fixed
use std.io.Console

type Words = RandomAccess of (u64, u64) + Updating of (u64, u64)

fn indices(n: u64) -> List of u64 =
    List.unfold(0, (i, build) ->
        if i >= n: List.Nil else: List.Cons(i, build(i + 1))
    )

fn scramble(seed: u64) -> u64 =
    indices(1000).fold(seed, (x, _) -> (x % 65521 * 25173 + 13849) % 65521)

fn table(n: u64) -> Words = Updating.tabulate(n, (i) -> scramble(i))

fn main() -> () with Console + OutOfBounds =
    Console.printLine(table(100000).at(99999).show())
```

```text
21326
```

Independent calls and folds over trees are split the same way. Where you
count on it, write `par` before a call: the build then fails if the call
cannot be split.

More: [the measured speedups](benchmarks.md#on-several-threads).

## Update in place, without mutation

Values never change, yet a value nobody else holds is reused. A `fip`
function promises that: the compiler refuses it unless it runs without
any allocation:

```fixed
use std.io.Console

data L:
    N
    C(h: u64, t: L)

fip rec fn flip(a: L, done: L) -> L = match a:
    L.N => done
    L.C(h, t) => flip(t, L.C(h, done))

fn main() -> () with Console =
    Console.printLine(flip(L.C(1, L.C(2, L.C(3, L.N))), L.N).show())
```

```text
C(3, C(2, C(1, N)))
```

More: [Memory management](memory_management.md).

## Text

`s"…"` puts values in text, and `f"…"` lays them out in columns. A layout
that does not fit its value is a compile error:

```fixed
use std.io.Console

fn row(name: String, share: f64, count: u64) -> String =
    f"$name%-8s $share%6.2f $count%05d"

fn main() -> () with Console =
    Console.printLine(row("walnut", 3.14159, 42))
    let n = 7
    Console.printLine(s"$n squared is ${n * n}")
```

```text
walnut     3.14 00042
7 squared is 49
```

More: [Text and interpolation](cookbook/text.md).

## Constants computed by the compiler

A `let` at the top level is computed once, when you compile. Tables with
cosines in them end up in the executable as read-only data:

```fixed
use std.io.Console

let width: u64 = 64 * 4
let pixels: u64 = width * width

rec fn gcd(a: u64, b: u64) -> u64 with Diverge + DivideByZero =
    if b == 0: a else: gcd(b, a % b)

let step: u64 = gcd(pixels, 1000)

fn main() -> () with Console =
    Console.printLine(s"$pixels pixels in steps of $step")
```

```text
65536 pixels in steps of 8
```

`gcd` may divide by zero or run forever, and `main` need not say so: the
compiler has run it. A constant that fails does not compile.

More: [Tables that never change](cookbook/capabilities-not-data.md#tables-that-never-change).

## One program, three kinds of machine

```sh
fixed ship program.fixed -o program                                   # native
fixed ship program.fixed -o program.wasm --target=wasm32-wasip1       # WebAssembly
fixed ship program.fixed -o program.gpu --target=amdgcn               # AMD GPU
```

On a GPU a program runs as one work item today; it does not spread over
the device.

More: [Compilation targets](compiler/compilation-targets.md).

## What is not here yet

- Handlers that capture a continuation or resume more than once.
- Choosing a representation across packages that are already compiled.
- `fixed falsify`, which will search for counterexamples to open laws.
- Bit operations on integers.
- Cost contracts.

The [implementation plan](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md)
follows each of them.
