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
    numbers.fold(0, (sum, number) -> sum + number)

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
    Tree.unfold(depth, (level, build) ->
        if level == 0: Tree.Leaf
        else: Tree.Node(build(level - 1), level, build(level - 1))
    )

fn main() -> () with Console + Overflow =
    let tree = balanced(3)
    let sum = tree.fold(() -> 0, (left, value, right) -> left + value + right)
    Console.printLine(sum.show())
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

A `prop` stands beside the code it is about. Two railway lines share a
platform, so their timetables are merged into one. `start` says that the
merged one begins no earlier than the two do. `order` says that it is in
order if they are. The compiler proves both by induction when it checks
the file:

```fixed
use std.io.Console

data Timetable:
    End
    Departure(time: u64, later: Timetable)

rec fn merge(north: Timetable, south: Timetable) -> Timetable = match north:
    Timetable.End => south
    Timetable.Departure(time, later) => match south:
        Timetable.End => north
        Timetable.Departure(other, rest) =>
            if time <= other: Timetable.Departure(time, merge(later, south))
            else: Timetable.Departure(other, merge(north, rest))

fn startsFrom(table: Timetable, earliest: u64) -> bool = match table:
    Timetable.End => true
    Timetable.Departure(time, _) => earliest <= time

rec fn inOrder(table: Timetable) -> bool = match table:
    Timetable.End => true
    Timetable.Departure(time, later) => startsFrom(later, time) && inOrder(later)

prop start: forall (north: Timetable, south: Timetable, earliest: u64) ->
    startsFrom(north, earliest) && startsFrom(south, earliest) implies
        startsFrom(merge(north, south), earliest)

prop order: forall (north: Timetable, south: Timetable) ->
    inOrder(north) && inOrder(south) implies inOrder(merge(north, south))

fn main() -> () with Console =
    let north = Timetable.Departure(905, Timetable.Departure(940, Timetable.End))
    let south = Timetable.Departure(920, Timetable.End)
    Console.printLine(merge(north, south).show())
```

```text
Departure(905, Departure(920, Departure(940, End)))
```

A law that does not hold is a compile error, with values that break
it. Putting one timetable after the other depends on which comes first:

```fixed
data Timetable:
    End
    Departure(time: u64, later: Timetable)

rec fn append(first: Timetable, second: Timetable) -> Timetable = match first:
    Timetable.End => second
    Timetable.Departure(time, later) => Timetable.Departure(time, append(later, second))

prop swap: forall (first: Timetable, second: Timetable) ->
    append(first, second) == append(second, first)
```

```text
error[E102]: prop failed: swap; counterexample: first = Departure(0, End), second = Departure(0, Departure(1, End))
```

`rec` marks a function that calls itself; the compiler warns there and
shows the fold to write instead. A law the prover can neither prove nor
break stays *open*, and the compiler counts it as open.

More: [Properties](cookbook/properties.md).

## Checks that leave no code behind

A parameter may say which values it takes. Each call must show that it
passes one, and the multiplication then needs no overflow check:

```fixed
use std.io.Console

fn between(min: Number is Ord, max: Number) -> cap of Number =
    prop inRange: min <= Self && Self <= max

fn fare(distance: u64 is between(0, 1000)) -> u64 = distance * 3

fn cappedFare(distance: u64) -> u64 =
    if distance <= 1000: fare(distance) else: fare(1000)

fn main() -> () with Console =
    Console.printLine(cappedFare(5000).show())
```

```text
3000
```

A call that does not show it is refused, with a value that breaks it:

```fixed
fn between(min: Number is Ord, max: Number) -> cap of Number =
    prop inRange: min <= Self && Self <= max

fn fare(distance: u64 is between(0, 1000)) -> u64 = distance * 3

fn wrongFare(distance: u64) -> u64 =
    if distance < 3000: fare(distance) else: 0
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

fn speed(distance: u64, hours: u64) -> u64 with Fail of String =
    if hours == 0: Fail.fail("the train has not left") else: distance / hours

fn main() -> () with Console =
    handle Console.printLine(speed(360, 4).show()):
        Fail.fail(why) => Console.printLine(why)
        return(done) => done
    handle Console.printLine(speed(360, 0).show()):
        Fail.fail(why) => Console.printLine(why)
        return(done) => done
```

```text
90
the train has not left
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

fn indices(count: u64) -> List of u64 =
    List.unfold(0, (index, build) ->
        if index >= count: List.Nil else: List.Cons(index, build(index + 1))
    )

fn scramble(seed: u64) -> u64 =
    indices(1000).fold(seed, (state, _) -> (state % 65521 * 25173 + 13849) % 65521)

fn table(size: u64) -> Words = Updating.tabulate(size, (index) -> scramble(index))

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
any allocation. Reversing a train reuses its wagons:

```fixed
use std.io.Console

data Train:
    End
    Wagon(number: u64, next: Train)

fip rec fn reverse(train: Train, done: Train) -> Train = match train:
    Train.End => done
    Train.Wagon(number, next) => reverse(next, Train.Wagon(number, done))

fn main() -> () with Console =
    let train = Train.Wagon(1, Train.Wagon(2, Train.Wagon(3, Train.End)))
    Console.printLine(reverse(train, Train.End).show())
```

```text
Wagon(3, Wagon(2, Wagon(1, End)))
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
    let side = 7
    Console.printLine(s"$side squared is ${side * side}")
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

rec fn gcd(first: u64, second: u64) -> u64 with Diverge + DivideByZero =
    if second == 0: first else: gcd(second, first % second)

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
