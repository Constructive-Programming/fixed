{%
laika.excludeFromNavigation = false
%}

# A tour of Fixed

What the compiler does today, in short programs. Each one is complete:
save it, run `fixed ship file.fixed -o program`, and it prints what is
shown. The compiler's tests build and run every program on this page, so
what you read here is what it does.

## Ask for what you need

A function says what it does with a value, not which type holds it.
`total` takes anything that can be folded, of any kind of number:

```fixed
use std.io.Console

fn total(numbers: is Folding of (Number is Numeric)) -> Number with Overflow =
    numbers.fold(0, (sum, number) -> sum + number)

fn main() -> () with Console + Overflow =
    Console.printLine(total([3, 4, 5]).show())
    Console.printLine(total([0.5, 0.25]).show())
```

```text
12
0.75
```

`+` may overflow, and the type says so: `with Overflow`. A program that
may fail in a way its type does not name is refused. No number type is
named here, nor in the rest of this tour: each function asks for the
capability it needs, such as `Numeric`, `Integral` or `Ord`.

More: [Capabilities, not data](cookbook/capabilities-not-data.md).

## Data comes with its operations

Declare the shape. The compiler derives `fold`, `unfold`, `map`, `==`,
`compare` and `show` from it:

```fixed
use std.io.Console

data Tree of Value:
    Leaf
    Node(left: Tree of Value, value: Value, right: Tree of Value)

fn main() -> () with Console + Overflow =
    let tree = Tree.unfold(2, (level, build) ->
        if level <= 0: Tree.Leaf
        else: Tree.Node(build(level - 1), level, build(level - 1))
    )
    let sum = tree.fold(() -> 0, (left, value, right) -> left + value + right)
    Console.printLine(tree.show())
    Console.printLine(sum.show())
    Console.printLine((tree == tree.map((value) -> value)).show())
```

```text
Node(Node(Leaf, 1, Leaf), 2, Node(Leaf, 1, Leaf))
4
true
```

An `unfold` that a `fold` reads at once is fused into one loop, and the
structure between them is never built. This is guaranteed by a rule, not
left to an optimizer: a list used only to count costs nothing.

More: [Recursion schemes](cookbook/recursion-schemes.md).

## State a law and have it proved

A `prop` stands beside the code it is about. Two railway lines share a
platform, so their timetables are merged into one. A time can be anything
that has an order, `Time is Ord`:

```fixed
use std.io.Console

data Timetable of Time:
    End
    Departure(time: Time, later: Timetable of Time)

rec fn merge(
    north: Timetable of (Time is Ord),
    south: Timetable of Time
) -> Timetable of Time =
    match north:
        Timetable.End => south
        Timetable.Departure(time, later) => match south:
            Timetable.End => north
            Timetable.Departure(other, rest) =>
                if time <= other: Timetable.Departure(time, merge(later, south))
                else: Timetable.Departure(other, merge(north, rest))

fn startsFrom(table: Timetable of (Time is Ord), earliest: Time) -> bool = match table:
    Timetable.End => true
    Timetable.Departure(time, _) => earliest <= time

rec fn inOrder(table: Timetable of (Time is Ord)) -> bool = match table:
    Timetable.End => true
    Timetable.Departure(time, later) => startsFrom(later, time) && inOrder(later)

prop either: forall (time: Time is Ord, other: Time) -> time <= other || other <= time

prop start: forall (first: Time is Ord, north: Timetable of Time, south: Timetable of Time) ->
    startsFrom(north, first) && startsFrom(south, first) implies
        startsFrom(merge(north, south), first)

prop order: forall (north: Timetable of (Time is Ord), south: Timetable of Time) ->
    inOrder(north) && inOrder(south) implies inOrder(merge(north, south))

fn main() -> () with Console =
    let north = Timetable.Departure(905, Timetable.Departure(940, Timetable.End))
    let south = Timetable.Departure(920, Timetable.End)
    Console.printLine(merge(north, south).show())
```

```text
Departure(905, Departure(920, Departure(940, End)))
```

`start` says that the merged timetable begins no earlier than the two do.
`order` says that it is in order if they are. The compiler proves both by
induction when it checks the file, for every type of time. `either` is a
step that the proof of `order` uses.

A law that does not hold is a compile error, with values that break
it. Which train is in front matters:

```fixed
data Class:
    First
    Second

data Train:
    End
    Wagon(class: Class, next: Train)

rec fn couple(front: Train, back: Train) -> Train = match front:
    Train.End => back
    Train.Wagon(class, next) => Train.Wagon(class, couple(next, back))

prop swap: forall (front: Train, back: Train) -> couple(front, back) == couple(back, front)
```

```text
error[E102]: prop failed: swap; counterexample: front = Wagon(First, End), back = Wagon(First, Wagon(Second, End))
```

`rec` marks a function that calls itself; the compiler warns there and
shows the fold to write instead. A law the prover can neither prove nor
break stays *open*, and the compiler counts it as open.

More: [Properties](cookbook/properties.md).

## Checks that leave no code behind

Integer division checks for zero. Here the `if` shows that the check
cannot fail, so it is gone from the program and from the type of `main`:

```fixed
use std.io.Console

fn main() -> () with Console =
    let trains = [4, 0, 3]
    let each = trains.map((wagons) -> if wagons == 0: 0 else: 120 / wagons)
    Console.printLine(each.show())
```

```text
Cons(30, Cons(0, Cons(40, Nil)))
```

Without the `if`, the type of `main` would have to say that it may divide
by zero:

```fixed
use std.io.Console

fn main() -> () with Console =
    let trains = [4, 0, 3]
    let each = trains.map((wagons) -> 120 / wagons)
    Console.printLine(each.show())
```

```text
error[E080]: effect DivideByZero is not declared by main
```

A type can say which values it holds. Each place that builds one must
show it, and a value that breaks it is refused:

```fixed
use std.io.Console

data Zone of (Number is Integral):
    Zone(number: Number)
    prop onMap: 0 < self.number && self.number <= 5

fn main() -> () with Console = Console.printLine(Zone.Zone(9).show())
```

```text
error[E111]: prop Zone.onMap does not hold for this value: counterexample: number = 9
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

fn board(passengers: Number is Ord, seats: Number) -> Number with Fail of String =
    if passengers <= seats: passengers else: Fail.fail("the train is full")

fn main() -> () with Console =
    handle Console.printLine(board(80, 120).show()):
        Fail.fail(why) => Console.printLine(why)
        return(done) => done
    handle Console.printLine(board(200, 120).show()):
        Fail.fail(why) => Console.printLine(why)
        return(done) => done
```

```text
80
the train is full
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

`tabulate` fills a grid or an array. Where the elements do not depend on
each other, the compiler fills it on several threads. The program does
not ask for them, and prints the same with one thread as with sixteen:

```fixed
use std.io.Console

fn noise() -> is Grid of bool with Overflow =
    Grid.tabulate(400, 250, (column, line) ->
        let steps = List.unfold(1000, (step, build) ->
            if step <= 0: List.Nil else: List.Cons(step, build(step - 1))
        )
        let last = steps.fold(column + line, (state, _) ->
            (state % 65521 * 25173 + 13849) % 65521
        )
        last % 2 == 0
    )

fn main() -> () with Console + Overflow + OutOfBounds =
    Console.printLine(noise().at(399, 249).show())
```

```text
false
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

data Class:
    First
    Second

data Train:
    End
    Wagon(class: Class, next: Train)

fip rec fn reverse(train: Train, done: Train) -> Train = match train:
    Train.End => done
    Train.Wagon(class, next) => reverse(next, Train.Wagon(class, done))

fn main() -> () with Console =
    let train = Train.Wagon(Class.First, Train.Wagon(Class.Second, Train.End))
    Console.printLine(reverse(train, Train.End).show())
```

```text
Wagon(Second, Wagon(First, End))
```

More: [Memory management](memory_management.md).

## Text

`s"…"` puts values in text, and `f"…"` lays them out in columns. A layout
that does not fit its value is a compile error:

```fixed
use std.io.Console

fn row(name: String, share: Share is ToFloat, count: Count is Integral + Show) -> String =
    f"$name%-8s ${share.toF64()}%6.2f $count%05d"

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

A `let` at the top level is computed once, when you compile. Trains leave
every 90 and every 120 minutes. Do they leave together at noon, 720
minutes after midnight?

```fixed
use std.io.Console

rec fn gcd(first: Number is Integral, second: Number) -> Number with Diverge + Arithmetic =
    if second == 0: first else: gcd(second, first % second)

let bothAtNoon: bool = 720 % (90 / gcd(90, 120) * 120) == 0

fn main() -> () with Console =
    Console.printLine(bothAtNoon.show())
```

```text
true
```

`gcd` may divide by zero or run forever, and `main` need not say so: the
compiler has run it. A constant that fails does not compile. Tables with
cosines in them end up in the executable as read-only data.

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
