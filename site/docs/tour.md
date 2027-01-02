{%
laika.excludeFromNavigation = false
%}

# A tour of Fixed

What the compiler does today, in short programs. Each one is complete:
save it, run `fixed ship file.fixed -o program`, and it prints what is
shown, or is refused with the error shown. The compiler's tests check
every program on this page, so what you read here is what it does.

## Ask for what you need

A function says what it does with a value, not which type holds it.
`total` takes anything that can be folded, of any kind of number:

```fixed
use std.io.Console

fn total(numbers: is Folding of (Number is Numeric)) -> Number with Arithmetic =
    numbers.fold(0, (sum, number) -> sum + number)

fn main() -> () with Console + Arithmetic =
    Console.printLine(total([3, 4, 5]).show())
    Console.printLine(total([0.5, 0.25]).show())
```

```text
12
0.75
```

`+` may overflow, and on floats it rounds. The type says so: `Arithmetic`
names `Overflow`, `DivideByZero` and `Rounding` together. A program that
may fail in a way its type does not name is refused. No number type is
named here, nor in the rest of this tour: each function asks for the
capability it needs, such as `Numeric`, `Integral` or `Ord`. If you ask for
more than you use, a [warning](cookbook/capabilities-not-data.md#asking-only-for-what-a-function-needs-w119)
suggests the wider signature.

Whole numbers offer their bits in the same way. `free` works on a number of
any width, and `foldSetBits` visits each bit that is set:

```fixed
use std.io.Console

fn free(tracks: Tracks is Bits, taken: Tracks) -> Tracks = tracks.and(taken.not())

fn main() -> () with Console =
    let open = free(15, 5)
    Console.printLine(open.countOnes().show())
    let names = open.foldSetBits("tracks", (text, track) -> s"$text ${track.trailingZeros()}")
    Console.printLine(names)
```

```text
2
tracks 1 3
```

More: [Capabilities, not data](cookbook/capabilities-not-data.md).

## Capabilities of your own

A `cap` lists what a value must be able to do. A data type of any shape
`satisfies` it, and a member with a body comes for free:

```fixed
use std.io.Console

cap Journey:
    fn from -> String
    fn to -> String
    fn back -> Self
    fn describe -> String = s"${self.from} to ${self.to}"

data Direct:
    Direct(start: String, end: String)

data Night:
    Night(west: String, east: String, eastbound: bool)

Direct satisfies Journey:
    fn from = self.start
    fn to = self.end
    fn back = Direct.Direct(self.end, self.start)

Night satisfies Journey:
    fn from = if self.eastbound: self.west else: self.east
    fn to = if self.eastbound: self.east else: self.west
    fn back = Night.Night(self.west, self.east, !self.eastbound)

fn both(journey: is Journey) -> () with Console =
    Console.printLine(s"${journey.describe}, then ${journey.back().describe}")

fn main() -> () with Console =
    both(Direct.Direct("Linz", "Graz"))
    both(Night.Night("Paris", "Wien", true))
```

```text
Linz to Graz, then Graz to Linz
Paris to Wien, then Wien to Paris
```

`both` works for each type that will ever satisfy `Journey`. Leave a
member out, and the compiler names the one that is missing. A capability
can also state laws that every type with it must obey, as `Ord` and
`Monoid` do.

More: [Capabilities, not data](cookbook/capabilities-not-data.md) and
[Properties on capabilities](cookbook/properties.md#properties-on-capabilities).

## The structure behind your Data is derived and available for exploration

Declare the shape. The compiler derives from it the functions that build
a value (`unfold`), take it apart (`fold`, `para`) and change its elements
(`map`), as well as `==`, `compare` and `show`:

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

The fields can be explored too: with `foldFields` you write a member once,
such as a printer or a hash, and each data type whose fields have it can
have it too.

More: [Recursion schemes](cookbook/recursion-schemes.md) and
[Derivations over the fields](cookbook/recursion-schemes.md#derivations-over-the-fields).

## Recursion is discouraged

Fixed is designed around exploring structure, not around loops and calls
of a function to itself. This one keeps the first class wagons:

```fixed
data Class:
    First
    Second

data Train:
    End
    Wagon(class: Class, next: Train)

fn firstClass(train: Train) -> Train = match train:
    Train.End => Train.End
    Train.Wagon(Class.First, next) => Train.Wagon(Class.First, firstClass(next))
    Train.Wagon(Class.Second, next) => firstClass(next)
```

```text
error[T035]: `firstClass` calls itself, and is not marked `rec`
```

Such a function must be written `rec fn`. Even then the compiler gives
warning `W117`, which says that recursion is discouraged and shows the
`fold` to write instead:

```fixed
use std.io.Console

data Class:
    First
    Second

data Train:
    End
    Wagon(class: Class, next: Train)

fn firstClass(train: Train) -> Train =
    train.fold(() -> Train.End, (class, kept) -> match class:
        Class.First => Train.Wagon(class, kept)
        Class.Second => kept
    )

fn insert(train: Train, added: Class) -> Train =
    train.para(() -> Train.Wagon(added, Train.End), (class, next, inserted) ->
        if added <= class: Train.Wagon(added, Train.Wagon(class, next))
        else: Train.Wagon(class, inserted())
    )

fn main() -> () with Console =
    let train = Train.Wagon(Class.First, Train.Wagon(Class.Second, Train.End))
    Console.printLine(firstClass(train).show())
    Console.printLine(insert(train, Class.First).show())
```

```text
Wagon(First, End)
Wagon(First, Wagon(First, Wagon(Second, End)))
```

A `fold` gives each step the result for the rest of the train. A `para`
also gives it the rest itself, and a function that goes on: `insert` does
not call it once the wagon has its place, and leaves the wagons behind
untouched. `unfold` goes the other way and builds a value.

A fold ends by its form, runs in bounded stack on a list, fuses with what
builds the list, and is simple for the prover. A `rec fn` has to earn the
same: it must pass on something smaller than its argument, or count
towards a bound. Otherwise it does not compile until its type says
`with Diverge`, that it may never return.

More: [Recursion is marked, and discouraged](cookbook/recursion-schemes.md#recursion-is-marked-and-discouraged).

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

fn inOrder(table: Timetable of (Time is Ord)) -> bool =
    table.para(() -> true, (time, later, laterInOrder) ->
        startsFrom(later, time) && laterInOrder())

prop either: forall (time: Time is Ord, other: Time) -> time <= other || other <= time

prop start: forall (at: Time is Ord, north: Timetable of Time, south: Timetable of Time) ->
    startsFrom(north, at) && startsFrom(south, at) implies
        startsFrom(merge(north, south), at)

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
step that the proof of `order` uses. `merge` walks two timetables at once,
which is why it is a `rec fn`.

A law that does not hold is a compile error, with values that break
it. Which train is in front matters:

```fixed
data Class:
    First
    Second

data Train:
    End
    Wagon(class: Class, next: Train)

fn couple(front: Train, back: Train) -> Train =
    front.fold(() -> back, (class, coupled) -> Train.Wagon(class, coupled))

prop swap: forall (front: Train, back: Train) -> couple(front, back) == couple(back, front)
```

```text
error[E102]: prop failed: swap; counterexample: front = Wagon(First, End), back = Wagon(First, Wagon(Second, End))
```

A law the prover can neither prove nor break stays *open*, and the
compiler counts it as open. With `--require-proved` an open law is an
error.

More: [Properties](cookbook/properties.md).

## Explicit algebraic effects

Input, output and failure are effects. A function lists the ones it may
perform, and a handler takes one away and says what it means:

```fixed
use std.io.Console

fn board(passengers: Number is Ord, seats: Number) -> Number with Fail of String =
    if passengers <= seats: passengers else: Fail.fail("a train is full")

fn main() -> () with Console =
    handle Console.printLine([80, 110].map((passengers) -> board(passengers, 120)).show()):
        Fail.fail(why) => Console.printLine(why)
        return(done) => done
    handle Console.printLine([80, 200].map((passengers) -> board(passengers, 120)).show()):
        Fail.fail(why) => Console.printLine(why)
        return(done) => done
```

```text
Cons(80, Cons(110, Nil))
a train is full
```

`map` knows nothing of trains that are full. A function that is given
another one performs what that one performs, so there is no second `map`
for code that may fail, and no monad to wrap it in.

More: [Effects and handlers](cookbook/effects-and-handlers.md) and
[Error handling](cookbook/error-handling.md).

## Compiler drops Effects it can prove impossible

Integer division may perform `DivideByZero`. Here the `if` shows that it
never does, so the effect is gone from the type of `main`, and the check
is gone from the program:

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

Without the `if`, the effect is possible, and `main` has to declare it:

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

## Effects have linearity

An operation hands control to its handler, and the handler gives it back
with `resume`: **at most once**, unless the effect says otherwise. How often
it may happen is part of the declaration:

| Kind | Declared as | The handler resumes |
|---|---|---|
| Abortive | `effect`, with the result `!` | never: its value is that of the whole `handle` |
| Linear | `linear effect` | exactly once, as its last step |
| Affine | `effect`, with any other result | once or not at all |
| Multi-shot | `multishot effect` | as often as it likes |

A train that drives past a signal uses the first three:

```fixed
use std.io.Console

effect Obstacle:
    fn stop(place: String) -> !

linear effect Signal:
    fn clear(place: String) -> bool

effect Staff:
    fn mayPass(place: String) -> bool

fn drive(place: String) -> String with Obstacle + Signal + Staff =
    if Signal.clear(place): s"through $place"
    else if Staff.mayPass(place): s"slowly through $place"
    else: Obstacle.stop(place)

fn report(place: String) -> String =
    handle drive(place):
        Obstacle.stop(where) => s"stopped before $where"
        Signal.clear(where) => resume(where == "the bridge")
        Staff.mayPass(where) => resume(where == "the tunnel")

fn main() -> () with Console =
    Console.printLine(report("the bridge"))
    Console.printLine(report("the tunnel"))
    Console.printLine(report("the station"))
```

```text
through the bridge
slowly through the tunnel
stopped before the station
```

An operation may still be performed many times: each time has its own
`resume`. What is counted is how often one call returns, and an affine one
cannot return twice:

```fixed
effect Staff:
    fn ask(place: String) -> bool

fn journey() -> bool =
    handle Staff.ask("the tunnel"):
        Staff.ask(place) => resume(place == "the bridge") || resume(true)
```

```text
error[E072]: `resume` may run twice on one path (Rule Q5.11)
```

A `linear effect` promises more, and the compiler checks each of its
handlers. Every path must end in `resume`, and nothing before that may
fail, stop the program or run forever:

```fixed
linear effect Signal:
    fn clear(place: String) -> bool

fn drive(place: String) -> String with Signal =
    if Signal.clear(place): "through" else: "waiting"

fn journey(place: String) -> String =
    handle drive(place):
        Signal.clear(where) => if where == "the bridge": resume(true) else: "no answer"
```

```text
error[E083]: linear operation `Signal.clear`: does not end in a direct `resume`
```

A `multishot effect` lifts the limit. This handler answers each question both
ways, and so finds every route:

```fixed
use std.io.Console

multishot effect Points:
    fn straight -> bool

fn route() -> String with Points =
    let first = if Points.straight(): "Mill" else: "Quarry"
    let second = if Points.straight(): "Harbour" else: "Airport"
    s"$first to $second"

fn main() -> () with Console =
    let routes = handle route():
        Points.straight() => s"${resume(true)}, ${resume(false)}"
    Console.printLine(routes)
```

```text
Mill to Harbour, Mill to Airport, Quarry to Harbour, Quarry to Airport
```

The rest of `route` runs once for each answer. A file or another resource
cannot stay open across such an operation, since it would be closed twice.

The stricter promises pay for themselves in the machine code:

- An abortive operation is a direct call and a test. What the abandoned
  code owned is released on the way out.
- A linear operation is an ordinary call that returns. No continuation is
  ever stored.
- An affine operation gets the same code where the compiler can infer
  that its handler is linear, as for `Staff` above.
- Any other handler, such as one that prints before it resumes, gets the
  rest of the computation as a value, stored and freed like any other. Where
  the compiler sees all of that rest and the handler only calls `resume`, the
  rest is a function, `resume` calls it, and nothing is stored.
- Work that runs on several threads handles such effects within the thread.
  Only an effect that aborts may leave it.

More: [Handlers that resume](cookbook/effects-and-handlers.md#handlers-that-resume).

## States in the type

A type parameter that no field uses is a label. It costs nothing at run
time, and it can say which state a value is in. Only a closed door may
leave the station:

```fixed
use std.io.Console

data Closed:
    Closed

data Open:
    Open

data Door of State:
    Door(name: String)

fn open(door: Door of Closed) -> Door of Open = Door.Door(door.name)

fn close(door: Door of Open) -> Door of Closed = Door.Door(door.name)

fn depart(door: Door of Closed) -> () with Console =
    Console.printLine("leaving, closed: ".concat(door.name))

fn main() -> () with Console =
    let door = Door.Door("front") is Door of Closed
    depart(open(door))
```

```text
error[T002]: expected Door of Closed, got Door of Open
```

With `depart(close(open(door)))` the program compiles. Units work the same
way: metres and seconds are both numbers, and adding them is a type error.

More: [Phantom types](cookbook/phantom-types.md).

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
any allocation. Reversing a train reuses its wagons, and the call of
`reverse` to itself is a jump that takes no stack:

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

## String interpolation

`s"…"` puts values in text, and `f"…"` lays them out in columns. A layout
that does not fit its value is a compile error:

```fixed
use std.io.Console

fn row(name: String, share: Share is ToFloat, count: Count is Integral + Show) -> String with Rounding =
    f"$name%-8s ${share.toF64()}%6.2f $count%05d"

fn main() -> () with Console + Rounding =
    Console.printLine(row("walnut", 3.14159, 42))
    let side = 7
    Console.printLine(s"$side squared is ${side * side}")
```

```text
walnut     3.14 00042
7 squared is 49
```

A prefix can also be a function of yours. ``sql"… where id = $id"`` can
keep the value apart from the text of the query, and refuse one of the
wrong type when you compile.

More: [Text and interpolation](cookbook/text.md).

## Ask the compiler what it did

Nothing the compiler decides for you is hidden:

```sh
fixed compile program.fixed --explain-memory       # allocations, copies, threads
fixed compile program.fixed --explain-effects      # which effects a call can lose
fixed compile program.fixed --explain-selection    # chosen representations
fixed compile program.fixed --explain-cardinality  # number of states of each type
```

Each report is also there as JSON, with `--format json`. Proofs are kept in
`props.lock` beside the source, so they are found once. For a quick look
while you work, `trace"seats = $seats"` prints any value and is no effect.

More: [Commands and reports](https://github.com/Constructive-Programming/fixed/blob/main/README.md#available-commands-and-reports).

## Packages, compiled one at a time

A package is a directory with a `fixed.json`. What is not `pub` stays
inside. Compile a package once, and link programs against the result:

```sh
fixed compile fares -o out/fares
fixed compile app -o out/app
fixed link out/app out/fares -o program
```

Some optimizations need the code on both sides of a call. Making one loop of
the stages of a stream is one. So `fixed link` compiles the packages again as
one program, from the code they ship beside their object code. A public function
that it cannot compile again, such as a `fip fn`, stays as it was compiled, and
the rest still becomes one program. With `--dev` it
links what was compiled, which is faster to build. A link without `--dev`
keeps the machine code it made in `out/app/link`. After an edit of one package
it makes again only what that edit changes. You can delete the folder at any
time.

To have a list of one package fuse with a function of another in a `--dev`
build too, compile the package that imports with `--fuse-imports`. It then has
copies of the library's functions, so an edit of one of them asks for the
importer to be compiled again: the link says so (`L001`).

More: [Compiling packages](https://github.com/Constructive-Programming/fixed/blob/main/README.md#compiling-packages).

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

- Choosing a representation across packages that are already compiled.
- `fixed falsify`, which will search for counterexamples to open laws.
- Cost contracts.

The [implementation plan](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md)
follows each of them.
