# Phantom types

Unit `data` types (one variant, no fields) used as a phantom type
parameter give compile-time state tracking and unit safety
([`type_system.md` §5.9](../type_system.md)). Tags are data, not
caps: a cap declares requirements, and a tag provides nothing to
satisfy ([`type_system.md` §6.4](../type_system.md)).

Every sample on this page is taken from
`examples/05_phantom_types.fixed`, which compiles and runs.

## State machines in the type

A `State` parameter that appears in the `of` clause but never in a
field or member signature is inferred **phantom**. A phantom
argument that nothing fixes (a `Door` built and never given a state)
is `()`; it is erased either way. A parameter with a bound is not
filled in: `T029` asks for a type to be given, which an ascription
`e is T` does (`spec/type_system.md` Rule 5.11). The ascription
generates no code, and the compiler reads `e` through it: an ascribed
function is called as the function itself. Transitions are
functions between the phantom instantiations. The invalid ones do not
exist, so they cannot be called:

```fixed
data Locked:
    Locked

data Unlocked:
    Unlocked

data Open:
    Open

cap Door of (State):
    Self.fn new(name: String) -> Self
    fn name -> String

fn unlock(door: is Door of Locked) -> is Door of Unlocked =
    Door.new(door.name)

fn open(door: is Door of Unlocked) -> is Door of Open =
    Door.new(door.name)
```

Each transition takes the door in one state and returns it in
another. Calling `open` on a `Door of Locked` is a type error
(`T002`), not a run-time error: no function accepts it.

A function polymorphic over the state works on any door. The same
type variable constrains input and output (Quine's "reflection"):

```fixed
fn inspect(door: is Door of S) -> String =
    "Door: ".concat(door.name)
```

The example applies the same pattern to protocol states:
`Closed → Listening → Established` for a TCP socket, with `send`
accepting only `Established`.

## Unit-safe arithmetic

Tag a quantity with its unit the same way:

```fixed
data Meters:
    Meters

data Seconds:
    Seconds

data MetersPerSecond:
    MetersPerSecond

cap Quantity of (Unit):                    // Unit inferred phantom (unused in fields/methods)
    Self.fn new(value: f64) -> Self
    fn value -> f64

fn add(a: is Quantity of U, b: is Quantity of U) -> is Quantity of U with Rounding =
    Quantity.new(a.value + b.value)

fn divideUnits(
    distance: is Quantity of Meters,
    time: is Quantity of Seconds,
) -> is Quantity of MetersPerSecond with Rounding =
    Quantity.new(distance.value / time.value)
```

`add(distance, time)`, with `distance` in meters and `time` in
seconds, is a type error (`T002`). `divideUnits` produces a
*different* phantom instantiation, so a speed cannot flow back into a
distance. Arithmetic on `f64` gives the nearest value of the type, not
always the exact one, so the functions that compute declare `Rounding`
([`effects.md`](../effects.md) Rule E3.6.k). `Quantity.new` and
`value` only carry a number, and declare nothing.

The phantom parameter has no run-time representation.

> Source: [`examples/05_phantom_types.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/examples/05_phantom_types.fixed)
