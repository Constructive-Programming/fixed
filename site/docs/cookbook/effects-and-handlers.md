# Effects and handlers

I/O, logging, failure and concurrency are algebraic effects: declared,
tracked in the type, and handled with `handle` blocks
([`effects.md`](../effects.md)). A function lists its effects in its
type; there are no monad transformers.

What is built: effects are declared, inferred and checked, and a
handler of any operation type-checks. The backend compiles only
operations that abort (they return `!`, like `Fail.fail`), as direct
calls and checked aborts. An operation that returns to its caller
through `resume` type-checks, but the backend rejects it.

## Rows compose with `+`

A function's `with` clause lists every effect it may perform. The row
is unordered. A `handle` removes the effects its clauses handle:

```fixed
use std.io.Console

fn ratio(a: f64, b: f64) -> f64 with Fail of String =
    if b.ieeeEq(0.0): Fail.fail("division by zero") else: a / b

// The row is unordered: `Console + Fail of String` is `Fail of String + Console`.
fn printRatio(a: f64, b: f64) -> () with Console + Fail of String =
    Console.printLine(ratio(a, b).show())

// A `handle` removes the effects its clauses handle; `Console` stays.
fn main() -> () with Console =
    handle printRatio(3.0, 4.0):
        Fail.fail(e) => Console.printLine("error: ".concat(e))
        return(v) => v
    handle printRatio(1.0, 0.0):
        Fail.fail(e) => Console.printLine("error: ".concat(e))
        return(v) => v
```

It prints `0.75` and `error: division by zero`. A float has no `==`: it
compares by name, `b.ieeeEq(0.0)` ([`stdlib.md`](../stdlib.md) Rule S4.9.f).
It has `<` and `>`, the IEEE ones (false where either side is NaN), and no
`<=` or `>=`, since `!(b < a)` is not `a <= b` at NaN;
`b.ordered()` gives a value of the subset without NaN and `-0.0`, which has
`==`, `<=` and `compare` (Rule S4.9.g). A float also has `b.sqrt()`,
`b.abs()` and `f64.pi`, as IEEE 754 gives them, with no effect (Rule
S4.9.h). A float literal has them too: `let z = 2.0` then `z.sqrt()`
is an `f64`, unless a later use makes `z` an `f32` ([`type_system.md`](../type_system.md)
Rule 5.7). `Fail` is declared in
the prelude. `fail` returns `!`, so the clause gives the value of the
whole `handle`. An effect that is not handled before `main` is a
compile error. The runtime handles a few effects at `main` itself,
such as `Console`. A pure helper has no `with` clause.

## Handlers that resume

A clause that calls `resume(v)` continues the computation at the
operation, with `v` as its result. This type-checks:

```fixed
use std.io.Console

effect Log:
    fn log(level: String, message: String) -> ()

fn work() -> u64 with Log =
    Log.log("info", "working")
    42

fn main() -> () with Console =
    let n = handle work():
        Log.log(level, msg) =>
            Console.printLine("[".concat(level).concat("] ").concat(msg))
            resume(())
    Console.printLine(n.show())
```

`fixed ship` rejects it today, with exit status `99` and these errors on
the standard error:

```text
error[B002]: `Log.log`: only abortive operations are supported
error[B005]: `msg` as a value is not supported by the backend slice yet
error[B005]: Resume is not supported by the backend slice yet
```

Swapping a handler keeps the program: the same `work` can run under a
handler that prints, one that collects the lines, or one that drops
them.

## Concurrency as effects

**Specified, not built.** There is no built-in scheduler and no
async/await. Spawning and yielding are effects like any other, and a
program can implement the scheduler. These declarations type-check:

```fixed
// A typed channel for sending/receiving messages
effect Channel of A:
    fn send(value: A) -> ()
    fn receive -> A

// Spawning concurrent tasks
effect Async:
    fn spawn(task: () -> () with Async + E) -> () with E
    fn yieldNow -> ()
```

A cooperative scheduler is a `handle` over `Async` whose clauses
`resume` the tasks, and a channel is a `handle` over `send` and
`receive` that threads a buffer. Both need `resume`, which the backend
does not compile. `runScheduler` and `runWithChannel` in
`examples/08_effects_handlers.fixed` sketch them; that example still
has type errors, one of them the open question OQ-E8 (row-polymorphic
data, [`effects.md`](../effects.md)). The loops that drive the
scheduler are bounded by a `maxSteps` count, folded over a `Nat`; see
[Recursion schemes](recursion-schemes.md#when-you-need-a-loop).

> Source: [`examples/08_effects_handlers.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/examples/08_effects_handlers.fixed)
