# Effects and handlers

I/O, logging, failure and concurrency are algebraic effects: declared,
tracked in the type, and handled with `handle` blocks
([`effects.md`](../effects.md)). A function lists its effects in its
type; there are no monad transformers.

What is built: effects are declared, inferred and checked, and a
handler of any operation type-checks. Every effect and operation carries
a resumption contract — `linear` (exactly one direct tail resume),
`affine` (at most one; the default for an unmarked resumable operation),
or `multishot` (zero, one or many, with `resume` at quantity ω) — either
per operation in a plain `effect` or uniformly on `affine effect`,
`multishot effect` and `linear effect`. Inconsistent declarations are
`E083` (`spec/effects.md` §3.5). Abortive operations (returning `!`, like
`Fail.fail`) compile as direct calls and checked aborts. Resumable
operations compile in direct style when the clause is a verified direct
tail resume: declared linear clauses are checked by Rule E3.5 (`E083`),
and ordinary, affine or multishot clauses are inferred locally where
their implementation and evidence permit. The front end, quantity and
ownership checks (including the multi-shot resource barrier, `E072`),
package interface contracts, runtime yield-bubbling primitives
(`fx_prompt_next`, `fx_yield_*`, `fx_ev_snapshot`/`fx_ev_restore`),
persistent handler evidence cells, direct scalar operation dispatch and
all 15 audited Lean 4 continuation theorems are built. General
capturing and multi-shot clauses lower through yield-bubbling
continuation frames in Perceus cells (or a local LIFO `fx_kframe` area
for local, non-escaping capturing handlers), with per-site monomorphic
`fx.resume.<site>` dispatchers in whole-program code and link-tagged
closures (`ClosureLink`) in packages. Resumed code finds the handlers
around `resume`, not those of the time when it was suspended
([Resume under another handler](#resume-under-another-handler)). A lane may install and handle its
own local capturing or multi-shot handlers inside `tabulate` and `par`;
only an unhandled resuming effect that escapes a lane is `E113`.

## Rows compose with `+`

A function's `with` clause lists every effect it may perform. The row
is unordered. A `handle` removes the effects its clauses handle:

```fixed
use std.io.Console

fn ratio(a: f64, b: f64) -> f64 with Fail of String + Rounding =
    if b.ieeeEq(0.0): Fail.fail("division by zero") else: a / b

// The row is unordered: `Console + Fail of String` is `Fail of String + Console`.
fn printRatio(a: f64, b: f64) -> () with Console + Fail of String + Rounding =
    Console.printLine(ratio(a, b).show())

// A `handle` removes the effects its clauses handle; `Console` stays.
fn main() -> () with Console + Rounding =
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
`b.abs()` and `f64.pi`, as IEEE 754 gives them (Rule
S4.9.h), and `sin`, `cos`, `exp`, `log` and `floor`, as the C maths
library gives them (Rule S4.9.i). Those with a result that may not be exact,
`sqrt`, `sin`, `cos`, `exp` and `log`, perform `Rounding`, as `+`, `-`, `*`
and `/` do. A float becomes an integer by
`b.truncateToI64()`, `b.truncateToU64()` or `b.truncateToU8()`, which perform `Overflow` on
NaN and out of range, and a number becomes a float by `n.toF64()` or
`n.toF32()` (Rule S4.9.j), with `Rounding` where the float type does not have
every value of `n`'s and the prover does not show that it has this one, as it
does in `(n % 256).toF64()`. An integer becomes one of another type by
`n.toU8()`, `n.toI64()` and their kin: with no effect where the type has
every value of `n`'s or the prover shows that `n` fits, as in
`(n % 256).toU8()`, and with `Overflow` elsewhere (Rule S4.9.l). A float literal has them too: `let z = 2.0` then `z.sqrt()`
is an `f64`, unless a later use makes `z` an `f32` ([`type_system.md`](../type_system.md)
Rule 5.7). A member that the default type lacks comes from the one
capability in scope that declares it: `4.sqrt()` is an `f64` where the `4` is
one. `Fail` is declared in
the prelude. `fail` returns `!`, so the clause gives the value of the
whole `handle`. An effect that is not handled before `main` is a
compile error. The runtime handles a few effects at `main` itself,
such as `Console`. A pure helper has no `with` clause.

## One name for several effects

A type alias of effects is a group. A function that declares a group may
perform any part of it, and callers see the effects it stands for. The prelude
has one for numbers, `Arithmetic`, which is
`Overflow + DivideByZero + Rounding`. A program writes wider ones:

```fixed
use std.io.Console

type Kernel = Arithmetic + OutOfBounds

fn relative(samples: is RandomAccess of (f64, u64), i: u64) -> f64 with Kernel =
    samples.at(i) / samples.at(0)

fn main() -> () with Console + Kernel =
    let samples = Updating.tabulate(3, (i) -> i.toF64() + 2.0)
    Console.printLine(relative(samples, 1).show())
```

It prints `1.5`. `relative` only rounds and reads, and the compiler does not ask
for a narrower type: a group is one word for "this is numeric code". A group of which
the function performs nothing is `W081`, as a single effect that is not
performed is ([`effects.md`](../effects.md) Rule E4.5.f).

## Say where a result is rounded

`Rounding` marks a result that is the nearest value of its type and may not be
the exact one ([`effects.md`](../effects.md) Rule E3.6.k). No handler
runs for it, and it costs nothing at run time. `nearest` removes the mark
where rounding is what you want, and `rounded` adds it to code of your own that
rounds:

```fixed
use std.io.Console

// The caller of `share` needs no mark: a percentage for a report is rounded by design.
fn share(part: f64, whole: f64) -> f64 = nearest(() -> part / whole * 100.0)

// An odd count of cents has no half; the type says that the result may be rounded.
fn half(cents: u64) -> u64 with Rounding =
    if cents % 2 == 0: cents / 2 else: rounded(cents / 2)

fn main() -> () with Console + Rounding =
    Console.printLine(share(1.0, 8.0).show())
    Console.printLine(half(101).show())
```

It prints `12.5` and `50`. A call performs `Rounding` only where the prover does
not show that the result is exact: `half(100)` performs nothing, and nor does
`half(c)` under `if c % 2 == 0`. Arithmetic on floats and decimals has the same
proofs. Where the operands are literals and integers that became floats, their
types usually say enough:

```fixed
fn middle(a: u32, b: u32) -> f64 = (a.toF64() + b.toF64()) / 2.0

fn doubled(x: f64) -> f64 with Rounding =
    if (-1000.0).ieeeLt(x) && x.ieeeLt(1000.0): x * 2.0 else: rounded(1000.0)
```

`x * 2.0` performs nothing there, as the condition bounds `x`. Without one it
performs `Rounding`, because twice a very large `f64` is an infinity. A division
by 3 is exact where the code says that 3 divides the number:

```fixed
fn third(n: u32) -> f64 = if n % 3 == 0: n.toF64() / 3.0 else: 0.0
```

What is exact cannot overflow, so `Decimal64` arithmetic on such values performs
no `Overflow` either.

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
            Console.printLine(s"[$level] $msg")
            resume(())
    Console.printLine(n.show())
```

This ordinary effect clause is not inferred linear because it performs
`Console` before resuming, so it lowers through yield-bubbling
continuation frames: the operation starts a yield, the suspended
continuation is captured in Perceus cells, the clause prints the
message, and `resume(())` reinstates the continuation. A yield saves one
cell for each call on the way to the handler that has work left; the
compiler merges small functions and loops on that way, so a choice in the
step of a `fold` usually saves one cell. A clause whose
body only evaluates the resume value and resumes in tail position is
verified and lowered directly, with no continuation cell.

Linear effects make that guarantee explicit:

```fixed
use std.io.Console

linear effect Tick:
    fn tick -> ()

fn twice() -> () with Tick =
    Tick.tick()
    Tick.tick()

fn main() -> () with Console =
    handle twice():
        Tick.tick() => resume(())
    Console.printLine("done")
```

Repeated operations are legal because each dispatch runs the clause
with a fresh continuation result. Every path through a declared linear
handler must end in a direct `resume(v)` after safe evaluation: no
abortive effects (`Overflow`, `DivideByZero`, `Fail`, `Decode`), no
`Diverge`, panics, unknown callbacks or unresolved general effects
unless handled locally where proved to return normally. Continuation
capture is rejected, including inside closures; the existing `E072`
quantity errors are preserved. The checker resolves actual satisfaction
methods, capability defaults, statics, derived fields, operators and
invoked callback bodies, tracks recursive calls with bounded
context-sensitive summaries (changed callbacks, nested captures,
enclosing definitions, evidence contexts and mutual recursion) in a
monotone fixpoint, and fails closed when it cannot prove a clause.
Ordinary handler inference is local to the checked implementation and
evidence rather than a global property of an operation. The backend
lowers verified operations direct-style in every build mode,
specializing known handler installations through helpers, callbacks and
derived traversals to direct helpers; it allocates no
continuation, preserves handler selection, ordering, scopes and captures,
and leaves unknown declared evidence as an ordinary indirect evidence
call. Resource ownership is tracked separately (item 52).

## Resumption contracts: affine, multishot and mixed effects

Every resumable operation says how often its continuation may resume:
`linear` once in direct tail position, `affine` zero or one time (the
default when no modifier is written), or `multishot` zero, one or many
times. An `affine effect` or `multishot effect` enforces the contract on
every operation; a plain `effect` can mix them, and an abortive `fn op
-> !` is never resumed. A matching operation modifier under a uniform
effect is redundant; a conflicting one, or a modifier on an abortive
operation, is `E083`.

```fixed
affine effect Ask:
    fn ask -> u64

fn readOnce() -> u64 =
    handle Ask.ask:
        Ask.ask => resume(41)      // one resume: affine
```

A second resume on one path, or a capturing closure that escapes, is
`E072` for an affine operation (`spec/quantities.md` Rule Q5.11.a). A
mixed effect gives each operation its own contract:

```fixed
effect Search:
    linear fn visited(node: u64) -> ()
    multishot fn choose() -> bool
    affine fn hint() -> u64
    fn prune() -> !

fn search() -> u64 with Search + Overflow =
    Search.visited(1)
    let n = Search.hint()
    if Search.choose(): n + 1 else: Search.prune

fn runSearch() -> u64 with Overflow =
    handle search():
        Search.visited(_) => resume(())
        Search.hint() => resume(7)
        Search.choose() => resume(true) + resume(false)
        Search.prune => 0
```

`visited` must resume exactly once in direct tail position (`E083`);
`hint` may resume at most once (`E072`); `choose` may resume twice in
its clause (or any number of times, including from a stored closure);
`prune` is abortive and cannot call `resume`.

The classic use of `multishot` is backtracking. `Choice.flip` returns a
boolean choice, and the handler explores both branches by resuming the
continuation twice:

```fixed
multishot effect Choice:
    fn flip() -> bool

fn both() -> u64 with Choice =
    let a = Choice.flip()
    let b = Choice.flip()
    if a && b: 1 else: 0

fn countTrue() -> u64 with Overflow =
    handle both():
        Choice.flip() =>
            resume(true) + resume(false)
```

`countTrue()` returns `1`: `both()` runs once for each of the four
assignments of `a` and `b`, and one of them is true. A multishot
continuation may also be captured and stored (`let k = () -> resume(true)`)
and called repeatedly or allowed to escape; each shot starts from the
same shared continuation chain, allocated in ordinary Perceus cells and
release-counted (`spec/memory_management.md` §14). Owned resources are
the exception: a `Resource of E` or `AffineResource` cannot stay live
across a multishot operation, so release or move it first (`E072`); a
borrowed resource may be read by every shot, and capturing a borrow in
an escaping continuation is `E085` (`spec/quantities.md` Rule Q7.6.d).

### Resume under another handler

`resume(v)` runs the rest of the handled code where `resume` stands. So
its operations go to the nearest handler around that `resume`, as those
of any other call do:

```fixed
use std.io.Console

multishot effect Pick:
    fn pick() -> String

effect Ask:
    fn ask() -> String

fn work() -> String with Pick + Ask = Pick.pick().concat(Ask.ask())

// The clause runs the rest of `work` twice, once under a handler of its own.
fn both() -> String with Ask =
    handle work():
        Pick.pick() =>
            let second = handle resume(" 2"):
                Ask.ask() => resume("inner")
            resume("1").concat(second)

fn main() -> () with Console =
    let text = handle both():
        Ask.ask() => resume("outer")
    Console.printLine(text)
```

It prints `1outer 2inner`: the `Ask` of the second shot goes to the
handler around `resume(" 2")`, and `main` does not see it.

`resume` performs what its `handle` performs ([`effects.md`](../effects.md)
Rule E6.4.a). A function with a `resume` in it has these effects in its
type: `() -> resume("1")` in the clause above is a `() -> String with
Ask`, and a field of type `() -> String` does not take it (`E080`).

Swapping a handler keeps the program: the same `work` can run under a
handler that prints, one that collects the lines, or one that drops
them.

## Resources and cleanup rows

A type that owns an external resource declares how to release it by
satisfying the prelude's singular capability `Resource of E`, where `E`
is the release's effect row. Several effects go in parentheses.

```fixed
use std.io.Console

effect Log:
    fn log(message: String) -> ()

data Handle:
    Handle(n: u64)

Handle satisfies Resource of (Console + Log):
    fn release =
        Console.printLine(self.n.show())
        Log.log("closed")
```

A singular capability has one satisfaction per type, declared beside the
type. A capability that extends `Resource of E` passes it on: satisfying
`cap Closeable extends Resource of Console` makes a type a resource that
releases with `Console`, and it may not disagree with another satisfaction
of the same type about the row or the `release` body. A `consume` parameter takes ownership, and `Cleanup of T` in a row
stands for the effects of cleaning up a `T`:

```fixed
fn discard(consume x: T) -> () with Cleanup of T = ()

fn work() -> () with Console + Log = discard(Handle.Handle(1))
```

At the call, `Cleanup of Handle` becomes `Console + Log`, and the caller
must declare or handle them. A data type without its own `release` cleans
up its fields, however deeply they nest: `Box of Box of Handle` needs
`Console + Log` too. The argument of `Resource` must be an effect row: one
effect, several in parentheses, an effect alias or `()`;
`Handle satisfies Resource of u64` is an error.

The compiler infers how each parameter treats ownership, so the row can
be left out: `discard` above needs `Cleanup of T` even without the `with`
clause. `fn identity(x: T) -> T = x` moves its argument on and needs no
cleanup, a parameter that is only read is borrowed, and
`fn duplicate(x: T) -> (T, T) = (x, x)` cannot take a `Handle`. Using a
handle after it was released or moved is an error (Rule Q7.6).

A closure may read a handle as long as the handle lives. It may not leave
the function that opened the handle, neither alone nor inside another
value such as a stream or a failure: that is `E085`. Nor may it be used
after the handle was released or moved (`E072`). Return what the closure
computes, or let the caller open the handle and lend it.

To read a handle counts as an effect of the closure. So a field that
holds such a closure needs a row variable, as for any other effect:
`data Box of E: Box(f: () -> u64 with E)`, not `Box(f: () -> u64)`.

A generic function may let out a closure that reads its argument, as in
`fn later(x: T is Show) -> (() -> String) = () -> x.show()`. It then
works for numbers and strings, and a call with a handle is `E072`.

The body of a capability's member has the same obligations: a handle it
opens is released where the body ends, and the member's row must name
the effects. A caller does not see which body runs, so the capability
says what a member takes. A call `x.m(h)` lends `x` and `h`; declare the
parameter `consume` in the capability to hand `h` over. A static member
takes its arguments. A default body that returns `self`, or a closure
that reads it, works for types without a release only: a call on a
handle is `E072`, also in a function that calls it on a `T is Late`.
So does a default body that drops a value of its own type: one that it
takes with `consume o: Self`, or makes with `Self.mk(7)`.
The same holds of `xs.tail()` on a list of handles. Write the
member in the handle's own `satisfies` block instead. A `fold` or a `map` gives each element to your
function once, which then owns it, so the list itself is used up
(Rule Q7.6.c).

A value that only a bound names, such as `let a = Optional.some(h)` or
a field `it: is Optional of A`, owns the handle as a `Maybe` would
(Rule Q7.6.e). The capability needs a data type that satisfies it: a
value of a capability without one does not release what it holds, so
giving it a handle is `E085`.

Package interfaces preserve these rules. If a library exports `discard`
and a `Handle` whose release uses `Console + Log`, a caller must handle
or declare both effects even when the library ships no function bodies.
Moving one field leaves its siblings owned; discharge them before leaving
scope, since automatic cleanup of leftover fields is still pending.

A value still owned when its scope ends is
released there, the last acquired first, also when an abortive effect
such as `Fail` leaves the scope. Each release is attempted once,
including every element of a list or field of a data value, the last
first, even when an earlier one fails. If
several fail, the first failure is the one handled; the later ones are
kept with it in the order they occurred. The handler can retain a
snapshot of those failures. Generic code cleans
a `T` through its `Cleanup of T`, so a build with `--no-specialise`
releases the same values in the same order. An explicit `x.release()`
on a `T is Resource of (Console + Tag)` passes the caller's handler for
`Tag` to the release in every build mode, and so does one on a
`T is Resource of E` in a function `with E`: there the release runs
through the `Cleanup of T` it infers. A capability extending `Resource of E`
inherits this behavior. When you pass `discard` as a callback whose type
names the release effects, its cleanup uses the handlers supplied when
the callback runs.

A value that waits for the next argument counts as well. In
`Two.Two(open(1), open(3))` the first handle is released when the second
`open` fails, so the row of the function names the effects of that release
(Rule Q7.6.0). The same holds of a call that builds several values with
your function: `xs.map((i) -> open(i))` releases the handles it has made
when a later `open` fails (Rule Q7.6.c.1). A `par` cannot release between
its lanes, so `par Two.Two(open(1), open(3))` is `E113`.

`tail`, `head` and `orElse` may return a part of a value that they only
borrow, so they take no value that holds a resource (`E072`). Use a
`match` there.

You can require one effect and let the caller supply the rest.

```fixed
fn closeLogged(consume x: T is Resource of (Console + E)) -> () with Console + E =
    Console.printLine("closing")
    x.release()
```

For a resource whose release uses only `Console`, the compiler infers
`E = ()`. If release also uses `Fail of IOError`, the caller must handle
or declare that failure. A resource whose release uses only `Fail of IOError`
does not meet this bound because it lacks `Console`.

Native abort protection
currently covers function parameters, block locals, arguments, the
binders of a `match` case, a lambda's parameters and the branch arms of
`if` and `match`: if an argument aborts, the owned values already
evaluated for the same call are released, and a value the callee took at
the call is released once, by the callee. A value that is moved later,
on every path or in one branch, is released if an abort comes first,
before the branch or in the moving arm before the move, and only by its
receiver after it. So a function that can fail before it passes a value
on needs that value's cleanup effects: `fn forward(consume x: T) -> ()
with Fail of String` infers `Cleanup of T`. Generic code can fail
without writing `Fail`: in `fn hold(consume x: T, f: () -> () with E) ->
T with E`, which calls `f()` and then returns `x`, the callback may fail
while `x` is held, so `hold` infers `Cleanup of T` too, and so does a
wrapper that calls it. A function that passes `x` on before calling the
callback, or only reads `x`, needs none. A result is protected until
it reaches its receiver: if a function, block, case or lambda has
produced its value and one of its own releases then fails, that value is
released too, once, and the first failure goes on. A scope that can fail
therefore needs its result's cleanup effects as well, and so does generic
code whose releases may fail: `fn keep(consume x: T, consume y: U) -> T =
x` releases `y` after producing `x`, so it needs `Cleanup of T` as well as
`Cleanup of U`. The order stays last acquired first when a call takes an
older value: in `sink(check(), earlier)` with `later` acquired after
`earlier`, a failure in `check()` releases `later`, then `earlier`, while
a failure inside `sink` leaves `earlier` to `sink` and then releases
`later`. A value dropped on the spot (a statement whose result is unused,
`let _ = e`, or a `_` in a pattern) is released there; if that release
fails, the values still held are released after it, and its failure is
the one handled. Those include the other parts of the same pattern: in
`let (_, h) = (H.H(1), H.H(2))`, a failing release of `H.H(1)` still
releases `h`. A `match` guard binds its case without dropping anything;
the case taken drops its parts once. Coverage of other exits is
still in progress.

A failure's payload is owned. `Fail.fail(H.H(9))` hands the new `H` to the
failure, so the failing function releases nothing. The clause that catches
it owns it: `Fail.fail(err) => Console.printLine("caught")` releases `err`
when the clause ends, `Fail.fail(_)` releases it at once, and
`err.release()`, `Fail.fail(err)` or returning `err` hand it on once.
Releasing it twice is an error (Rule Q7.6.a). The function around the
`handle` declares the release effects.

A suppressed resource belongs to the receiving clause’s cleanup scope. If the body fails with handle 1 and cleanup fails with handle 2, the clause receives handle 1. On exit, the compiler releases handle 2 first, then handle 1 if the clause still owns it. Skipping `Fail.suppressed()` leaves the release order unchanged. Include the cleanup effects in the enclosing function’s row even if you ignore the list.

On success, `return(h)` owns the subject result. Returning `h` passes it
to the caller. Leaving it unused releases it at the end of the clause,
while `return(_)` releases it before the clause body runs.

The `Fail.fail` clause that receives the first failure reads the kept ones
with `Fail.suppressed()`: a `List of SuppressedFailure` in the order they
occurred, empty when there are none. It performs no effect, so existing
handlers can ignore it, and it is an error outside such a clause. An entry
names its effect instance with `effectName()`, and `payload()` gives its
payload as a `Maybe of E`, where the expected type names `E`. The result is
`Just` only for a failure of exactly `Fail of E`; two error types with the
same layout stay apart:

```fixed
fn asIO(e: SuppressedFailure) -> Maybe of IOError = e.payload()

fn report(db: Database, path: String) -> u64 with Console =
    handle export(db, path):
        Fail.fail(error: DBError) =>
            Console.printLine("export failed: ".concat(error.message))
            log(Fail.suppressed())      // the close failures, in close order
            1
        Fail.fail(error: IOError) => 2

rec fn log(es: List of SuppressedFailure) -> () with Console =
    match es:
        Cons(e, rest) =>
            match asIO(e):
                Just(io) => Console.printLine("  also: ".concat(io.message))
                Nothing => Console.printLine("  also: ".concat(e.effectName()))
            log(rest)
        Nil => ()
```

The list is an ordinary value, which the clause may keep or return. A
nested handler's clause gets its own list, and the outer list is not
changed. Inspect a resource directly in its receiving clause. A projection through a generic helper that cannot establish the origin of the entry gives `E085`.
Rule Q7.6.b permits a borrow during the receiving clause. The borrow cannot escape, be released or be rethrown. If cleanup can keep producing fresh resource payloads, Rule 7.4.h.1 requires a termination proof or `Diverge`.

## Functions that take functions

The effects of a function are a part of its type, wherever the type
stands. A function type in a *parameter* may leave the `with` clause out.
Then the function takes any callback, and performs what the callback
performs ([`effects.md`](../effects.md) Rule E8.5):

```fixed
use std.io.Console

effect Ask:
    fn ask() -> u64

// `g` may have any effect. A call of `twice` performs it.
fn twice(g: (u64) -> u64) -> u64 = g(g(3))

// A stored or returned function has its effects in its type.
data Task:
    Task(run: () -> u64 with Ask)

fn later(n: u64) -> Task = Task.Task(() -> n.wrappingAdd(Ask.ask()))

fn start(t: Task) -> u64 with Ask =
    match t:
        Task.Task(run) => run()

fn main() -> () with Console =
    Console.printLine(twice((n) -> n.wrappingAdd(1)).show())
    let a = handle twice((n) -> n.wrappingAdd(Ask.ask())):
        Ask.ask() => resume(10)
    Console.printLine(a.show())
    let b = handle start(later(5)):
        Ask.ask() => resume(20)
    Console.printLine(b.show())
```

It prints `5`, `23` and `25`. `later` performs nothing: it makes a
function. The handler is the one around the call that runs it.

- A function with fewer effects fits where more are allowed, in a list or
  another data type too. The reverse is an error (`E080` or `T002`).
- In a field and in a result a function type without `with` has no
  effects. So a parameter without `with` cannot be stored: give its row a
  name, `fn keep(f: () -> u64 with Ask) -> Task`, or a variable,
  `fn compose(f: A -> B with E, g: B -> C with E) -> (A -> C with E)`.
- A handler serves the effects that the types inside it name. If a
  function handles `Ask` and calls a parameter `g: () -> u64`, an `Ask` of
  `g` goes to the handler of its caller.

## Concurrency as effects

**No built-in scheduler.** There is no built-in scheduler or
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
`receive` that threads a buffer. A scheduler that may store and replay
its continuations can declare `Async` as a `multishot effect`: the
runtime provides persistent handler evidence cells, yield-bubbling
continuation cells and a local LIFO `fx_kframe` area, the backend
lowers general capturing and multi-shot clauses with per-site
monomorphic `fx.resume.<site>` dispatchers, and the 15 audited Lean 4
theorems prove their semantics and counts. Lane-local capturing
handlers work inside `tabulate` and `par`; an unhandled capturing effect
crossing a lane is `E113`. `runScheduler` and `runWithChannel` in
`examples/08_effects_handlers.fixed` sketch them; that example still has
type errors, one of them the open question OQ-E8 (row-polymorphic data,
[`effects.md`](../effects.md)). The loops that drive the scheduler are
bounded by a `maxSteps` count, folded over a `Nat`; see
[Recursion schemes](recursion-schemes.md#when-you-need-a-loop).

> Source: [`examples/08_effects_handlers.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/examples/08_effects_handlers.fixed)
