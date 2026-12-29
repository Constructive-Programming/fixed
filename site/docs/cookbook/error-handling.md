# Error handling without data

Success and failure are capabilities, not `Either`-shaped data you
commit to up front. The `Fail` effect propagates a failure without
threading a result type through every signature
([`effects.md` §3](../effects.md)).

Most samples on this page are taken from
`examples/03_option_result.fixed`, which compiles and runs (it prints
`Result: 28`).

## Optional and Result as capabilities

Both are caps with constructor *requirements* (`Self.fn`) and a
destructor (`fold`). Because they are capabilities, you consume them
with `fold`: `match` is for `data` types.

```fixed
cap Optional extends Functor + Folding:
    Self.fn some(value: Part) -> Self
    Self.fn none -> Self
    fn fold(onSome: Part -> R, onNone: () -> R) -> R
    fn isDefined -> bool = self.fold((_) -> true, () -> false)
    fn orElse(other: Self) -> Self = self.fold((_) -> self, () -> other)
```

`isDefined` and `orElse` have default bodies: `find(xs, 5).isDefined()` and
`find(xs, 1).orElse(find(xs, 7))` work on the prelude's results and on a type of yours that
satisfies `Optional` without writing them.

`cap Result of (E, A)`, with `ok`, `err` and `fold`, is the prelude's: `u64.parse(s)` and
`f64.parse(s)` return one (`spec/stdlib.md` Rules S4.9.b, S4.9.c). With no type of its own, a
program matches the prelude's `Parsed`: `match u64.parse(s): Parsed.Ok(n) => … Parsed.Err(e) => …`
(Rule S4.9.d), and so does a function that takes the result as a parameter typed
`is Result of (ParseError, u64)`; such a `match` must cover both variants, or it is `E091`, whose hint is the missing case to paste (`Parsed.Err(_) => ...`, the `...` being the body to write). The same holds below the top of a pattern: `match (u64.parse(a), u64.parse(b)): (Parsed.Ok(x), Parsed.Ok(y)) => …` needs cases for the errors too, and so does a field typed `is Result of (ParseError, u64)` matched inside its constructor. At one place, name the variants of one data type only (`E097`). The error is a `ParseError` (Rule S4.9.e): `ParseError.Invalid` where the text
is not a number of the type's grammar, `ParseError.OutOfRange` where it is and its value does not
fit (`"256"` as `u8`); `e.show()` is `"not a number"` or `"out of range"`, and `==` compares
them. A program that declares a `cap Result` of its own cannot take that result as its own
`Result`.

A `data` type provides them through `satisfies`, which maps its
constructors to the cap's constructors:

```fixed
data Outcome of (E, A):
    Success(value: A)
    Failure(error: E)

Outcome satisfies Result:
    Success as ok
    Failure as err
```

With the satisfaction in scope, `Result.ok(5)` constructs an
`Outcome.Success`. A function typed `-> is Result of (String, u64)`
does not name the data type it returns. The type of such an anonymous
result is to be chosen for the whole program when the application is
linked; that link step is not built, and today the compiler gives the
result the one data type in the program that has all the capabilities.

## Propagate with the `Fail` effect

`Fail` is an effect with one operation that aborts: `fail` returns
`!`, so it never returns to the call site.

```fixed
effect Fail of E:
    fn fail(error: E) -> !

fn divide(a: u64, b: u64) -> is Result of (String, u64) =
    if b == 0:
        Result.err("division by zero")
    else:
        Result.ok(a / b)
```

## Handle to `Result`

At the boundary, one `handle` turns the effect back into a value:

```fixed
// Chain multiple fallible operations using fold + Fail
fn compute(input: String) -> is Result of (String, u64) with Overflow =
    fn inner(input: String) -> u64 with Fail of String + Overflow =
        let n = parseU64(input).fold((v) -> v, (e) -> Fail.fail(e.show()))
        let doubled = n * 2
        let result = divide(doubled, 3).fold((v) -> v, (e) -> Fail.fail(e))
        result

    // Handle the Fail effect, converting it back to Result
    handle inner(input):
        Fail.fail(e) => Result.err(e)
        return(v) => Result.ok(v)
```

Inside `inner`, failing is a plain call (`Fail.fail(e)`). The `handle`
is the conversion point: `Fail` leaves the row, and what comes out is
a value again. `Overflow` stays in the row of `compute`, because
`n * 2` may leave the range of `u64` and nothing handles it here.
`compute("42")` is `Result.ok(28)`.

## Two kinds of failure in one row

`Fail of DBError` and `Fail of IOError` are two effects, even when the
two types look alike. A call picks its instance by the type of its
argument, and a clause picks one by the type written on its parameter:

```fixed
fn choose(db: bool) -> () with Fail of DBError + Fail of IOError =
    if db: Fail.fail(DBError.Timeout("database")) else: Fail.fail(IOError.Closed("io"))

fn report(db: bool) -> () with Console =
    handle choose(db):
        Fail.fail(err: DBError) => Console.printLine("db")
        Fail.fail(err: IOError) => Console.printLine("io")
```

Without the types, each clause fits both instances: `error[E096]`. A
`handle` may handle one instance and leave the other in its row. Naming
an instance by an alias (`type ParseFail = Fail of String`) is specified
and not built.

## Optional as the "soft" failure

Keep `Optional` for absence that is not an error, and convert to
`Fail` when absence becomes one:

```fixed
fn requireUserAge(users: is Map of (String, u64), name: String)
    -> u64 with Fail of String =
    lookupUserAge(users, name).fold(
        (age) -> age,
        () -> Fail.fail("user not found: ".concat(name)),
    )
```

Abortive operations like `fail` compile as direct calls and checked
aborts. A resuming operation compiles when its clause is a verified
linear tail resume, or one inferred locally; a general resuming clause
is rejected by the backend. See
[Effects and handlers](effects-and-handlers.md).

> Source: [`examples/03_option_result.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/examples/03_option_result.fixed)
