# Working with JSON

When a format is a sum of shapes, `data` is the right tool: concrete,
matchable variants. The derived `fold` still does most of the work
([`type_system.md` §7.4](../type_system.md)).

Most samples on this page are taken from `examples/04_json.fixed`,
which compiles and runs.

## The type

Recursive positions are wrapped in `List` (and `Tuple` for objects),
so the derived `fold` folds through them: the array function receives
`List of R`, not raw JSON.

```fixed
data Json:
    Null
    Bool(value: bool)
    Number(value: BigDecimal)
    String(value: String)
    Array(elements: List of Json)
    Object(fields: List of (Tuple of (String, Json)))
```

## Fold to pretty-print

Functions are total, so `pretty` does not call itself on the tree.
Each fold step produces a *function* `(u64) -> String` instead, and
the array and object functions pass `i + 2` to their already-folded
children. The indent travels without an accumulator parameter:

```fixed
fn pretty(json: Json, indent: u64) -> String with Overflow =
    json.fold(
        () -> (_) -> "null",                                                // Null
        (b) -> (_) -> b.show(),                                              // Bool
        (n) -> (_) -> n.show(),                                              // Number
        (s) -> (_) -> "\"".concat(s).concat("\""),                           // String
        (elements: List of (u64 -> String)) ->                                // Array
            (i: u64) ->
                if elements.size == 0:
                    "[]"
                else:
                    let pad = repeatStr(" ", i)
                    let innerPad = repeatStr(" ", i + 2)
                    let parts = elements.map((p: u64 -> String) ->
                        innerPad.concat(p(i + 2))
                    )
                    "[\n".concat(join(parts, ",\n")).concat("\n").concat(pad).concat("]"),
        (fields: List of (Tuple of (String, u64 -> String))) ->               // Object
            (i: u64) ->
                if fields.size == 0:
                    "{}"
                else:
                    let pad = repeatStr(" ", i)
                    let innerPad = repeatStr(" ", i + 2)
                    let parts = fields.map((kv) ->
                        let key = kv.first
                        let valueP = kv.second
                        innerPad
                            .concat("\"").concat(key).concat("\": ")
                            .concat(valueP(i + 2))
                    )
                    "{\n".concat(join(parts, ",\n")).concat("\n").concat(pad).concat("}"),
    )(indent)
```

`repeatStr` and `join` come from the prelude. `pretty` declares
`Overflow` because of `i + 2`.

## Deep match, fold to navigate

`match` is for data types; `fold` is for capabilities. Both appear
here: match the top shape, fold the `Optional` that comes back:

```fixed
fn mapOptional(opt: is Optional of A, f: A -> B) -> is Optional of B =
    opt.fold((value) -> Optional.some(f(value)), () -> Optional.none)

// Look up a key in a JSON object
fn getField(json: Json, key: String) -> is Optional of Json =
    match json:
        Json.Object(fields) =>
            fields.find((pair) -> pair.first == key)
                |> mapOptional((pair) -> pair.second)
        _ => Optional.none

fn navigate(json: Json, path: List of String) -> is Optional of Json =
    path.fold(Optional.some(json), (acc, key) ->
        acc.fold(
            (current) -> getField(current, key),
            () -> Optional.none,
        )
    )
```

Building a value reads like the data it produces:

```fixed
let user = Json.Object([
    ("name", Json.String("Alice")),
    ("age", Json.Number(BigDecimal.fromI64(30))),
    ("active", Json.Bool(true)),
    ("tags", Json.Array([
        Json.String("admin"),
        Json.String("user"),
    ])),
    ("address", Json.Null),
])
```

`Console.printLine(pretty(user, 0))` prints:

```json
{
  "name": "Alice",
  "age": 30,
  "active": true,
  "tags": [
    "admin",
    "user"
  ],
  "address": null
}
```

## Numbers of any precision

JSON gives numbers a notation and no limits. The prelude's
`BigDecimal` (the satisfier of `cap ExactDecimal`,
[`stdlib.md` §4.15](../stdlib.md)) reads that notation exactly and
keeps one representation per value, so `==` compares values:

```fixed
match BigDecimal.parse("10e-1"):
    Parsed.Ok(d) => Console.printLine(d.show())   // prints 1
    Parsed.Err(e) => Console.printLine(e.show())
```

`parse` accepts the ECMA-404 grammar and nothing more (`+1`, `01` and
`.5` are `not a number`); an exponent is never expanded, and one
beyond `i64` is `out of range`. `show` prints the canonical text
(`1.0` prints as `1`, `1e21` stays `1e21`). `toI64` and `toU64` give
`some` only where the value fits; `toF64` is the nearest `f64`, infinite
beyond the largest; `fromF64(0.1)` is the decimal `0.1`, the shortest
digits of the float. Generic code over `D is Decimal` calls the same
members as `D.parse(text)`, which performs `Rounding`, or `D.fromI64(n)`,
which performs `Overflow` and `Rounding` as it does through `Numeric`: `D` may
be a type that keeps a fixed number of digits. `BigDecimal` keeps every digit,
so at that type neither rounds.

Numbers compare too: `BigDecimal` satisfies `Ord` (`<`, `<=`) and
`Substitutive`, so a `Json.Number` holds a value with both.

## Fixed-size decimals

Where sixteen digits are enough, as for prices, rates and amounts, the
prelude's `Decimal64` ([`stdlib.md` §4.20](../stdlib.md)) is IEEE
754 decimal64 in one `u64`: no allocation, and arithmetic in tens of
cycles. `0.1 + 0.2 == 0.3` holds, results round to the nearest, the
even digit on a tie, and an overflow performs `Overflow` rather than
giving an infinity. An operation that may round performs `Rounding`, as one
on floats does ([`effects.md`](../effects.md) Rule E3.6.k):

```fixed
fn price(text: String) -> Decimal64 with Rounding =
    Decimal64.parse(text).fold((d) -> d, (_) -> Decimal64.fromI64(0))

fn main() -> () with Console + Arithmetic =
    let total = price("3") * 19.99                            // the literal is a Decimal64
    Console.printLine(total.show())                           // prints 59.97
    match Json.Number(total):                                 // a Json number that is a Decimal64
        Json.Number(n) => Console.printLine(n.isInteger().show()) // prints false
        _ => Console.printLine("not a number")
```

A literal with a point or an exponent (`2.5e-7`) takes the type its place asks
for, `f64` where nothing does, and at `Decimal64` or `BigDecimal` it is the
decimal written: `0.1` there is 0.1, and was never a float. It may have any
number of digits, and `BigDecimal` keeps them all. Such a literal calls
`fromDecimal` of `FromDecimal`, so generic code that writes one asks for it, and
a type of your own may satisfy it ([`stdlib.md` §4.9](../stdlib.md)):

```fixed
fn half(x: N is Numeric + FromDecimal) -> N with Arithmetic = x * 0.5
```

`x.roundTo(2)` rounds to two digits after the point, and `x.fixed(2)`, or `%.2f`
in an `f"…"`, writes two. The type keeps no zeros at the end, so `1.50` and
`1.5` are one value, and the count of digits belongs to the text
([`stdlib.md` Rules S4.9.o and S4.20.h](../stdlib.md)):

```fixed
fn receipt(net: Decimal64) -> String with Overflow + Rounding =
    let gross = (net * 1.21).roundTo(2)
    f"net $net%.2f, gross $gross%.2f"                         // receipt(12.5): net 12.50, gross 15.12
```

`Decimal64` satisfies both `Numeric` and `Decimal` (they share
`fromI64`), so generic code over `T is Numeric` and over `D is Decimal`
takes it, and so does `Json.Number`. A Json number is one type for the
whole program, and `BigDecimal` and `Decimal64` give different results
for a number of more than sixteen digits, so the program chooses
([`type_system.md` Rule 6.5.5.a](../type_system.md)): building its
numbers from `Decimal64`, as above, makes every Json number a
`Decimal64`; building them from `BigDecimal` keeps every digit. A
program that reads Json numbers and builds none, or builds them from
both, is `E064`. Code that needs every digit asks for
`is ExactDecimal`, which only `BigDecimal` satisfies.

For parsing, pair the type with the `Fail` effect: a parser is a
function `with Fail of String`, and the caller converts to the error
type it wants at the boundary; see
[Error handling](error-handling.md#handle-to-result).

> Source: [`examples/04_json.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/examples/04_json.fixed)
