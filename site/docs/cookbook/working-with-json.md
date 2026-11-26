# Working with JSON

When a format is a sum of shapes, `data` is the right tool: concrete,
matchable variants. The derived `fold` still does most of the work
([`type_system.md` §7.4](../type_system.md)).

Every sample on this page is taken from `examples/04_json.fixed`,
which compiles and runs.

## The type

Recursive positions are wrapped in `List` (and `Tuple` for objects),
so the derived `fold` folds through them: the array function receives
`List of R`, not raw JSON.

```fixed
data Json:
    Null
    Bool(value: bool)
    Number(value: f64)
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
                if elements.length == 0:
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
                if fields.length == 0:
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
    ("age", Json.Number(30.0)),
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
  "age": 30.0,
  "active": true,
  "tags": [
    "admin",
    "user"
  ],
  "address": null
}
```

For parsing, pair the type with the `Fail` effect: a parser is a
function `with Fail of String`, and the caller converts to the error
type it wants at the boundary; see
[Error handling](error-handling.md#handle-to-result).

> Source: [`examples/04_json.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/examples/04_json.fixed)
