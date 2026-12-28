# Text and interpolation

A name that touches the opening quote of a string makes it an
interpolated one, as in Scala. `$name` and `${expression}` put values in
the text ([`stdlib.md` Rule S4.10.b](../stdlib.md)):

```fixed
s"Hi $name, ${a + b} left"     // each value as its `show` gives it
s"$$5 and {braces}"            // $5 and {braces}
raw"C:\new\$file"              // `\` is an ordinary character
```

A value needs `Show`; in generic code that is a bound: `fn label(x: T is
Show) -> String = s"<$x>"`. Each piece is added to one growing text, so a
long text costs no more than its length. `s"$text$n"` even adds to `text`
itself where nothing else uses it.

## Your own prefix

Any other name before the quote is a function of yours. The pieces reach
what it returns one at a time, so each value keeps its type:

```fixed
data Query(text: String, values: List of u64)

cap Building:
    fn text(piece: String) -> Self
    fn value(x: u64) -> Self
    fn done -> Query

Query satisfies Building:
    fn text(piece: String) = Query.Query(self.text.concat(piece), self.values)
    fn value(x: u64) = Query.Query(self.text.concat("?"), List.Cons(x, self.values))
    fn done = self

fn sql() -> Query = Query.Query("", List.Nil)

let q = sql"select name from users where id = $id"
```

The last line is `sql().text("select name from users where id =
").value(id).done()`. No value ends up in the text of the query, and one
of the wrong type is a type error.

## Messages for yourself

`trace"b = $b"` writes to the diagnostic channel, and `unreachable"b =
$b"` stops the program with that message. They print any value, without
`Show`, and are no effect
([`diagnostics.md`](../diagnostics.md)).
