# Cookbook

Patterns for common questions, one page per feature cluster. Most
recipes quote the
[`examples/`](https://github.com/Constructive-Programming/fixed/tree/main/examples)
programs. The test suite runs every example through the parser and the
type checker. Examples `01`, `03`, `04` and `05` compile and run against
pinned output; `02`, `06`, `09` and `10` type-check, but the backend
stops before compiling them (`B005`); `07`, `08` and `11` still have
typer errors. The
[implementation plan](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md)
records the exact status. Each page says what is built and what is
**specified, not built**.

1. **[Capabilities, not data](capabilities-not-data.md)**: declare
   what values can do with `is` bounds, and name bundles of
   capabilities with type aliases.
2. **[Error handling without data](error-handling.md)**: `Optional`
   and `Result` as capabilities, the `Fail` effect for propagation,
   and `handle` to convert between them.
3. **[Recursion schemes](recursion-schemes.md)**: functions are total
   unless they declare `Diverge`; `fold`, `unfold`, `para` and
   structural recursion carry the recursion.
4. **[Working with JSON](working-with-json.md)**: a recursive `data`
   type, pattern matching, and a pretty-printer written as a fold.
5. **[Phantom types](phantom-types.md)**: state machines and unit-safe
   arithmetic checked at compile time.
6. **[Effects and handlers](effects-and-handlers.md)**: effect rows,
   handlers, resumption contracts (`linear`, `affine`, `multishot`), and
   concurrency as ordinary effects (general replayed and multi-shot
   effects built in the backend, with yield-bubbling continuation frames
   and lane-local capturing handlers in `tabulate` and `par`).
7. **[Properties](properties.md)**: `prop`, `forall` and `suchThat`,
   and refinement types through functions that return a capability.
8. **[Text and interpolation](text.md)**: `s"…"`, `f"…"`, `raw"…"`, a prefix of
   your own, and `trace"…"`.

If you start from a task rather than a feature:

| I want to… | Recipe |
|------------|--------|
| write one function over any collection | [Ask for the capability](capabilities-not-data.md#ask-for-the-capability) |
| name a bundle of capabilities | [Bundle capabilities](capabilities-not-data.md#bundle-capabilities) |
| propagate errors without `Either` chains | [Propagate with the `Fail` effect](error-handling.md#propagate-with-the-fail-effect) |
| turn an effect back into a value | [Handle to `Result`](error-handling.md#handle-to-result) |
| traverse a recursive structure | [Fold it](recursion-schemes.md#fold-catamorphism) |
| build a structure from a seed | [Unfold it](recursion-schemes.md#unfold-anamorphism) |
| rebuild one path of a tree, keep the rest | [Use a paramorphism](recursion-schemes.md#para-paramorphism) |
| work with a stream that may have no end | [Make it `codata`](recursion-schemes.md#streams-codata) |
| put values in a text | [Text and interpolation](text.md) |
| parse or pretty-print a nested format | [Working with JSON](working-with-json.md) |
| make an illegal state unrepresentable | [Track state in the type](phantom-types.md#state-machines-in-the-type) |
| stop meters being added to seconds | [Tag units](phantom-types.md#unit-safe-arithmetic) |
| resume a computation from a handler | [Handlers that resume](effects-and-handlers.md#handlers-that-resume) |
| backtrack over choices | [Resumption contracts](effects-and-handlers.md#resumption-contracts-affine-multishot-and-mixed-effects) |
| spawn tasks without async/await | [Concurrency as effects](effects-and-handlers.md#concurrency-as-effects) |
| state an invariant next to the type | [Declare a `prop`](properties.md#properties-on-capabilities) |
| constrain values without wrapper types | [Refinement types](properties.md#refinement-types) |

## Splitting a long expression

End the line with the operator, or start the next line with `+` or `-`,
indented more than the block:

```fixed
fn net(gross: i64, tax: i64, fees: i64) -> i64 with Overflow =
    let total = gross
        - tax
        - fees
    total
```

At the block's own indent, a line that starts with `-` is a new
statement. If nothing uses its value, the compiler says so
(`warning[W070]`), as it does for any value a block drops. Write
`let _ = …` to drop one on purpose
([`quantities.md` Rule Q5.10.a](../quantities.md)).

These are worked examples, not a tutorial. Start with [Getting
started](../getting-started.md) for the toolchain; for the semantics
behind each feature, see the [specification](../type_system.md) section
it cites.
