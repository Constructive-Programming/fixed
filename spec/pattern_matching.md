# Fixed Pattern Matching

> Part of the [Fixed specification guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/specification.md) · [documentation guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/README.md).

**Status:** Draft v0.3.12
**Specifies:** pattern syntax, type rules, exhaustiveness/redundancy checking, and match-expression semantics for Fixed v0.4.5 source.
**Last revised:** 2026-12-27

**Changes from v0.3.11.** §8.4: flat values are built, and generic code asks the runtime for the variant.

**Changes from v0.3.10.** §8.4: where the variant of a flat value is (`spec/compilation_model.md` Rule CM3.9, not built).

**Changes from v0.3.9.** Rule M7.1: reachability tests the intersection of the case's own pattern with the space left uncovered by earlier unconditional cases, not whether the whole remaining space is empty; an earlier guarded case removes coverage only where its guard is provably always true. Implementation: `Patterns.reachable`, the usefulness check of the same pattern matrix as §6.

**Changes from v0.3.8.** Rule M6.4.c (owner's decision of 2026-12-16, "55-1: A"): the body of each suggested case or clause is `...`, not `unreachable`. `...` is not an expression, so a pasted line is `P007` until its body is written.

**Changes from v0.3.7.** §8 (the coordinator's queue, item 66): as built, a `match` is a decision tree that takes each cell apart once per path and decides each nested variant once, binding a field where its test succeeds; a guard that fails leaves every cell whole for the cases after it. No rule changes.

**Changes from v0.3.6.** Rules M6.1, M6.4.c (owner's decision of 2026-12-16, "point 3: A"; the coordinator's queue, item 55): the compiler numbers a `match` that is not exhaustive `E091`, which it numbered `T020`, and a handler that misses an operation `E093`, which it numbered `T018`; the `T` codes are retired. Each error carries its suggestion as built: the cases, or the clause heads, to paste.

**Changes from v0.3.5, ninth part.** Rule M3.6.c: a struct pattern that names a field twice is `E099`, in a `match`, a `let`, a handler clause and a do-bind alike (owner's decision E18, option A; coordinator's queue, item 42).

**Changes from v0.3.5, eighth part.** Rule M5.6.a: a guard that is not `bool` is `T002`, the code of every other condition that is not `bool`; `E094` is retired (coordinator's ruling B, item 38).

**Changes from v0.3.5, seventh part.** §10: a refutable pattern in a handler's operation clause, its `return` clause or a do-bind is `E090`, found as in Rule M4.3, its message naming the place (ruling A, coordinator's queue, item 39).

**Changes from v0.3.5, sixth part.** Rule M5.5.b: the quantities are counted per alternative, the guard and body read under that alternative's binders, and joined; a name an alternative does not bind is the enclosing one there (coordinator's queue, item 35).

**Changes from v0.3.5, fifth part.** Rule M4.3: `E090` is built, by the pattern matrix of Rule M6.1 on the `let`'s one pattern; its message names a value the pattern does not match; Rule M4.2 says that a variant or struct pattern with a refutable field pattern is refutable (coordinator's queue, item 33).

**Changes from v0.3.5, fourth part.** §5.7: the guard of an or-pattern is evaluated once, under the binders of the first alternative that matches; when it is false the match goes on with the next case, not with the case's later alternatives; Rule M5.5.a's "one case per alternative" is for a case without a guard. Guards are built in the backend (coordinator's queue, item 32).

**Changes from v0.3.5, third part.** Rule M6.1: a variant pattern below the top of a case, on a value typed only by bounds, is checked for its cases as at the top; variant patterns of two data types at one such place are `E097`; Rule M5.5.a (`E095`) is built (coordinator's queue, item 24).

**Changes from v0.3.5, second part.** Rule M6.1: a scrutinee typed only by bounds has the variants of the data type its variant patterns name (coordinator's queue, item 19).

**Changes from v0.3.5.** Rule M3.4.d (item 6 of the equality decision): a pattern is structural; `W063` for a constructor pattern with a literal field against a type with a declared `Eq`.

**Changes from v0.3.4.** §3, `FLOAT_LITERAL` (owner's decision of 2026-11-27, "Equality", item 6, "A"): a float literal pattern is allowed on the subset of floats that has `Eq` only, as the field of `Ordered.Ordered(…)` (`spec/stdlib.md` Rule S4.9.g); on a plain `f32` or `f64` it is `error[E098]`.

**Changes from v0.3.3.** Statements of what the compiler has built move to `docs/plans/implementation-plan.md`, the one record of the state of the implementation. Each section that had one points to its plan item. Decisions of the owner, and deviations the owner has still to confirm, stay. No rule changes.

## 1. Scope

This document specifies pattern matching end-to-end — what a pattern is, where patterns can appear, how the typer assigns types and binds names, and how the compiler verifies that match expressions are exhaustive and that no case is unreachable. Concretely:

- The pattern algebra (§3): wildcard, binder, literal, data-variant (qualified / bare / `Self.`), tuple, struct-destructure.
- Pattern type rules and binding semantics (§4).
- Match expressions (§5): scrutinee typing, case-body unification, scoping.
- Exhaustiveness checking (§6) and redundancy/reachability checking (§7).
- The semantic relationship between `match` and the auto-derived `fold` of §7.4.a in type_system.md (§8) — they are *distinct* operations even though both are auto-derived for `data`.
- Pattern uses outside `match`: `let Pat = Expr` bindings (§9) and handler clause patterns (§10).

It does **not** specify:

- The compilation algorithm for the decision tree itself, beyond noting that Maranget's algorithm is the reference (the compiler implementation is free to choose any equivalent algorithm).
- Pattern matching on capability-bounded values (forbidden: caps don't expose variants — see §3.4 and `docs/plans/implementation-plan.md` "match vs fold").
- GADT-style per-case type narrowing — deferred per `spec/type_system.md` §7.6.

## 2. Dependencies and theoretical basis

- `spec/syntax_grammar.ebnf` v0.4.2 — `Pattern`, `LiteralPattern`, `DataVariantPattern`, `TuplePattern`, `StructDestructurePattern`, `FieldPattern`, `MatchExpr`, `MatchCase`, `HandlerClause`.
- `spec/type_system.md` v0.4.1 — Rule 4.1 (typevar introduction), §7.4.a (auto-derived `fold`), §7.6 (GADT deferred).
- `spec/quantities.md` v0.1 — Rule Q5.8 (pattern bindings).
- `spec/effects.md` v0.2 — handler clause patterns share the same algebra (§10).
- Maranget, *"Compiling Pattern Matching to Good Decision Trees"*, ML Workshop 2008 — the reference compilation algorithm for exhaustiveness and decision trees.
- Krauss, *"Pattern Matching in Theorem Proving"* — the reference for nested-pattern reasoning that informs §6.
- Pierce, *"Types and Programming Languages"*, ch. 11 — pattern-typing rules used in §4.

## 3. Patterns

### 3.1 Wildcard `_`

The wildcard pattern matches any value of any type and binds nothing.

```fixed
match x:
    _ => "default"
```

### 3.2 Binder (`LOWER_IDENT`)

A bare lowercase identifier introduces a binding for the matched value at the pattern's static type.

```fixed
match opt:
    Maybe.Just(v) => v + 1     // v is bound, type matches the variant's field type
    Maybe.Nothing => 0
```

A binder shadows enclosing-scope names of the same identifier inside the case body. **Rule M3.2 (Binder uniqueness):** within a single pattern, the same binder name may not appear twice (`Tuple.Tuple(x, x)` is a compile error). Linearity within a single pattern forces this.

### 3.3 Literal patterns

`LiteralPattern` matches a value equal to the literal:

| Literal | Matches |
|---|---|
| `INT_LITERAL` | A numeric value equal to the literal. Type inferred from the scrutinee. |
| `FLOAT_LITERAL` | Allowed on the subset of floats that has `Eq` only: the field of an `Ordered.Ordered(…)` or `Ordered { value: … }` pattern (`spec/stdlib.md` Rule S4.9.g), where it matches the value equal to the literal; the subset holds no NaN and no `-0.0`. On a plain `f32` or `f64`, in a `match` case, it is `error[E098]: a float literal pattern on a plain f64: match the value of ordered()` (owner's decision of 2026-11-27, "Equality", item 6); a literal in a `let` or other binding pattern is refused by the backend as before (`B005`). On a data type, `Decimal64` among them, it is `T002`, as an integer literal is: a pattern calls no member. Both match lowerings compare the field with the literal rounded to its precision (`f32` or `f64`), using IEEE equality. |
| `STRING_LITERAL` | A string value equal to the literal. |
| `CHAR_LITERAL` | A character value equal to the literal. |
| `BOOL_LITERAL` | `true` or `false`. |
| `UNIT_LITERAL` | `()` — matches the unique unit value. |

**Rule M3.3 (Literal type):** the literal's type must match the scrutinee's type. Numeric-literal polymorphism (per type_system.md §5.7) resolves the literal's type from the scrutinee.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 27.

### 3.4 Data-variant patterns

Three forms (all parse via `DataVariantPattern` per the grammar):

1. **Qualified:** `Type.Variant` or `Type.Variant(field-patterns)` — explicit reference to a variant of a named data type.
2. **Bare:** `Variant` or `Variant(field-patterns)` — the typer disambiguates from the scrutinee's type.
3. **Self-qualified:** `Self.Variant(...)` — used inside `satisfies` blocks where `Self` refers to the satisfying type.

```fixed
match d:
    Direction.North => "N"        // qualified
    East => "E"                     // bare; typer infers Direction.East from scrutinee
    Self.Just(v) => v               // (inside Maybe satisfies Optional, Self = Maybe)
    _ => "?"
```

**Rule M3.4.a (Variant resolution):** A bare `Variant` pattern resolves against the scrutinee's static type. If the scrutinee's type has a variant named `Variant`, the pattern matches it; otherwise the pattern is an error. If the bare name shadows a binder in scope, the pattern is treated as the binder iff the scrutinee's type has no such variant. This is the "binder-vs-variant" rule and is purely syntactic disambiguation by the typer.

**Rule M3.4.b (Field-pattern arity):** A variant pattern's parenthesised field patterns must match the variant's field count exactly. Trailing-field elision is **not** supported in v0.4.2 — `List.Cons(h, t)` requires both, and `List.Cons(h)` is a compile error. (The struct-destructure pattern §3.6 is the form for selective field binding by name.) **Unit variants (zero fields) are matched by name only — `List.Nil`, never `List.Nil()`.** Writing `List.Nil()` (empty parens) is a compile error: the trailing `()` is interpreted as a zero-arity argument list, which then fails arity-matching against a zero-field variant declaration. The same rule applies in expression position — the unit-variant value is `List.Nil`, not `List.Nil()`.

**Rule M3.4.d (A pattern is structural).** A pattern compares a value's structure, variant by variant and field by field; it never calls `eq` (owner's decision of 2026-11-27, "Equality", item 6). A constructor pattern with a literal field against a data type whose `Eq` a satisfaction declares is `` warning[W063]: a pattern of Ratio with a literal field compares its structure, not its declared `==` ``; a field holds a literal where one is in it at any depth (`Outer.O(Inner.I(1))` for a declared `Outer`) *(author's reading)*, and each alternative of an or-pattern is a pattern of its own: `Ratio.Ratio(1, 2)` does not match `Ratio.Ratio(2, 4)`, which is `==` to it. The warning is given in a `match` case, the pattern at any depth (`Maybe.Just(Ratio { num: 1, den: _ })`), and not for the prelude's `Ordered`, whose `==` is identity on its values (`spec/stdlib.md` Rule S4.9.g).

**Rule M3.4.c (Match on capability-bounded values is forbidden):** If the scrutinee's static type is a capability bound (`is Optional of A`, `C is Sequencing`, etc.) rather than a `data` type, `match` is a compile error. The user must call `value.fold(...)` explicitly. Capabilities are abstract — they do not expose variants — so pattern matching against variant names cannot type-check against an arbitrary satisfying type. See §8 for the precise relationship between `match` and `fold`.

### 3.5 Tuple patterns

`TuplePattern` matches a tuple of the same arity, element-wise:

```fixed
let (a, b) = pair                                 // 2-tuple binding
match pair:
    (0, _) => "starts with 0"
    (_, last) => last
```

**Rule M3.5 (Tuple arity):** the tuple pattern's arity must match the scrutinee's tuple arity. A tuple has exactly two elements (`spec/type_system.md` Rule 5.12): a tuple pattern of three or more elements is `error[T031]`. Parentheses around one pattern without a comma group it: `(p)` is `p`, and `()` is the unit pattern.

A one-element tuple pattern `(p,)` is `T031` too, and the grammar keeps the form so that the message can be given (owner's decision of 2026-11-24, `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 11).

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 34.

### 3.6 Struct-destructure patterns

`StructDestructurePattern` destructures a value of a single-variant `data` type by field name:

```fixed
let Tuple { first: x, second: y } = p
let Config { host, port, debug: d } = cfg     // shorthand: `host` ≡ `host: host`
```

**Rule M3.6.a (Coverage):** every field of the data type's single variant must appear in the pattern, **or** the pattern must end with `..` to ignore unmentioned fields. The `..` may appear alone (`Foo { .. }` matches without binding any field) or after named patterns (`Foo { x, y, .. }` binds `x` and `y`, ignores the rest). Per the grammar `StructFieldList`, `..` always appears last. (v0.4.3.)

**Rule M3.6.b (Type restriction):** struct-destructure patterns apply only to single-variant `data` types (declared either as `data T(field1, field2, ...)` or as `data T:` followed by a single-variant body with the same name as the type). Multi-variant data types require variant patterns (§3.4).

**Rule M3.6.c (Each field once):** a struct-destructure pattern names each field at most once. A field named again (`One { a: x, a: _, t: _ }`) is `error[E099]: field a is named twice in a pattern of One` at its second pattern, wherever the pattern is bound: a `match` case, a `let`, a handler clause or a do-bind (owner's decision E18, option A, 2026-12-08). Before, such a pattern was accepted, and the backend tested and bound the first occurrence only. A field named three times is one `E099`; a name that is no field is `T001` at each occurrence.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 40.

### 3.7 Pattern types

Every pattern has a **pattern type** equal to the scrutinee position's type. The typer threads pattern type through subpatterns:

- For a tuple pattern `(p1, p2, ..., pn)` against scrutinee type `(T1, T2, ..., Tn)`: each `pi` has pattern type `Ti`.
- For a variant pattern `Type.Variant(p1, ..., pk)` against scrutinee type `Type` (or `Type of Args`): each `pi` has pattern type `Type`'s i-th field type after type-argument substitution.
- For a struct destructure `Type { field1: p1, ... }`: each `pi` has pattern type matching the named field's declared type.

## 4. Pattern type rules

**Rule M4.1 (Pattern bindings carry quantity).** Every binder introduced by a pattern receives a quantity per `spec/quantities.md` Rule Q5.8 — its quantity is the sum of its usages in the case body (or, for `let`-bindings, the rest of the enclosing block).

**Rule M4.2 (Refutability).** A pattern is **refutable** if some value of the scrutinee type does not match it. A pattern is **irrefutable** if every value matches.

- Wildcard `_` — irrefutable.
- Binder — irrefutable (the binder binds whatever value is matched).
- Literal pattern — refutable.
- Variant pattern — refutable iff the type has more than one variant or one of its field patterns is refutable.
- Tuple pattern — irrefutable iff every element pattern is irrefutable.
- Struct-destructure pattern (single-variant data, every field named or `..`) — irrefutable iff every field pattern is irrefutable.

**Rule M4.3 (Irrefutability obligation in `let`).** A `let Pat = Expr` binding requires `Pat` to be irrefutable. Refutable patterns in `let` are a compile error: `error[E090]: refutable pattern in let binding`, which names a value the pattern does not match, found as for a `match` of one case (Rule M6.1; on a value typed only by bounds, the data type its variant patterns name). To handle refutable bindings, use `match`.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 40.

## 5. Match expressions

### 5.1 Form (recap)

```fixed
match SCRUTINEE:
    Pattern_1 => Body_1
    Pattern_2 => Body_2
    ...
    Pattern_n => Body_n
```

Per `spec/syntax_grammar.ebnf` §13, cases are NEWLINE-separated (no commas), and each case's `=>` may introduce a multi-line indented `BlockTail` body.

### 5.2 Scrutinee typing (Rule M5.2)

The scrutinee `SCRUTINEE` is type-checked under no expected type (synthesis mode). Its type must be a concrete `data` type (or a primitive type whose values can be enumerated as literal patterns: `bool`, finite-domain integers in special cases). Capability-bounded scrutinees are an error per Rule M3.4.c.

### 5.3 Case-body type unification (Rule M5.3)

Every case body must produce a value of the same type (or unifiable types). The match expression's type is the join of the case bodies' types. The match expression's effect row is the union of:

- Each case body's effect row.
- The scrutinee's effect row.

Cases whose bodies have type `!` (the never type, e.g., `Fail.fail(...)` or `unreachable`) do not contribute to the result type — they are valid in any expression position per type_system.md §5.6.

### 5.4 Case scoping (Rule M5.4)

A pattern's binders are in scope only within that case's body. Each case has its own binding scope; binders do not leak between cases or to the surrounding context.

```fixed
match x:
    Maybe.Just(v) => v + 1     // v in scope here
    Maybe.Nothing => v          // ERROR: v not in scope (different case)
```

### 5.5 Or-patterns (Rule M5.5)

A match case's pattern position is an `OrPattern`: one or more `Pattern` alternatives separated by `|`. The case fires when the scrutinee matches **any** alternative.

```fixed
match pair:
    (0, 1) | (1, 0) => "swap pair"
    (a, b) => a + b

match status:
    "ok" | "OK" | "Ok" => true
    _ => false
```

**Rule M5.5.a (Binder agreement).** Every alternative in an or-pattern must bind exactly the same set of names at exactly the same types. Otherwise: `error[E095]: or-pattern alternatives bind different names` (the compiler names them: `…: t`); a name bound at two types is `T002` *(as built)*. Bodies may reference any of the common binders. Without a guard, the case runs as one case per alternative, in order, each with the body; with one, as §5.7 says.

```fixed
// VALID — both bind `r: f64`:
match shape:
    Shape.Circle(_, r) | Shape.Sphere(r) => r * r

// ERROR — `Just` binds `x`, `Nothing` binds nothing:
match opt:
    Maybe.Just(x) | Maybe.Nothing => x       // E095: x not bound by all alternatives
```

**Rule M5.5.b (Quantity composition).** Each binder's quantity in an or-pattern is the **join** (`⊔`, per `spec/quantities.md` §3.3) over the binder's quantities in each alternative. Since alternatives are mutually exclusive (only one matches per evaluation), the join is the correct combinator — same rule as for `if`/`match` branches (Q5.9). The guard and the body are counted once per alternative, under that alternative's binders: a binder's quantity in its alternative is its uses there, and what the case uses of an enclosing binder is the join over the alternatives. A guarded alternative also carries what the cases after it use, which its false guard falls through to (Rule Q5.9.a); an unguarded alternative does not, since a hit runs its body alone. With Rule M5.5.a every alternative binds the same names, so each binder of a name has the same quantity and the first alternative stands for the others; no program that compiles sees a difference. The rule is stated per alternative so that it stays right if a name were bound in some alternatives only and referred to an enclosing binding in the others. An unused name is reported (`W021`) once, at its first alternative.

**Rule M5.5.c (Arity).** Or-patterns are not patterns (they cannot appear in `let`, struct-destructure field positions, or handler clauses). They appear only at the top level of a `MatchCase` per the grammar.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 40.

### 5.6 Guards (Rule M5.6)

A match case may carry an optional **guard** — an `if`-suffixed boolean expression that the case requires to be true after the pattern matches:

```fixed
match value:
    n if n > 0 => "positive"
    0 => "zero"
    n if n < 0 => "negative"
```

**Rule M5.6.a (Type).** A guard's expression has type `bool`. Any other type is `error[T002]: expected bool, got T` at the guard's expression, as for any other condition (`E094` is retired).

**Rule M5.6.b (Scoping).** A guard sees the binders introduced by its case's pattern (and outer-scope bindings); it does not see binders from other cases. The guard is evaluated **after** the pattern matches and **before** the case body runs.

**Rule M5.6.c (Fall-through).** If the pattern matches but the guard evaluates `false`, control falls through to the next case — the same scrutinee is tried against subsequent patterns.

**Rule M5.6.d (Effects in guards).** Guards may perform effects, contributing them to the match expression's effect row (per Rule M5.3). However, guards run during pattern dispatch, before the case body — implementations should keep guards inexpensive. There is no compiler restriction on guard effects in v0.4.3, but stylistic guidance is to use guards for pure boolean conditions.

**Rule M5.6.e (Exhaustiveness interaction).** A guarded case does **not** fully cover its pattern for exhaustiveness purposes — some values matching the pattern might fail the guard. The exhaustiveness check (§6) treats guarded cases conservatively: a guarded case contributes nothing to the covered space; the residual uncovered space must be covered by subsequent cases (typically a wildcard or unguarded fallback).

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 40.

### 5.7 Or-pattern + guard composition

When a match case has both an or-pattern and a guard, the guard sees the common binders of the or-pattern's alternatives and is evaluated once for whichever alternative matched:

```fixed
match pair:
    (a, 0) | (0, a) if a > 0 => a       // a is the common binder; guard fires after either alt matches
    (a, b) => a + b
```

The alternatives are tried in order, and the first that matches binds the names the guard and the body see. If the guard is then `false`, the match goes on with the next case (Rule M5.6.c); the case's later alternatives are not tried, so the guard runs at most once per case. On `(0, 5)` in `(a, _) | (_, a) if a > 0 => a`, `a` is `0` and the case does not fire.

### 5.8 Cases match in declaration order (informational)

Cases are matched **in declaration order**. The first case whose pattern matches the scrutinee — and whose guard, if any, is true — fires; subsequent cases are not tried for this match. This means an earlier wildcard case can shadow later specific cases (which then become unreachable per §7).

## 6. Exhaustiveness checking

**Rule M6.1 (Exhaustiveness).** A match expression's set of case patterns must cover every possible value of the scrutinee type. A match that is not exhaustive is a compile error: `error[E091]: non-exhaustive match: missing case <value>`, naming one counterexample value (a value of the scrutinee type not matched by any case, written as a pattern: `L.C(_, _)`, `(false, L.D(_))`, `_` for a number's other values), with the suggestion of Rule M6.4.c.

The typer uses a standard *pattern-matrix algorithm* (Maranget 2008): the residual *uncovered space* after each case is the complement of the case's pattern within the previous uncovered space; if the final uncovered space is non-empty, the match is non-exhaustive and the algorithm constructs a witness.

A scrutinee typed only by capability bounds (`is Result of (ParseError, A)`, a call's anonymous result, or a function's parameter typed by the bound) has the variants of the data type its variant patterns name (`spec/stdlib.md` Rule S4.9.d): at the arguments the bounds give it: `match i8.parse(s): Parsed.Ok(v) => v` is non-exhaustive, with the witness `Parsed.Err(_)`, and so is `Parsed.Ok(0) => … Parsed.Err(_) => …`, with the witness `Parsed.Ok(_)` (coordinator's queue, item 19). The same holds below the top, at every place of the patterns: a tuple's element (`match (i8.parse(s), 1): (Parsed.Ok(v), _) => v` is non-exhaustive, with the witness `(Parsed.Err(_), _)`) and a field typed by bounds (`Box.Box(Parsed.Ok(v)) => v` on `data Box: Box(r: is Result of (ParseError, i8))`, with the witness `Box.Box(Parsed.Err(_))`); an or-pattern counts its alternatives. One data type represents such a value, so the variant patterns at one place of a `match`'s patterns that meet a value typed only by bounds name one data type: `Parsed.Ok(v)` and `Res.Bad(_)` there is `error[E097]: variant patterns of `Parsed` and `Res` on one value typed by bounds` *(author's choice of the code)*; two places may name two types (coordinator's queue, item 24).

### 6.1 Type-specific exhaustiveness

| Scrutinee type | Exhaustiveness check |
|---|---|
| `bool` | `true` and `false` both covered, or a wildcard case. |
| `()` | A single case matching `()` or a wildcard. |
| `data T` (single-variant) | The variant's fields' patterns are jointly exhaustive at their types. |
| `data T` (multi-variant) | Every variant has a case (or the variant's pattern is implied by a wildcard / binder). For each variant, its field patterns are jointly exhaustive. |
| Tuple `(T1, ..., Tn)` | Element-wise: each position's patterns across cases are jointly exhaustive at `Ti`. |
| Integer / float / string / char | A wildcard or binder case is required (the value space is too large for literal coverage). |

State of the implementation: `docs/plans/implementation-plan.md`, Phase 3, exhaustiveness checker row; Phase 4.2, item 18 (codes not emitted).

### 6.2 Exhaustiveness with refinement caps

**Rule M6.2 (Refinement-aided exhaustiveness, required).** The typer **must** apply in-scope refinement caps to compute the *reachable value-domain* of the scrutinee. Patterns are matched against this domain rather than the unrefined type. Exhaustiveness is satisfied iff the union of case patterns covers the reachable domain.

When a refinement cap (per type_system.md §6.4 Marker class — e.g., `between(1, 3)`, `multipleOf(2)`, `between(0, 10) + multipleOf(2)`) restricts the scrutinee's domain to a finite set, exhaustiveness checks against that narrowed set. Literal patterns covering the narrowed set certify exhaustiveness without a wildcard:

```fixed
fn name(d: u8 is between(1, 3)) -> String =
    match d:
        1 => "one"
        2 => "two"
        3 => "three"
    // exhaustive — refinement cap proves d ∈ {1, 2, 3}; no wildcard needed
```

For open-ended refinements (e.g., `n is positive()` allowing infinitely many positive values), the reachable domain is still infinite — a wildcard or binder case is still required for exhaustive coverage. The benefit shows up in **redundancy** checks: a case matching `0` (per Rule M7.1) is redundant when the refinement excludes `0`, and the typer is required to detect that.

The check is required (not optional): an implementation that ignores refinement-cap evidence and demands wildcards even when the reachable domain is fully covered by literals is non-conformant.

### 6.3 Counterexamples

The error message for a non-exhaustive match must include at least one **uncovered value** — a concrete value of the scrutinee type that is not matched by any case. Per `docs/plans/implementation-plan.md` "Agent-Friendly CLI and Compiler Output", error messages include copy-pasteable suggestions; a non-exhaustive-match error suggests adding the missing case verbatim.

### 6.4 Coverage as a unified obligation (Rule M6.4) — resolves X3

The exhaustiveness obligation specified in §6.1–6.3 is one instance of a more general **constructor-coverage obligation**: every case or clause list whose dispatch is by constructor name must cover every constructor of the discriminator. The two instances in Fixed v0.4.5 are:

1. **`match` cases** (this section) — the discriminator is a `data` type; the constructors are its variants; the algorithm is the pattern-matrix / Maranget machinery of §6.1–6.3.
2. **Handler clauses** (`spec/effects.md` §5.3) — the discriminator is the set of effects handled by a `handle` block; the "constructors" are the operation names of those effects (plus an optional `return(...)` case for normal completion); coverage requires that every operation of every handled effect appear as a case.

Both are checked by the same algorithm at the implementation level — the constructor-set matrix is identical in shape; the only difference is the discriminator's source (a data declaration vs an effect declaration). Implementations are required to maintain a single coverage pass that consumes either kind of input.

**Rule M6.4.a (Coverage shape).** Given a discriminator `D` with constructor set `K(D) = {k_1, ..., k_n}` and a case or clause list `A = [a_1, ..., a_m]` where each entry dispatches on a constructor name, define `cover(A) = ⋃_i constructors_matched(a_i)`. The list is **covering** iff `K(D) ⊆ cover(A)`. Wildcards in `match` and `return(...)` in handlers contribute the residual constructor set.

**Rule M6.4.b (Refinement-aided coverage).** Refinement caps (§6.2 Rule M6.2) narrow the data discriminator's reachable variant set; the same narrowing applies in handler-clause coverage when the SUBJECT's type is refined (rare in practice; effect rows do not carry refinement caps in v0.4.5). The conformance requirement is the union of M6.2 + M6.4.

**Rule M6.4.c (Error reporting parity).** A non-exhaustive match emits `error[E091]`; a handler block missing one or more operation clauses emits `error[E093]`. Both errors must include a copy-pasteable suggestion adding the missing case(s) or clause(s), per `docs/plans/implementation-plan.md` "Agent-Friendly CLI and Compiler Output". As built, the suggestion (the diagnostic's hint) is one line per case or clause, its body `...`, which is not an expression: the pasted line does not parse (`error[P007]: expected an expression: write the body in place of `...``, one for each such line; `...` is scanned as one token that no production accepts) until its body is written, so a case that was pasted and forgotten cannot compile (owner's decision of 2026-12-16, "55-1: A"):

- `E091`: one case per constructor of the scrutinee's type that no case names, its fields `_` (`L.C(_, _) => ...`, `L.D(_) => ...`), where no case is `_` or a binder; else the counterexample itself, which is the one value the check names below the top (`(false, L.C(_, _)) => ...`), a number's other values as `_`. Pasted and given a body, the error moves to the next missing value, if any. A case with a guard does not count, so its constructor is suggested again.
- `E093`: one clause head per missing operation, its parameters named as the operation's declaration names them (`Log.flush() => ...`, `Log.log(msg, level) => ...`); a parameter the written body does not use is `W021`.

```text
m.fixed:13:5: error[E091]: non-exhaustive match: missing case L.C(_, _)
  hint: L.C(_, _) => ...
        L.D(_) => ...
m.fixed:26:5: error[E093]: handler does not cover operations Log.flush
  hint: Log.flush() => ...
```

## 7. Redundancy / reachability

**Rule M7.1 (Reachability).** Each case should be **reachable**: at least one value of the scrutinee type matches the case's pattern and is not matched by an earlier case that covers unconditionally. An earlier case covers unconditionally when it has no guard or when its guard is provably always true; an earlier case with a guard that can fail (Rule M5.6.c) leaves the values matching its pattern available to later cases, so a preceding guarded wildcard does not subsume a later case. An unreachable case is dead code, not an unsound program, so it is a warning and the build goes on (owner's decision of 2026-11-25; the same severity as an unreachable handler clause, `spec/effects.md` §5.3): `warning[W092]: unreachable match case`. The warning names the case's pattern and points to the earlier case(s) whose patterns cover it, jointly where no one case covers it alone.

A case `K` is unreachable iff its own pattern has an empty intersection with the space left uncovered by the earlier unconditional cases, tested by the pattern-matrix usefulness algorithm of §6 (Maranget 2008). It is not enough that the whole remaining space before `K` is empty: in a `match` on `bool` with `true => …`, `true => …`, `false => …`, `false` is still uncovered before the second `true`, yet that second case is unreachable because its pattern `true` is already covered, and `false` is reachable. An or-pattern case is unreachable only when every alternative is dead; duplicate literals and nested patterns are tested by the same matrix, and a wildcard or binder covers the values below it. Implementation re-uses the matrix machinery from §6.

```fixed
match x:
    Maybe.Just(v) => v + 1
    _ => 0                        // wildcard
    Maybe.Nothing => -1           // warning[W092]: unreachable, _ above subsumes Nothing

match b:
    true => 1
    true => 2                     // warning[W092]: unreachable, true above subsumes true
    false => 3
```

## 8. `match` and `fold` — the relationship (Rule M8)

Both `match` and the auto-derived `fold` of type_system.md §7.4.a destructure a `data` value, but they have **different semantics**. The distinction matters for recursive data.

### 8.1 Match semantics

A match case receives the **raw fields** of the matched variant. For recursive types, recursive subtrees are *not* pre-folded: the case receives them as values of the data type. A case that needs a result for a subtree folds it, as below, or calls the function on it, which is structural recursion (`spec/type_system.md` Rule 7.4.h):

```fixed
fn count(t: Tree of A) -> u64 with Overflow =
    match t:
        Tree.Empty => 0
        Tree.Leaf(_) => 1
        Tree.Branch(l, _, r) =>                            // l, r are raw subtrees
            let size = (s: Tree of A) -> s.fold(() -> 0, (_) -> 1, (lc, _, rc) -> 1 + lc + rc)
            1 + size(l) + size(r)
```

### 8.2 Fold semantics (recap from type_system.md §7.4.a)

A fold callback for a recursive variant receives **pre-folded** results for `Self`-typed fields and raw values for non-`Self` fields. The fold is the structural catamorphism:

```fixed
fn count(t: Tree of A) -> u64 with Overflow =
    t.fold(
        () -> 0,                                              // Empty
        (_) -> 1,                                             // Leaf
        (lCount, _, rCount) -> 1 + lCount + rCount,       // Branch (subtrees pre-folded)
    )
```

### 8.3 Equivalence on non-recursive data (Rule M8.3)

When the data type has **no recursive variants** (no field of type `Self`), `match` and `fold` are operationally equivalent — pre-folding and raw-field access coincide because there is nothing to pre-fold.

```fixed
data Direction:
    North
    South
    East
    West

// Equivalent:
match d:                         d.fold(
    Direction.North => "N"           () -> "N",
    Direction.South => "S"           () -> "S",
    Direction.East  => "E"           () -> "E",
    Direction.West  => "W"           () -> "W",
                                 )
```

For non-recursive data, the compiler is free to compile `match` via the auto-derived `fold` or via a direct decision-tree dispatch — both produce the same observable behavior.

### 8.4 Compilation strategy (informative)

The compiler's `MatchDesugar` pass (per `docs/plans/implementation-plan.md` Phase 4) compiles `match` via Maranget's decision-tree algorithm. For non-recursive `data`, this strategy is equivalent to a fold-based switch and the implementation may choose either lowering. For recursive data, the decision-tree compilation preserves raw subtree access (per §8.1) — `match` is **not** desugared to `fold` in that case. As built, the tree takes each cell apart once on each path, loading with a field the other fields of its cell that a case still tests or binds, decides each nested variant by one switch on the field, and binds a field where its test succeeds; a guard runs with what it reads borrowed, and when it is false the cases after it go on with every cell whole (`spec/memory_management.md` Rules PR5.4.a, PR6.1.a). A path that no case covers is unreachable, which the exhaustiveness check guarantees. A tree emits a body once per path that reaches it, so a `match` whose tree would have more than 64 leaves is lowered case by case instead, each case tested as a whole, with the same behaviour. (The implementation plan's "match → fold" terminology is shorthand for this lowering; it does not imply catamorphic pre-folding.)

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4, match desugarer row.

Dispatch reads the variant from the value's representation. A cell's tag is unique in the link unit, so a `match` on a cell subtracts the type's base, a link-time constant, before it switches (`spec/compilation_model.md` Rule CM8.8, `spec/memory_management.md` Rule PR3.1). An immediate has no cell: its tag is the low byte of the slot, and a single-variant type has no tag (`spec/compilation_model.md` Rule CM3.5). In generic code, where an instance of a parameterised type may be an immediate or a cell depending on its argument witnesses, the `match` reads the variant through the type's accessor `T.variant(x, witnesses)` (`spec/compilation_model.md` Rule CM3.7): the low byte of the slot if the instance's witness is an immediate's, else the cell's tag. Where the instance is a flat value (Rule CM3.9 there) the variant is in the tag, or in a pattern that the type leaves unused; code that knows the type tests that word, and generic code asks the runtime (`fx_data_tag`).

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, items 6 and 8.

## 9. Pattern bindings in `let`

`let Pat = Expr` introduces the binders of `Pat` into the rest of the enclosing block.

**Rule M9.1.** `Pat` must be irrefutable per Rule M4.3, else `E090`. Common irrefutable patterns:

- Binder: `let x = expr`
- Tuple: `let (a, b) = pair`
- Struct destructure: `let Tuple { first: key, second: value } = pair`

For refutable patterns, use `match`:

```fixed
// REFUTABLE — use match:
match opt:
    Maybe.Just(v) => useV(v)
    Maybe.Nothing => default

// IRREFUTABLE — let is fine:
let (key, value) = pair
let Tuple { first: key, second: value } = pair
```

**Rule M9.2.** A `let Pat = Expr` binding's quantities are inferred per Rule Q5.8 in `spec/quantities.md`: each binder's quantity is the sum of its usages in the rest of the block.

## 10. Pattern bindings in handler clauses

Per `spec/effects.md` §6, handler clauses have their own pattern syntax distinct from match cases but sharing the binder rules:

```ebnf
HandlerClause
    = UPPER_IDENT "." LOWER_IDENT "(" PatternList? ")" "=>" BlockTail
    | "return" "(" Pattern ")" "=>" BlockTail
```

The `(p1, p2, ...)` parameter list of an effect-operation clause uses the same pattern algebra as match cases, but with two restrictions:

- Each `pi` is matched against the operation's i-th declared parameter type (synthesised from the effect declaration).
- The patterns must be **irrefutable** — handler clauses intercept *every* call to the operation, so refutable patterns make no semantic sense. (`Eff.op(0)` as a handler clause matching only when the arg is `0` is not supported in v0.4.2 — see OQ-M2.)

The `return(Pat) => ...` clause's `Pat` is similarly irrefutable, matching the SUBJECT's normal-completion value.

**Rule M10.1.** A refutable pattern in an operation clause is `error[E090]: refutable pattern in a handler clause`, in a `return` clause ``error[E090]: refutable pattern in a `return` clause``, and in a do-bind `pat <- m` (the pattern matched against `m`'s element type) `error[E090]: refutable pattern in a bind`; each names a value the pattern does not match and is found as in Rule M4.3. As built, `do` is `B005` in the backend, so only the check runs for a do-bind; the parser takes a pattern there where `DoBindStmt` names a `LOWER_IDENT`.

## 11. Open questions

**Resolved in v0.2:**

- **OQ-M1 — Field elision via `..`.** Resolved → §3.6 Rule M3.6.a. Struct-destructure patterns may end with `..` to ignore unmentioned fields.
- **OQ-M3 — Or-patterns.** Resolved → §5.5. `Pat1 | Pat2 => body` with binder-agreement (M5.5.a) and quantity-by-join (M5.5.b).
- **OQ-M4 — Guards.** Resolved → §5.6. `Pat if cond => body` with bool-typed guard (M5.6.a), case-scoped binders (M5.6.b), fall-through on false (M5.6.c), exhaustiveness-conservative treatment (M5.6.e).

**Closed (decided not to add):**

- **OQ-M2 — Refutable handler clause parameters.** Decision: handler clause parameters remain irrefutable. Handlers intercept *every* call to the operation; refutable clause parameters would silently leave some calls unhandled (or require a fall-through that complicates the dispatch model). Closed in v0.2 — handler clauses continue to use only irrefutable patterns per §10.
- **OQ-M5 — View patterns / smart constructors.** Decision: not added. View patterns interact non-trivially with exhaustiveness checking — the compiler cannot reason about arbitrary user code, so guarded cases (§5.6) cover the same use cases without breaking exhaustiveness analysis. Use guards instead. Closed in v0.2.
- **OQ-M6 — Range patterns for literals.** Decision: not added. Guards (§5.6) provide range-matching cleanly: `n if n >= 1 && n <= 10 => "low"`. The cost of dedicated range syntax is not justified when guards cover the use case with no special parser support. Closed in v0.2.

**Resolved by reference (cross-document):**

- GADT-style per-variant type narrowing — deferred per `spec/type_system.md` §7.6.

## 12. Cross-references

| Document | Relationship |
|---|---|
| [`spec/syntax_grammar.ebnf`](syntax_grammar.ebnf) | All pattern syntax (Pattern, MatchCase, HandlerClause) |
| [`spec/type_system.md`](type_system.md) | Rule 4.1 (typevars), §5.7 (numeric literal polymorphism in literal patterns), §7.4.a (auto-derived fold), §7.6 (GADT deferred) |
| [`spec/quantities.md`](quantities.md) | Rule Q5.8 (pattern binder quantities), Rule Q5.9 (branching uses `⊔`) |
| [`spec/effects.md`](effects.md) | §6, §10 — handler clause pattern algebra |
| [`spec/properties.md`](properties.md) | Match cases inside `prop` bodies are checked at quantity 0 — same rules apply |
| [`spec/memory_management.md`](memory_management.md) | Match-bound values' RC and reuse: an exclusively owned scrutinee gives exclusively owned field binders and, if it is a cell, an unconditionally reusable cell (an immediate has no cell, Rule PR6.3); a shared scrutinee gives shared binders (`spec/quantities.md` Rule Q4.1.b) |
| [`docs/references/scala3-compiler-reference.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/references/scala3-compiler-reference.md) | The dotc PatternMatcher transform (`transform/PatternMatcher.scala`) — Maranget's algorithm; reference implementation |
| [`docs/plans/implementation-plan.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md) | Phase 3 deliverable: `typer/Exhaustiveness.scala`; Phase 4: `transform/MatchDesugar.scala`. The state of both is in the plan's tables |
