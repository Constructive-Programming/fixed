# P10 — Types indexed by values: shapes, then selection by an index

**Status:** Proposed, 2026-12-23. Nothing here is built, and stage 0 is not started. §13 lists what is decided and what is open.
**Decided by the owner (2026-12-23):** Fixed takes this direction, since a prop is already a statement in the code with a status; shapes come before integers that carry their range; computed types are part of this document, as a step of representation selection (§9); a signature binds an index by its first use, with a warning for a name used once (§4); `_` means "some size" (§7); a satisfaction of an indexed capability may come from any package, and a contradiction is a compile error (§9.3).
**Decided by the owner (2026-12-31):** a capability takes value parameters, `cap Row(s: Schema)` with types that satisfy it, in stage 5 and not before (§9).
**Affects (when adopted):** `spec/type_system.md` (§4.1, §5.9, §6.5, Rules 6.3.1, 6.3.3, 7.3.a to 7.3.c, OQ-T3), `spec/properties.md` (Rules P3.2, P7.2), `spec/effects.md` (Rule E3.6.e), `spec/quantities.md` (Rule Q5.3), `spec/compilation_model.md` (Rules CM4.4, CM5.1, CM6.5, CM8.1, CM8.4), `spec/syntax_grammar.ebnf` (§10). It closes OQ-P7.5 of `docs/decisions/P7-stratified-verification.md`.

## Summary

A data type may already have a value parameter: `data Vec of (A, n: u64)`. This document makes such an **index** useful:

- A signature binds an index by naming it. `dot(a: Vec of (f64, n), b: Vec of (f64, n))` says that both have one size.
- Two types with different index terms are equal where the prover shows the terms equal. The conditions of the program and the props in scope take part. The typer evaluates nothing.
- `Vec of (f64, _)` is a `Vec` of some size, for a size known only when the program runs.
- An index is erased. No value stores it.
- A capability may have an index too: `is Row(s)`. There the index decides which types are right, and the score of representation selection decides which of those is fastest. This is what other languages call a computed type.

Refinements stay. An index says what a value's shape **is**; a refinement says how a value **relates** to it: `i: u64 is below(n)`.

## 1. Problem

`bench/imaging/walnut_fdk.fixed` needs twelve refinement capabilities to say which volumes fit together:

```fixed
fn weighted(p: Volume, geometry: Volume is vectors() + places(p)) -> Volume is like(p)
fn backProjected(q: Volume, m: Volume is matricesOf(q), n: u64, cell: f64) -> Volume
fn bilinear(v: Volume, x: u64 is beforeColumn(v), y: u64 is beforeRow(v), z: u64 is plane(v), fx: f64, fy: f64) -> f64
```

Each repeats, for one relation, that a side equals a side. They reach only as far as refinements reach: a parameter, a parameter of a function type, and a result. A field, a type argument, a value read straight from a call and a `pub fn` have none.

With indexes the same signatures need one refinement, `below`:

```fixed
fn weighted(p: Volume of (w, h, d), geometry: Volume of (3, 4, d)) -> Volume of (w, h, d)
fn backProjected(q: Volume of (w, h, d), m: Volume of (4, 3, d), n: u64, cell: f64) -> Volume of (n, n, n)
fn bilinear(v: Volume of (w, h, d), x: u64 is below(w - 1), y: u64 is below(h - 1), z: u64 is below(d), fx: f64, fy: f64) -> f64
```

**What it will not give.** The loops of `walnut_fdk` have almost no checks left, so this will hardly make it faster. The gain is shorter signatures, and facts that hold in more places.

## 2. Where Fixed stands

Each line was tried on `8ba8d04c`, with `data Vec of (A, n: u64)`, one field `cells: Array of A` and the invariant `Self.cells.size() == n`.

| Program | Result | Verdict |
|---|---|---|
| a `Vec of (f64, 3)` where a `Vec of (f64, 4)` is expected | `T002` | right |
| `Vec.Vec(c)` where a `Vec of (f64, 3)` is expected, ascribed or not | `T002`: expected `Vec of (f64, 3)`, got `Vec of f64` | **defect**, against Rule 7.3.c: no value of such a type can be built. Fixed on 2026-12-30 |
| `fn f(v: Vec of (f64, zzz))`, and even `fn f(x: zzz)` | accepted | **defect**: an unknown lower-case name is taken for a primitive type |
| `v.n` in a body | `T001` | **not built**; Rule 7.3.b has `b.lo`. Built on 2026-12-30 where the type has the value |
| the invariant `full` | open, "`n` is outside the fragment", with no diagnostic | **not built**; built on 2026-12-30 |
| the same with a default, `n: u64 = 3`, and `Vec.Vec(c)` of any array | accepted | the invariant is open, so it is no premise and nothing false follows; but the type says 3. `E111` since 2026-12-30 |
| `keep(n: u64, v: Vec of (f64, n))` called as `keep(5, v)` | `T002`, "expected `Vec of (f64, n)`" | the call does not put 5 for `n` |
| `dot(a: Vec of (f64, n), b: Vec of (f64, n))` | declared, but no call passes | `n` is the unknown name of the third line |
| `v.cells.at(2)` on a `Vec of (f64, 3)` | keeps its check | the 3 does not reach the prover. It does since 2026-12-30, and the check is gone |
| `Vec of (f64, 1 + 2)`, `Vec of (f64, _)` | syntax error | not in the grammar |

So the declaration and the comparison of two literals exist, and nothing between them.

Types that follow a value were tried as well, for §9:

| Program | Result | Verdict |
|---|---|---|
| a format built from data types, `AnInt.AnInt("n = ", End.End).render(Arg.Arg(3, Nil.Nil))`, with `AnInt satisfies Format of (Arg of (u64, B))` | prints `n = 3`; a `String` for the 3 is `T002` | works: a type is checked against a computed one, where the index is itself a type |
| a recursive function that matches on a `Schema` made from the input, and nests one `Next` per column around a value of type `A is Row` | runs; the length of the input decides the type | works: the witness is a hidden parameter |
| `u64 satisfies Cell(Col.IntCol)`, for `cap Cell(c: Col)` | `T005`, "refinement argument must be a literal or a parameter" | **not built**: a value as the index of a capability |
| a call of `fn cell(c: C is Cell of (C, A), a: A)`, a bound that names its own variable | the compiler ends with a `StackOverflowError` | **defect** |

## 3. Index parameters and index terms

An **index parameter** is a value parameter in the `of` clause of a `data` or a `cap`. The first stages admit the integer types only; stage 5 adds data types, for §9.

An **index term** is what stands for one:

| Term | Stage |
|---|---|
| a literal; an index name; an integer parameter of the signature; in a body, an integer `let` | 1 |
| `+`, `-`, `*` over index terms | 2 |
| the index of a value, `v.n`; a field of a value, `p.width`; `xs.size()` | 2 |
| a constructor applied to index terms, `Schema.Then(Col.IntCol, rest)`, for a parameter of a data type | 5 |

Values never change, so each of these stands for one number wherever it is written. No call of a program's own function is an index term, so nothing is evaluated and Rule 7.4.h (termination) is not touched.

**The arguments of a refinement are the same terms.** `below(w - 1)` and `below(xs.size())` come with stage 2. This is one definition for both, and takes the place of the list in Rule 6.3.3.

**Arithmetic in an index is algebra.** It has the meaning of the laws of `Integral` (P9 §1), on exact integers. It never runs, so it performs no `Overflow`. `w - 1` with `w == 0` is −1, and no `u64` is below it, which is what `below(w - 1)` should say.

**Range.** A body may take `0 <= n <= u64.max` as a premise of `n: u64`. So every term given for `n` must be shown to lie in that range. For a name, a literal or a measure it does so by its type; `Vec of (A, n - 1)` is an obligation.

## 4. Binding an index in a signature

A lower-case name in an `of` argument at the place of an index parameter means, in this order:

1. a parameter of the signature written before it, or in a result any parameter (Rule 6.3.3);
2. an index name that the signature has already bound;
3. otherwise a new index name, with the type the declaration gives the parameter.

Case 3 is Rule 4.1 for values: `n` is introduced as `A` is. A name that a later parameter takes again is `T004`.

**A misspelt name** would silently be a new index: `heigth` accepts every height. So an index name that a signature uses once is a warning, silenced by `_` or a name that starts with `_`. A type variable has no such warning; an index is worth one, since a name used once relates nothing.

**In the body** an index name may stand in types, refinements and props. It is erased (quantity 0). Reading it as a number, `fn len(v: Vec of (A, n)) -> u64 = n`, is `E070` at first (`spec/quantities.md` §6; the code is specified and not built): the program has `v.cells.size()`. Rule CM4.4 already describes a hidden argument for this; it is built when a program needs it (§10).

## 5. When two indexed types are equal

`Vec of (A, s)` and `Vec of (B, t)` are one type where `A` is `B` and `s == t` holds.

1. **The typer** compares everything but the index terms, as today. An index of a call that is not solved yet takes the first term it meets, in the order of the arguments. Every other pair of terms becomes an equation.
2. **An equation** whose sides are one sum of products is dropped at once; most are. `n + 1` and `1 + n` need no prover.
3. **The rest** are goals of the prover, with the premises of that place in the code: conditions, invariants, refinements, and the instances of the props in scope (Rule P7.2.c). They have a budget and a line in `props.lock` like any range goal.
4. **An equation that is not proved is an error**, never an assumption. A refuted one is `T002` with both types. An open one is a new code, `E113`: `these are not shown to be one size: w * h and h * w2`, with the premises that were known and a hint to state a prop or to test the sizes in an `if`.

**A call proves the premises of the function.** A body is checked under its premises, and it is accepted even where no value can meet them: `fn bad(i: u64 is below(0))` may do anything with `i`. Nothing goes wrong, but only because no call of it that can run compiles. So each premise that a body uses is proved once, at the place where control or a value comes in:

| Premise of the body | Proved |
|---|---|
| a refinement of a parameter, an equation of its indexes | by each call, at the terms the call puts for the index names |
| an invariant of an indexed type | by each constructor call |
| a condition | by the test at run time |
| a prop in scope | by its own status; one that is `assumed` is recorded with everything that rests on it |

A premise that a call leaves open is an error, as in step 4. There is no entrance without this rule. A function that is passed as a value has its premises in its function type, and a type without them does not fit. A `pub fn` has them in the interface of its package, and until they are there (stage 4) such a signature is refused (`E107`), never called unproved. Two contradictory premises deserve a warning, since the function is dead code; soundness does not need it.

`formal/Fixed/Indexed.lean` proves the rule for calls and for tests of two sizes on a small core, and assumes a prover that never proves what is false: a program that is accepted never reads out of bounds without a check, and `uncallable` in its examples is `bad` above.

Step 2 already decides every equation that holds by the laws of `+` and `*` alone:

```fixed
fn flat(m: Matrix of (w, h)) -> Vec of (f64, w * h)
fn turn(m: Matrix of (w, h)) -> Matrix of (h, w)
fn norm(m: Matrix of (w, h)) -> f64 = dot(flat(m), flat(turn(m)))   // w * h == h * w
```

Where two terms are equal only under a condition, a prop can say why, and the program does not name it:

```fixed
prop sameSide: forall (w: N is Integral, h: N, k: N) ->
    0 < w && w * h == w * k implies h == k
```

A program that knows two matrices to be `w` wide, not empty and of one number of cells may then use them as matrices of one shape. The condition may also be a test in the program:

```fixed
if a.cells.size() == b.cells.size(): dot(a, b) else: 0.0
```

The invariant `full` ties each size to its index, so the condition proves the equation. The language needs no cast and no proof object for this.

**The prover never changes what a program means.** Inference, overloads, the choice of a satisfaction and the index step of selection (§9) see only step 1. The verdict of an equation accepts or refuses the program. A budget that runs out can give an error, never a program with another result.

The prover does take part in the choice of a representation already: Rule 6.5.3 keeps out a candidate that a refinement constrains unless its props are `proved` or `assumed`. That is a choice among candidates that are all correct, so a verdict there changes speed and memory, not results. An equation between indexes is no such filter. One that is open is an error, and never removes a candidate.

**Solving an index from a sum.** `fn tail(v: Vec of (A, n + 1)) -> Vec of (A, n)` binds `n` nowhere by itself. A name that occurs with the coefficient 1 or −1 is solved from the sum (`n` is the argument's index less 1), and its range is an obligation (§3), so `tail` of an empty `Vec` is refused. Any other form is an error that asks for an argument that names the index.

## 6. Building a value and taking it apart

**A constructor** takes the index from the type expected of it (Rule 7.3.c). With `Vec.Vec(cells)` for a `Vec of (f64, n)`, the invariant `cells.size() == n` is the obligation, `E111` as for any invariant. The fact about the size of `Updating.tabulate(n, f)` that the prover has already proves the usual case.

Where nothing is expected the index is unknown, as a type argument is in Rule 5.9.a, and it is an error that asks for an ascription. The invariant itself would determine it here, `n` being `cells.size()`; taking it from there is left out until programs show the need (OQ-P10.3).

**A value of an indexed type** brings the invariants of its type as premises, with the index terms of that type. That is how `v.cells.at(2)` on a `Vec of (f64, 3)` loses its check. The premise comes with the type, so it holds wherever the type does: for a field, for an element of a `List of (Vec of (f64, 3))`, for `side(m).width`.

An invariant over an index that the prover does not prove at the constructor must be an error. Today it is only open, as §2 shows.

## 7. Sizes known only at run time

`_` as an index term means "some number, and the value knows which":

```fixed
fn readVolume(raw: Bytes) -> Volume of (_, _, _) with Overflow + OutOfBounds
data Scan:
    Scan(image: Volume of (_, _, _), step: f64)
```

- For a value `v` of such a type the index has a name, `v.n`. It is one term wherever it is written, since `v` does not change. So nothing new is needed to open or to pack such a value.
- A call gives a new unknown each time, named by its result. `let v = readVolume(raw)` makes `v.width` a size like any other, and two calls give two sizes with nothing known between them.
- `Volume of (3, 4, d)` passes where `Volume of (_, _, _)` is expected. The reverse needs the equations of §5.
- This holds of the value itself, not below another type: a `List of (Vec of (f64, 3))` is no `List of (Vec of (f64, _))` at first.
- Branches with different indexes have the type with `_` only where it is expected; the typer does not invent it.
- A result type may not name a `let` of the body, which its caller cannot see. The message says to write `_`.

Leaving the index out cannot mean this: `Bounded of N` already means the defaults (Rule 7.3.a).

## 8. Capabilities

- **`Self` keeps its index.** For `Vec of (A, n) satisfies Functor`, `map` returns `Self of B`, a `Vec of (B, n)`. That a map keeps the size is then checked once, at the satisfaction. A type whose `filter` must return `Self` cannot satisfy `Filtering` with an index, which is right: a filter does not keep the size.
- **No satisfaction for one index of a data type.** `Vec of (f64, 3) satisfies Show` cannot be written today and stays out: whether it applies to a `Vec of (f64, n)` would need the prover. The index of a capability is another matter (§9).
- **`Array` and `List` get no index.** `size()` is an index term, and `Vec` above adds the index where a program wants it. An indexed `Array` would put a size into every signature of the library.

## 9. Selection by an index

> **Today** (owner's decision of 2026-12-30): a capability has no arguments of its own, `cap Row(s: Schema)` is a function that generates a refinement, and no type satisfies one. So `Done satisfies Row(Schema.End)` is refused with `T010` (`spec/type_system.md` Rule 6.3.4). It stays refused until stage 5 (owner's decision of 2026-12-31), which brings the form of this section, and with it the check of the capability's laws at the index of each satisfaction.

A **computed type** is a type that follows from a value: the type of a row from its schema, the type of the arguments from a format. Fixed already has a process that finds a type nobody wrote: representation selection (`spec/type_system.md` §6.5). It takes a bound, forms the pool of satisfactions, drops those that are not viable and scores the rest. An index adds one step before the score:

> The index decides which types are right. The score decides which of them is fastest.

```fixed
cap Row(s: Schema):
    Self.fn blank -> Self
    fn line -> String

data Next of (col: Col, rest: Schema, A is Column(col), R is Row(rest)):
    Next(head: A, tail: R)

Done satisfies Row(Schema.End): …
Next satisfies Row(Schema.Then(col, rest)): …
```

### 9.1 One relation, three uses

`T satisfies Row(s)` is one relation. What is known decides how it is used, as the binding times of Rule 5.1.1 do:

| Known | The compiler | Where |
|---|---|---|
| `T` | checks that it satisfies the bound at `s` | an argument, `T010` otherwise |
| `s`, when compiling | selects `T` | a choice point, `Row.blank() is Row(schema)` |
| `s`, only at run time | passes the witness of `T` | a type parameter; each branch of a `match` on `s` calls on with its own type |

### 9.2 The index step

- **Patterns.** The index of a `satisfies` is a pattern: constructors, literals and names, each name once. The names are the value parameters of the data type, as `col` and `rest` above.
- **Matching only.** A satisfaction stays in the pool where its pattern matches the index term. The step reads constructors and nothing else: no score, no prover, no function of the program. So it gives the same answer everywhere, and never "not decided in the budget".
- **It runs in the typer,** as soon as the index is solved. The score stays where it is, after the prover or at link. The result of the score never reaches the typer.
- **Parts.** The bounds of the chosen type's parameters are choice points of their own, `A is Column(col)` and `R is Row(rest)`, with the terms the match gives.
- **Termination.** The index of such a bound must be a part of the pattern of the satisfaction, as in structural recursion (Rule 7.4.h). An index term is finite, so the step ends.
- **An unknown index.** Where the term has a name at the place of a constructor, no type is chosen. The value is used through the members of `Row`, as every anonymous result is (Rule 5.1.2).
- **No match** for a known index is `E060`, at the place of the choice point, with the index and the patterns.

### 9.3 What the index makes known

The type that is chosen stays opaque: a program may use only the members of the bound, so a later choice by the score breaks nothing. What the typer does learn are the **arguments of the capability**:

```fixed
cap Format(f: Fmt) of Args:
    fn render(a: Args) -> String

End satisfies Format(Fmt.End) of Nil: …
AnInt satisfies Format(Fmt.AnInt(rest)) of (Arg of (u64, B)): …
```

At a known format `Args` is known, so `render` takes a `u64` where the format says so.

For this, the index must determine the arguments: where the patterns of two satisfactions overlap, their arguments are the same. Two types may then serve one index, as a row stored cell by cell and one that is packed; they differ in speed only, and the score chooses by use. In a language with computed types the function gives one type. Here it gives a bound, and the layout stays free.

**Who may add a satisfaction.** Any package, as Rule 8.4 says for every capability that is not singular. The typer uses the satisfactions that are in scope.

**A contradiction is a compile error.** Two satisfactions in scope whose patterns overlap, and which give different arguments there, are `E114`: `these give different arguments for one index`, with both declarations and an index that both match. It is reported at the declaration or the `use` that brings the second one into scope, whether or not a call needs it. No `using` settles it, since `using` chooses between satisfactions of one type and the two may belong to different types. The way out is not to import one of them.

**At link** the pool also holds satisfactions that the site did not see. The arguments the typer found are part of the bound of the choice point, and an interface records them with it. A satisfaction with other arguments is then no candidate, and one with the same arguments is a further layout for the score. So a package that is added later cannot change a type, and the link needs no check of its own.

### 9.4 A schema known only at run time

Generic code receives the witness of its type as a hidden parameter, and builds the witness of `Next of (…, A)` on its own stack (Rule CM4.2). So a function that takes a schema apart can go on with a type that grows with each step, today without an index:

```fixed
fn build(s: Schema, i: u64, row: A is Row) -> String =
    match s:
        Schema.End => row.line()
        Schema.Then(Col.IntCol, rest) => build(rest, i, Next.Next(i, row))
        Schema.Then(Col.TextCol, rest) => build(rest, i, Next.Next("t", row))
```

With the index in the bound, each branch must know that `s` is its pattern. A `match` gives that equation to the types of the branch, by substitution and without the prover.

**What stays out** is a result whose type depends on data of the run, `fn read(s: Schema) -> is Row(s)` for an `s` from a file. The type would have to travel with the value, and Rule 5.1.1 says that nothing is bound per value. The program passes what it does with the row instead, as `build` shows.

### 9.5 What it costs

| Part | Cost |
|---|---|
| data values as index terms, patterns in `satisfies` | medium; §3 to §5 give the terms and the solving |
| a step of selection in the typer, apart from the score | medium, and the main risk: selection is one pass after the typer now |
| the overlap check for each scope, termination | small |
| code size | one instance for each known schema at most, under the clone budget of Rule CM5.3 |
| a format written as a string, `"%d %s"` | large: it needs an evaluator in the compiler. Out; a format is built from constructors |

## 10. Running code and packages

- **Erased.** No value stores an index, and the index of a data type is no part of a symbol's name or of a clone's key. The index of a capability is part of the bound of its choice point, and so of the entry in the lock file (Rule CM8.5). `Volume` keeps its fields `width`, `height` and `depth`, since its loops read them; the invariants `Self.width == w` tie them to the type.
- **Specialisation** for a known index (`Matrix of (4, 3)` with its loops unrolled) needs the index in the clone key. Rule CM5.1 lists a known value parameter already. It waits until a measurement shows a gain.
- **Packages.** Indexes stand in types, so an interface that carries types carries them. A refinement is not in an interface yet, which is why it is `E107` on a `pub fn`. The equations of a call are goals of the caller's package. Its interface must therefore bring the invariants of the types it names.
- **The facts lane** (Rule P7.8.a). A program compiles only with every equation proved, so a check may go on the strength of an index. An equation that rests on an `assumed` prop is recorded so.

## 11. Order of work

| Stage | Contents | Test |
|---|---|---|
| 0 | the defects of §2: an unknown lower-case type name is an error; a constructor takes the index from the expected type; an invariant may name an index, and is an error where it stays open at a constructor; a bound that names its own variable does not crash the compiler | `make`, `wrong`: a `Vec of (f64, 3)` built from three cells is accepted, from four refused |
| 1 | §4 and §5 with the terms of stage 1; the invariants of an indexed type as premises | `dot`, `keep(3, v)` and `third` compile, the last without a check; `keep(5, v)`, a `dot` of 3 and 4 and every call of `bad` are refused |
| 2 | sums, products, measures and `v.n` as terms, for refinements too; `E113` | `flat`, `turn`, `tail`; `below(xs.size())` |
| 3 | `_` | `readVolume`; `walnut_fdk` with `Volume of (w, h, d)` and one refinement instead of twelve, no check and no 1 % more instructions than now |
| 4 | indexes and invariants in the interface of a package | a `pub fn` over `Volume of (w, h, d)` used from another package; a call there that does not prove a premise is refused |
| 5 | §9 for an index known when compiling: value parameters of a capability, `cap Row(s: Schema)`, and satisfactions at an index; data values as index terms, patterns, the index step in the typer | `Format`: the wrong argument is refused at a known format; `Row`: a constant schema with two layouts, the score chooses, also when one of them comes from another package; two satisfactions in scope that contradict each other are `E114`; an unknown index stays opaque |
| 6 | the equation of a `match` branch for its types | `build` with `row: A is Row(done)`, for a schema from the input |

Stage 5 needs stage 1 only, so it may come before 2, 3 or 4.

After each stage the statuses in `props.lock` of the examples and benchmarks are compared with those before, as in P9. The compile time of `walnut_fdk` (4.2 s with the lock) is measured, since equations are new goals.

Stage 0 is worth doing even if the rest is refused.

**Later, each with a document of its own or a program that needs it:** integers that carry their range (OQ-T3, below); reading an index as a number; specialisation; a pure function of the program as an index term that is never evaluated, `Vec of (A, count(p, xs))`, of which only props say anything; formats written as strings; `proof` terms and induction (P7, stage 3).

**Integers that carry their range** use the same two parts: an index term may be a sum or a product, and an equation is a goal. `a * b` would have the range its operands give. They differ in one point, which is why they come later: a range changes how a number is stored. The width must follow from the terms of the range, as the index step follows from constructors, and not from a verdict of the prover.

## 12. Alternatives

- **Refinements only.** Extend `is sized(w, h, d)` to fields, type arguments and packages. It needs most of the same work and leaves a program to name every relation between two shapes. Rejected for shapes; kept for relations.
- **Dependent types in full** (Idris, Lean). Any function may stand in a type, and two types are equal where they compute to the same. That puts an evaluator into the typer, and makes the body of a function part of its interface. P7 rejected it, and this document does not take it up. An index term is not a program. Of what it would add, types that follow from data are in §9, without the evaluator.
- **Type families** (Haskell). A function from types to types, matched by patterns, closed or open. The index step is close to a closed family. A family gives one type, and the index step gives the types that are right and leaves the choice of one to selection.
- **Constant generics** (Rust, C++). The index is a constant, and each value of it is a copy of the code. Sizes read at run time are out, and they are the common case in imaging.
- **Indexes of singleton types** (DML, ATS). The nearest to this design, also with a solver of linear arithmetic. There an integer of the program has a type `int(n)` of its own. Here a parameter or a `let` is an index term directly, since values do not change.
- **An index for `Array` itself.** See §8.

## 13. Questions

Decided by the owner on 2026-12-23:

- ~~**OQ-P10.1 — How a signature binds an index.**~~ By its first use, as a type variable, with the warning of §4.
- ~~**OQ-P10.2 — `_` for "some size".**~~ Yes, as in §7.
- ~~**OQ-P10.5 — Who adds a satisfaction of an indexed capability.**~~ Any package. What counts is what is in scope, and a contradiction is a compile error (§9.3).

Decided by the owner on 2026-12-31:

- **Value parameters of a capability.** Yes, in stage 5 (§9). Until then a type that satisfies `Row(Schema.End)` is `T010`.

Open:

- **OQ-P10.3 — An index from an invariant.** Whether `Vec.Vec(c)` without an expected type is a `Vec of (A, c.size())`, because `full` says so. Recommended: not in the first stages.
- **OQ-P10.4 — Recursive types.** `data Chain of (A, n: u64)` with `Nil` and `Cons` needs `n == 0` in one variant and `n == rest.n + 1` in the other. An invariant with a `match` can say it, and a `match` in the program would then give the premise. This would do the work of the constraints per variant of §7.6 of `spec/type_system.md`. To be tried in stage 2, not promised.
