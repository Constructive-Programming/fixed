# P10 — Types indexed by values: shapes first

**Status:** Proposed, 2026-12-23. Nothing here is built. §12 lists what the owner decides.
**Decided by the owner (2026-12-23):** Fixed takes this direction, since a prop is already a statement in the code with a status; shapes come before integers that carry their range.
**Affects (when adopted):** `spec/type_system.md` (§4.1, §5.9, Rules 6.3.1, 6.3.3, 7.3.a to 7.3.c, OQ-T3), `spec/properties.md` (Rules P3.2, P7.2), `spec/effects.md` (Rule E3.6.e), `spec/quantities.md` (Rule Q5.3), `spec/compilation_model.md` (Rules CM4.4, CM5.1, CM6.5), `spec/syntax_grammar.ebnf` (§10). It closes OQ-P7.5 of `docs/decisions/P7-stratified-verification.md`.

## Summary

A data type may already have a value parameter: `data Vec of (A, n: u64)`. This document makes such an **index** useful:

- A signature binds an index by naming it. `dot(a: Vec of (f64, n), b: Vec of (f64, n))` says that both have one size.
- Two types with different index terms are equal where the prover shows the terms equal. The conditions of the program and the props in scope take part. The typer evaluates nothing.
- `Vec of (f64, _)` is a `Vec` of some size, for a size known only when the program runs.
- An index is erased. It selects no representation, no satisfaction and no clone.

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
| `Vec.Vec(c)` where a `Vec of (f64, 3)` is expected, ascribed or not | `T002`: expected `Vec of (f64, 3)`, got `Vec of f64` | **defect**, against Rule 7.3.c: no value of such a type can be built |
| `fn f(v: Vec of (f64, zzz))`, and even `fn f(x: zzz)` | accepted | **defect**: an unknown lower-case name is taken for a primitive type |
| `v.n` in a body | `T001` | **not built**; Rule 7.3.b has `b.lo` |
| the invariant `full` | open, "`n` is outside the fragment", with no diagnostic | **not built** |
| the same with a default, `n: u64 = 3`, and `Vec.Vec(c)` of any array | accepted | the invariant is open, so it is no premise and nothing false follows; but the type says 3 |
| `keep(n: u64, v: Vec of (f64, n))` called as `keep(5, v)` | `T002`, "expected `Vec of (f64, n)`" | the call does not put 5 for `n` |
| `dot(a: Vec of (f64, n), b: Vec of (f64, n))` | declared, but no call passes | `n` is the unknown name of the third line |
| `v.cells.at(2)` on a `Vec of (f64, 3)` | keeps its check | the 3 does not reach the prover |
| `Vec of (f64, 1 + 2)`, `Vec of (f64, _)` | syntax error | not in the grammar |

So the declaration and the comparison of two literals exist, and nothing between them.

## 3. Index parameters and index terms

An **index parameter** is a value parameter in the `of` clause of a `data` or a `cap`. The first stages admit the integer types only; `bool` and an enumeration of constants may follow.

An **index term** is what stands for one:

| Term | Stage |
|---|---|
| a literal; an index name; an integer parameter of the signature; in a body, an integer `let` | 1 |
| `+`, `-`, `*` over index terms | 2 |
| the index of a value, `v.n`; a field of a value, `p.width`; `xs.size()` | 2 |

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

**In the body** an index name may stand in types, refinements and props. It is erased (quantity 0). Reading it as a number, `fn len(v: Vec of (A, n)) -> u64 = n`, is `E070` at first (`spec/quantities.md` §6; the code is specified and not built): the program has `v.cells.size()`. Rule CM4.4 already describes a hidden argument for this; it is built when a program needs it (§9).

## 5. When two indexed types are equal

`Vec of (A, s)` and `Vec of (B, t)` are one type where `A` is `B` and `s == t` holds.

1. **The typer** compares everything but the index terms, as today. An index of a call that is not solved yet takes the first term it meets, in the order of the arguments. Every other pair of terms becomes an equation.
2. **An equation** whose sides are one sum of products is dropped at once; most are. `n + 1` and `1 + n` need no prover.
3. **The rest** are goals of the prover, with the premises of that place in the code: conditions, invariants, refinements, and the instances of the props in scope (Rule P7.2.c). They have a budget and a line in `props.lock` like any range goal.
4. **An equation that is not proved is an error**, never an assumption. A refuted one is `T002` with both types. An open one is a new code, `E113`: `these are not shown to be one size: w * h and h * w2`, with the premises that were known and a hint to state a prop or to test the sizes in an `if`.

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

**The prover never changes what a program means.** Inference, the choice of a satisfaction, the choice of a representation and overloads see only step 1. The verdict of an equation only accepts or refuses the program. A budget that runs out can give an error, never a different program.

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
- **No satisfaction for one index.** `Vec of (f64, 3) satisfies Show` cannot be written today and stays out. Choosing it would need the prover.
- **`Array` and `List` get no index.** `size()` is an index term, and `Vec` above adds the index where a program wants it. An indexed `Array` would put a size into every signature of the library.

## 9. Running code and packages

- **Erased.** No value stores an index, and it is no part of a symbol's name or of a clone's key. `Volume` keeps its fields `width`, `height` and `depth`, since its loops read them; the invariants `Self.width == w` tie them to the type.
- **Specialisation** for a known index (`Matrix of (4, 3)` with its loops unrolled) needs the index in the clone key. Rule CM5.1 lists a known value parameter already. It waits until a measurement shows a gain.
- **Packages.** Indexes stand in types, so an interface that carries types carries them. A refinement is not in an interface yet, which is why it is `E107` on a `pub fn`. The equations of a call are goals of the caller's package. Its interface must therefore bring the invariants of the types it names.
- **The facts lane** (Rule P7.8.a). A program compiles only with every equation proved, so a check may go on the strength of an index. An equation that rests on an `assumed` prop is recorded so.

## 10. Order of work

| Stage | Contents | Test |
|---|---|---|
| 0 | the defects of §2: an unknown lower-case type name is an error; a constructor takes the index from the expected type; an invariant may name an index, and is an error where it stays open at a constructor | `make`, `wrong`: a `Vec of (f64, 3)` built from three cells is accepted, from four refused |
| 1 | §4 and §5 with the terms of stage 1; the invariants of an indexed type as premises | `dot`, `keep(3, v)` and `third` compile, the last without a check; `keep(5, v)` and a `dot` of 3 and 4 are refused |
| 2 | sums, products, measures and `v.n` as terms, for refinements too; `E113` | `flat`, `turn`, `tail`; `below(xs.size())` |
| 3 | `_` | `readVolume`; `walnut_fdk` with `Volume of (w, h, d)` and one refinement instead of twelve, no check and no 1 % more instructions than now |
| 4 | indexes and invariants in the interface of a package | a `pub fn` over `Volume of (w, h, d)` used from another package |

After each stage the statuses in `props.lock` of the examples and benchmarks are compared with those before, as in P9. The compile time of `walnut_fdk` (4.2 s with the lock) is measured, since equations are new goals.

Stage 0 is worth doing even if the rest is refused.

**Later, each with a document of its own or a program that needs it:** integers that carry their range (OQ-T3, below); reading an index as a number; specialisation; `proof` terms and induction (P7, stage 3).

**Integers that carry their range** use the same two parts: an index term may be a sum or a product, and an equation is a goal. `a * b` would have the range its operands give. They differ in one point, which is why they come second: a range changes how a number is stored, and §5 forbids the prover to decide that.

## 11. Alternatives

- **Refinements only.** Extend `is sized(w, h, d)` to fields, type arguments and packages. It needs most of the same work and leaves a program to name every relation between two shapes. Rejected for shapes; kept for relations.
- **Dependent types in full** (Idris, Lean). Any function may stand in a type, and two types are equal where they compute to the same. That puts an evaluator into the typer, and makes the body of a function part of its interface. P7 rejected it, and this document does not take it up. An index term is not a program.
- **Constant generics** (Rust, C++). The index is a constant, and each value of it is a copy of the code. Sizes read at run time are out, and they are the common case in imaging.
- **Indexes of singleton types** (DML, ATS). The nearest to this design, also with a solver of linear arithmetic. There an integer of the program has a type `int(n)` of its own. Here a parameter or a `let` is an index term directly, since values do not change.
- **An index for `Array` itself.** See §8.

## 12. Questions for the owner

- **OQ-P10.1 — How a signature binds an index.** Recommended: by its first use, as a type variable, with the warning of §4. Otherwise explicitly, `a: Vec of (f64, n: u64)`, which the grammar already reads, and which finds a misspelt name without a warning but is longer in every signature.
- **OQ-P10.2 — `_` for "some size".** Recommended as in §7. Otherwise a word such as `some`.
- **OQ-P10.3 — An index from an invariant.** Whether `Vec.Vec(c)` without an expected type is a `Vec of (A, c.size())`, because `full` says so. Recommended: not in the first stages.
- **OQ-P10.4 — Recursive types.** `data Chain of (A, n: u64)` with `Nil` and `Cons` needs `n == 0` in one variant and `n == rest.n + 1` in the other. An invariant with a `match` can say it, and a `match` in the program would then give the premise. This would do the work of the constraints per variant of §7.6 of `spec/type_system.md`. To be tried in stage 2, not promised.
