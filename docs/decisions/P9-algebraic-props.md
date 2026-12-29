# P9 — Props outside a type, algebraic laws, and facts on parameters and results

**Status:** Design accepted by the owner, 2026-12-23. All stages of §5 are built (`spec/properties.md` Rules P4.2.a, P4.3.b and P7.2.c, `spec/stdlib.md` Rules S4.9.k and S4.9.k.1, `spec/type_system.md` Rule 6.3.3, `spec/effects.md` Rule E3.6.e).
**Decided by the owner (2026-12-23):** the prover uses every prop in scope when it removes a check; a law is written algebraically, apart from overflow; facts on parameters and results are designed together with top-level props; the argument of a refinement may be a parameter; the laws stand on one capability, `Integral`, a tag with laws.
**Affects (when adopted):** `spec/properties.md` (Rules P4.2, P4.3.a, P7.2, P7.4, §3.3), `spec/type_system.md` (Rule 6.3.3, OQ-T3), `spec/stdlib.md` (§4.9), `spec/effects.md` (Rule E3.6.d), `spec/syntax_grammar.ebnf`. It is a first part of stage 3 of `docs/decisions/P7-stratified-verification.md`, without proof terms or induction.

## Problem

A program should be able to give the prover a fact it does not find, in Fixed and not by a change of the compiler. Today a prop belongs to a capability, a data type, a `satisfies` block or a refinement capability (Rule P4.3.a), and what the prover knows of products is Scala code (`prover/Products.scala`).

`bench/imaging/walnut_fdk.fixed` shows the cost. It reads a voxel at `(z * height + y) * width + x` and takes 1.52 times the cycles of C. Rewritten by hand, on the same compiler, it takes 1.06 times. The trace found five places where a fact is lost:

| # | Cause | Kind |
|---|---|---|
| 1 | the position multiplies three variables, and the built-in rules cover products of two | a law is missing |
| 2 | at a call, the fields that only an invariant names (`rows`, `cells.size()`) are not made equal to the argument's | compiler defect |
| 3 | a lambda does not know what the function that calls it guarantees | a fact on a parameter |
| 4 | a constant argument loses the proof | compiler defect, not traced to its end |
| 5 | nothing is known of the fields of a returned value | a fact on a result |

This document is about 1, 3 and 5. Defects 2 and 4 are repaired on their own.

## 1. Laws are algebraic

A law and overflow are two questions:

- **The law** says how the operations relate: `(a + b) * c == a * c + b * c`. It belongs to the algebra.
- **Overflow** says whether one type can hold a result. It belongs to the operation on that type, and Rule E3.6.d decides it.

A law over `u64` with the condition `d <= u64.max / h` mixes them. So a law is stated over a capability, and never names a machine type or its limits:

```fixed
// Numbers without a value between `a` and `a + 1`. A tag and its laws, as `RandomAccess` is over `DenseIndexed`.
cap Integral extends Numeric + Ord:
    prop distributes: forall (a: Self, b: Self, c: Self) -> (a + b) * c == a * c + b * c
    prop scales: forall (a: Self, b: Self, c: Self) -> a <= b && 0 <= c implies a * c <= b * c
    prop discrete: forall (a: Self, b: Self) -> a < b implies a + 1 <= b
    // and the usual laws of `+`, `*`, `0`, `1` and the order
```

`Numeric` cannot hold these laws itself: `f32` and `f64` satisfy it, and they break `distributes`. They do not satisfy `Ord`, so they are not `Integral`.

**Meaning.** A law speaks of an operation where that operation has a value. It does not claim that the operation fits, so it is no proof that a check may go. This differs from Rule P4.2, which refuses an operation in a prop that may overflow; that rule stays for a prop over a concrete type. It keeps the decision of 2026-11-26 that a prop has no "mathematical" integers of its own: the law is over `Self`.

**Use.** A range goal already speaks of the exact results of `+`, `-` and `*`, which are integers, and asks whether they fit. The integers are a model of `Integral`, so every law proved from its props holds of the terms of a range goal. The goal then decides overflow, as today.

## 2. Props at the top level

A `prop` may stand at the top level. Its binders are typed by a capability, with a type variable as in a `fn`:

```fixed
prop rowFits: forall (y: N is Integral, h: N, z: N, d: N) ->
    y < h && z < d && 0 <= h implies z * h + y < d * h
```

`0 <= h` belongs to the algebra: without it the statement is false for negative numbers. On `u64` it is always true, so no caller writes anything for it.

- **Proof.** Once, from the props of the capabilities of its binders and from the other props in scope that stand before it, so that no proof is circular. `rowFits` follows from `discrete`, `scales` and `distributes`.
- **Status.** As for any prop: `proved`, `assumed`, open or failed, and a line in `props.lock`. `assume prop` works as elsewhere.
- **Visibility.** Private by default; `pub prop` is exported and comes into scope with `use`. The prelude's are in scope everywhere.
- **Cost at run time.** None.

## 3. The prover uses every prop in scope

A range goal, a read, a data invariant and a prop take as premises all `proved` and `assumed` props in scope. An open prop is never used (Rule P7.8.a). The program names none of them.

A law has infinitely many instances, so the compiler must choose which to give the prover, in the same way on every machine:

1. **Patterns.** The operations and calls in a law that together name all its binders are its pattern: `z * h + y` and `d * h` for `rowFits`.
2. **Matching.** The pattern is matched against the terms of the goal and its premises, up to the order of `+` and `*`. A match gives one instance. A term may stand for a binder, so `row * w + x` with `row` equal to `z * h + y` uses `rowFits` a second time.
3. **Bounds.** One further round of matching on the terms the instances bring in, and a fixed number of instances for a goal.
4. **Order.** The goal is tried without them first. A prop added to the scope thus never loses a proof that did not need props.

**Known cost.** A new prop can change which instances reach the bound, and so lose a proof that did need props. `props.lock` shows it, and the report names the props a proof used and says when the bound was reached.

The key of a goal in `props.lock` covers the instances it was given. A goal that no prop matches keeps its key.

The rules that `Products.scala` had are props over `Integral` since stage 4. What stays in the compiler is the matching.

## 4. Facts on parameters and results

Refinement capabilities already state a fact on a parameter: `fn f(x: u64 is below(10))`. Two limits stop them from covering causes 3 and 5: their arguments are constants (Rule 6.3.3), and the compiler establishes one only on a parameter of a top-level `fn`. Lifting both covers parameters, parameters of a function type, and results:

```fixed
fn below(n: N is Ord) -> cap of N =
    prop under: Self < n

fn sized(w: u64, h: u64, d: u64) -> cap of Volume =
    prop sides: Self.width == w && Self.height == h && Self.depth == d

fn volume(
    width: u64, height: u64, depth: u64,
    f: (u64 is below(width), u64 is below(height), u64 is below(depth)) -> f64
) -> Volume is sized(width, height, depth) with Overflow = …
```

- An argument may be a constant, an earlier parameter of the same signature, or in a result any parameter.
- `volume` must prove each `below` where it calls `f`. Inside a lambda passed as `f`, they are premises.
- `volume` must prove `sized` of what it returns. At a call it is a premise about the result.
- No `result` binder is needed (`docs/decisions/X6-result-binder.md`): `Self` is the value.
- A refinement with a parameter does not take part in type identity or in the choice of a representation. It is an obligation and a premise, and is erased.

**This revises an earlier decision.** In the fourth round of P6 the owner chose constants only and left the rest to OQ-T3 (dependent types). On 2026-12-23 the owner accepted a parameter as an argument: the smallest part of OQ-T3, values already bound in the signature. Rule 6.3.3 changed with stage 3.

## 5. Order of work

| Stage | Contents | Test |
|---|---|---|
| 0 | defects 2 and 4 | the small programs of the trace, each without checks |
| 1 | `Integral`; top-level `prop`; proofs of props use the product rules | `rowFits` is `proved` |
| 2 | matching, with every prop in scope | `(z * h + y) * w + x` needs no `let row` |
| 3 | refinements with parameters, on function types and results | `volume` and `voxel` need no added `if` |
| 4 | the rules of `Products.scala` as props of `Integral` | no program loses a proof |
| 5 | the laws of division; `distributes` as the rewriting rule | the same, and a prop on quotients removes a check |

After stage 3, `walnut_fdk` as committed, with only its types changed, should run without checks in its loops. That is the measure of the whole.

### Stage 1 as built (2026-12-23)

`rowFits` is `proved` in 21 steps, and stays open without `0 <= h`. A value of a type parameter bounded by `Integral` is an integer without limits for the prover, so the laws need no matching: what the prover shows of the integers with the lemmas for products follows from the twelve laws. The prelude has twelve, not three, because the proof uses all of them: a ring's (`addCommutes` to `distributes`), and those that tie the order to it (`shifts`, `scales`, `grows`, `discrete`).

Differences from §1 and §2 that stage 2 left:

- `pub prop` is refused, since no package reads the props of another.
- A literal other than 0 and 1 is outside the fragment. No law says what `fromI64` gives; one that did would have to speak of its overflow.
- A call with an argument of such a type is outside the fragment: `==` of a program's type need not be identity.
- A false prop with a product stays open and is not refuted, since a product is an unknown to the prover.

### Stage 2 as built (2026-12-23)

`modes/prop_premises.fixed` reads a volume at `(z * height + y) * width + x`, without `let row`. With `rowFits` in the file no check is left in `voxel`; without it there are two of operations and one of the read. The invariants of the volume divide (`cells.size() / width == rows`), as those of the trace did, so the quotient stands for `d`.

- **Matching** is `prover/Laws.scala`. It gives the instance for the row and the one for the cell from the same two patterns. The six instances with the fewest unstated conditions suffice for this read; the bound is 12 in each round.
- **A summand may be 0.** `(z * height + y) * width` alone fits because `rowFits` holds with `y` as 0. Without that, the check of this product stayed.
- **Order of the compile.** A prop at the top level is typed and decided before the bodies, in the typer, since a range goal needs its status. The prover phase decides it again with the same premises.
- **Cost.** On `walnut_fdk`, which nothing in the prop helps yet, `rowFits` adds 395 goals that stay open, and about 0.6 s to a compile of 3.8 s that reads the lock.
- **Not proved:** `z * (height * width) + (y * width + x)` in the same volume, where no premise writes a product of all three sides.

Differences from §3: an instance is preferred by how many of its conditions a premise states, not by order alone. No report names the props of a range goal or says that the bound was reached. `pub prop` waits for packages that read each other's props.

### Stage 3 as built (2026-12-23)

`walnut_fdk` runs without a check in the loops of its reconstruction, with its types changed, three props at the top level and an invariant, and no `if` added. Its bodies are as they were but for one `is Array of f64`. Least user cycles and instructions, in millions, of 10 interleaved runs on a loaded machine:

| C | Fixed before | Fixed after |
|---:|---:|---:|
| 6072 / 22103 | 8506 / 51201 (1.40 / 2.32) | 5861 / 24734 (0.97 / 1.12) |

That is the count of instructions the code had with all checks taken out by hand (24736). What stays: the size `width * height * depth` where a volume is made, once for each, and one bounds test for each voxel in `psnr`, which reads two arrays whose sizes nothing relates. `readVolume` keeps the test of its input, whose size only the run knows.

- **The volume needs two more props.** `volume` must show the invariant of three sides for `width * height * depth` cells, and its calls of `f` that `i / width / height < depth`. Both are facts of division, and two props say them without `/`, over the quotient and the remainder:

  ```fixed
  prop exact: forall (a: N is Integral, q: N, r: N, w: N) ->
      a * w == q * w + r && 0 <= r && r < w implies q == a && r == 0
  prop within: forall (q: N is Integral, w: N, r: N, n: N) ->
      q * w + r < n * w && 0 <= r && 0 <= w implies q < n
  ```

  No rule of the compiler was added for them: this is what §3 was for.
- **The choice of instances had to improve** for these: a condition that follows from a definition, or from a type without negative values, now counts as stated, and each prop is also tried alone (Rule P7.2.c).
- **A refinement may be of a data type.** `Self.width` in a generator's body is a field, and the names of `vectors()` or `like(p)` say what a function expects of a volume.
- **Cost.** A compile that reads the lock takes as long as before (about 4 s), and the program's part of the lock is smaller, 78 KB for 128 KB, since a function without checks leaves its callers no goals.

Limits, each a refusal or a check that stays, never a fact taken on trust:

- an argument is a literal or a parameter, not `xs.size()` or `n + 1`;
- a refined parameter of a `pub fn` is `E107` in a package, whose interface has no refinements yet;
- a function parameter with a refinement is called only, not passed on;
- a field read straight from a call (`side(m).width`) does not carry the refinement of the value (`let u = v` does since 2026-12-23);
- the type of a generator's argument is not checked against its parameter: a wrong one leaves the claim unreadable, and so `E107`.

### Stage 4 as built (2026-12-23)

Four props of the prelude, `signed`, `squares`, `ordered` and `nonNegative`, replace the rules that were Scala code (`spec/stdlib.md` Rule S4.9.k.1). The matching of stage 2 finds their instances among the products of a goal.

- **Props over `Integral`, not in it.** They follow from its laws. In the body of the capability each would be one more law that a satisfying type must prove or assume.
- **Proved.** A test proves each from `scales`, the ring and the order, without the other three, so that none rests on itself. A compile does not prove them again.
- **No proof lost.** Over the examples and both sets of benchmarks no prop and no goal changed its status for the worse, and the steps stay within 1 % (`examples`, `bench/runtime`). `walnut_fdk` has 38 fewer open goals, and `volume` keeps one overflow check of its allocation size where it had two: products of three factors match the props too, which the rules in Scala did not cover.
- **What stays in Scala:** reading a product of sums as a sum of products, which is the ring's laws as a procedure; the choice of instances and its bounds; and the relation of `/` and `%` to `*`. Stage 5 moved the first and the last into the prelude.

### Stage 5 as built (2026-12-23)

`Integral` has five laws of division: `divides`, `remainsBelow`, `remainsAbove`, `remainsPositive` and `remainsNegative` (`spec/stdlib.md` Rule S4.9.k). `/` and `%` are allowed in a prop over it (`spec/properties.md` Rule P4.2.a).

- **Read, not written twice.** `Products` takes the relation of a quotient and a remainder to their operands from those laws, and rewrites a product of sums with the law `distributes`. Their formulas are no longer in Scala.
- **Laws, not props beside it.** Nothing else in `Integral` implies them, so a type that satisfies it owes them. `modes/integral` assumes five laws more.
- **Five, each with one condition.** `implies` does not stand in parentheses, so one law with a case for each sign of the divisor cannot be written.
- **A prop on quotients removes checks.** Where a prop of the file speaks of `/` or `%`, the quotients of a goal are written out for the matching. With `0 <= x && x <= z && 0 < y && y <= w implies x / w <= z / y` in scope, `b / c - a / d` needs no overflow check. A goal without such a prop is read as before.
- **No proof lost** over the examples and both sets of benchmarks; the steps stay within 1.1 %.
- **A proof may need a product that the prop does not name.** The prover spends its budget on the prop as written above: the proof needs `(x / w) * y`, and matching invents no term. With `&& (x / w) * y <= (x / w) * w` added at the end of the conclusion it is proved in 158 steps, and still removes the check. Written first, the same fact makes the product a pattern of the prop, which the goal does not have, and the check stays.
- **What stays in Scala:** the order of the factors of a product, the names of equal products, and the choice of instances with its bounds.

### Bodies of members that return data values (2026-12-27)

The prover reads the body of a member that returns a data value (`spec/properties.md` Rule P4.2.b), so the laws of `Monoid` are proved or refuted instead of assumed (`spec/stdlib.md` Rule S4.18.b). `Integral` has six laws more, those of `wrappingAdd` and `wrappingMul`: a sum in a `combine`, which has no effects, uses these members.

- **The laws are in the prelude, not in Scala.** The prover knows nothing of a wrapping member except what these props say.
- **Each `if` or `match` in a `combine` multiplies the cases** of `(a.combine(b)).combine(c) == a.combine(b.combine(c))`. The limit is 256 for one value or comparison. Reading the derived `==` field by field where both sides are constructors keeps the monoids of the tests well within the budget.
- **What stays open:** what Rule S4.18.b lists, and addition modulo a number needs `%` within `%`, which spends the budget.
- **No status changed** in the examples and both sets of benchmarks.

### Bodies of functions (2026-12-28)

The prover reads the bodies of the functions of the file and of members that return an integer or a `bool` as definitions, and a call that takes a function in place (`spec/properties.md` Rule P4.2.b). It is the first step of the plan for `==` (`P11-metaprogramming.md`, §7).

- **Definitions, not text put in place.** A call stays a call, so a function that calls itself has a definition too, and equal calls stay equal where a body is not needed.
- **Substitution goes everywhere.** The instances of a law did not replace the names inside the condition of an `if`. No law had an `if` before; a definition has, and a false prop was `proved` until this was repaired. One walk of the parts of a term now serves every rewriting.
- **A definition may not serve a goal of its own function.** It says that the function returns, and the goal is what shows that. A range goal takes a prop at the top level only where it names no call and has a proof without definitions. A prop about members serves no goal in what those members run.
- **No status changed** in the examples and both sets of benchmarks.

### Functions in props (2026-12-29)

The owner decided that `forall` binds functions, with an empty row only, and that the prover reads recursive functions that take a function (`spec/properties.md` Rules P4.2.c and P5.2).

- **No functions in the solver.** Each recursive function is taken together with the function it is given, as one function that takes none. Its name is what the passed function computes, and what that function reads of its scope are arguments. The solver, the induction and the search for a counterexample stay as they were.
- **The derived members and the prelude are read too.** `fold`, `para` and `map` are read as the code a program would write, so the laws of a fold need no rule of their own in the compiler.
- **Two names must differ where the code does.** Two variants with a field of the same name first gave one name to two functions, which would have proved a false prop. A field is now named by its variant and its place.
- ~~**TODO:** look into allowing some effects of these functions, such as `Overflow`, under compiler flags (OQ-P11).~~ **Decided** (owner, 2026-12-29): no. The rules stay, for `Diverge` too. A function with effects may be bound once another prop can show that they do not happen. `size` performs nothing, by the assumption that its elements are in memory (`spec/stdlib.md` Rule S4.14.a).
- **No status changed** in the examples and both sets of benchmarks.

## What was tried (2026-12-23)

- `rowFits` over `u64` with the overflow condition, in a `data` body, is accepted and stays open after 625 steps: proofs of props do not use the product rules.
- A `cap` that extends `Numeric + Ord` with `distributes` is refused with `T002`: `Self` of such a capability is not taken as a numeric operand, nor is the literal `0`. Stage 1 repaired this.
- `u64 is below(10)` on a parameter is accepted. On a parameter of a function type and on a result it is `E107`.
- Two uses of `rowFits` prove the position of a voxel: argued here first, and run in stage 2.

## Open questions

- **OQ-P9.1 — Name.** Closed: `Integral` (owner, 2026-12-23).
- **OQ-P9.2 — Built-in types.** `u64` and the other integer types satisfy the laws by construction, as they satisfy the order's (`spec/stdlib.md` Rule S4.8.a). A program's type must prove them. Wrapping types fail `scales`, as they should.
- **OQ-P9.3 — Constants only.** Closed: a parameter is admitted (owner, 2026-12-23), as §4 says.
- **OQ-P9.4 — The falsifier.** Which types it tries for a binder typed by a capability; an input whose operation overflows should be skipped, since the law does not speak of it.
