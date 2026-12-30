# P11 — Metaprogramming: code and props that no one wrote as such

**Status:** Direction decided, 2026-12-26. Level 0 is built, and constants (`spec/type_system.md` Rule 5.13), by a separate decision of the same day. Derivations in the language (§7) are agreed on 2026-12-27; the two members are built (`spec/type_system.md` Rule 7.4.k), and since 2026-12-28 `==`, `compare` and `show` are default bodies of the prelude that use them (`spec/stdlib.md` Rule S4.7.e). Level 1 (§5) is agreed on the same day and built on 2026-12-29.
**Decided by the owner (2026-12-26 and 27):** the order of the levels (§3); a compile-time function may run forever, and a limit on steps with a flag stops it (§5); a type asks for a derivation, except `==`, `compare`, `show` and `map`, which stay automatic (§6); derivations should move into the language where they can (§7); syntax macros are not ruled out (§8); data that holds a function of itself does not perform `Diverge` for now, and the proof that a function ends is to be exposed as an attribute (§9).
**Affects (when adopted):** `spec/type_system.md` (Rules 5.13, 7.4.n, §7.4), `spec/properties.md`, `spec/compilation_model.md` (Rule CM5.9, §7.1), `spec/stdlib.md`, `spec/syntax_grammar.ebnf`. The cuts it answers to are 10 to 12 of `docs/feature-matrix.md`.

Sections say what is **decided** and what is **proposed**. Only the first binds.

## 1. Problem

Fixed has no macros, but much of what runs, and most of what is proved, no one wrote as such: `fold`, `map`, `==` and `show` of a data type, default bodies of capabilities, refinements that a function returns, clones. Metaprogramming here means both this generated code and code that a user writes to be run, or to generate code, at compile time.

Two things were wrong when this was written. The prover knew less about generated code than about the same code written by hand (gaps 28, 29 and 30 of the matrix; level 0 closes them but for a read in a member's body). And how a member is derived is known only to the compiler: `backend/Generated.scala` has more than 800 lines for it (about 100 of them for `show`, `==` and `compare`, the rest for the loops of `fold`, `unfold`, `para`, `map` and the lists), a user can neither read, change nor extend them in Fixed, and no prop speaks of them.

## 2. Principles

These follow from decisions that hold already.

- Facts are props, and the prover uses every prop in scope (P9). Generated code states what it guarantees as props; the prover gets no special case for it.
- What the prover knows is taught in Fixed code, not in the compiler.
- A result does not depend on the machine that compiles.

## 3. The levels

**Decided:** in this order.

| Level | What | State |
|---|---|---|
| 0 | Props on the members that the compiler generates | built |
| 1 | Values computed at compile time | built (§5) |
| 2 | Derivations that a user writes, which a type asks for | decided with §7, which has the same mechanism; built first |
| – | Syntax macros | open, not before the three levels |

## 4. Level 0: props on generated members

It is to close two gaps:

- **Gap 28.** The entries of a member are not read at its call, so `if 0 < i: x.step(i, n)` performs `DivideByZero`, and a `fn` with the same body does not.
- **Gap 29.** The callback of the derived `fold` of a record does not know the invariant of the record. The Lean model says that it may rely on it (`Derived.fold_knows`).

**Decided** (2026-12-27), to be built in this order:

| Part | What | State |
|---|---|---|
| A | A call of a member whose body is known takes the table of that body, as a call of a `fn` does (`spec/effects.md` Rule E3.6.e.4) | built; a read in the member keeps its test (gap 28) |
| B1 | The callback of the derived `fold` and `para` knows the invariants of the value, as a case of a `match` does (Rule E3.6.d, item 2) | built |
| C | What a capability states of its members may be used at a call, also through a bound: the refinement of a result and a prop. A satisfaction that does not establish a refined result is an error. One whose prop is not proved is a warning, and then the prop is not used through a bound | built, `spec/effects.md` Rule E3.6.e and `spec/properties.md` Rule P3.1.a |
| D | The derived `==` states its prop: `a == b` says that each field is equal by the `==` of its type. The report of the props shows it, marked as derived. An `==` written by hand states what the program's own prop says of it (gap 30) | built, `spec/properties.md` Rule P3.2.b |
| B2 | The parameters of a function type may have names, `f: (k: u64, i: u64 is over(k)) -> R`, so that a refinement of one may name another | built, `spec/type_system.md` Rule 6.3.3 |

## 5. Level 1: values computed at compile time

**Decided:**

- A function run at compile time need not be proved to end. A limit stops it, in place of a time-out.
- The limit counts steps, not seconds. A build then does not pass on one machine and fail on another.
- A flag changes the limit.

**Built** (2026-12-29): `spec/type_system.md` Rule 5.13 and `spec/compilation_model.md` Rule CM5.9 have the rules. The fallback of a constant without effects, computed at each use with `W115`, is safe only because such a constant is proved to end.

**Decided** (2026-12-27): items 1 to 6 below, item 6 at the owner's request. No new syntax: the constant stays the only place that asks for a value at compile time, and it is admitted for more bodies.

1. **What the body may perform.** `Diverge`, and the effects by which arithmetic and reads abort: `Overflow`, `DivideByZero`, `OutOfBounds`. The compiler runs the body, so it sees whether one happens. The constant itself still has an empty row: a use of it performs nothing. Everything else stays `E080`.

   ```fixed
   rec fn gcd(a: u64, b: u64) -> u64 with Diverge + DivideByZero = if b == 0: a else: gcd(b, a % b)
   let step: u64 = gcd(48, 36)     // before, E080, twice
   ```

2. **It is computed or it is an error.** A constant whose body performs one of these has no fallback. At the limit, at an abort, and where the evaluation lacks an operation, the package does not compile, and the error names the constant and the reason. A constant without effects keeps the fallback and `W115`.
3. **Where.** The package that declares such a constant computes it, used or not, so an importer never meets the error.
4. **The flag.** `--constant-steps=<n>`, for both kinds of constant, 5,000,000 if not given. As with `--prover-steps`, a program that needs more than the default does not build without the flag. A step is counted on Core before versions are made, so no other flag changes the count; another version of the compiler may.
5. **Arrays.** The evaluation makes, reads and updates arrays, of at most 1 MiB each: tables are what the benchmarks would use.
6. **A computed constant is a literal constant.** Every constant of an integer type or `bool` that the compiler computes is its literal at each use, as `64 * 64` is today (Rule 5.13, item 6). So the prover knows its number, and it may be the argument of a refinement: `x: u64 is low(calc)`, `T005` before. The value is needed before the types are checked, so the compiler works in stages: it compiles the constant with the declarations it reaches, runs it, puts the literal in, and compiles the whole. A constant that depends on a declaration that needs its value is an error, as is one that is needed as an argument and cannot be computed. The interface of a package has the literal, so changing the value changes the interface. The cost is one more run of the front end for each level of dependency, in files that have such a constant.

## 6. Level 2: derivations that a user writes

**Decided:** a type asks for a derivation. It does not get one because its structure would allow it. The exceptions are `==`, `compare`, `show` and `map`: every type that can have them has them, as today.

**Decided** (2026-12-27): the request is a satisfaction without a body, `T satisfies C`. The derivation is the default body that `C` gives its member (§7).

`clone` works this way already: a type asks for it with `T satisfies Clone`.

## 7. Derivations in the language

**Decided:** investigate how to move derivations into the language, so that most of them can be Fixed code.

**Investigated** (2026-12-27), with `==` on four types: a record, a sum of four variants, a list and a tree. Each program compares two values of about a million cells 40 times; the times are medians of seven runs, taken in turn on a machine that did other work. No compiler change was made; the forms are written by hand as a derivation would give them.

| `==` | List: instructions | List: time | Tree: instructions | Recursive types | A long list in 256 KiB of stack |
|---|---|---|---|---|---|
| derived by the compiler | 1.71 × 10⁹ | 0.40 s | 0.97 × 10⁹ | yes | runs |
| written, a `match` in a `match` | 1.66 × 10⁹ | 0.41 s | 1.01 × 10⁹ | yes | runs |
| one generic step per field, `both(a, b, () -> …)` | 1.66 × 10⁹ | 0.44 s | 0.90 × 10⁹ | yes | runs |
| by a representation of nested sums and pairs | 13.7 × 10⁹ | 0.96 s | not measured | no, `T027` | not measured |

What follows:

- **Fixed code costs nothing here.** The written form and the form with a step compile to the same number of instructions as the derived one, within 8 %, the times do not differ by more than the runs of one form do, and the binaries have the same size to 16 bytes.
- **A representation is ruled out.** It is how Haskell's generics work: each type is converted to sums and pairs, and `==` is written for those. The compiler does not remove the conversion (8 times the instructions, 2.4 times the time), and the check that a recursion ends does not see through the conversion. The measured program uses it only for the types that are not recursive.
- **The step covers more than `==`.** `compare` and `show` were written the same way and run. It does not cover a member that makes a value, such as `map`: it only takes values apart.
- **Two things a written `==` lacks.** A written `==` of a generic type needs the bound in the declaration (`data B of (A is Eq)`), where the derived one asks for it at the use. And its laws are proved for each type: they are for the record, and not for a type that holds another type of the program, which has to `assume` them. The derived one holds them by construction.
- **Little code leaves the compiler:** about 100 lines, of the 861. The gain is that a user can read, and write, a derivation.

**Decided** (2026-12-27): a derivation is a default body of a capability that uses a new member of every data type, beside `fold` and `para`. There is no new declaration.

```fixed
cap Eq:
    fn eq(other: Self) -> bool =
        fn field(a: F is Eq, b: F, rest: () -> bool) -> bool = if a == b: rest() else: false
        self.foldFieldsWith(other, field, () -> true, (_, _) -> false)
```

1. `foldFieldsWith(other, field, end, differ)` takes two values of one type apart. For one variant it is `field(a1, b1, () -> field(a2, b2, () -> end()))`; for two, `differ` of their positions. `foldFields(field, end, variant)` takes one value apart: its step is `field(position, name, a, rest)`, and `variant(name, count, fields)` gets the name of the variant, the number of its fields and the fold of them, so that `show` can write `Dot` without parentheses. *(The order of the arguments: owner, 2026-12-27.)*
2. **As built:** the front end writes the body out as a `match` for each type that asks, before names are resolved (`typer/FieldFolds.scala`). This paragraph said before that the backend would make it, in place of `derivedEq`. As a `match` it needs nothing of the typer, the prover or the backends, and a law of it is proved as one of a written body. The automatic `==` will need its bound at the use and not in the declaration (item 3), which this form does not give.
   *The three automatic members, 2026-12-28:* their bodies are in the prelude, and the backend writes each out for the types that a program uses it at, with the step in the place of each field (`backend/Derivations.scala`). So the bound is needed at the use. For a program's own derivation the front end still writes the `match`.
3. The bound in `field` says what every field needs. The step is a generic function that is a value (`spec/type_system.md` Rule 5.1.4, built before `==` moves; owner, 2026-12-27), so it can also be a lambda with the bound in its annotation, `(a: is Eq, b, rest: () -> bool) -> …`. A type with a field that lacks it is an error at the satisfaction. A generic type has the member where its arguments satisfy the bound, and the check that a recursion ends has the edges it has now.
4. `==`, `compare` and `show` stay automatic (§6). The body that a satisfaction writes may use the two members as well. Only the author of a capability can write its default.
5. **The laws are shown once, for the step.** The capability states them as props, with an unknown truth value `r` for `rest()`: `field(a, a, true)`; `field(a, b, r)` equals `field(b, a, r)`; and `field(a, b, r) && field(b, c, s)` implies `field(a, c, t)` where `r && s` implies `t`. With the like for `end` and `differ`, induction over the fields gives the laws for every type. Shown for each type, a wrong step is an error at a type whose author did not write it, and a type that holds another type of the program is not proved at all.
   The prover shows such props since 2026-12-28 (`spec/properties.md` Rule P4.2.b): it reads the body of a named step and takes `rest()` as an unknown. The induction over the fields is the part it has not. A proof in Lean covers the prelude's derivations, and a type that asks for a user's derivation proves its laws itself.
   *Built for `==`, 2026-12-28:* `sameField` in the prelude with its props (`spec/stdlib.md` Rule S4.7.d), and the induction in `formal/Fixed/Derivation.lean`. Two things came out of it. The three laws do not say that every field is compared, since a step that ignores `rest` keeps them; a fourth prop, `sameEach`, does. And `differ` needs no law: `false` is the only choice that keeps transitivity.
   *Built for `compare`, 2026-12-28:* `orderField` with its props (`spec/stdlib.md` Rule S4.8.b), and the induction beside the other. Two laws are enough: the reverse of the reverse way round, and one law of three values in order. Reflexivity follows from the first. That `compare` gives `Equal` exactly where `==` holds is a proof of its own, over both derivations, since the second is another step. The laws leave the order open (largest first, last field first), so `orderEach` says that the first field that is not equal decides.
6. What level 0 states of the derived `==` (Rule P3.2.b) stays as it is.
7. `fold`, `unfold`, `para` and `map` stay in the compiler: they define what a structure is, and their loops are most of `Generated.scala`. A form that makes values, for a decoder or `map`, is a later question.
   `Folding` is asked for (owner, 2026-12-27): `Tree satisfies Folding` without a body. It needs no syntax of its own. The front end writes `fold` and `foldRight` for the type (`typer/PartFolds.scala`, `spec/type_system.md` Rule 7.4.l). They are no default bodies in the prelude, since the step of `foldFields` gets every field and cannot ask whether one is a part. `find` and `foldMap` are default bodies.
   `Parallel` is asked for in the same way (owner, 2026-12-29): `Tree satisfies Parallel` gets `parMap` and `parFoldMap` from its shape (`typer/PartLanes.scala`, `spec/type_system.md` Rule 7.4.m).
8. A derivation moves only if the programs lose nothing: bounded stack, the first difference ends `==`, the code size, the benchmarks and the counts of `--stats`.
   *Checked for the three, 2026-12-28,* on the 242 benchmarks, test programs and examples that link: 192 are the same file, 49 have the same instructions with other registers or numbers, and one (`derived_ord`) is 8 % smaller. Comparing, showing and the counters of `--stats` cost the same. Two rules were needed for it. A `match` that gives each variant back is the value itself; without that the last field of `compare` was no call in tail position, and a list of a million elements overflowed a small stack (`ScalarReplace.same`). And the text of `show` is joined from left to right; as the body is written, a list would have copied its tail four times for each element and not twice. (Since then, on the same day, it is not copied at all: each part is added to one text, `spec/stdlib.md` Rule S4.7.e, item 3.)

This is the mechanism of level 2, with the prelude as its first user. It needs nothing of level 1, and is built before it.

## 8. Syntax macros

**Decided:** not ruled out. Nothing is planned. The question comes back when the three levels exist and it is known what they cannot do.

## 9. The proof that a function ends

Gap 1: data that holds a function of itself lets an endless computation into a lane, and the result then depends on the number of threads. A rule was proposed by which a call of such a function performs `Diverge`.

**Decided first** (owner, 2026-12-26): not now. First the compiler's proof that a function ends is exposed as an attribute.

**Decided** (2026-12-30, by the author on the owner's request to close gap 1; to be confirmed by the owner): **the attribute is the row.** A function without `Diverge` ends; one with it may not. OQ-P11.3 asked four things of the attribute, and the row answers each:

| Question | Answer |
|---|---|
| name and place | `Diverge`, in the row, where every other thing a call may do stands |
| inferred or written | as every effect: inferred for a lambda, written for a `fn`, and an error (`E080`) where it is missing |
| across a package border | it is in the interface already |
| data that holds a function of itself | what takes the function out performs `Diverge` (`spec/type_system.md` Rule 7.4.n) |

A mark of its own, `ends fn` or a line in the interface, would say the same thing a second time, and the two could disagree. Lanes, constants, props and fusion read the row already, so none of them changes.

The rule marks the use of the field, not the call of the function, as was first proposed. A function that has been taken out is an ordinary value: it can be passed to code that knows nothing of the data and called there.

Two more ways to the same loop came up, and one rule covers all three: an effect whose operation gives a function that performs that effect (Landin's knot, with a handler in place of a memory cell), and data behind a capability. On `364d4d2f` each ended in a stack overflow, or never, with no `Diverge` in any row.

## 10. Questions

- ~~**OQ-P11.1 — The form of a derivation.**~~ A default body with `foldFields` or `foldFieldsWith` (§7; owner, 2026-12-27).
- ~~**OQ-P11.2 — `map`.** Whether a type asks for it.~~ No, it stays automatic (owner, 2026-12-27).
- ~~**OQ-P11.3 — The attribute for an ending function.**~~ The row: no `Diverge` (§9; 2026-12-30, to be confirmed by the owner).
- ~~**OQ-P11.4 — The limit.**~~ An error, `--constant-steps`, for both kinds of constant (§5; owner, 2026-12-27).

## 11. Next

1. Derivations (§7), `==` first: the laws of its step as props of the prelude, with the induction in Lean; then its body in the prelude (owner, 2026-12-28). Built for `==`, `compare` and `show`. The laws of the step of `compare` are not stated yet.
2. Level 1 (§5): built. No benchmark uses it yet.
3. ~~A proposal for the attribute of §9.~~ Built, 2026-12-30.
