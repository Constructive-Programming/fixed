# P11 — Metaprogramming: code and props that no one wrote as such

**Status:** Direction decided, 2026-12-26. Level 0 is built, and constants (`spec/type_system.md` Rule 5.13), by a separate decision of the same day. For level 1 (§5) and for derivations in the language (§7) there are proposals of 2026-12-27, not yet agreed. Each level needs a proposal of its own, agreed with the owner, before it is built.
**Decided by the owner (2026-12-26 and 27):** the order of the levels (§3); a compile-time function may run forever, and a limit on steps with a flag stops it (§5); a type asks for a derivation, except `==`, `compare`, `show` and `map`, which stay automatic (§6); derivations should move into the language where they can (§7); syntax macros are not ruled out (§8); data that holds a function of itself does not perform `Diverge` for now, and the proof that a function ends is to be exposed as an attribute (§9).
**Affects (when adopted):** `spec/type_system.md` (Rule 5.13, §7.4, OQ-T5), `spec/properties.md`, `spec/compilation_model.md` (Rule CM5.9, §7.1), `spec/stdlib.md`, `spec/syntax_grammar.ebnf`. The cuts it answers to are 10 to 12 of `docs/feature-matrix.md`.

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
| 1 | Values computed at compile time | constants are built; functions that may not end are proposed (§5) |
| 2 | Derivations that a user writes, which a type asks for | proposed with §7, which needs the same mechanism |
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

Rule 5.13 is narrower and stays as it is until this level is agreed: a constant has no effect, so its body may not perform `Diverge`, and the limit of 5,000,000 steps has no flag. A constant over the limit is computed at each use, with the warning `W115`. That fallback is safe only because a constant is proved to end.

**Proposed** (2026-12-27). No new syntax: the constant stays the only place that asks for a value at compile time, and it is admitted for more bodies.

1. **What the body may perform.** `Diverge`, and the effects by which arithmetic and reads abort: `Overflow`, `DivideByZero`, `OutOfBounds`. The compiler runs the body, so it sees whether one happens. The constant itself still has an empty row: a use of it performs nothing. Everything else stays `E080`.

   ```fixed
   fn gcd(a: u64, b: u64) -> u64 with Diverge + DivideByZero = if b == 0: a else: gcd(b, a % b)
   let step: u64 = gcd(48, 36)     // today E080, twice
   ```

2. **It is computed or it is an error.** A constant whose body performs one of these has no fallback. At the limit, at an abort, and where the evaluation lacks an operation, the package does not compile, and the error names the constant and the reason. A constant without effects keeps the fallback and `W115`.
3. **Where.** The package that declares such a constant computes it, used or not, so an importer never meets the error.
4. **The flag.** `--constant-steps=<n>`, for both kinds of constant, 5,000,000 if not given. As with `--prover-steps`, a program that needs more than the default does not build without the flag. A step is counted on Core before versions are made, so no other flag changes the count; another version of the compiler may.
5. **Arrays.** The evaluation has none, and tables are what the benchmarks would use. This part needs no decision but has to be built.
6. **Not in this level:** a computed value as the argument of a refinement (`T005` today: `x: u64 is low(calc)`, where `calc` calls a function). The evaluation runs in the backend, after the types are checked. To have the value earlier, the functions that a constant calls would be checked and lowered first. It is worth a proposal of its own once a program needs it.

## 6. Level 2: derivations that a user writes

**Decided:** a type asks for a derivation. It does not get one because its structure would allow it. The exceptions are `==`, `compare`, `show` and `map`: every type that can have them has them, as today.

**Proposed:** the request is written on the satisfaction, `T satisfies C by structure`. The syntax and the form of a derivation itself are open (OQ-P11.1).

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

**Proposed:** a derivation is a satisfaction for a structure instead of a type. It gives the step for a field, the end, and the answer for two different variants:

```fixed
structure satisfies Eq:
    fn field(a: F is Eq, b: F, rest: () -> bool) -> bool = if a == b: rest() else: false
    fn end -> bool = true
    fn differ(a: u64, b: u64) -> bool = false      // the positions of two different variants
```

1. The compiler makes the member of a type from it when the type is used at it: a `match` whose case for each variant is `field(a1, b1, () -> field(a2, b2, () -> end))`. This replaces `derivedEq` and stays in the backend, which has the loop over variants already.
2. The bound in `field` says what every field needs. So a generic type has the member where its arguments satisfy the bound, and the check that a recursion ends has the edges it has now.
3. `==`, `compare` and `show` have such a derivation in the prelude and apply to every type. One that a user writes applies to a type that asks for it, `T satisfies C by structure` (§6). `field` of a derivation of one value takes also the name and position of the field.
4. **Laws.** The laws of `==` hold for every type if the step keeps them: reflexive, symmetric and transitive for `rest`, given that the `==` of the field is. That is shown once for a derivation. The prover cannot do it yet: it does not look into a call of the step, and has no lambda. Until then the prelude's are held by construction, as now, with a proof in Lean; a type that asks for a user's derivation proves its laws or assumes them, as for a member it writes.
5. What level 0 states of the derived `==` (Rule P3.2.b) stays as it is.
6. `fold`, `unfold`, `para` and `map` stay in the compiler: they define what a structure is, and their loops are most of `Generated.scala`. A form that makes values, for `clone` of a deep copy, a decoder or `map`, is a later question.
7. A derivation moves only if the programs lose nothing: bounded stack, the first difference ends `==`, the code size, the benchmarks and the counts of `--stats`.

This is the mechanism of level 2, with the prelude as its first user. It needs nothing of level 1, so the two can be built in either order.

## 8. Syntax macros

**Decided:** not ruled out. Nothing is planned. The question comes back when the three levels exist and it is known what they cannot do.

## 9. The proof that a function ends

Gap 1: data that holds a function of itself lets an endless computation into a lane, and the result then depends on the number of threads. A rule was proposed by which a call of such a function performs `Diverge`.

**Decided:** not now. OQ-T5 stays as it is. First the compiler's proof that a function ends is exposed as an attribute.

**Open:** what the attribute looks like, who reads it, and whether a lane asks for it (OQ-P11.3). Gap 1 stays open until then.

## 10. Questions

- **OQ-P11.1 — The form of a derivation.** How Fixed code speaks of the variants and fields of a type it does not know, and how the request is written. §7 proposes the step, the end and the answer for different variants. Open in it: the word `structure`, and whether the laws are shown for the step or for each type.
- ~~**OQ-P11.2 — `map`.** Whether a type asks for it.~~ No, it stays automatic (owner, 2026-12-27).
- **OQ-P11.3 — The attribute for an ending function.** Its name and place, whether it is inferred or written, whether it crosses a package border, and what it says of data that holds a function of itself.
- **OQ-P11.4 — The limit.** What happens when a function that may not end reaches it, the name of the flag, and whether constants use the same one. §5 proposes an error, `--constant-steps`, and yes.

## 11. Next

1. The owner's answer to §5 and §7, which may be built in either order.
2. A proposal for the attribute of §9.
