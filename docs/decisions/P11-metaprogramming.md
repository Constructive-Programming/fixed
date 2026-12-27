# P11 — Metaprogramming: code and props that no one wrote as such

**Status:** Direction decided, 2026-12-26. Of the levels below only constants are built (`spec/type_system.md` Rule 5.13), by a separate decision of the same day. Each level needs a proposal of its own, agreed with the owner, before it is built.
**Decided by the owner (2026-12-26 and 27):** the order of the levels (§3); a compile-time function may run forever, and a limit on steps with a flag stops it (§5); a type asks for a derivation, except `==`, `compare`, `show` and `map`, which stay automatic (§6); derivations should move into the language where they can (§7); syntax macros are not ruled out (§8); data that holds a function of itself does not perform `Diverge` for now, and the proof that a function ends is to be exposed as an attribute (§9).
**Affects (when adopted):** `spec/type_system.md` (Rule 5.13, §7.4, OQ-T5), `spec/properties.md`, `spec/compilation_model.md` (Rule CM5.9, §7.1), `spec/stdlib.md`, `spec/syntax_grammar.ebnf`. The cuts it answers to are 10 to 12 of `docs/feature-matrix.md`.

Sections say what is **decided** and what is **proposed**. Only the first binds.

## 1. Problem

Fixed has no macros, but much of what runs, and most of what is proved, no one wrote as such: `fold`, `map`, `==` and `show` of a data type, default bodies of capabilities, refinements that a function returns, clones. Metaprogramming here means both this generated code and code that a user writes to be run, or to generate code, at compile time.

Two things were wrong when this was written. The prover knew less about generated code than about the same code written by hand (gaps 28, 29 and 30 of the matrix; level 0 closes them but for a read in a member's body). And how a member is derived is known only to the compiler: `backend/Generated.scala` has more than 800 lines for it, a user can neither read, change nor extend them in Fixed, and no prop speaks of them.

## 2. Principles

These follow from decisions that hold already.

- Facts are props, and the prover uses every prop in scope (P9). Generated code states what it guarantees as props; the prover gets no special case for it.
- What the prover knows is taught in Fixed code, not in the compiler.
- A result does not depend on the machine that compiles.

## 3. The levels

**Decided:** in this order.

| Level | What | State |
|---|---|---|
| 0 | Props on the members that the compiler generates | decided on 2026-12-27; parts A and B1 are built |
| 1 | Values computed at compile time | constants are built; functions that may not end are not |
| 2 | Derivations that a user writes, which a type asks for | after 0 and 1 |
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

Rule 5.13 is narrower and stays as it is until this level is proposed: a constant has no effect, so its body may not perform `Diverge`, and the limit of 5,000,000 steps has no flag. A constant over the limit is computed at each use, with the warning `W115`. That fallback is safe only because a constant is proved to end. For a function that may not, the proposal has to say what happens at the limit; an error is the likely answer, as a fallback would move the endless computation into the program.

## 6. Level 2: derivations that a user writes

**Decided:** a type asks for a derivation. It does not get one because its structure would allow it. The exceptions are `==`, `compare`, `show` and `map`: every type that can have them has them, as today.

**Proposed:** the request is written on the satisfaction, `T satisfies C by structure`. The syntax and the form of a derivation itself are open (OQ-P11.1).

`clone` works this way already: a type asks for it with `T satisfies Clone`.

## 7. Derivations in the language

**Decided:** investigate how to move derivations into the language, so that most of them can be Fixed code.

**Proposed:**

- `fold`, `unfold` and `para` stay in the compiler. They define what the structure of a type is, and the others can be written with them.
- `==`, `compare`, `show`, `clone` and `map` become Fixed code in the prelude. `==` is first.
- A derivation moves only if the programs lose nothing: the loops in bounded stack, the reuse in place, the first difference that ends `==`, and the code size. The benchmarks and the counts of `--stats` are compared before and after.

That derivations which every type has can still be prelude code follows from §6: how one is asked for and where it is written are separate questions.

## 8. Syntax macros

**Decided:** not ruled out. Nothing is planned. The question comes back when the three levels exist and it is known what they cannot do.

## 9. The proof that a function ends

Gap 1: data that holds a function of itself lets an endless computation into a lane, and the result then depends on the number of threads. A rule was proposed by which a call of such a function performs `Diverge`.

**Decided:** not now. OQ-T5 stays as it is. First the compiler's proof that a function ends is exposed as an attribute.

**Open:** what the attribute looks like, who reads it, and whether a lane asks for it (OQ-P11.3). Gap 1 stays open until then.

## 10. Questions

- **OQ-P11.1 — The form of a derivation.** How Fixed code speaks of the variants and fields of a type it does not know, and how the request is written.
- ~~**OQ-P11.2 — `map`.** Whether a type asks for it.~~ No, it stays automatic (owner, 2026-12-27).
- **OQ-P11.3 — The attribute for an ending function.** Its name and place, whether it is inferred or written, whether it crosses a package border, and what it says of data that holds a function of itself.
- **OQ-P11.4 — The limit.** What happens when a function that may not end reaches it, the name of the flag, and whether constants use the same one.

## 11. Next

1. A proposal for level 0.
2. The investigation of §7, with `==`.
3. A proposal for the attribute of §9.
