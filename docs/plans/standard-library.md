# The prelude and a standard library in modules

**Status: draft of 2027-01-01, revised the same day after the owner's first answers. Step 2 is built; the rest is not.** It works out item 59 of the [implementation plan](implementation-plan.md): a decision, name by name, of what stays in scope everywhere.

## What there is

`prelude.fixed` has 1,663 lines; on 2026-12-23 it had 682. `io.fixed` has 12 and holds only declarations.

| Part of the prelude | Lines |
|---|---:|
| Text and numbers: parsing, `show`, `BigDecimal`, with their hidden helpers (lines 520 to 1134) | 615 |
| Satisfactions (from line 1237 on) | about 420 |
| Capabilities, data types, effects, functions and the rest | about 630 |

591 lines are in functions whose names begin with `$`. No program can write such a name, so these lines are a matter for who maintains the prelude, not for who uses it.

### Who uses the names

Counted on 2027-01-01 on commit `8a3b30cb`: the files that contain the name outside comments, in 98 programs (`examples/`, `bench/`) and 267 test programs. A file that declares the name itself counts too, so the numbers are upper limits.

| Names | Programs | Tests |
|---|---:|---:|
| `Overflow` | 78 | 137 |
| `List` | 64 | 96 |
| `Decode` | 55 | 3 |
| `Updating` | 32 | 57 |
| `RandomAccess` | 30 | 27 |
| `ParseError` | 23 | 9 |
| `Bits` | 10 | 0 |
| `Grid` | 8 | 11 |
| `Nat` | 9 | 6 |
| `ofSize` | 7 | 0 |
| `ofSides`, `columnOf`, `rowOf` | 4, 2, 2 | 0 |
| `F32s`, `U16s` | 2, 1 | 1, 1 |
| `BigDecimal`, `Json` | 2, 1 | 7, 1 |
| `BitSet`, `BitArray`, `BitComposition` | 1 each | 1, 1, 0 |
| `arithmeticOrNone`, `boundsOrNone` | 0 | 4, 11 |
| `Rounded`, `Hexadecimal`, `BitRotation`, `BitSize`, `SignedBits`, `decodeOrNone`, `decodeOrError` | 0 | 0 |

A member is used without the name of its capability: 48 programs call `parse`, and only tests name `Parseable`.

### Two signs of trouble

- **Too much is in scope.** Six of the eleven examples declare a name that the prelude has, and get `W060`: `Sequencing`, `Folding`, `Filtering`, `Empty`, `Optional`, `Sized`, `Fail`, `Map`, `Json`, `Nat` (item 23 of the implementation plan).
- **Common things are missing.** 69 programs and tests define `upto` and 13 define `indices`, the list of the numbers below `n`. 31 define `readSize`, a number read from a line.

## What a module can do today

Pull request 74, merged on `main` after the commit counted above, added modules with bodies (`Stdlib.compiled`) and the first one, `std.stream`. Rule S1.2 of `spec/stdlib.md` says that a program has a module's names by a `use` alone. Three of its properties limit this plan:

1. **A module is compiled with the prelude.** Moving a name clears the scope of programs. It does not make the compiler faster, and it does not make a program smaller.
2. **All modules share one set of names.** No two modules, nor the prelude, may declare one name. `std.stream` has taken `map`, `filter`, `fold`, `take`, `empty` and `range`, so no other module can have them.
3. **The compiler still finds a moved name.** The table it looks names up in keeps those of the modules. A name that the compiler knows, such as `Grid`, can therefore move.

A satisfaction in a module works without a `use`, as the prelude's do: `Stream satisfies Concat`.
A limit of the compiler, which a program's own data type has too: where a generic type is passed to a function of another
package that is generic over `is Concat`, and the body of the member owns elements, the package is `B005` ("no `Cleanup of A`
evidence"). Inside one package it works.
Not checked yet: a package whose interface names a module's type.

## The direction: methods of capabilities

Owner, 2027-01-01: the library grows by giving capabilities more methods, new capabilities among them, and not by functions of a package that work on one data type. Code names capabilities and does not name `List`.

What follows from it:

- **A module holds capabilities and the types that satisfy them.** A function of its own is the exception: a handler such as `boundsOrNone`, or a generator such as `ofSize`.
- **The shared set of names matters less.** A member belongs to its capability, so `map` of one and `map` of another do not collide.
- **`std.stream` goes the other way.** It has `map`, `filter`, `take`, `fold` and others as functions on the data type `Stream`. Its Rule S4.19.c gives the reason: the members of `Folding` and `Functor` have no row for what a read performs. The missing thing is a capability whose members have that row.
- **Functions of today's prelude to look at again:** `repeatStr` could be a member of `Monoid`. `join` could be one of `Folding`, if a member may ask more of `Part` than its capability does (not checked).

### `indices` and `FoldingSequence`

Owner, 2027-01-01: code calls a member `Self.fn indices(n: u64) -> Self of u64` and does not name `List`. It was first asked for on `Sequencing`, and then put on `FoldingSequence` (D5).

Tried on `8a3b30cb` with a capability `Counted` of the program's own that has this member, satisfied by `List`. Each program folds 5,000,000 numbers to a checksum, and all that ran gave the same answer as `List` does. About 9 MB of peak memory means that no list was built.

| Program | Result |
|---|---|
| `upto(n) -> List of u64`, as today | 9 MB |
| `upto(n) -> is Sequencing of u64 + Folding`, the same body | 9 MB |
| `Counted.indices(n).fold(…)`, where `Counted extends Folding` | 9 MB |
| The same, where `Counted` does not extend `Folding` | `T001`: no member `fold` |
| `total(Counted.indices(n))`, `total` taking `is Folding of u64` | `B005` |
| `Counted.indices(n).map(…)` | `B005` |
| The last two, through `fn upto(n: u64) -> is Counted of u64` | 9 MB |
| A member `generate(n, f)` that takes a function for the elements | 154 MB: it is not fused |
| `Updating.tabulate(n, (i) -> i)`, then `fold` | 40 MB: the array is built |

So the member costs nothing. As built (`spec/stdlib.md` Rule S4.14.e):

1. **The capability.** `cap FoldingSequence extends Sequencing + Folding` (D7). `List` and `Array` say that they satisfy it.
2. **`indices` is a member of `FoldingSequence`, and not of `Sequencing`** (D5). As a requirement of `Sequencing` it broke every type that satisfies `Sequencing`: nine tests failed. A default body does not repair that: a type may satisfy `Sequencing` for one element type alone, as a program's own bytes do, and has no `Self of u64` to give. Such a type cannot satisfy `Folding`, so the question does not arise at `FoldingSequence`.
3. **The choice of a type.** `Self of B` of a bound now has the elements `B`, and what a use requires of `xs.map(f)` holds for `xs` too (`spec/type_system.md` Rule 5.4.c). Before, `map` on a choice point was an error, and `List of String` was accepted for a sequence of `u64`.
4. **What is known of the elements.** They are below `n` (`spec/effects.md` Rule E3.6.d, item 4). Without this, 22 of the 43 benchmarks did not compile, as their reads needed a test.

43 benchmark programs had an `upto` or `indices` of their own and now use the member: 258 lines fewer. Each gives the result it gave, with the same allocations; on the inputs run, the count of instructions differs by less than 0.03%. Two imaging programs, `lodopab_fbp` and `walnut_fdk`, were only compiled, as their measured data is not in the repository. The generated sources of `bench/comparison` (`bench_*.py`, `*.fixed.inc`) use it too, and so do the test programs.

**Who keeps an `upto` of its own** (owner, 2027-01-01): only a test whose subject is an `unfold` that a program writes. Those are the programs `modes/fusion_{generic,order,params,shapes}`, `FusionSuite`, two tests of `ArithmeticRunSuite` (Rule 7.4.b.1, condition 4, and the range of a builder's elements), `ArithmeticSuite` and `RefinementSuite` (what the prover knows of a program's own builder), and `FipSuite` (a `fip` builder). Tests with a list type of their own keep the builder of that type.

**Across packages.** Peak memory of a fold over 5,000,000 numbers, in an application linked with a library compiled apart:

| Fold | Peak memory |
|---|---|
| `FoldingSequence.indices(n)`, folded in the library or in the application | 9 to 10 MB |
| The library's own `upto`, folded in the library | 9 MB |
| The library's own `upto`, folded in the application | 9 MB; 154 MB before item 62 |
| `indices(n)` or `upto(n)`, passed to a `fn` of the library that folds it | 9 to 10 MB; 154 MB before item 62 |

The last two rows fuse since a release link fuses lists across packages (item 62 of the [implementation plan](implementation-plan.md)). Rule 7.4.b.1 still promises the fusion of a program's own builders and consumers in one package only, so `indices`, folded where it is called, is the loop to use in every package. `MultishotLinkRunSuite` tests all rows by their allocations.

**Not done:** `xs.size()` on a sequence whose type is left to the compiler is `B005`, and `xs.clone()`, `xs == ys` and `xs <= ys` are `T022`. The sequence then needs its type, as in `FoldingSequence.indices(n) is List of u64`.

`List` stands on 200 lines of `bench/`, 64 of `examples/` and 394 of the test programs, 266 of them in all with `List.Cons` or `List.Nil`. Some tests are about `List` itself and keep it.

## The rule proposed

A name stays in the prelude if one of these holds:

1. **Syntax, literals, operators or derivation mean it** (`spec/type_system.md` Rule 4.3.g): `Eq`, `Ord`, `Show`, `List`, `Sequencing`, `Tuple`, `Overflow`.
2. **Most signatures need it**: `Optional`, `Result`, `Folding`, `RandomAccess`, `Updating`, `Fail`.
3. **It is an effect that a member in scope performs**: `Decode`, `OutOfBounds`.

Everything else goes to a module. **Members stay where they are**: `x.and(y)`, `x.sin()` and `u64.parse(s)` need no `use`, since a satisfaction is not a name. Only a program that writes the capability as a bound needs the `use`.

## Proposal, name by name

| Names | To | Why |
|---|---|---|
| `Eq`, `StrictPartialOrd`, `PartialOrd`, `Ord`, `Substitutive`, `Order`, `Ordering`, `Boolean`, `Numeric`, `Integral`, `Show`, `Clone`, `Concat`, `Monoid` | stay | rule 1, or a bound of a member that stays |
| `List`, `Tuple`, `Pair`, `Maybe`, `Optional`, `Result`, `Functor`, `Folding`, `Filtering`, `Parallel`, `Sequencing`, `Sized` | stay | rules 1 and 2 |
| `DenseIndex`, `DenseIndexed`, `RandomAccess`, `Updating`, `within`, `Bytes`, `Text` | stay | rule 2 |
| `Overflow`, `DivideByZero`, `Arithmetic`, `OutOfBounds`, `Decode`, `Diverge`, `Fail`, `AffineResource`, `Resource`, `Cleanup` | stay | rule 3 |
| `Parseable`, `Parsed`, `ParseError` | `std.parsing` | item 59; `u64.parse(s)` needs no `use`, see D2 |
| `inspect`, `trace`, `join`, `repeatStr` | stay | small and general |
| `Bits`, `SignedBits`, `BitSize`, `BitComposition`, `BitRotation`, `BitSet`, `BitArray` | `std.bits` | one subject, few programs |
| `Grid`, `Raster`, `ofSides`, `columnOf`, `rowOf` | `std.grid` | one subject, imaging only |
| `LittleEndian`, `U16s`, `F32s` | `std.binary` | binary files only |
| `ofSize`, `indexBelow` | `std.sizes` | item 59; only signatures with proved reads |
| `Json` | `std.json` | one example, which declares its own |
| `Decimal`, `BigDecimal` | `std.decimal` | `Json` needs it; with `Decimal64`, which is in the prelude since pull request 77 |
| `Float`, `Ordered`, `Rounded`, `Hexadecimal`, `Limits`, `ToFloat`, `ToInteger` | `std.numbers` | written only as bounds |
| `ArithmeticError`, `arithmeticOrNone`, `arithmeticOrError`, `boundsOrNone`, `DecodeError`, `Decoded`, `decodeOrNone`, `decodeOrError` | `std.attempts` | only tests use them |
| `Indexed`, `Map` | open | moves with the first real map (`spec/stdlib.md` OQ-S2) |
| `Nat` | `std.nat` | D3 |
| `Empty` | removed | D3 |
| `sameField`, `orderField`, `showField` and their props | hide with `$` | parts of derivation that no program uses |

## Steps

Each step is its own pull request, with `spec/stdlib.md`, the site and the programs changed in it.

1. **Satisfactions for streams.** `Stream satisfies Concat` is built (2027-01-02, D6). The others wait for a decision ([streams](streams.md)).
2. **`FoldingSequence` and `indices`.** Built 2027-01-01, see above.
3. **Find the methods that are missing.** List the functions that programs write on `List`, `Array` and `String`, and give each to a capability, an old or a new one.
4. **Stop naming `List`** in signatures and in code that builds values, where a program is not about `List`. This needs steps 2 and 3, and it shows where the choice of a type is not good enough yet.
5. **Try one module with satisfactions: `std.grid`.** It has data, a capability, generators and a satisfaction, and the compiler knows `Grid` and `Raster` by name. Check a package that exports a `Grid`. Measure the build of a small program before and after. A program that uses a moved name without its `use` gets an error that names the module.
6. **Move the others**: `std.bits`, `std.binary` and `std.sizes`; `std.decimal` and `std.json`; `std.parsing`, `std.nat`, `std.numbers` and `std.attempts`. Remove `Empty`.
7. **Split the file.** The 615 lines of text and numbers become a file of their own, still part of the prelude. No program sees a difference.

## Decisions of the owner

- **D1. The goal.** Answered 2027-01-01: a clear scope is part of it. The direction is methods of capabilities, as above.
- **D2. Parsing.** Decided 2027-01-01: `Parseable`, `Parsed` and `ParseError` move to `std.parsing`. By D4 a call such as `u64.parse("42")` needs no `use`.
- **D3. `Nat` and `Empty`.** Decided 2027-01-01: `Nat` moves to `std.nat`, and `Empty` goes.
- **D4. A member needs no `use` of its capability.** Decided 2027-01-01.
- **D5. `indices`.** Decided 2027-01-01: a member of `FoldingSequence`, for the reason above. Code stops naming `List`.
- **D6. Streams.** Decided 2027-01-02: no capability for streams. There is one type of stream, `Stream.unfold` is already open to any source, fusion and lanes hold of any `codata`, and the names of `std.stream` are in scope by a `use` alone. Instead `Stream` satisfies the capabilities of the prelude that it can, `Concat` today; [streams](streams.md) has what keeps it from the others. This replaces the decision of 2027-01-01, by which the functions were to become members.
- **D7. `Sequencing` and `Folding`.** Decided 2027-01-01: `Sequencing` does not extend `Folding`. A separate capability, `FoldingSequence`, has both.
