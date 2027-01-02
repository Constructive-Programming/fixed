# Fixed Standard Library — Core Types and Capabilities

> Part of the [Fixed specification guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/specification.md) · [documentation guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/README.md).

**Status:** Draft v0.3.80
**Specifies:** the core data types and capabilities Fixed's stdlib provides; the cap-vs-data classification each one takes; the auto-derived satisfactions; the arithmetic effects and their handlers.
**Last revised:** 2027-01-02

**Changes from v0.3.79.** New Rule S4.19.e (owner's decision of 2027-01-02): `Stream satisfies Concat`. Streams get no capability of their own. Rule S1.2: a satisfaction in a module.

**Changes from v0.3.78.** New Rule S4.19.d (owner's decision of 2027-01-01): `parFoldMap` of a stream.

**Changes from v0.3.77.** (User's requests of 2027-01-01.) §4.9: new `cap FromDecimal`, which a literal with a point or an exponent calls at a type other than `f32` and `f64`: `1.25` is `fromDecimal(125, -2)`, and a literal of more digits than an `i64` has is `fromText`. `Decimal64`, `BigDecimal`, `f32` and `f64` satisfy it, and a program's type may. At a type without it the literal is `T010`, also at a type parameter bounded by `Numeric` alone; before, it was accepted there and was `B005` at each instance but `f32` and `f64`. A type has literals where it satisfies `FromInteger`, no longer where it satisfies `Numeric`, so `BigDecimal` and a type parameter bounded by `Decimal` have them, and `-0` at a type without `negate` is 0. New Rule S4.9.o: `roundTo(places)` of `cap Rounded`; `Decimal64` satisfies `Rounded`, so `f"$price%.2f"` is `1.50` (Rule S4.10.c), and Rule S4.20.h says why it has no `quantize` and no `sameQuantum`. New Rule S4.9.p: `cap Precision`, the numbers that a type which rounds has; what the prover shows to be exact by them performs nothing (`spec/effects.md` Rule E3.6.k; Rules S4.9.j, S4.20.c, S4.20.f and S4.20.g). Rule S4.9.k.1: `ordered` with a constant for a factor. New Rule S4.15.g.

**Changes from v0.3.76.** New Rule S4.14.e (owner's decisions of 2027-01-01, `docs/plans/standard-library.md`): `cap FoldingSequence extends Sequencing + Folding`, with `indices(n)`, the numbers below `n`. `List` and `Array` satisfy it.

**Changes from v0.3.75.** The effect `Rounding` (owner's decisions of 2026-12-31, `spec/effects.md` Rule E3.6.k). §4.13: the effect, its place in `Arithmetic`, and the functions `rounded` and `nearest`. The requirements that may round declare it: `fromI64`, `add`, `sub`, `mul`, `div` and four `checked…` members of `Numeric` (§4.9), `sqrt`, `sin`, `cos`, `exp`, `log` (Rules S4.9.h and S4.9.i), `toF64` and `toF32` (Rule S4.9.j), `parse` (Rule S4.9.b), and `fromU64` and `fromF64` of `Decimal` (§4.15); `rem` declares `Overflow` and `DivideByZero`. `f32`, `f64` and `Decimal64` perform it, the integer types and `BigDecimal`'s own values do not. Rule S4.15.f: `Decimal` is no longer named by the rule that asks a program to choose; that one of the candidates rounds is what decides, for every capability.

**Changes from v0.3.74.** New §4.20: `data Decimal64`, IEEE 754-2008 decimal64 written in Fixed in the prelude, one `u64` in the binary-integer encoding, with `Eq`, `Substitutive`, `Ord`, `Show`, `Limits`, `Numeric` and `Decimal`. It has no NaN, infinity or negative zero; an operation that overflows performs `Overflow`. §4.9: the new `cap FromInteger` holds `fromI64`, and `Numeric` extends it, so a type that satisfies `Numeric` and `Decimal` has one `fromI64` (before, `Numeric.fromI64` and `Decimal.fromI64` were two members of one name, `E067` where both met); the table of `Numeric` holds `fromI64` last. §4.15: `cap Decimal` extends `FromInteger + Parseable + ToFloat` and may round; the new `cap ExactDecimal extends Decimal` promises every digit, and `BigDecimal` satisfies it (Rule S4.15.f). Through a bound, `fromI64` declares `Overflow`, as through `Numeric`; a call on `BigDecimal` or `Decimal64` performs what the prelude's body performs, so `fromI64` nothing (`spec/effects.md` Rule E3.6.c). §4.9: an operator or a literal at a data type that satisfies `Numeric` has the row of the member it runs, where it had the requirement's. `toF64` of a `Decimal` is `ToFloat`'s, an `f64`, infinite of the value's sign beyond the largest finite one, where it was `none`; `toF32` is new. `Json.Number`'s choice point has two candidates, `BigDecimal` and `Decimal64`, which give different results, so the program chooses (§3.2; `spec/type_system.md` Rule 6.5.5.a, `E064`). §5: `Decimal64` is a candidate at a choice point bounded by `Numeric`, `Parseable`, `ToFloat`, `Limits` or `Decimal`.

**Changes from v0.3.73.** New §4.19 (owner's request of 2026-12-31): the module `std.stream`, the first module of the library that is written in Fixed. New Rule S1.2: what such a module is.

**Changes from v0.3.72.** New Rule S4.14.d (owner's decision of 2026-12-30): the generator `ofSize`.

**Changes from v0.3.71.** New Rule S4.16.j (owner's decision of 2026-12-30): `U16s` and `F32s`, bytes read as numbers by position.

**Changes from v0.3.70.** Rules S4.16.f and S4.16.i (owner's decision of 2026-12-30): the signature of `Grid.tabulate` states the sides of its result, with the new generator `ofSides`, in place of the law `built` of `Grid`. A grid type whose `tabulate` is not shown to give the sides it takes is `E107`, and there is no `assume` for it.

**Changes from v0.3.69.** Rules S4.16.f and S4.16.i (owner's decision of 2026-12-30, `docs/plans/proved-reads.md`): `Grid` has the law `built`, so the sides of what its `tabulate` builds are known on every type. A grid type whose `tabulate` does not give the sides it takes is `E102`, or `E112` where the compiler cannot tell.

**Changes from v0.3.68.** Rules S4.16.c and S4.16.f (owner's decision of 2026-12-30, `docs/plans/proved-reads.md`): the signature of `tabulate` states the positions it passes, with the new generator `indexBelow`, so a type that writes its own passes positions only (`E107` otherwise). Rule S4.16.e: a read at such a position performs no `OutOfBounds`, whatever type is built.

**Changes from v0.3.67.** Rule S4.16.e (owner's decision of 2026-12-30, `docs/plans/proved-reads.md`, stage 2): a read whose position is proved performs no `OutOfBounds`, on every type.

**Changes from v0.3.66.** Rules S4.16.b and S4.16.i (owner's decision of 2026-12-30, `docs/plans/proved-reads.md`, stage 1): `validIndex` is a law that a satisfaction has to discharge, `E112` where it stays open (before, `W116`), and the compiler shows it of the bodies of `get` and `size`. An `at` that a type writes itself has a value at each position, or is `E112`.

**Changes from v0.3.65.** Rule S4.16 (owner's decision of 2026-12-29): `validIndex` left open is `W116`; before, nothing reported it. Rule S4.9.n: the laws of `BitSet` are checked for a program's own provider (`spec/properties.md` Rule P3.1.b).

**Changes from v0.3.64.** Rule S4.9.n (new; owner's decision of 2026-12-29, `docs/plans/bit-set.md`): `cap BitSet`, a set of small numbers as places and not as bits, on `u32`, `u64` and the new data type `BitArray`, which has any number of places. §5: `BitArray` declares its `Eq`, and a program that replaces a member of `BitSet` on one of the three gets `W113`.

**Changes from v0.3.63.** Rule S4.16.g (owner's request of 2026-12-30, gap 28 of `docs/feature-matrix.md`): a call of a member runs a version of its body without the tests that the call proves, as a call of a `fn` does. Before, the body of a member kept every test.

**Changes from v0.3.62.** Rule S4.18: `parMap` and `parFoldMap` take arrays of strings and of records with strings, where the function keeps no part of its argument (`spec/memory_management.md` Rule PR8.5). Before, they were `E113`.

**Changes from v0.3.61.** Rule S4.9.k (owner's decision of 2026-12-30): `Integral` gives laws and no range. What v0.3.61 said, that a type that satisfies it is a range of integers with 0 to 127, is withdrawn: `Integral` removes no effect (`spec/effects.md` Rule E3.6.e.13).

**Changes from v0.3.60.** Rule S4.9.k (gap 6 of `docs/feature-matrix.md`): a type that satisfies `Integral` is a range of integers with 0 to 127, on which the prover relies in generic code. Withdrawn in v0.3.62.

**Changes from v0.3.59.** Rule S4.18.b: the compiler may regroup a `foldMap` over a range or an array (`spec/quantities.md` Rule Q5.13.a, site 3).

**Changes from v0.3.58.** Rules S4.14.b and S4.14.c (new) and Rule S4.16.c: `Array of A` satisfies `Sequencing` for every `A` it can hold. Before, only `Array of u8` did, and `cons`, `empty`, `head` and `tail` at another element were `B005`. The tail given to a `cons` may be a sequence of any type and of any element. Before, one of another type than the result gave wrong values or stopped the program where its elements were not `u8`, and so did a `cons` with a body that reads its tail.

**Changes from v0.3.57.** §4.18 and Rule S4.9.m: `fold`, `foldRight` and `foldSetBits` declare `init` as `consume` (`spec/quantities.md` Rule Q7.6.c.1). A satisfaction that writes them needs no change. `foldMap` cleans what it has combined where its function aborts.

**Changes from v0.3.56.** Rule S4.18.c (owner's decision of 2026-12-29): a type of the program whose shape can be shared out writes `Tree satisfies Parallel` and no bodies (`spec/type_system.md` Rule 7.4.m).

**Changes from v0.3.55.** §4.18: `cap Parallel` is built. The built-in array satisfies it, and with it `Folding` and `Functor`. New Rule S4.18.c: a type satisfies `Parallel` only where its own shape can be shared out, so `List` does not.

**Changes from v0.3.54.** New Rule S4.7.f (owner's request of 2026-12-29): `==`, the order and `show` of the built-in array are derived from its elements, for an element of any type. Before, they were `B005` for another element than `u8`, and `Array of f64` was said to have an `==`, which was `B005` at its use; it is `T010` now. `Array of u8` has a `show`; the bound `Bytes` does not name it (`Bytes + Show`). Rule S4.16.c follows.

**Changes from v0.3.53.** Rules S4.16.c and S4.16.d: the built-in array holds an element of any type but a resource, records and strings included. Before, one that is no immediate was `B005`. A little-endian read of an array whose elements hold references aborts. `==`, `compare` and `show` on an array of another element than `u8` are `B005`; before, the program crashed.

**Changes from v0.3.52.** Rule S4.9.m (new; owner's decision of 2026-12-29, `docs/plans/bit-manipulation.md`): five pure fixed-width bit capabilities — `Bits`, `SignedBits` (extends `Bits`), `BitSize`, `BitComposition` (extends `BitSize`), and `BitRotation` — provided on all eight built-in integer types (`SignedBits` on signed integers only), independent of `Numeric` and `Integral`. `Boolean.not` is preserved on `bool`; `bitIndex(i)` returns `false` at or above width `W`; `foldSetBits` is an effect-polymorphic low-to-high fold of one-hot `Self` masks; shifts are total on `u64` distances; §5: none of the five may be replaced on a primitive (`E066`).

**Changes from v0.3.51.** New Rule S4.14.a (owner's decisions of 2026-12-29): the number of elements has one name, `size`, the member of `Sized`. `Sequencing.length` is gone, and `Sequencing` does not extend `Sized`: a function that needs both asks for both. A `List` satisfies `Sized`, which promises no cost. `size` performs nothing; `length` declared `Overflow`, so that no prop could use a list's length. The elements of `Json.Array` satisfy `Sized` too. Rule S4.16.i: a size that reads itself is not known; before, the compiler did not end.

**Changes from v0.3.50.** Rule S4.8.b (new; `docs/decisions/P11-metaprogramming.md`, §7): the three props of `orderField`, the step of `compare` over the fields of a value.

**Changes from v0.3.49.** Rule S3.7.c (owner's decisions of 2026-12-28, which replace D2): `Ascii` and `String.fromAscii` are gone. `String.fromUtf8` performs no `Decode` where the prover shows that its bytes are `ascii()`, or where they are the bytes of a `String`.

**Changes from v0.3.48.** Rule S4.10.c (new; owner's decisions of 2026-12-28): `f"…"` with the layouts of C, and the members that it calls: `fixed` and `scientific` of `cap Rounded`, `hex` of `cap Hexadecimal`, `padLeft` and `padRight` of `cap Text`.

**Changes from v0.3.47.** Rule S4.10.b (new; owner's request and decision of 2026-12-28): string interpolation, `s"…"`, `raw"…"` and a program's own prefixes. §5: the message of `trace` and `unreachable` with values is `trace"…"`.

**Changes from v0.3.46.** Rule S4.7.e, item 3 (owner's request of 2026-12-28): the derived `show` adds each part to the text so far, so its time is linear in the length of the text.

**Changes from v0.3.45.** §4.9 and §4.10 (`docs/plans/runtime-into-fixed.md`, step 6): the prelude parses and shows floats in Fixed, one text for every target. Rule S4.10.a (new) states the text of a float, which programs already got. No result changes.

**Changes from v0.3.44.** §4.10 (`docs/plans/runtime-into-fixed.md`, step 5): the prelude writes the `show` of the integers, `bool` and `char` in Fixed; only that of the floats is provided by the compiler and the runtime. No result changes.

**Changes from v0.3.43.** §4.15 (`docs/plans/runtime-into-fixed.md`, step 4): the members of `BigDecimal` are written in Fixed in the prelude, and no longer provided by the compiler and the runtime. The digits of a `Large` are an `Array of u8`. A program can build a `Large` where it tests `largeCanonical` first (Rule S4.15.a). No result changes.

**Changes from v0.3.42.** Rule S3.7.c (new; owner's decisions of 2026-12-28, `docs/plans/runtime-into-fixed.md`, D1 and D2): `text.bytes()` reads a string's bytes without a copy, and `String.fromAscii` makes a string of `Ascii` values without a test. `trim`, `trimAscii` and the parsing of integers are written in Fixed in the prelude. No result changes.

**Changes from v0.3.41.** Rule S4.16.c: the built-in array holds `char` and every data type that is an immediate, such as an enumeration or `Maybe of u8`. Before, it was `B005`.

**Changes from v0.3.40.** Rule S4.7.e (new; owner's decision of 2026-12-28, `docs/decisions/P11-metaprogramming.md`, §7): the derived `==`, `compare` and `show` are default bodies of the prelude. No program changes its result.

**Changes from v0.3.39.** Rule S4.7.d (new; owner's decision of 2026-12-28, `docs/decisions/P11-metaprogramming.md`, §7): `sameField`, the step of `==` over the fields of a value, and its four props.

**Changes from v0.3.38.** Rule S4.9.k (owner's request of 2026-12-27): six laws of `wrappingAdd` and `wrappingMul`. Rule S4.18.b: the prover reads `zero` and `combine`, so it proves the laws of a monoid or refutes them.

**Changes from v0.3.37.** §4.18 (owner's decisions of 2026-12-27): `cap Monoid` is built, and `Folding` gets `foldMap`, with a default body. `find` has one too. `parFold` is now `parFoldMap`. `String` and `Order` satisfy `Monoid`. Rule S4.18.b: a type owes the laws of `Monoid` (`E112` until assumed).

**Changes from v0.3.36.** Rule S4.9.j (owner's request of 2026-12-26): how a `u64` is converted to and from a float. No value changes.

**Changes from v0.3.35.** Rule S4.16.c (owner's request of 2026-12-26): the built-in array holds `bool`, one byte for each element. Before, it was `B005`.

**Changes from v0.3.34.** Rule S4.9.l (new; owner's request of 2026-12-26): `ToInteger` converts between the integer types. A conversion to a type that has every value of the source performs nothing, and any other performs `Overflow`, which the prover can remove. §5: its members cannot be replaced on a primitive (`E066`).

**Changes from v0.3.34.** §4.18 (owner's decision of 2026-12-26): the function `both` is gone; `par` before a call takes its place, for two to eight arguments (`spec/quantities.md` Rule Q5.13.e.1).

**Changes from v0.3.33.** §4.18 (new; owner's decision of 2026-12-25; not built): `cap Parallel`, `cap Monoid` and `both`.

**Changes from v0.3.32.** Rules S4.16.c, S4.16.e and S4.16.f (owner's request of 2026-12-24): `Updating` has the laws `built`, `kept` and `ended`, and `Grid` the law `kept`, which each satisfaction proves or assumes (new Rule S4.16.i). The coordinates of `Grid.set` are refined by the new generators `columnOf` and `rowOf`, and it no longer performs `OutOfBounds`. The body of a satisfaction takes the refinements of `set` as premises.

**Changes from v0.3.31.** Rule S4.16.c (owner's decision of 2026-12-24): the index of `Updating.set` is refined, `index: I is within(self)`, for an `Integral` index type. `set` no longer performs `OutOfBounds`: a call proves that its index is a position, or is `E107`. The prelude has the generator `within`. Rule S4.16.h speaks of reads only.

**Changes from v0.3.30.** Rule S4.16.b: on the built-in array too, `at` is the prelude's body, which the compiler puts in the place of the call, and the abort names the call's position. No program changes its result.

**Changes from v0.3.29.** Rule S4.9.k (`docs/decisions/P9-algebraic-props.md`, stage 5): `Integral` has five laws of `/` and `%`, which a type that satisfies it discharges too. Rule S4.9.k.1: the prover reads a product of sums by `distributes`, and a quotient and a remainder by those five.

**Changes from v0.3.28.** Rule S4.9.k.1 (new; `docs/decisions/P9-algebraic-props.md`, stage 4): four props of the prelude over `Integral`, which give the prover what it knows of products.

**Changes from v0.3.27.** Rule S4.9.k (new; `docs/decisions/P9-algebraic-props.md`, stage 1): `Integral`, a tag over `Numeric` and `Ord` with the laws of the integers; the integer types satisfy it.

**Changes from v0.3.26.** Rule S3.7.a (`docs/plans/phase-5.1-numeric-arrays.md`, slice S12): `Console.writeByte` writes a byte to standard output. Rule S4.9.j: `Float` gains `truncateToU8` *(author's choice of both names)*.

**Changes from v0.3.25.** Rule S4.16.e (`docs/plans/phase-5.1-numeric-arrays.md`, slice S11): `u16Le` and `f32Le` have no test where the value's last byte is proved in range.

**Changes from v0.3.24.** Rules S4.16.e and S4.16.f (`docs/plans/phase-5.1-numeric-arrays.md`, slice S10): the positions that `tabulate` passes are below 2^63. Rule S4.16.b: `tabulate` stops the program where its array does not fit in memory, before it calls `f`.

**Changes from v0.3.23.** Rule S4.9.j: a truncation under conditions that bound the float has no check (`spec/effects.md` Rule E3.6.e.7), and Rules S4.16.e and S4.16.f read an index that comes from one.

**Changes from v0.3.22.** Rule S4.16.h (new; `docs/plans/phase-5.1-numeric-arrays.md`, slice S7): a read or a `set` at an index already read has no test. Rule S4.16.g: a version leaves out arithmetic checks too (`spec/effects.md` Rule E3.6.e.6), and a call past the second version runs the nearest one.

**Changes from v0.3.21.** Rule S4.16.f (`docs/plans/phase-5.1-numeric-arrays.md` §4.5): `Raster` has the invariant `full`, so its constructor is checked where a program calls it, and a `Raster` read makes no test that the compiler proves. Rules S4.16.e and S4.16.g hold for a grid's reads.

**Changes from v0.3.20.** Rule S4.16.g (new; the same slice): a read proved at a call has no test in the version of the callee that call runs.

**Changes from v0.3.19.** Rule S4.16.e (the same slice): a position in rows, `y * n + x`, is in what the prover decides.

**Changes from v0.3.18.** Rule S4.16.e (slice S5b of `docs/plans/phase-5.1-numeric-arrays.md`): an index may be an `if` or a `match`.

**Changes from v0.3.17.** Rule S4.16.f (`docs/plans/phase-5.1-numeric-arrays.md` §4.5; owner's choice of 2026-12-22): the prelude's `Grid of A`, values by column and row, and its satisfier `Raster of A`, written in Fixed over the packed array. Rule S4.16.c: the built-in array works in code that does not know its element type.

**Changes from v0.3.16.** Rule S4.16.e (`docs/plans/phase-5.1-numeric-arrays.md`, slice S5): a read of the built-in array whose index the prover shows in range compiles without a test. Its row keeps `OutOfBounds`.

**Changes from v0.3.15.** Rules S3.7.a and S4.16.d (`docs/plans/phase-5.1-numeric-arrays.md` §4.4, slice S3; owner's decisions D5 of 2026-12-20 and D7 of 2026-12-21): `Bytes` is no longer a built-in type but the prelude alias `type Bytes = RandomAccess of (u8, u64) + Sequencing of u8 + Eq + Ord + LittleEndian`, which selects the built-in `Array of u8`; the spellings `b: Bytes` and `Bytes.cons(…)` keep working (`spec/type_system.md` Rule 5.8.a). The new capability `LittleEndian` reads a `u16` or an `f32` at a byte offset. `Console.readAll` reads the rest of standard input as `Bytes`.

**Changes from v0.3.14, third part.** State of the implementation of Rules S4.16.a and S4.16.c (`docs/plans/phase-5.1-numeric-arrays.md` §4.2, slice S2): the prelude's built-in `Array of A`, for an integer or float `A`, satisfies `RandomAccess of (A, u64)` and `Updating of (A, u64)`, and a bound of those capabilities selects it.

**Changes from v0.3.14, second part.** Rules S4.16.b and S4.16.c (`docs/plans/phase-5.1-numeric-arrays.md`, slice S2; owner's agreement of 2026-12-20, D6 of that plan): `DenseIndexed` gains `at`, which aborts with the new prelude effect `OutOfBounds` where `get` gives `none`, and `boundsOrNone` handles it; the new capability `Updating` declares `tabulate` and `set`. A prelude capability may now have both props and default bodies.

**Changes from v0.3.14.** Rule S4.16.a (`docs/plans/phase-5.1-numeric-arrays.md`, slice S2.0; owner's decisions of 2026-12-19, D1 of that plan, and of 2026-12-22 on cost props): the prelude declares `RandomAccess of (A, I)`, which extends `DenseIndexed of (A, I)` and adds no member. Its cost law, `steps(get) is O(1)`, waits for cost props.

**Changes from v0.3.13.** Rules S4.9.i and S4.9.j (`docs/plans/phase-5.1-numeric-arrays.md`, slice S1; the names are the author's choice, decision D3 of that plan): `Float` gains `sin`, `cos`, `exp`, `log` and `floor`, with no effect, and `truncateToI64` and `truncateToU64`, which overflow on NaN and out of range; the new prelude capability `ToFloat` gives every numeric type `toF64` and `toF32`. A program's `satisfies Float` writes all fifteen members (`T010` lists the missing ones). The `amdgcn` target refuses `sin`, `cos`, `exp` and `log` of an `f64` (`B004`).

**Changes from v0.3.12.** §4.12: the cost contracts are deferred to a future release with cost props (owner's decision of 2026-12-22).

**Changes from v0.3.11.** §4.11: nothing copies implicitly for a `fip fn`; a program that keeps a value copies it itself (item 71).

**Changes from v0.3.10, twenty-eighth part.** §4.1, §4.5 (owner's decision of 2026-12-16, "point 2: B"; the coordinator's queue, item 54): `isDefined`, `orElse` and `not` are in the prelude with these default bodies and run on the prelude's types (`Maybe`, `bool`, whose `not` is the machine's), on a program's satisfier that writes none, and on one that writes its own; `!a` on a type other than `bool` that satisfies `Boolean` is `a.not`, of `a`'s type. A program's own member of one of these names on a type that also satisfies `Optional` or `Boolean` makes the call by name `E067`.

**Changes from v0.3.10, twenty-seventh part.** §4.13: `widen` says it is not built, as `docs/plans/implementation-plan.md` row 22 did.

**Changes from v0.3.10, twenty-sixth part.** Rule S4.9.f: a member of `Float` on a float literal whose type is not yet known (`(1.5).isNaN()`, `z.sqrt()` with `let z = 2.0`) is found, and bounds the literal by `Float` (`spec/type_system.md` Rule 5.7); before, it was not found (coordinator's queue, item 51).

**Changes from v0.3.10, twenty-fifth part.** Rule S4.9.h (owner's decision of 2026-12-01, evening, items 18 and 19; the coordinator's queue, item 50): `x.sqrt()`, `x.abs()` and `f64.pi` (and `f32`'s) are required members of `Float`, as IEEE 754 gives them, with no effect; the examples' `builtin.sqrt`, `builtin.abs` and `builtin.pi` become these. A program's `satisfies Float` without them is `T010`, and a program's own member of one of these names on a float makes the call `E067`.

**Changes from v0.3.10, twenty-fourth part.** Rule S4.9.d: a variant pattern of another type than the one chosen (`Parsed.Ok` where the program's `Outcome` is chosen) matches the chosen type's variant that implements the same constructor requirement (`Ok as ok`, `Good as ok`), where one capability pairs all the variants of the two types; it was `B005` (coordinator's queue, item 34).

**Changes from v0.3.10, twenty-third part.** §4.9: a program's data type that satisfies `Numeric` takes the operators, both bound forms and integer literals (coordinator's queue, item 28), and the six `checked…` members have their default bodies, which such a type runs where its block does not write them; before, it was `T010` (item 30).

**Changes from v0.3.10, twenty-second part.** Rule S4.9.d: a variant pattern on a parameter typed by the bound (`r: is Result of (ParseError, i8)`, or `r: R is Result of …`) binds at the bound's arguments, as on a `let`, a field or a call's result; it was `T002` (coordinator's queue, item 19); and such a `match` covers the variants of the pattern's type (Rule M6.1): `Parsed.Ok(v)` alone is `T020` `missing case Parsed.Err(_)`, where before a value typed by bounds counted as covered and the program read the wrong cell at run time; a bound that leaves the pattern's arguments open stays `T002`.

**Changes from v0.3.10, twenty-first part.** Rule S4.9.d: a pattern whose type two satisfactions of the bound give differently is `T011` (coordinator's queue, item 15, *author's choice*).

**Changes from v0.3.10, twentieth part.** Rule S4.15.b: `D.parse(text)` and `Decimal`'s other static members through a bound (`D is Decimal`) run as on `BigDecimal` (coordinator's queue, item 14).

**Changes from v0.3.10, nineteenth part.** §5: a static member through a bound (`T.parse(s)`) is built; it was `B005`. Rule S4.9.d: a variant pattern of the chosen type on any value typed `is Result of (E, A)`, a static member's anonymous result too, binds at those arguments.

**Changes from v0.3.10, eighteenth part.** §5: a replaced static member (`Parseable.parse`, `Boolean.yes`) is built, `W113` in place of `B005`; a block whose default loses to another block's written body is not `W113`; the `E066` of `Numeric` on a float is the owner's decision of 2026-12-03, item 13.

**Changes from v0.3.10, seventeenth part.** §5: a program's satisfaction that replaces a built-in member of a primitive or prelude type (owner's decision of 2026-12-01, evening, item 12): the program's member is the type's on every path, with `W113`; `Numeric`, `Limits` and `Float` on a primitive stay `E066`; a static member is not built (`B005`).

**Changes from v0.3.10, sixteenth part.** Rule S4.8.a: the definitions of `eq`, `lt`, `le` and `compare` are found by the member's identity in a block of any capability, a program's capability's default included; a written `compare` in a block of a program's capability that extends `Ord` defines `<` and `<=` as in a block of `Ord`.

**Changes from v0.3.10, fifteenth part.** Rule S4.8.a: an `eq`, `lt`, `le` or `compare` given by a program's capability's default runs that default; it is no longer `B005`.

**Changes from v0.3.10, fourteenth part.** Rule S4.9.f (item 11): `==` and `!=` on a float that a satisfaction of the program gives `Eq` are legal and run its `eq`; `<=` and `>=` on one given `PartialOrd` run its `le`; without one they are `T010`, literals included.

**Changes from v0.3.10, thirteenth part.** Rule S4.8.a: a satisfaction declares an `eq` or order by the members it gives a body, matched by identity, a program's capability's default among them (`B005` in the backend); Rule S4.9.f: such a default on an integer, `char`, `String` or `bool` is `E066`, on a float its laws are owed.

**Changes from v0.3.10, twelfth part.** Rule S4.9.f: a float's block that reaches `Substitutive` is `E109` alone, without `W112`; the `E066` of a restated `eq`, `lt`, `le` or `compare` on another primitive matches the member by identity.

**Changes from v0.3.10, eleventh part.** Rule S4.9.f (owner's decision of 2026-12-01, evening, item 10): a program's own satisfaction of `Eq`, `PartialOrd`, `Ord` or `Substitutive` on a float is allowed; its laws are obligations under Rule S4.8.a, none by construction; what it writes is what the operators run; the block is `W112`, and a block that reaches `Substitutive` is `E109`.

**Changes from v0.3.9.** Rule S4.8.a (owner's decision of 2026-12-01, evening, items 1 and 3): `Eq` carries the laws of an equivalence (§4.7); the laws of a declared order or `eq`, proved or assumed, are premises at the type; the laws of a declared order are decided from the bodies of `eq`, `lt`, `le` and `compare`; a law not decided is `E112` until the program writes `assume prop <law>` in the satisfaction.

**Changes from v0.3.10, tenth part.** Rule S4.7.b: a law that stands for the substitution of `==` or a written order may not be proved through `Substitutive` (`E109`); the note on a `compare` whose `Ordering` carries more than the variant.

**Changes from v0.3.10, ninth part.** §4.8 (item 9): the componentwise order on a pair written out as the example of a `PartialOrd` that is not total.

**Changes from v0.3.10, eighth part.** Rule S4.7.b (owner's decision of 2026-12-01, evening, items 5 and 9): a declared `Substitutive` beside a written order is no longer `E109`; `lt`, `le` and `compare` read the structure as `eq` does, where the type satisfies `PartialOrd`, their substitution resting on the laws of the order. Rule S4.8.a: `assume prop` of a law that holds by construction is `W108`.

**Changes from v0.3.10, seventh part.** Rule S4.9.f (item 9): `f32` and `f64` satisfy `StrictPartialOrd`; `<` and `>` on a plain float are `ieeeLt`; `==`, `!=`, `<=`, `>=` stay `T010`.

**Changes from v0.3.10, sixth part.** §4.8 (item 9): a type that writes `lt` and no `le` gets `le` as `a == b || a < b`, with `nonStrict` by construction; a written `lt` beside `compare` is what `<` runs.

**Changes from v0.3.10, fifth part.** §4.8 (owner's decision of 2026-12-01, evening, item 8): the law `consistent` of `Ord`, discharged by a type that writes `compare` beside `lt` or `le`.

**Changes from v0.3.10, fourth part.** §4.8, Rule S4.8.a (owner's decision of 2026-12-01, evening, item 9): three tiers, `StrictPartialOrd` (`lt`, `irreflexive`, `transitive`, no `Eq`), `PartialOrd extends StrictPartialOrd + Eq` (`le`, `nonStrict`, `congruent`, `congruentRight`), `Ord` (`compare`, `total`); `<` and `>` ask for the first, `<=` and `>=` for the second; the laws `reflexive`, `antisymmetric` and `transitive` of `<=` are no longer stated; a type that declares a lower tier derives no higher one.

**Changes from v0.3.10, third part.** Rule S4.7.b: a reader's prop covers the member its call resolves to, by identity; the type the prop compares must be `Substitutive`.

**Changes from v0.3.10, second part.** Rule S4.7.b (item 6 as amended): reads of a declared `Substitutive` type's structure are found by their site; one not on a parameter of its owner, or inside a lambda, is `E109` there; a reader's prop proved through `Substitutive` is no evidence.

**Changes from v0.3.10.** §4.7.a, Rule S4.7.b (owner's decision of 2026-12-01, evening, item 6): a member served by a derived field accessor, a member of another type that reads the structure, a function over a holder and a nested pattern are readers; the premise `Substitutive[N]` at a bound is offered at every type, but in a unit where a declared one has arguments or a derived member that takes a function.

**Changes from v0.3.8, third part.** Rule S4.15.d (owner's decision of 2026-12-01, evening, item 7): the laws of `BigDecimal`'s order are premises, `assumed` and trusted from the runtime, after a test over hostile texts.

**Changes from v0.3.8.** §4.8 (owner's decision of 2026-12-01, evening, "the open choices of the equality work", item 2): a type that declares its `Eq` derives no order, nor does a type with a field without an order for that reason; `<` on it is `T010` with a hint. Rule S4.7.b: the order that makes a declared `Substitutive` `E109` is one the type writes.

**Changes from v0.3.7, sixth part.** Rule S4.15.a (owner's decision of 2026-12-01, "the invariants of a data type are checked where a value is built"): `Large`'s invariants are the prop `largeCanonical`, through an uninterpreted function; a program cannot build a `BigDecimal` against an invariant (`E111`).

**Changes from v0.3.7, fifth part.** Rule S4.7.c (item 5 of the equality decision): the prop of a function's substitution and the definition of a written `eq` are premises.

**Changes from v0.3.7, fourth part.** §4.7.a, Rule S4.7.b (owner's decision of 2026-11-27, "Equality", items 3 to 5): `Substitutive`.

**Changes from v0.3.7, third part.** Rule S4.9.g (owner's decision of 2026-11-27, "Equality", items 2, 6 and 8): the subset of floats with `Eq` and `Ord`, the prelude's `Ordered`, entered by `ordered()` (`T033` otherwise); `==` and `<` on a plain float are type errors that name the members to use.

**Changes from v0.3.7, second part.** §4.9 (owner's decision of 2026-11-27, "Equality", items 7 and 8): `Numeric` extends nothing; the integer types satisfy `Ord`, the float types `Numeric` and the new `Float` only (Rule S4.9.f).

**Changes from v0.3.7.** §4.7, §4.8: the ladder of equality and order (owner's decision of 2026-11-27, "Equality", item 1): `PartialOrd extends Eq` holds `<`, `<=`, `>`, `>=` and the laws of a partial order, `Ord extends PartialOrd` adds `compare` and totality; the laws are props of the capabilities, premises of the prover where a bound has them, discharged by each satisfaction.

**Changes from v0.3.6.** Statements of what the compiler has built move to `docs/plans/implementation-plan.md`, the one record of the state of the implementation. Each section that had one points to its plan item. Decisions of the owner, and deviations the owner has still to confirm, stay. No rule changes. §4.12 says that a cost prop binds a satisfaction, not a satisfying type.

## 1. Scope

This document is the normative source for which built-in stdlib types are `data` types (closed sums or product records the programmer can match on by variant) and which are `cap`s (abstract capabilities the compiler picks a representation for). It also records the prelude's `satisfies` declarations that bridge them.

The prelude is the package `std.prelude`. Every declaration this document gives is `pub` in it (`spec/type_system.md` §8.6), and the code below writes `pub` on each. Its names are in scope everywhere, after a package's own declarations and `use`s. A package may declare a name the prelude declares, which then means the package's entity there (with `warning[W060]`); the prelude's stays reachable as `std.prelude.<Name>` through `use std.prelude.List as PreludeList`. Literals, operators, the built-in `show` and the derivation rules always mean the prelude's entities (`spec/type_system.md` §4.3).

**Naming (Rule S1.1).** Value-level names are written in camelCase: functions, members of capabilities and of data types, effect operations, parameters, fields, bindings and props (`fromI64`, `isEmpty`, `foldRight`, `printLine`). Type-level names are written in PascalCase: data types, variants, capabilities, effects, type variables and named satisfactions. The standard library, the examples and this specification follow the convention without exception. The grammar fixes only the case of the first letter (`spec/syntax_grammar.ebnf`); the rest is a convention, which the compiler may report as a warning and never as an error.

**Modules (Rule S1.2).** A module of the standard library, `std.<name>`, holds what only some programs need. A program has its names by a `use` alone: without one they mean nothing, and a program that declares such a name hides nothing and gets no `W060`. A module's code is compiled with the program, as the prelude's is, so its functions are specialised and fused as the program's own (`spec/type_system.md` Rule 7.7.d). A satisfaction in a module is no name, so it holds without a `use`, as the prelude's do. `std.io` declares effects (`spec/effects.md`); `std.stream` is §4.19.

It does **not** specify:
- The full method surface of each cap beyond the declarations shown here; the prelude source is [`compiler/src/main/resources/stdlib/prelude.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/compiler/src/main/resources/stdlib/prelude.fixed).
- Effect-only stdlib items outside the prelude (`Console`, `FileSystem`, etc.) — see `spec/effects.md` and [`compiler/src/main/resources/stdlib/io.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/compiler/src/main/resources/stdlib/io.fixed). The prelude's arithmetic effects are in §4.13.

## 2. Classification (normative)

| Stdlib name   | Kind | Reason                                                                 |
|---------------|------|------------------------------------------------------------------------|
| `List`        | data | Closed sum (`Cons` + `Nil`) the programmer matches on by variant       |
| `Json`        | data | Closed sum (6 variants) the programmer matches on by variant           |
| `Tuple`       | data | Single-variant product type (the concrete carrier behind `Pair`)       |
| `Nat`         | data | Closed sum (`Zero` + `Succ`) — recursion-scheme example                |
| `Maybe`       | data | Closed sum (`Just` + `Nothing`); the prelude's satisfier of `Optional` (§3.5) |
| `Parsed`      | data | `Ok` + `Err`; the prelude's satisfier of `Result of (ParseError, A)`, the result of `parse` (Rule S4.9.d) |
| `ParseError`  | data | Closed sum (`Invalid` + `OutOfRange`); the error of `parse` (Rule S4.9.e) |
| `Order`       | data | Closed sum (`Less` + `Equal` + `Greater`); the prelude's satisfier of `Ordering` (§3.6) |
| `ArithmeticError` | data | Closed sum (`Overflowed` + `DividedByZero`); the error of `arithmeticOrError` (§4.13) |
| `BitArray`    | data | An `Array of u64` as a set; the prelude's satisfier of `BitSet` for any number of places (Rule S4.9.n) |
| `BigDecimal`  | data | `SimpleInt` + `Split` + `Large`, one variant per value; the prelude's satisfier of `ExactDecimal` (§4.15) |
| `Decimal64`   | data | One `u64`, IEEE 754-2008 decimal64 in its binary-integer encoding, one encoding per value; a `Numeric` and a `Decimal` of sixteen digits (§4.20) |
| `Optional`    | cap  | Abstract presence-or-absence; representation chosen per use            |
| `Result`      | cap  | Abstract success-or-failure; representation chosen per use             |
| `Pair`        | cap  | Abstract two-projection container; `Tuple` is the prelude's satisfier |
| `Ordering`    | cap  | Abstract `<`/`==`/`>` outcome; `Order` is the prelude's satisfier      |
| `Boolean`     | cap  | Abstract two-state with `fold`; backed by primitive `bool`             |
| `Empty`       | cap  | Abstract "has no inhabitants"                                          |
| `Sequencing`  | cap  | Abstract ordered sequence built by `cons` and `empty`; what a list literal is built through (§4.14) |
| `FoldingSequence` | cap | `Sequencing` and `Folding`, with `indices(n)`, the numbers below `n` (Rule S4.14.e) |
| `Eq`          | cap  | `==`/`!=` operator support (§4.7)                                       |
| `StrictPartialOrd` | cap | `<`/`>` operator support and the laws of a strict partial order, needs no `Eq` (§4.8) |
| `PartialOrd`  | cap  | `<=`/`>=` operator support and the laws that tie `<` to `==`, extends `StrictPartialOrd` and `Eq` (§4.8) |
| `Ord`         | cap  | `compare` and totality, extends `PartialOrd` (§4.8)                     |
| `FromInteger` | cap  | `fromI64`, the member an integer literal calls; `Numeric` and `Decimal` extend it (§4.9) |
| `FromDecimal` | cap  | `fromDecimal`, the member a literal with a point or an exponent calls, and `fromText`, for one of more digits than an `i64` has; `f32`, `f64`, `Decimal64` and `BigDecimal` satisfy it (§4.9) |
| `Numeric`     | cap  | `+`/`-`/`*`/`/`/`%` operator support; arithmetic only, extends only `FromInteger` (§4.9) |
| `Integral`    | cap  | `Numeric` and `Ord` with the laws of a commutative ring with a discrete order; the integer types (Rule S4.9.k) |
| `Substitutive`| cap  | Equal values cannot be told apart; derived with `Eq`, declared with the props of its readers (§4.7.a) |
| `Ordered`     | data | The subset of `f32` or `f64` with `Eq` and `Ord`: no NaN, no `-0.0`; built by `ordered()` (Rule S4.9.g) |
| `Float`       | cap  | The IEEE comparisons of `f32` and `f64`, `ieeeEq`, `ieeeLt`, `ieeeLe`, `isNaN` (Rule S4.9.f); `sqrt`, `abs`, `pi` (Rule S4.9.h); `sin`, `cos`, `exp`, `log`, `floor` (Rule S4.9.i); `truncateToI64`, `truncateToU64`, `truncateToU8` (Rule S4.9.j) |
| `ToFloat`     | cap  | A number as a float, `toF64`, `toF32` (Rule S4.9.j); every numeric type satisfies it |
| `ToInteger`   | cap  | An integer in another integer type, its value unchanged, `toU16`, `toI64` (Rule S4.9.l); every integer type satisfies it |
| `Rounded`     | cap  | A number with a given count of digits after the point: its text, `fixed`, `scientific` (Rule S4.10.c), and its value, `roundTo` (Rule S4.9.o); `f32`, `f64` and `Decimal64` satisfy it |
| `Precision`   | cap  | Which numbers a type that rounds has: `radix`, `whole`, `places` (Rule S4.9.p); `f32`, `f64` and `Decimal64` satisfy it |
| `Hexadecimal` | cap  | The digits of an integer in base 16, `hex` (Rule S4.10.c); every integer type satisfies it |
| `Bits`        | cap  | Exact-width mask and total shift operations: `and`, `or`, `xor`, `not`, `shiftLeft`, `shiftRightLogical` (Rule S4.9.m); every integer type satisfies it |
| `SignedBits`  | cap  | Extends `Bits` with `shiftRightArithmetic` (Rule S4.9.m); signed integer types only |
| `BitSize`     | cap  | Full representation width `bitSize -> u64` (Rule S4.9.m); every integer type satisfies it |
| `BitComposition` | cap | Extends `BitSize` with `countOnes`, `leadingZeros`, `trailingZeros`, `bitIndex`, `foldSetBits` (Rule S4.9.m); every integer type satisfies it |
| `BitRotation` | cap  | Modular bit rotations `rotateLeft`, `rotateRight` (Rule S4.9.m); independent of `Bits` and `BitSize`; every integer type satisfies it |
| `BitSet`      | cap  | A set of small numbers: `upTo`, `single`, `isEmpty`, `union`, `minus`, `lowest`, `up`, `down` (Rule S4.9.n); `u32`, `u64` and `BitArray` satisfy it |
| `Limits`      | cap  | The least and greatest value of an integer type, `u64.max`, `i8.min` (§4.9), and of `Decimal64` (§4.20) |
| `Parseable`   | cap  | A number from its decimal text, `u64.parse(s)`, a `Result` (§4.9)     |
| `Text`        | cap  | Members of `String` that are not operators: `bytes`, `trim`, `trimAscii` (§3.7), `padLeft`, `padRight` (Rule S4.10.c) |
| `Show`        | cap  | `.show -> String` (§4.10)                                                |
| `Clone`       | cap  | Explicit `.clone()`: an equal value on the heap, for a value the program knows is long-lived (§4.11) |
| `Decimal`     | cap  | A decimal number read and shown as ECMA-404 text, which a satisfier may round; extends `FromInteger`, `Parseable` and `ToFloat`; no arithmetic (§4.15) |
| `ExactDecimal` | cap | Extends `Decimal`, no member: a decimal of any precision, every digit kept (Rule S4.15.f) |

> **Update from prior drafts.** Earlier drafts of `docs/plans/implementation-plan.md` listed `Pair` and `Ordering` as data types. The classification above supersedes that — they are caps, with `Tuple` (new) as the canonical concrete satisfier of `Pair`. See §6 for migration guidance.

## 3. Data declarations (normative shape)

These are the shapes programmers may match on. The compiler still owns the representation for each (e.g., `List` may be backed by linked list or array depending on use). A value carries its representation by witness to code that does not know it (`spec/compilation_model.md` §4), so the choice never becomes part of a package's ABI.

### 3.1 `data List`

```fixed
pub data List of A:
    Cons(head: A, tail: List of A)
    Nil
```

### 3.2 `data Json`

```fixed
pub data Json:
    Null
    Bool(value: bool)
    Number(value: is Decimal + Show + Eq + Ord + Substitutive)
    String(value: String)
    Array(elements: is Sequencing of Json + Sized of (Json, u64) + Show + Eq)
    Object(fields: is Map of (String, Json) + Show + Eq)
```

The three anonymous bounds are choice points (`spec/type_system.md` Rule 4.1.a, P6 D3): one representation for every `Json` number, one for the elements of every array, and one for the fields of every object, chosen when the application is linked. They carry `Show + Eq` because the derived `Json satisfies Show` and `Json satisfies Eq` (§5) call `show` and `eq` on them (`spec/type_system.md` Rule 5.1.3).

A number is a decimal of any precision (owner's decision of 2026-12-01, §4.15), not an `f64`: ECMA-404 gives no limits. Its bound carries `Ord` and `Substitutive` too (the same decision): numbers compare, and two equal numbers cannot be told apart. The prelude has two candidates for `Number`'s choice point: `BigDecimal`, which keeps every digit, and `Decimal64`, which keeps sixteen (§4.20). They give different results, so the program chooses (Rule S4.15.f, `spec/type_system.md` Rule 6.5.5.a): it builds its numbers from one of them (`Json.Number(BigDecimal.fromI64(30))`, `Json.Number(Decimal64.fromI64(30))`), or pins one in the lock file at link; a program that meets a number and does neither is `E064`, and one that builds numbers from both is `E064` too. A number is equal by value where built by `parse` or a conversion (`1.0` and `1` are one number, Rule S4.15.a) and shown in its canonical text (Rule S4.15.c). The prelude has no JSON reader yet. As built, the derived `Json.show` and `==` of the prelude's `Json` are not compiled: `Object`'s field has no representation in the slice, since no data type satisfies `Map` (`B005`).

### 3.3 `data Tuple`

```fixed
pub data Tuple of (A, B):
    Tuple(first: A, second: B)
```

This is the single-constructor sugar form. Construction: `Tuple(x, y)`. Destructure: `let Tuple { first: a, second: b } = t` or pattern `Tuple(a, b)`.

### 3.4 `data Nat`

```fixed
pub data Nat:
    Zero
    Succ(pred: Nat)
```

### 3.5 `data Maybe`

```fixed
pub data Maybe of A:
    Just(value: A)
    Nothing

pub Maybe satisfies Optional:
    Just as some
    Nothing as none
```

The prelude's satisfier of `Optional` (§4.1), so a program that uses `Optional` without declaring a data type for it has a representation. It is declared in `Optional`'s own package, so it is the canonical satisfaction of `Optional` in the sense of §5: it wins a tie, and nothing else. A program that declares its own `cap Optional` hides the prelude's name (`spec/type_system.md` Rule 4.3.a). This satisfaction still serves `std.prelude.Optional`, which the prelude's own code and the program's `use std.prelude.Optional as …` reach, and never the program's capability. Added for the Phase 4.0 backend slice (`docs/plans/phase-4.0-backend-slice.md` §7.3); M11's built-in representation candidates may later make it unnecessary.

### 3.6 `data Order`

```fixed
pub data Order:
    Less
    Equal
    Greater

pub Order satisfies Ordering:
    Less as lt
    Equal as eq
    Greater as gt
```

The prelude's satisfier of `Ordering` (§4.4), so `Ord.compare -> is Ordering` has a representation (P6 D17). It holds no reference and fits in one byte, so it is an immediate: it travels inside the slot, with no cell (`spec/compilation_model.md` Rule CM3.5). A program may `match` on an `Order` value. On an `is Ordering` value it uses `fold` (§4.4). Like `Maybe`, it is the canonical satisfaction of its capability in the sense of §5 only.


### 3.7 `String`

**Rule S3.7 (Strings are UTF-8).** A `String` is a sequence of Unicode scalar values, held as valid UTF-8. No `String` holds bytes that are not valid UTF-8: every way to make one either cannot produce such bytes or checks them. (Owner's decision, fourth round of P6.)

- **Order.** `String satisfies Ord` compares by Unicode code point, a shorter string before any string it is a prefix of. For valid UTF-8 this is the order of the bytes compared as unsigned values, which is how it is implemented. It is not alphabetical order in any language: `"Z" < "a"`.
- **Equality.** `String satisfies Eq` compares code points. No Unicode normalisation is applied: a precomposed character and the same character written with a combining mark are different strings (confirmed by the owner). Canonical equivalence can come later as a library function and a named satisfaction of `Eq` (`spec/type_system.md` Rule 8.4.c).
- **Collation and normalisation** are library matters: a named satisfaction (`String satisfies Ord named …`, `spec/type_system.md` Rule 8.4.c) selected by `using`, with the locale as an explicit value.
- **Where bytes come in.** A string literal is checked by the scanner. Text read from outside the program (`Console.readLine`, and later files and sockets) is checked where it enters; text that is not valid UTF-8 does not become a `String`. Such an operation performs the abortive effect `Decode` (Rule S3.7.a).

**Rule S3.7.a (Decoding).** (Owner's decision, fourth round of P6.)

```fixed
pub effect Decode:
    fn invalidUtf8(at: u64) -> !            // byte offset of the first invalid sequence

Console.readLine  -> String with Console + Decode
Console.readBytes -> Bytes  with Console    // the raw bytes of one line, without its end; no check
Console.readAll   -> Bytes  with Console    // the rest of standard input, every byte; no check
Console.writeByte(byte: u8) -> () with Console  // the byte as it is
String.fromUtf8(bytes: Bytes) -> String with Decode

type Bytes = RandomAccess of (u8, u64) + Sequencing of u8 + Eq + Ord + LittleEndian
```

`Bytes` is a sequence of `u8` with no claim about its content. `readLine` is `readBytes` followed by `String.fromUtf8`. `String.fromUtf8` reads the bytes in the order of `Sequencing`, through the members of the argument's own type: a type a program declares with these capabilities is read as it says, and only the prelude's flat buffer is read in place. The handlers follow the arithmetic ones (`spec/effects.md` §3.6): one that turns `Decode` into an `Optional`, one that turns it into a `Result`. An unhandled `Decode` at `main` aborts with a message that gives the offset. Nothing substitutes replacement characters silently; a program that wants them calls a library function that says so.

The effect is named `Decode` and has the one operation above; later decoders add operations to the same effect. `Bytes` is a prelude alias of capabilities (owner's decision D5 of 2026-12-20, `docs/plans/phase-5.1-numeric-arrays.md` §4.4): a sequence of `u8` with dense constant-time lookup, bytewise `Eq` and `Ord` (unsigned), and the little-endian readers of Rule S4.16.d. The prelude's one type with all of them is the built-in `Array of u8`, a flat buffer, so `readBytes` builds no cell per byte. Written bare, `Bytes` is its anonymous bound, and `Bytes.cons(h, t)` and `Bytes.empty()` are `Sequencing`'s static calls at that bound (`spec/type_system.md` Rule 5.8.a). `readAll` is for binary input; `readBytes` stops at a line end. `writeByte` is for binary output, and its bytes come out in order with the lines of `printLine`. It takes one byte, not a `Bytes`: any source of bytes serves, and an operation with a parameter of a bounded type would count as one that can carry a closure out of a handler (`spec/effects.md` Rule E5.5.b), in every program that uses `Console`. (The flat buffer and the three capabilities were confirmed by the owner, fourth round of P6.)

**Rule S3.7.b (`trim`, `trimAscii`).** Members of the prelude's `cap Text`, which `String` satisfies (owner's decisions of 2026-11-24, item 12, and of 2026-11-25, choice "C"):

- `s.trim()` is `s` without its leading and trailing Unicode white space: the 25 code points with the property `White_Space` (U+0009..U+000D, U+0020, U+0085, U+00A0, U+1680, U+2000..U+200A, U+2028, U+2029, U+202F, U+205F, U+3000). Other code points stay, among them U+200B, U+180E and U+FEFF, which do not have the property. The text is read as UTF-8 at its two ends only; a byte that does not begin a valid encoding of one of those code points, a byte of text that is not valid UTF-8 included, is not white space, and trimming stops at it on that side (of the bytes `FF 20 78 20`, `trim` takes off only the last) (confirmed by the owner, 2026-11-25: the simplest sound rule, since such text cannot come from a literal but can from `Console.readLine`).
- `s.trimAscii()` is `s` without its leading and trailing ASCII white space (space, tab, line feed, vertical tab, form feed, carriage return), a scan of bytes, whatever the other bytes are.

Where nothing is trimmed, either is `s` itself: no string is allocated *(author's choice)*.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 28.

**Rule S3.7.c (`bytes`, and text without `Decode`).** (Owner's decisions of 2026-12-28, `docs/plans/runtime-into-fixed.md`, D1 and D2.)

```fixed
pub fn ascii() -> cap of u8 =
    prop inside: Self < 128

pub cap Text:
    fn bytes -> Bytes
    …
```

- `s.bytes()` is the UTF-8 of `s` as a `Bytes` (Rule S3.7.a). It copies nothing: a `String` and an `Array of u8` are the same cell in memory, and the result shares it.
- `String.fromUtf8(b)` performs no `Decode` and tests nothing at run time in two cases:
  1. **Each element of `b` is shown to be `ascii()`.** A byte below 128 is its own encoding in UTF-8. The static prover shows it where the elements come from: a `tabulate`, a `set`, or a parameter or a result of type `Array of u8 is ascii()` (`spec/effects.md` Rule E3.6.e.11).
  2. **`b` is `s.bytes()` of a `String`**, itself or through a `let` or the branches of an `if` or a `match`. A `set` on it is not such a value.

```fixed
fn digit(n: u64) -> u8 is ascii() = 48 + (n % 10).toU8()

fn digits() -> String = String.fromUtf8(Updating.tabulate(10, digit))
```

Anywhere else the effect stays, also where the bytes are valid and the prover does not show it: text beyond ASCII that a program writes byte by byte is tested. No function makes a `String` on the caller's word. Where the compiler can write the array in place, the text is that array and nothing is copied (Rule S4.16.c).

## 4. Capability declarations (normative shape)

### 4.1 `cap Optional`

```fixed
pub cap Optional extends Functor + Folding:
    Self.fn some(value: Part) -> Self
    Self.fn none -> Self
    fn fold(onSome: Part -> R, onNone: () -> R) -> R
    fn isDefined -> bool = self.fold((_) -> true, () -> false)
    fn orElse(other: Self) -> Self = self.fold((_) -> self, () -> other)
```

`isDefined` and `orElse` are in the prelude with these bodies: `Maybe` (the type of `find`, `head` and `get` results) writes the same bodies in its satisfaction, and a program's satisfier gets the defaults unless it writes its own, which then runs. A program's own capability member named `isDefined` or `orElse` on a type that also satisfies `Optional` makes such a call `error[E067]` (two members answer to the name), as Rule S4.9.h does for `Float`'s `sqrt`, `abs` and `pi`: qualify the call or rename one in a block of the bound. A program's capability that extends `Optional` and gives `isDefined` or `orElse` a default body of its own makes a satisfaction of it that writes neither body `error[E068]` (two bodies for one member, `spec/type_system.md` Rule 6.2.c), as between any two capabilities: write the body in the satisfaction, or prove or assume the two equivalent.

### 4.2 `cap Result`

```fixed
pub cap Result of (E, A):
    Self.fn ok(value: A) -> Self
    Self.fn err(error: E) -> Self
    fn fold(onOk: A -> R, onErr: E -> R) -> R
```

### 4.3 `cap Pair`

```fixed
pub cap Pair of (A, B):
    Self.fn pair(a: A, b: B) -> Self
    fn first -> A
    fn second -> B
```

### 4.4 `cap Ordering`

```fixed
pub cap Ordering:
    Self.fn lt -> Self
    Self.fn eq -> Self
    Self.fn gt -> Self
    fn fold(onLt: () -> R, onEq: () -> R, onGt: () -> R) -> R
```

Programmers do not `match` on an `is Ordering` value — they `.fold(...)`.

### 4.5 `cap Boolean`

```fixed
pub cap Boolean:
    Self.fn yes -> Self
    Self.fn no -> Self
    fn fold(onYes: () -> R, onNo: () -> R) -> R
    fn not -> Self = self.fold(() -> Self.no, () -> Self.yes)
```

The primitive `bool` satisfies `Boolean` (the typer auto-bridges). Operator desugaring:

```text
!a         ≡   a.not
```

On `bool`, `!` is the machine's negation, as `bool`'s own `not` is. On any other type the operand must satisfy `Boolean`, and `!a` is `a.not`, of `a`'s type: the satisfier's own body if it writes one, else the default above. An operand whose type nothing else fixes is `bool`. A program's own capability member named `not` on a type that also satisfies `Boolean` makes `a.not()` `error[E067]`, as for `Optional`'s members above; `!a` names `Boolean`'s `not` and is not ambiguous. A program's capability that extends `Boolean` and gives `not` a default body of its own makes a satisfaction of it that writes no `not` `error[E068]` (Rule 6.2.c), with the same remedies.

Per the v0.4.6 grammar (`UnaryExpr`), prefix `!` is single-arity: `!!a` is not admitted; iterate via parens (`!(!a)`) or call methods directly.

### 4.6 `cap Empty`

```fixed
pub cap Empty:
    Self.fn empty -> Self
```

A constructor-only cap. Common base for collection caps.

### 4.7 `cap Eq`

```fixed
pub cap Eq:
    fn eq(other: Self) -> bool
    prop reflexive: forall (a: Self) -> a == a
    prop symmetric: forall (a: Self, b: Self) -> a == b implies b == a
    prop transitive: forall (a: Self, b: Self, c: Self) -> a == b && b == c implies a == c
```

Operator desugaring:

```text
a == b     ≡   a.eq(b)
a != b     ≡   !a.eq(b)          // ≡ a.eq(b).not; `!` applies to the whole call (UnaryExpr)
```

Auto-derived for any `data` whose every field type satisfies `Eq` (compiler-generated component-wise equality). The props are the laws of an equivalence (owner's decision of 2026-12-01, evening, "the open choices of the equality work", item 3, "A"; the choices not taken: no laws, or reflexive and symmetric only). They follow Rule S4.8.a: a type whose `eq` a satisfaction writes discharges them as `T.Eq.reflexive` … `T.Eq.transitive`, proved from the body of `eq` (`T.eq#body`), `error[E102]` where refuted (`fn eq(other: Odd) = self.n < other.n` is neither reflexive nor symmetric), `error[E112]` where undecided until the program writes `assume prop reflexive` (`assume prop Eq.transitive` where `StrictPartialOrd`'s law of the name is discharged too); a derived `Eq`, the primitives' and `String`'s hold them by construction and write no line in `props.lock`. They are premises at a type parameter or bound with `Eq`, at a data type whose `Eq` is derived, and at a type whose own are proved or assumed, with their status (`spec/properties.md` Rule P7.2).

#### 4.7.a `cap Substitutive`

```fixed
pub cap Substitutive extends Eq
```

No members (owner's decision of 2026-11-27, "Equality", item 4): equal values give equal results and perform the same effects under every function. It is derived where `Eq` is derived and every field type is `Substitutive`; the integer types, `bool`, `char` and `String` have it, compiler-provided (the prelude writes `u64 satisfies Substitutive`), and so does the prelude's `Ordered` (Rule S4.9.g); a float has no `Eq` and so none. The capability checks; it does not normalise. A merge item of a sum requires its result type to be `Substitutive` (`spec/type_system.md` Rule 6.2.g). The static prover takes `a == b` as the identity of `a` and `b` (the premise `Substitutive[T]`, `spec/properties.md` Rule P7.2) at a data type whose `Substitutive` is derived and rests on no declared `Eq` at any depth of its fields; never at a declared one, whose fields the package's props may read. At a type parameter or bound that has it, the premise is offered at every type (owner's decision of 2026-12-01, evening, item 6): the check of Rule S4.7.b covers the derived readers generic code reaches. One case stays withheld *(author's choice; open for the owner)*: a unit in which a declared `Substitutive` type has arguments (its derived `Folding` and `Functor` read them) or satisfies a capability whose `fold`, `foldRight`, `find`, `map`, `para` or `unfold` the derived member serves, since their substitution takes a function and no prop of the fragment states it. A site that selects another `Eq` by `using` has none: `using` is not built (`docs/plans/implementation-plan.md`, item 4), so no site can.

**Rule S4.7.b (A declared `Substitutive`).** A type whose `eq` a satisfaction writes may satisfy `Substitutive` in its own package only (item 4). Then everything the package makes public about the type that reads its structure has an empty row and carries the prop of its substitution, `proved` or `assumed` (item 3):

```fixed
data Angle:
    Angle(degrees: u16, clockwise: bool)
Angle satisfies Eq:
    fn eq(other: Angle) = turn(self) == turn(other)
Angle satisfies Show:
    fn show = turn(self).show()
Angle satisfies Substitutive:
    assume prop turn: forall (a: Angle, b: Angle) -> a == b implies turn(a) == turn(b)

fn turn(a: Angle) -> u16 = if a.clockwise: (360 - a.degrees % 360) % 360 else: a.degrees % 360
```

Every reader counts, public or not *(author's choice; the check does not narrow readers by visibility)*: a satisfaction of any capability that reaches `Substitutive` declares it; and every read of the structure, found by its site, not by the types of a function's parameters (item 6, as the coordinator amended it after two false proofs): a field read on a value of the type, a `match` on one, a pattern that takes one apart (at any depth of another pattern), a `let` that does, the derived `fold`, wherever it stands (a top-level function, a member of any satisfaction, a lambda, a nested or a generic function). A read is allowed only in the type's own `eq` (in a block of `Eq`, `StrictPartialOrd`, `PartialOrd` or `Ord`) and, where it satisfies `PartialOrd`, its own `lt`, `le` and `compare` (in a block of an order of the prelude), or in a top-level function or an instance member of the type `f`, outside any lambda and nested function, on a parameter of `f` itself (`p.n`, `match p`, `self.n`), all of `f`'s reads on one parameter (reads of two are ``f reads the structure of two values of T; a prop states one``), where `f` has an empty row and the prop of its substitution is `proved` or `assumed` without resting, at any depth of its premises, on `Substitutive` (a prop proved from `Substitutive[N]` or `Substitutive[T]` is no evidence: the circle). Every other read is `error[E109]` at its site: ``T is not Substitutive: viaCap reads the structure of T here, not through a parameter of its own``, with the hint ``write a reader `fn f(p: T)` with its prop and call it`` (a read on a call's result, `x.toMod().n`; on a value of a lambda's parameter or inside a lambda; through a holder, `w.r.n`; in a member of another type, a static member or a capability's default body; a lambda's parameter default, which the typer does not type, is always one). So are its derived readers: its derived `show`, and a member of a capability it satisfies that a derived field accessor serves (`Ratio satisfies HasNum` with `num` a field, Rule 7.4.d), each needing its prop. Its derived `clone` returns the same value and needs no prop. *Why this suffices:* every function reaches the structure of a value of the type only through a checked reader, whose result is equal for equal arguments; a function built from readers, calls, constructors and `==` therefore gives equal results for equal arguments, by induction on its body; generic code reaches the type only through the members of its bounds, each a reader of this list or one that reads nothing. *Where it would fail:* a derived member that takes a function (`fold`, `map`; the premise stays withheld, §4.7.a), a reader in another package (cross-package readers are not checked yet), and the runtime's own code (trusted). The prop is `forall (a: T, b: T) -> a == b implies f(a) == f(b)`, or `a.f() == b.f()` for a member, in any prop's home. A prop covers the one function or member its call resolves to, by member identity (`spec/type_system.md` Rule 6.2.a), and no other of its name: with `m()` of `C1` and `m(k)` of `C2` both written on `T`, a prop of `a.m()` is `C1.m`'s, and `C2.m`, which reads the field, is `E109`; `a.n()` that resolves to the field `n` covers the derived accessor, which serves the members named `n` (a member renamed by an `extends` block is not served: the type writes its body), and a body that defines no one member (Rule 6.2.b) reads loosely. The type that the prop's `==` compares, the reader's result, must itself be `Substitutive`, at every depth (a primitive that has it, a derived one, a declared and checked one; not `(U, u8)` or `Maybe of U` where `U` has a declared `Eq` without it): otherwise equal results say nothing, and another function can take them apart. Such a prop does not count: ``T is not Substitutive: the prop of f's substitution compares values of U, which is not Substitutive``, with the hint ``let f return a Substitutive type, or make U Substitutive``. A member's row is the one its capability declares (a written member performs no other, `E080`); a row variable in it counts as an effect. A reader without it, or whose row performs an effect, is `error[E109]: T is not Substitutive: f reads the structure of T without a proved or assumed prop of its substitution`, reported after the prover. Such a type derives no order (§4.8), so an order is one it writes, and its written `lt`, `le` and `compare` need no prop of their own (owner's decision of 2026-12-01, evening, items 5 and 9): their substitution follows from the laws `congruent` and `congruentRight` (for `<`), `nonStrict` (for `<=`) and `consistent` with `irreflexive` and `transitive` (for `compare`), with those of `Eq`, which the type discharges (Rule S4.8.a): proved, or assumed by the program, a refuted one being `E102` and an undecided one `E112`. The premise `Substitutive[T]` rests on them as it rests on the readers' props, and like a reader's prop none of them, nor a law of `Eq` (on which the substitution of `==` rests), may be proved through `Substitutive` (``T is not Substitutive: the law T.PartialOrd.congruent, on which the substitution of its `==` or order rests, is proved through Substitutive``; no premise of a law offers `Substitutive[T]` at a declared one today, so this guards the circle rather than meets it): an `assume prop congruent` that is false gives a false premise, as a false `assume prop` of a reader does. A type with `StrictPartialOrd` alone has no `congruent`, so its `lt`, which reads two values, stays a reader and is `E109` (``T is not Substitutive: lt reads the structure of two values of T; a prop states one``) *(author's choice)*; so is any other member that compares two values (a written `max`, another capability's member), and an order member written in a block of a program's capability. A `compare` whose result is a program's type satisfying `Ordering` with more in it than the variant (a field that reads the structure) is covered only because generic code sees such a result through `fold` alone; the laws do not look past it. `modes/substitutive_order` runs a generic prop resting on `Substitutive[N]` at such a type, on two equal values of different structure. A view, a function into a type with a derived `Eq`, is a reader like any other and carries its prop once.

**Rule S4.7.c (The substitution of one function).** For a declared `Eq` the prop of item 3 states substitution for one function, `proved` or `assumed`, and is a premise (`spec/properties.md` Rule P7.2) of every prop with a binder of the type, as every prop of a `satisfies` block of the type is. The prover proves it from the written `eq`: the definition `forall (self: T, other: T) -> (self == other) == <eq's body>`, named `T.eq#body`, is a premise wherever a binder has a type whose one written `eq` is in a `satisfies Eq` block and in the fragment (true: that body is what `==` runs, and its row is empty). A type that writes another member named `eq` (a capability's own, or a restated one with a second body, Rule 6.2.c) gets no definition, and neither does a type with arguments (`Box of u8`): its sort is spelled with them, the body's without *(a limit of the prover)*. For `Angle` above, `turn` is proved, and `a == b implies a.degrees == b.degrees` stays open (`Angle(0, false) == Angle(360, false)`). For a derived `Eq` substitution is automatic: the premise `Substitutive[T]` of §4.7.a.

**Rule S4.7.d (The step of `==`).** *(Owner's decision of 2026-12-28.)* The prelude has the step that compares one field and leaves the others to `rest`, for a derivation with `foldFieldsWith` (`spec/type_system.md` Rule 7.4.k):

```fixed
fn sameField(a: F is Eq, b: F, rest: () -> bool) -> bool = if a == b: rest() else: false
prop sameReflexive: forall (a: F is Eq) -> sameField(a, a, () -> true)
prop sameSymmetric: forall (a: F is Eq, b: F, r: bool) -> sameField(a, b, () -> r) == sameField(b, a, () -> r)
prop sameTransitive: forall (a: F is Eq, b: F, c: F, r: bool, s: bool, t: bool) ->
    (!(r && s) || t) && sameField(a, b, () -> r) && sameField(b, c, () -> s) implies sameField(a, c, () -> t)
prop sameEach: forall (a: F is Eq, b: F, r: bool) -> sameField(a, b, () -> r) == (a == b && r)
```

The props speak of one field, with an unknown `r` for what the fields left give. The first three are the laws of `Eq` for one step. Any step that keeps them, with `true` at the end and `false` for two variants, makes an equivalence of every data type, a recursive one too; `false` is the only choice for two variants, since any other joins all their values. The laws do not say that each field is read: a step that forgets `rest` keeps them. `sameEach` says it, and so equal values have equal fields (`spec/properties.md` Rule P3.2.b).

The prover shows the four props from the body, in the compiler's tests, as it shows the prelude's other props. The induction over the fields is a proof in Lean (`formal/Fixed/Derivation.lean`), of a model of data types and not of the compiler. The derived `==` runs `sameField` (Rule S4.7.e).

**Rule S4.7.e (The derived `==`, `compare` and `show`).** *(Owner's decision of 2026-12-28.)* The three members are default bodies of the prelude, made of the fields as a program makes its own derivations (`spec/type_system.md` Rule 7.4.k):

```fixed
cap Eq:
    fn eq(other: Self) -> bool = self.foldFieldsWith(other, sameField, () -> true, (_, _) -> false)

cap Ord extends PartialOrd:
    fn compare(other: Self) -> is Ordering =
        self.foldFieldsWith(other, orderField, () -> Order.Equal, (i, j) -> if i < j: Order.Less else: Order.Greater)

cap Show:
    fn show -> String =
        self.foldFields(showField, () -> ")", (name, count, fields) ->
            if count == 0: name else: name.concat("(").concat(fields()))

fn orderField(a: F is Ord, b: F, rest: () -> Order) -> Order =
    a.compare(b).fold(() -> Order.Less, () -> rest(), () -> Order.Greater)
fn showField(i: u64, name: String, a: F is Show, rest: () -> String) -> String =
    (if i == 0: "" else: ", ").concat(a.show()).concat(rest())
```

1. **Who has them.** Unlike a derivation of a program, no type asks for them: each data type has the member where its fields have it (`spec/type_system.md` Rule 7.4), a type of the prelude too. A generic type needs no bound in its declaration. The bound is needed at the use, where the arguments are known.
2. **What they cost.** The compiler writes the body out for each type that a program uses the member at, with the step in the place of each field. There is no closure and no call of the step. The first difference ends `==` and `compare`, and the last field is a call in tail position: two lists are compared in bounded native stack.
3. **`show`** adds each part to the text so far, from left to right, whatever the order of the body says, since concatenation is associative. A field of a data type with a derived `show` adds its own parts to that text (`spec/memory_management.md` Rule PR8.2.b), so no text of a part is made and copied: the time is linear in the length of the text. The text that a `show` of the program or of a type parameter's table gives is made first and copied once. A type whose variants have no fields gives a static text and allocates nothing. The native stack still grows with the depth of the value, since `)` follows the last field. `show` uses the built-in `concat`, also where a program has replaced that of `String` (§5).
4. **What stays the compiler's:** the three members on primitive types and `String`, and `compare` and `show` of `BigDecimal` (§4.15).

**Rule S4.7.f (`==`, `compare` and `show` of the built-in array).** The elements of an array are its fields, in their order. So the array has the members of Rule S4.7.e, with the same bodies and steps, and no satisfaction in the prelude states them.

1. **Who has them.** `Array of A` has `==`, an order, `show` or `Substitutive` where `A` has it. `Array of f64` has a `show`, and no `==` and no `<`, as a data type with an `f64` field (`T010`). An array of a type that declares its own `Eq` has an `==`, which calls that one for each element, and no derived order (§4.8).
2. **`==`** compares the sizes first. Arrays of two sizes are not equal, and no element is read. Else it stops at the first pair of elements that differ.
3. **`compare`** is the order of a dictionary: the first pair of elements that differ decides, and an array is before a longer one that it begins. It is not the derived order of a `List`, whose variant `Cons` is declared before `Nil`, so that a longer list is before one that it continues.
4. **`show`** is that of a variant `Array` with one field for each element: `Array(1, 2, 3)`, and `Array` for one without elements. The text is made as Rule S4.7.e, item 3, says.
5. **What they cost.** One loop, without a closure, in bounded native stack. The elements are borrowed. An array inside its own element type (`Node(v: u64, kids: Array of Tree)`) takes native stack for its depth, not for its size.
6. **Laws.** An array read from a position on is data taken apart: nothing, or an element and those after it. So the induction of Rules S4.7.d and S4.8.b covers it, and the prover has the laws of its order as those of a derived one (`spec/properties.md` Rule P7.2). `array_laws` and `array_orders` in `formal/Fixed/Derivation.lean` state this, and `same_by_position` and `compare_by_position` that the loop over positions computes the same.

### 4.8 `cap StrictPartialOrd`, `cap PartialOrd` and `cap Ord`

The ladder of order has three tiers (owner's decision of 2026-12-01, evening, "the open choices of the equality work", item 9, which replaces the two tiers of 2026-11-27, "Equality", item 1): `StrictPartialOrd`, a strict partial order, which needs no `Eq`, so that a type without a lawful `==` can have a lawful `<`; `PartialOrd extends StrictPartialOrd + Eq`, which adds `<=` and ties `<` to `==`; `Ord extends PartialOrd`, a total order. No law below `Ord` forces totality.

```fixed
pub cap StrictPartialOrd:
    fn lt(other: Self) -> bool
    prop irreflexive: forall (a: Self) -> !(a < a)
    prop transitive: forall (a: Self, b: Self, c: Self) -> a < b && b < c implies a < c

pub cap PartialOrd extends StrictPartialOrd + Eq:
    fn le(other: Self) -> bool
    prop nonStrict: forall (a: Self, b: Self) -> (a <= b) == (a < b || a == b)
    prop congruent: forall (a: Self, b: Self, c: Self) -> a == b && b < c implies a < c
    prop congruentRight: forall (a: Self, b: Self, c: Self) -> a == b && c < a implies c < b

pub cap Ord extends PartialOrd:
    fn compare(other: Self) -> is Ordering
    prop total: forall (a: Self, b: Self) -> a <= b || b <= a
    prop consistent: forall (a: Self, b: Self) -> a.compare(b).fold(() -> a < b, () -> a == b, () -> b < a)
```

`consistent` (owner's decision of 2026-12-01, evening, item 8): `compare` gives `Less` exactly where `a < b`, `Equal` exactly where `a == b`, `Greater` exactly where `b < a` (with the other laws, the fold's one direction gives both). A type that writes `compare` and `lt` or `le` discharges it under the regime of Rule S4.8.a: a correct `lt` and `le` beside `compare = Order.Less` is `error[E102]: prop failed: R.Ord.consistent; counterexample: a = R(0), b = R(0)`. A type that writes only `compare`, in satisfactions of the prelude's capabilities, writes no line for it: its `lt` and `le` are read from `compare`, so `consistent` follows from `nonStrict`, `total` and the laws of `Eq` it discharges *(author's choice: no obligation)*; a type whose `lt` may come from a program's capability (a restated `lt` with a default body) discharges it. It is a premise at a bound of `Ord`. `total` and `consistent` are the only laws that force totality.

`congruent` and its mirror `congruentRight` are two props *(author's choice of the names and of two props over one)*. The reflexivity, antisymmetry and transitivity of `<=` are not stated: they follow from these laws and those of `Eq` (§4.7), and so does the substitution of the order, `a == b implies (a < c) == (b < c)`, `(c < a) == (c < b)` and the same for `<=`; the prover derives each at a bound of `PartialOrd` (`LawsSuite`).

The relational operators are the members of the tiers:

```text
a < b      ≡   a.lt(b)      StrictPartialOrd
a > b      ≡   b.lt(a)      StrictPartialOrd
a <= b     ≡   a.le(b)      PartialOrd
a >= b     ≡   b.le(a)      PartialOrd
```

`<` and `>` ask for `StrictPartialOrd` (`error[T022]` ``write the bound: `T is StrictPartialOrd` `` on a type parameter, `T010` ``bool does not satisfy StrictPartialOrd`` on a type without it); `<=` and `>=` for `PartialOrd`; `compare` for `Ord`. The integer types, `char`, `String`, `BigDecimal`, the prelude's `Ordered` and every type with `Ord` hold all three tiers; `f32` and `f64` hold `StrictPartialOrd` alone (Rule S4.9.f).

A satisfaction of `Ord` writes `compare`, and its `lt` and `le` are `compare` read through `Ordering.fold`: `a.lt(b)` is `a.compare(b)` being `lt`, `a.le(b)` its not being `gt`. A satisfaction of `PartialOrd` alone writes `lt`, and `le` where it wants (an order over a large value can answer `<=` in one pass); one of `StrictPartialOrd` alone `lt`. Where a type writes `lt` and no `le`, its `le` is derived as `a == b || a < b`, the equality evaluated first, and `nonStrict` holds by construction, without an obligation (owner's decision of 2026-12-01, evening, item 9); where it writes both, `nonStrict` is an obligation. A type that writes `lt` beside `compare` runs its written `lt` for `<` and `>`, and the `le` derived from that `lt` for `<=` and `>=` unless it writes `le` *(author's choice: the written `lt` wins over `compare` for `le` too)*; `compare` is tied to them by `consistent` (`OrderEmitSuite`). `Ord` extends `PartialOrd` and `Eq`; any `Ord` satisfaction also provides `==`/`!=`. `Ord` is auto-derived for `data` types whose every field type satisfies `Ord` (lexicographic by declaration order), and `StrictPartialOrd` and `PartialOrd` with it *(author's choice: a data type derives the lower tiers exactly where it derives `Ord`, since the derived `lt` and `le` are the derived `compare`'s)*. A type that declares a lower tier derives no higher one it does not declare: `S satisfies StrictPartialOrd` with its own `lt` has no `PartialOrd` and no `Ord` from its fields, since the derived `le` and `compare` would not be its `lt`'s, and `<=` on it is `T010` *(author's choice)*. A data type whose `eq` a satisfaction writes derives no order, and neither does a data type one of whose fields or arguments, at any depth, has no order for that reason (owner's decision of 2026-12-01, evening, "the open choices of the equality work", item 2): an order is always the one written for the `==` it stands beside. `<`, `<=`, `>`, `>=` and `compare` on such a type, and a bound `StrictPartialOrd`, `PartialOrd` or `Ord` it is passed to, are `error[T010]: Mod does not satisfy PartialOrd`, with the hint ``Mod declares its `Eq`, so it derives no order: write `Mod satisfies PartialOrd` or `Mod satisfies Ord` `` (the tier asked and those above it: ``write `Mod satisfies StrictPartialOrd` or `Mod satisfies PartialOrd` or `Mod satisfies Ord` `` for `<`, ``write `Mod satisfies Ord` `` where `Ord` is asked), naming the type that declares its `Eq`; a function's types are not searched for it. Its laws are then those of Rule S4.8.a. `Ord` adds no `min` or `max`: none existed before the ladder.

**Rule S4.8.a (The laws).** The props of `StrictPartialOrd`, `PartialOrd` and `Ord` are the laws of the order (owner's decision of 2026-11-27, items 1 and 5, with the laws of 2026-12-01, evening, item 9). A prop is proved once, for every type: where a prop's `Self` or one of its binders is of a type that satisfies one of them (a type parameter, a bound, a data type whose order is derived), the static prover takes the laws of those capabilities, read at that type, as premises with the status `proved` (`spec/properties.md` Rule P7.2), and a proof that uses one rests on it, named `StrictPartialOrd.transitive[N]`. Each satisfaction discharges the laws once:

1. The order of a primitive type and of `String`, which the compiler provides, the prelude's `Ordered` (Rule S4.9.g), and a derived order of a data type, which is lexicographic over fields that discharge their own, hold the laws by construction *(author's choice)*.
2. A data type whose `eq`, `lt`, `le` or `compare` a `satisfies` block of the program gives a body, in a satisfaction of any capability that reaches `Eq` or `StrictPartialOrd` (`Ord`, a program's capability that extends one), discharges the laws of each of `StrictPartialOrd`, `PartialOrd` and `Ord` it satisfies as props of its own, `T.StrictPartialOrd.irreflexive` … `T.Ord.consistent` (`consistent` as above), each read with `Self` as `T` and reported at that block. They are decided by the prover, never assumed for the program (owner's decision of 2026-12-01, evening, "the open choices of the equality work", item 1). Its obligation has as hypotheses the definitions of what the operators run on `T` (`spec/properties.md` Rule P7.2): `T.eq#body` from a written `eq`, the derived `==` as identity where `eq` is derived, and `T.lt#body` and `T.le#body`, `forall (self: T, other: T) -> (self < other) == <the body>`, and `T.compareLess#body` and `T.compareEqual#body`, what its written `compare` gives, from the body the type's blocks give `lt` and `le`, or, for a member they give none, `le` from a given `lt` as `a == b || a < b` and either from the given `compare`, read as `Less` for `<` and as not `Greater` for `<=`, as the code runs it (§4.8). The bodies are found by the member's identity (`spec/type_system.md` Rule 6.2.a) in a block of any capability, `Ord` itself or a program's capability that extends it: the body a block writes, else the default a program's capability gives it, read with `Self` as `T` (the coordinator's queue of 2026-12-03); a capability's own member of the name is not the operator's, a member renamed in an `extends` block (`{Ord compare -> cmp}`) is read by what it is, not by its name, and a member two blocks write, or two capabilities of one chain give defaults, gives no definition, since which runs is not known. A body is read where it lies in the fragment: integer fields and arithmetic, comparisons, `if`, `match`, the variants of the prelude's `Order` and the prelude's `compare` of two integers. A law proved is `proved` in `props.lock`. A law refuted is `error[E102]`, with a counterexample of data values: `fn compare(other: Rev) = Order.Less` gives `prop failed: Rev.StrictPartialOrd.irreflexive; counterexample: a = Rev(0)`. A law neither proved nor refuted is `error[E112]: the prover does not show that `Rev.StrictPartialOrd.transitive` holds: <reason>`, class `11`, at the satisfaction, with the hint ``bring the body of `eq`, `lt`, `le` or `compare` into the prover's fragment (integer fields, `if`, `match`, `Order`'s variants), or write `assume prop StrictPartialOrd.transitive` in the satisfaction`` (the law named with its capability where `Eq` and `StrictPartialOrd` name it alike), until the program writes `assume prop transitive` in a satisfaction of `T` *(author's choice of the form: a third form of `PropDecl` without `:`, which names a law the type discharges and the block's capability reaches, `T001` otherwise or outside a satisfaction; where two capabilities name it alike, `transitive` of `Eq` and `StrictPartialOrd`, it is written with its capability, `assume prop StrictPartialOrd.transitive`, and the short name is `E067`)*. Then the law is `assumed` unless it is refuted (`E102` all the same) or proved (`W108`). A law that holds by construction, `consistent` where the type writes `compare` and no `lt` or `le`, `nonStrict` where it writes `lt` and no `le`, is no obligation, and `assume prop` of it is the warning `W108`: ``prop C.Ord.consistent holds by construction; `assume` is unnecessary``. Once proved or assumed, its laws are premises where a prop's `Self` or binder has the type, as the laws of a derived order are, by their names (`Rev.StrictPartialOrd.transitive`) and with the status `props.lock` gives them, so that a proof resting on an `assumed` law is `assumed` (`spec/properties.md` Rule P7.2; owner's decision of 2026-12-01, evening, item 1); a refuted or undecided law is none. A type whose derived order rests on such a type, at any depth of its fields and arguments (`Wrap(r: Rev)`), offers no laws. A prop that a satisfaction writes may not take the name of a law of the satisfied capability itself that the type discharges (`T003`: `prop nonStrict` in `Rev satisfies PartialOrd` is `Rev.PartialOrd.nonStrict`, the law's own name) *(author's choice)*. A law of a bound counts as `proved` in a proof that uses it: the assumption, where there is one, is recorded once, at the satisfaction. The laws of `Eq` (§4.7) follow the same rule for a type that declares its `eq`.

A block gives a body to one of these members where it writes one, or where a program's capability its own reaches gives one a default that no satisfaction of the type writes; the member is matched by its identity (`spec/type_system.md` Rule 6.2.a), so a capability's own member that bears one of these names (`fn compare(other: Self) -> u8`, `fn eq(n: u8) -> bool`) declares no `eq` or order, and the type keeps its derived `==`, order and `Substitutive`. A type whose `eq` such a default gives declares its `Eq` as one that writes it does. What runs is that default, with `Self` the satisfying type, for the operators, a call of the member and a comparison through a bound alike (`spec/type_system.md` Rule 6.1; `modes/default_bodies`).

`==` and `!=`, and `<` and `<=` with `>` and `>=` as their operands swapped, are uninterpreted predicates of a type in the prover (`spec/properties.md` Rule P7.2.a), so that a law of `<=` speaks of `>=` too; `nonStrict` relates `<` to `<=`. A componentwise order is the example of a partial order that is not total (owner's decision of 2026-12-01, evening, item 9):

```fixed
data P:
    P(x: u8, y: u8)

P satisfies Eq:
    fn eq(other: P) = self.x == other.x && self.y == other.y

P satisfies PartialOrd:
    fn lt(other: P) = self.x <= other.x && self.y <= other.y && !(self.x == other.x && self.y == other.y)
    fn le(other: P) = self.x <= other.x && self.y <= other.y

cap T:
    fn t -> P
    prop total: forall (a: P, b: P) -> a <= b || b <= a
```

`P` satisfies `PartialOrd` with every law proved (`P.StrictPartialOrd.irreflexive` … `P.PartialOrd.congruentRight`, and `Eq`'s), has no `Ord`, so `a.compare(b)` on it is `error[T010]: P does not satisfy Ord`, and `T.total` is `error[E102]: prop failed: T.total; counterexample: a = P(0, 1), b = P(1, 0)` (`LawsSuite`; `modes/partial_ord` runs such an order).

**Rule S4.8.b (The step of `compare`).** *(Owner's decision of 2026-12-28, as Rule S4.7.d for `==`.)* The laws of a derived `compare` are shown once, for its step:

```fixed
fn orderField(a: F is Ord, b: F, rest: () -> Order) -> Order =
    a.compare(b).fold(() -> Order.Less, () -> rest(), () -> Order.Greater)
prop orderReversed: forall (a: F is Ord, b: F, r: Order, s: Order) ->
    s == r.fold(() -> Order.Greater, () -> Order.Equal, () -> Order.Less) implies
    orderField(b, a, () -> s) ==
        orderField(a, b, () -> r).fold(() -> Order.Greater, () -> Order.Equal, () -> Order.Less)
prop orderTransitive: forall (a: F is Ord, b: F, c: F, r: Order, s: Order, t: Order) ->
    (r == Order.Greater || s == Order.Greater || t == r.fold(() -> Order.Less, () -> s, () -> Order.Greater)) &&
    orderField(a, b, () -> r) != Order.Greater && orderField(b, c, () -> s) != Order.Greater implies
    orderField(a, c, () -> t) ==
        orderField(a, b, () -> r).fold(() -> Order.Less, () -> orderField(b, c, () -> s), () -> Order.Greater)
prop orderEach: forall (a: F is Ord, b: F, r: Order) ->
    orderField(a, b, () -> r) == (if a < b: Order.Less else: if a == b: r else: Order.Greater)
```

The unknowns `r`, `s` and `t` are what the fields left give. The first prop: two values the other way round give the reverse. The second: of three values in order, the first and the last compare as the first of the two comparisons that is not `Equal`. A step that keeps both, with `Order.Equal` at the end and the order of the variants for two variants, gives every data type an order, a recursive one too. `compare` then gives `Equal` exactly where `==` holds, and every law of `StrictPartialOrd`, `PartialOrd` and `Ord` follows.

The two laws do not say which order it is. They hold too of a step that puts the largest first, of one that compares the last field first, and of one that forgets the fields left. `orderEach` says it: the first field that is not equal decides.

The prover shows the three from the body, in the compiler's tests. The induction, the agreement with `==` and the laws of `Ord` are proofs in Lean (`formal/Fixed/Derivation.lean`), of a model of data types and not of the compiler.

### 4.9 `cap Numeric`

```fixed
pub cap FromInteger:
    Self.fn fromI64(n: i64) -> Self with Overflow + Rounding

pub cap FromDecimal extends FromInteger:
    Self.fn fromDecimal(digits: i64, exponent: i64) -> Self with Overflow + Rounding    // digits * 10^exponent
    Self.fn fromText(text: String, digits: i64, exponent: i64) -> Self with Overflow + Rounding =
        Self.fromDecimal(digits, exponent)                                              // the number `text`, below

pub cap Numeric extends FromInteger:
    fn add(other: Self) -> Self with Overflow + Rounding
    fn sub(other: Self) -> Self with Overflow + Rounding
    fn mul(other: Self) -> Self with Overflow + Rounding
    fn div(other: Self) -> Self with Arithmetic                  // truncating for integers, IEEE for floats
    fn rem(other: Self) -> Self with Overflow + DivideByZero     // remainder; pairs with div
    fn negate -> Self with Overflow                              // additive inverse — `-x ≡ x.negate`

    // Members without `Overflow` or `Rounding` (spec/effects.md Rule E3.6.i)
    fn wrappingAdd(other: Self) -> Self
    fn wrappingSub(other: Self) -> Self
    fn wrappingMul(other: Self) -> Self
    fn wrappingNegate -> Self
    fn wrappingDiv(other: Self) -> Self with DivideByZero
    fn wrappingRem(other: Self) -> Self with DivideByZero
    fn saturatingAdd(other: Self) -> Self
    fn saturatingSub(other: Self) -> Self
    fn saturatingMul(other: Self) -> Self
    fn saturatingNegate -> Self
    fn saturatingDiv(other: Self) -> Self with DivideByZero
    fn checkedAdd(other: Self) -> is Optional of Self with Rounding =
        handle self.add(other):
            Overflow.overflow() => Optional.none
            return(v) => Optional.some(v)
    fn checkedSub(other: Self) -> is Optional of Self with Rounding = ...
    fn checkedMul(other: Self) -> is Optional of Self with Rounding = ...
    fn checkedNegate -> is Optional of Self = ...
    fn checkedDiv(other: Self) -> is Optional of Self with Rounding = ...
    fn checkedRem(other: Self) -> is Optional of Self = ...
```

Each `checked…` member has the default body shown for `checkedAdd`, around its own member; `checkedDiv` and `checkedRem` also map `DivideByZero.divideByZero()` to `Optional.none`. The body constructs the requirement's own anonymous result (`spec/type_system.md` Rule 5.1.2), which is why it does not call `arithmeticOrNone` (§4.13), whose result is another choice point. As built, the six default bodies are `arithmeticOrNone(() -> self.add(other))` and its kin, the same values (both choice points are represented by `Maybe`), and the prelude gives each primitive numeric type a `satisfies Numeric` block that writes the same six bodies; a table of `Numeric` holds them as six entries more, and a generic function that takes a `Numeric` table reaches `arithmeticOrNone` *(author's choice)*. A program's own satisfaction of `Numeric` may leave them out and runs the defaults at its type, in the typer and the backend alike, or writes its own (coordinator's queue, item 30; before, it had to write all six, or it was `T010`), and a program's capability with a member named `checkedAdd` that `i8` satisfies makes `a.checkedAdd(b)` on an `i8` `E067`, as for any two members of one name (`spec/type_system.md` Rule 6.2.b). On `f32` and `f64`, which perform neither `Overflow` nor `DivideByZero`, the result is always `some` (`1.5.checkedDiv(0.0)` is `some` of infinity).

**Effects.** The rows are those of `spec/effects.md` Rule E3.6.c. A satisfaction's member may perform less than its requirement declares: the integer types perform `Overflow` and `DivideByZero` exactly where Rule E3.6.b says, `f32` and `f64` perform neither of them and `Rounding` where Rule E3.6.k says, and an operation whose range is proved performs nothing (Rule E3.6.d). A call on a value of a type parameter has the requirement's row, whatever laws its bound has (`spec/effects.md` Rule E3.6.e.13). `wrapping…` computes modulo 2^n, `saturating…` gives the nearest value of the range, and `checked…` gives `Optional.none` where the plain member would perform one of the two that abort; on `f32` and `f64` the wrapping and saturating members are the IEEE 754 operations. The `checked…` members have default bodies (below); a program's satisfaction of `Numeric` defines the `wrapping…` and `saturating…` members, which have none, since they depend on the range of the type *(author's choice; the owner's confirmed choice puts them on `Numeric`)*.

Operator desugaring:

```text
a + b      ≡   a.add(b)
a - b      ≡   a.sub(b)
a * b      ≡   a.mul(b)
a / b      ≡   a.div(b)
a % b      ≡   a.rem(b)
-a         ≡   a.negate           // prefix unary, single-arity per v0.4.6 grammar
```

Per the v0.4.6 grammar (`UnaryExpr`), prefix `-` is single-arity: `--a` is not admitted; iterate via parens (`-(-a)`) or call `.negate` directly.

Numeric-literal polymorphism (`type_system.md` §5.7) goes through `Self.fn fromI64`: an integer literal at a type parameter or a data type that satisfies `FromInteger` is desugared to `Self.fromI64(LITERAL)`. The member is `FromInteger`'s, which `Numeric` and `Decimal` (§4.15) both extend, so a type that satisfies both has one `fromI64` and one table entry for it (user's request of 2026-12-30; before, each capability declared its own, and a type of both had two members of one name, `E067` at a call, `spec/type_system.md` Rule 6.2.b). The primitive numeric types satisfy `FromInteger`, the compiler providing it with `Numeric`; a satisfaction of `Numeric` or `Decimal` may write `fromI64` in its own block, and a type that satisfies both writes it once. The table of `Numeric` holds the entries of `FromInteger` after its own, `fromI64` last *(author's choice)*.

A literal with a point or an exponent goes through `Self.fn fromDecimal` of `FromDecimal` in the same way: its digits without the point and without the zeros at its end, and the power of ten that gives them their place, so `1.25` is `Self.fromDecimal(125, -2)`, `100.0` is `Self.fromDecimal(1, 2)` and `6.02e23` is `Self.fromDecimal(602, 21)`. A sign before a literal belongs to it: `-1.25` is `Self.fromDecimal(-125, -2)` and `-5` is `Self.fromI64(-5)`, not a negation, so a type without `Numeric` has negative literals; before zero it is `negate`, which a float has a value for, and at a type without `Numeric` it changes nothing (`-0 is BigDecimal` is 0). The value is the decimal that the program wrote, never a float on the way: `0.1 is Decimal64` is `0.1`. `FromDecimal` is no part of `Numeric`, since an integer type has no such value; generic code writes the bound `N is Numeric + FromDecimal`. `f32`, `f64`, `Decimal64` and `BigDecimal` satisfy it: `f64.fromDecimal(125, -2)` is the float nearest to 1.25, which is the value of the literal `1.25` there, so a literal at `f32` or `f64` stays a constant and calls nothing. A program's type satisfies it with a block of its own. At a type that does not satisfy it the literal is `error[T010]: N does not satisfy FromDecimal`. At `f32` and `f64` it is `T023` where the nearest value is infinite (`1e400`).

A literal has any number of digits. One of more than an `i64` holds, an integer literal too where the type satisfies `FromDecimal`, is `Self.fromText(text, digits, exponent)`: `text` has every digit and an exponent (`"123456789012345678901e-3"`), and `digits` and `exponent` are the number cut after 17 digits, with a 1 after these for the digits cut, the last of which is not 0. The default body takes the second form, which rounds as the number does at a type of at most 16 digits, as `Decimal64` is; `BigDecimal`, `f32` and `f64` read the text. A program's type that has more digits writes the member. Such an integer literal at a type with `FromInteger` alone is `T023`, as `fromI64` takes an `i64`.

A literal needs no more than `FromInteger` of its type, and `FromDecimal` with a point or an exponent; an operator needs `Numeric`. `BigDecimal` satisfies the first two: `19.99 is BigDecimal`, `price < 0.01`, and `1 + 2` there is `T002`. So does a type parameter bounded by `Decimal` have integer literals (`x == 3` with `x: D is Decimal + Eq`), and by `Decimal + FromDecimal` the others; each has the row of the requirement, as at any type parameter.

All built-in primitive numeric types — `i8`/`i16`/`i32`/`i64`, `u8`/`u16`/`u32`/`u64`, `f32`/`f64` — satisfy `Numeric` (compiler-provided). A program's data type satisfies it with a `satisfies Numeric` block of its own, as decision item 13 of 2026-12-01, evening, has a program wrap a float to get another arithmetic (a primitive's restating block is `E066`): its values then take the operators, which run the block's members (`a + b` its `add`, `-a` its `negate`), a named bound `T is Numeric` and an anonymous one, and integer literals, each its `fromI64` (`5 is M`, `a + 1` with `a: M`, a literal at `T` where a call passes `M`), in the range of `i64` (`T023`), directly, in a clone and through a table alike (`modes/numeric_data`) *(coordinator's queue, item 28)*. An operator or a literal there is a call of the member it runs and has that call's row whose bound does not reach `Integral` (Rule E3.6.c, item 1): `x + x` performs what the block's `add` performs, nothing where its body performs nothing, as `x.add(x)` does (user's request of 2026-12-30; before, the operator had the requirement's row, as at a type parameter). One whose type is known only once the unit's types are solved has that row too, from the next round (Rule E3.6.e, "When the prover runs"). An integer literal pattern on such a type is `T002` (``match its variants``): a pattern is structural and calls no member. The pattern `1.5` is too. A literal with a point or an exponent there is the type's `fromDecimal`, where it satisfies `FromDecimal`, and has that call's row as an integer literal has its `fromI64`'s, both without `Rounding` (`spec/effects.md` Rule E3.6.k; `modes/decimal64_literal`). Its `checked…` members are the defaults unless it writes them (`modes/numeric_data`). `Numeric` holds arithmetic only and extends only `FromInteger`, whose one member it declared before (owner's decision of 2026-11-27, "Equality", item 7; the split, user's request of 2026-12-30). The integer types satisfy `Eq`, `PartialOrd` and `Ord` besides, compiler-provided (the prelude writes `u64 satisfies Ord`); `f32` and `f64` satisfy `Numeric` and `StrictPartialOrd`, not `Eq` or a higher order (a program may give them one, with `W112`, Rule S4.9.f), and compare by name besides `<` and `>` (Rule S4.9.f). Generic code that compares writes the bound `N is Numeric + Ord` (or `+ Eq`). Code that uses only `<` and `>` writes `N is Numeric + StrictPartialOrd`, the one such bound a float satisfies.

**Rule S4.9.f (Comparing floats).** A plain float is compared by name (owner's decision of 2026-11-27, "Equality", item 8). The IEEE 754 comparisons are members without laws of a capability that `f32` and `f64` satisfy, the compiler providing them:

```fixed
pub cap Float:
    fn ieeeEq(other: Self) -> bool    // ordered equal: false where either is NaN; -0.0 ieeeEq 0.0
    fn ieeeLt(other: Self) -> bool    // ordered less
    fn ieeeLe(other: Self) -> bool    // ordered less or equal
    fn isNaN -> bool
```

The capability's name `Float` is the author's *(author's choice)*. `f32` and `f64` satisfy `StrictPartialOrd` (§4.8) and nothing above it (owner's decision of 2026-12-01, evening, item 9, which amends item 3 of 2026-11-27 for `<` and `>` only): IEEE `<` is irreflexive and transitive, NaN and negative zero included, so `a < b` and `a > b` are legal on a plain float and mean what `ieeeLt` means: `false` where either side is NaN, `-0.0 < 0.0` is `false`, and the infinities bound every finite value (`modes/float_order`). A float has no `Eq`, `PartialOrd` or `Ord`, so no generic equality and no sort; `==`, `!=`, `<=` and `>=` on a plain `f32` or `f64` are type errors that name these members, on variables and literals alike (`1.0 == 2.0`), unless a satisfaction of the program gives the float `Eq` or `PartialOrd` (below). *The risk taken:* `!(b < a)` written for `a <= b` is wrong at NaN, where both are `false`; at a bound of `StrictPartialOrd` no totality follows (`!(a < b) implies b < a` stays open):

```text
error[T010]: `==` on f64: f64 does not satisfy Eq
  hint: compare a float by name: `a.ieeeEq(b)`, `a.ieeeLt(b)`, `a.ieeeLe(b)`, `a.isNaN()`; `a.ordered()` enters the subset that has `Eq` and `Ord`
```

*A program's own `Eq` or order on a primitive* (owner's decision of 2026-12-01, evening, item 10, "B, with a warning"). A program may write `f64 satisfies Eq`, `PartialOrd` or `Ord` (and `f32` alike), or a satisfaction of a capability of its own that extends one, with the members written as for a data type:

```fixed
f64 satisfies Eq:
    fn eq(other: f64) -> bool = self.ieeeEq(other)
    assume prop reflexive
    assume prop symmetric
    assume prop transitive
```

- The laws of the capabilities the block reaches are obligations under Rule S4.8.a, as on a data type: proved, `E102` with a counterexample where refuted, `E112` until the block writes `assume prop <law>`, then `assumed` in `props.lock`. The prover does not model floats, so every law of a float is `E112` until assumed. No law of a primitive holds by construction: a member its blocks do not write is the compiler's comparison (`lt`, `le` the IEEE ones), not one read from `compare` or `lt`, so `consistent` and `nonStrict` are owed as the others are. An `Eq` block owes no law of a float's own `StrictPartialOrd`, which is the prelude's; a block of `PartialOrd` or `Ord` reaches it and owes its laws. A program's second `satisfies StrictPartialOrd` of a float is `E066`, and so is a satisfaction of any of these capabilities on an integer type, `bool`, `char` or `String`, which have them already, and a block of a capability of the program's own that gives a body for their `eq`, `lt`, `le` or `compare`, written or by the capability's default (``u8 already satisfies Eq; the default of `MyEq.eq` would restate its `eq` ``), the member matched by its identity (Rule 6.2.a of `spec/type_system.md`): a member of the capability's own that bears one of these names is not one of them.
- *An assumed law of a float is false at NaN*, where `ieeeEq` is not reflexive, and the program takes that on itself: every bound of the capability then admits the float in the whole program, a prop proved at such a bound holds at the float only as far as the assumption does, and what the block writes is what runs: `<` and `>` written on the float, a call of the member (`x.lt(y)`), every comparison through a bound (specialised or through a table) and a data type's derived `==` and order call the program's `eq`, `lt` and `le`, a member it does not write being the compiler's comparison (`modes/primitive_eq`: `same(nan, nan)` is `false` through a bound of `Eq`, and so is `P(nan) == P(nan)`; `modes/primitive_order`: an `Ord` that reverses the order and makes NaN equal to itself gives `1.0 < 2.0` `false` and `P(nan) == P(nan)` `true`). No law of such a satisfaction is a premise at the float, or at a data type with a float field: a float is outside the prover's fragment, so no such premise is translated.
- `warning[W112]` stands at each such block, one per block, whatever the state of its laws, unless the block is refused (`E109`, below):

```text
warning[W112]: f64 satisfies Eq in the whole program, not only where this block is seen; IEEE comparison breaks these laws at NaN, where an assumed one is false
  hint: for a lawful order use `x.ordered()`, or wrap f64 in a `data` type
```

- A block that reaches `Substitutive` (`f64 satisfies Substitutive` beside such an `Eq`) is `E109` in place of `W112`, the block being refused *(author's choice, kept by the coordinator 2026-12-03)*: the prelude's operations read a float's structure (`1.0 / -0.0` and `1.0 / 0.0` differ, though `-0.0 ieeeEq 0.0`) and none carries the prop of its substitution that Rule S4.7.b asks of a reader. Without an `Eq` it is `T010` (`missing eq`).
- *The operators are the members' short form* (owner's decision of 2026-12-01, evening, item 11, "A"): once a satisfaction of the program gives the float `Eq`, `==` and `!=` on values of that type are legal and run its `eq`; once one gives it `PartialOrd`, `<=` and `>=` are legal and run its `le`. The rule is the same in every position: operands that are variables, literals, results of calls or fields, in a function's body, in `main`, in a prop's body and in a `match` guard; and the satisfaction is seen in the whole program, so an operator in a function above the block is legal too (`modes/primitive_operators`). In a prop, `a == b` on such a float is the program's `eq`, which the prover does not model: the prop is `open`, never proved as the equality of reals. A float literal pattern stays `E098` (Rule S4.9.g): a program's `Eq` does not widen the subset rule. A comparison of floats in a prop, by any operator, is outside the prover's fragment, whatever runs it.

A member on a float literal whose type is not yet known (`(1.5).isNaN()`) is found through `Float`, which then bounds the literal: a later use may still make it `f32`, and otherwise it is `f64` (`spec/type_system.md` Rule 5.7).

**Rule S4.9.g (The subset with `Eq` and `Ord`).** The subset of `f32` and `f64` that has `Eq` excludes NaN and negative zero and keeps the infinities (owner's decision of 2026-11-27, "Equality", item 2). On it the IEEE comparisons are exact and total, so the laws of §4.8 hold and substitution holds. It is the prelude's data type `Ordered`, whose satisfactions of `Eq`, `PartialOrd` and `Ord` are the IEEE comparisons:

```fixed
pub data Ordered of (F is Float):
    Ordered(value: F)

pub cap Float:
    …
    fn ordered -> is Optional of (Ordered of Self)   // none for NaN and -0.0
```

`x.ordered()` is the checked conversion into it, the only way in: `Ordered.Ordered(v)` outside the prelude, called or named as a value, and a `satisfies` mapping `Ordered as c` of a program's capability are `error[T033]: an Ordered is built by ordered() alone, which excludes NaN and -0.0`, since a value built otherwise could break the laws the prover takes as premises. A pattern reads it (`Ordered.Ordered(v)`), and a float literal pattern is allowed there and nowhere else (`spec/pattern_matching.md` §3, `E098`). The subset is not closed under arithmetic: it has none of its own; arithmetic is on `value`, a plain float, which enters the subset again through `ordered()` *(author's choice: the decision's "a result is a plain float" read as no `Numeric` on the subset)*. The language's refinements (`spec/type_system.md` §6.3) carry no satisfactions and are built on integer parameters only, so the subset is a data type of one field, a box per value *(author's choice; the name `Ordered` is the author's)*. Its laws are offered as premises like those of a derived order (Rule S4.8.a): `T033` makes them hold by construction.

**Rule S4.9.h (Square root, absolute value, pi).** `Float` (Rule S4.9.f) has three members more, which the compiler provides on `f32` and `f64` (owner's decision of 2026-12-01, evening, item 18; the members' place and form are the coordinator's ruling; required of every satisfier by item 19, "A"):

```fixed
pub cap Float:
    …
    fn sqrt -> Self with Rounding   // IEEE 754 squareRoot, correctly rounded
    fn abs -> Self                  // the value with its sign bit cleared
    Self.fn pi -> Self              // the value of the type nearest to π
```

`x.sqrt()` of a negative number, `-inf` included, is NaN; `(-0.0).sqrt()` is `-0.0`; of NaN, NaN. `x.abs()` clears the sign bit and changes nothing else: `(-0.0).abs()` is `0.0`, and the result of NaN is NaN. `f64.pi` is `3.141592653589793` (the nearest `f64` to π) and `f32.pi` the nearest `f32`, which `show` prints as `3.1415927410125732` (a `f32` is shown through `f64`). `sqrt` performs `Rounding` (`spec/effects.md` Rule E3.6.k), and the other two perform nothing. A float's members are called as other members are: directly (`x.sqrt()`, `f64.pi`), and through a bound (`x.sqrt()` and `F.pi` on `F is Float`), the same in every mode (`modes/float_math`). They compile to LLVM's `llvm.sqrt` and `llvm.fabs` of the type and to a constant, which every target the backend builds for (native, `wasm32`, `amdgcn`) lowers without the runtime. On an integer type, `bool` or any type without `Float` they are not found (`T001`). They are required members (owner's decision of 2026-12-01, evening, item 19, "A"; `docs/decisions/P6-resolution-round-2026-11-20.md`): a program's data type that satisfies `Float` writes them, as it writes the other five, none having a default, since the capability has no arithmetic to give one. This refuses two forms that compiled before:

- a `satisfies Float` block of a program's type that writes the five members of Rule S4.9.f only is `error[T010]: Fx does not satisfy Float: missing pi, abs, …`, the list naming every member of Rules S4.9.h to S4.9.j it lacks; a block that writes all fifteen runs, directly and through a bound (`modes/float_own`; `Self.fn pi -> Fx = Fx.Fx(f64.pi)` calls `f64`'s `pi`, not itself);
- a program's own capability with a member named `abs`, `sqrt` or `pi`, satisfied on a float (`cap Mag: fn abs -> Self` with `f64 satisfies Mag`), makes the call on the float name two members, `error[E067]` (`` `abs` names 2 members here ``, `spec/type_system.md` Rule 6.2.b). Its hint gives the ways out: qualify the call (`Mag.abs(n)` or `Float.abs(n)`, Rule 6.2.e), rename one in a block of the bound, or merge them in a block of the bound where they are equivalent. A call through a bound on the program's capability (`x.abs()` with `x: F is Mag`) names one member and is not affected. The prover does not model a float (Rule S4.9.f): a prop that reads one of the three, `!(x.abs() < 0.0)` or `0.0 < f64.pi`, is `open`, and no fact about them is a premise, since `x.abs()` and `x.sqrt()` are NaN at NaN *(author's choice: none added)*. Like the other members of `Float`, they cannot be replaced (`E066`, the replacement of a built-in member below).

**Rule S4.9.i (Sine, cosine, exponential, logarithm, floor).** `Float` has five members more, which the compiler provides on `f32` and `f64` and which every satisfier writes, as Rule S4.9.h's are written *(author's choice, following owner's decision of 2026-12-01, evening, item 19)*:

```fixed
pub cap Float:
    …
    fn sin -> Self with Rounding    // radians
    fn cos -> Self with Rounding
    fn exp -> Self with Rounding    // e to the power of the value
    fn log -> Self with Rounding    // the natural logarithm
    fn floor -> Self                // the greatest integral value not above the value
```

They are what the target's C maths library gives (`sin`, `cos`, `exp`, `log`; on `f32`, `sinf` and its kin), which IEEE 754 recommends and does not require to be correctly rounded: a result may differ from the nearest value in its last place between libraries. `floor` is exact. At the edges they follow C: `(0.0).log()` is `-inf`, a negative number's `log` is NaN, `exp` of a large value is `inf`, and NaN gives NaN; `(-0.0).floor()` is `-0.0`. The first four perform `Rounding` and `floor` performs nothing. They compile to LLVM's `llvm.sin`, `llvm.cos`, `llvm.exp`, `llvm.log` and `llvm.floor` of the type; the first four become calls into the maths library, which every native and `wasm32` link has. The `amdgcn` backend selects `f32` forms as the device's own instructions (whose precision is the device's), and has no `f64` form without the device library, which is not linked: a program whose code has `sin`, `cos`, `exp` or `log` of an `f64` is `error[B004]: the amdgcn target does not build `cos` of an `f64` (the device library is not linked)` before any tool runs. `modes/float_transcendental` checks them directly and through a bound.

**Rule S4.9.j (Conversions between numbers and floats).** A number becomes a float through a capability every numeric type satisfies, the compiler providing it; a float becomes an integer through three members of `Float` *(author's choice of names and form)*:

```fixed
pub cap ToFloat:
    fn toF64 -> f64 with Rounding   // the nearest f64
    fn toF32 -> f32 with Rounding   // the nearest f32

pub cap Float:
    …
    fn truncateToI64 -> i64 with Overflow   // toward zero
    fn truncateToU64 -> u64 with Overflow   // toward zero
    fn truncateToU8 -> u8 with Overflow     // toward zero
```

`toF64` and `toF32` round to nearest, ties to even: exact for every integer the significand holds (all of `u8` to `u32` and `i8` to `i32` as `f64`), so `u64.max.toF64()` is `1.8446744073709552e+19` and `16777217.toF32()` is `16777216`. On a float, `toF64` of an `f32` is exact, `toF32` of an `f64` rounds, and the conversion to its own type is the value. A conversion that is exact for every value of its source type performs nothing, nor does one that the prover shows to be exact for the value at hand, and any other performs `Rounding` (`spec/effects.md` Rule E3.6.k): `n.toF64()` performs it for `n: u64` and not for `n: u32`, nor for `n: u64` under `if n < 1000`. `truncateToI64`, `truncateToU64` and `truncateToU8` drop the fraction, rounding toward zero, and perform `Overflow` (`spec/effects.md` Rule E3.6) when the result does not fit: NaN, the infinities, and every value whose truncation is outside the integer type (`-0.75` truncates to `0` and fits a `u64`; `-1.0` does not). Nothing is cast silently: `x.floor().truncateToU64()` is the index of a sample, and a negative or NaN one overflows. The handlers of §4.13 see the failure. Where conditions bound the float on both sides, `if (0.0).ieeeLe(u) && u.ieeeLt(n.toF64()): u.truncateToU64() else: …`, the check is not compiled and the result is known to be below `n` (`spec/effects.md` Rule E3.6.e.7). A `u64` proved below 2^63 is converted as a signed integer (Rule E3.6.e.10 there). Any other takes the processor's conversion of unsigned integers; x86-64 without AVX-512 has none, so there a test takes the signed one below 2^63, and a larger value is halved with its lowest bit kept, converted and doubled, which rounds as the whole does. `modes/numeric_convert` checks both directions, the edges of the three integer types, of the significands and of 2^63 among them.

**Rule S4.9.l (Conversions between integer types).** An integer becomes a value of another integer type through a capability that every integer type satisfies, the compiler providing it (owner's request of 2026-12-26; the names and the form are the author's choice, after `ToFloat`):

```fixed
pub cap ToInteger:
    fn toI8 -> i8 with Overflow
    fn toI16 -> i16 with Overflow
    fn toI32 -> i32 with Overflow
    fn toI64 -> i64 with Overflow
    fn toU8 -> u8 with Overflow
    fn toU16 -> u16 with Overflow
    fn toU32 -> u32 with Overflow
    fn toU64 -> u64 with Overflow
```

A conversion keeps the value. Where the target type does not have the value, the conversion performs `Overflow` (`spec/effects.md` Rule E3.6.b): nothing is truncated and no sign is lost silently.

- **To a type that has every value of the source** (`u8` to `u64`, `u8` to `i16`, any type to itself) a conversion on a known type performs nothing and needs no proof (`spec/effects.md` Rule E3.6.c, item 1).
- **To any other type** (`u64` to `u16`, `i8` to `u64`, `u64` to `i64`) it performs `Overflow`, unless the prover shows that the value fits. Its range goal is decided as that of an operator (`spec/effects.md` Rule E3.6.d, item 2): the effect leaves the row, and no check is compiled. A caller can prove it for the function it calls (Rule E3.6.e.4).
- **Through a bound**, `n: N is ToInteger`, each conversion has the row of the requirement, `Overflow` (Rule E3.6.c, item 2).
- **For the prover** a conversion is the integer it converts: what is known of `n` is known of `n.toU64()`, and the other way round, in code, in a refinement and in a prop. So `forall (n: u16) -> n.toU64().toU16() == n` is `proved`.

```fixed
fn low(n: u64) -> u8 = (n % 256).toU8()                            // no effect: the remainder is below 256
fn clamped(n: u64) -> u16 = if n < 65536: n.toU16() else: 65535    // no effect
fn narrow(n: u64) -> u16 with Overflow = n.toU16()
```

A call is no constant operand (Rule E3.6.d, item 1): a conversion that cannot fit, `(300 is u16).toU8()`, performs `Overflow` and is not `T025`. So does a conversion whose operand has no known type at the call, a literal or a `let` of one (`let n = 5` then `n.toU64()`); an ascription, `let n = 5 is u8`, gives it one. `arithmeticOrNone(() -> n.toU8())` gives `none` where the value does not fit. A conversion that wraps or saturates is not provided. On `bool`, `char`, a float or `String` the members are not found (`T001`). `modes/integer_convert` runs the 64 conversions at the edges of each type, directly and through a bound.

**Rule S4.9.m (Fixed-width bit manipulation).** Five capabilities in the prelude provide exact-width mask, shift, width-query, inspection, set-bit fold, and rotation operations (`docs/plans/bit-manipulation.md`). All five are independent of `Numeric` and `Integral`:

```fixed
pub cap Bits:
    fn and(other: Self) -> Self
    fn or(other: Self) -> Self
    fn xor(other: Self) -> Self
    fn not -> Self
    fn shiftLeft(distance: u64) -> Self
    fn shiftRightLogical(distance: u64) -> Self

pub cap SignedBits extends Bits:
    fn shiftRightArithmetic(distance: u64) -> Self

pub cap BitSize:
    fn bitSize -> u64

pub cap BitComposition extends BitSize:
    fn countOnes -> u64
    fn leadingZeros -> u64
    fn trailingZeros -> u64
    fn bitIndex(i: u64) -> bool
    fn foldSetBits(consume init: R, f: (R, Self) -> R with E) -> R with E

pub cap BitRotation:
    fn rotateLeft(distance: u64) -> Self
    fn rotateRight(distance: u64) -> Self
```

- **Built-in satisfactions.** All eight integer types (`i8`, `i16`, `i32`, `i64`, `u8`, `u16`, `u32`, `u64`) satisfy `Bits`, `BitSize`, `BitComposition` and `BitRotation`. Only the four signed integer types satisfy `SignedBits`. `bool` remains under `Boolean` (preserving `Boolean.not` and `!`), and `f32`/`f64` satisfy none of the five. A generic caller may request `BitSize` or `BitRotation` alone without requiring `Bits`.
- **Masks and complement.** `and`, `or`, `xor` and `not` operate on the exact `W`-bit two's-complement pattern of `Self` and return `Self`. Binary mask operands must have the same type (including signedness); an integer literal infers its type from the receiver.
- **Total shifts.** `shiftLeft`, `shiftRightLogical` and `shiftRightArithmetic` take a `u64` distance and are total and pure. The full 64-bit unsigned distance is tested before any instruction narrowing: for `distance >= W`, `shiftLeft` and `shiftRightLogical` return `0`, and `shiftRightArithmetic` fills the entire result with the receiver's sign bit (`0` for non-negative, `-1` for negative).
- **Size and composition.** Positions are zero-based at the least significant bit. `bitSize()` returns `W`. `countOnes()`, `leadingZeros()` and `trailingZeros()` return `u64` counts with defined zero behavior (`leadingZeros` and `trailingZeros` return `W` for `0`). `bitIndex(i)` returns `true` iff `i < W` and bit `i` is set, and `false` for all `i >= W` (including on signed words).
- **`foldSetBits`.** Visits each set bit of the receiver once, from lowest bit to highest, passing the accumulator and the one-hot `Self` mask (`i8.min` for the sign bit of `i8`, etc.). Returns `init` without calling `f` when the word is zero. Carries its callback's effect row `E` and preserves effect order, early aborts, multi-shot resumption, linearity and ownership; it does not implicitly parallelize. For built-in integers the prelude implements it as a bounded unfold (`W` steps) fused with a left fold.
- **Rotations.** `rotateLeft` and `rotateRight` reduce the `u64` distance modulo `W`. Distance `0` and multiples of `W` preserve the receiver; reversing direction with the same distance restores the receiver; both preserve `countOnes()`.
- **Prover range facts.** Restricted to built-in integer types (never inferred from user capability names or custom providers): for unsigned built-in integers, `x.and(y)` is proved `<= x` and `<= y` (so `x.and(255)` lies in `0..255`), and `x.shiftRightLogical(d)` is proved `<= x` (and `0` or `<= max >> k` for literal `k`). For all built-in integers of width `W`, `bitSize()` equals `W`, and `countOnes()`, `leadingZeros()`, `trailingZeros()` lie in `0..W`.
- **Replacement.** None of the five capabilities may be replaced on a built-in primitive (`error[E066]`, §5). User data types and unrelated user capabilities with overlapping names retain their own implementations on every path.

**Rule S4.9.n (Sets of small numbers).** A set of the places 0, 1, 2 and so on, for a program that means places and not bits (`docs/plans/bit-set.md`):

```fixed
pub cap BitSet:
    // The places below `size`.
    Self.fn upTo(size: u64) -> Self with Overflow
    Self.fn single(place: u64) -> Self with Overflow
    fn isEmpty -> bool
    fn union(other: Self) -> Self
    fn minus(other: Self) -> Self
    // The set of the least place alone; empty for an empty set.
    fn lowest -> Self
    // Each place one higher, those in `within` kept.
    fn up(within: Self) -> Self
    // Each place one lower, 0 dropped.
    fn down -> Self
    prop unites: forall (a: Self, b: Self) ->
        a.minus(a.union(b)).isEmpty() && b.minus(a.union(b)).isEmpty() && a.union(b).minus(a).minus(b).isEmpty()
    prop removes: forall (a: Self, b: Self) ->
        a.minus(b).minus(a).isEmpty() && b.minus(b.minus(a.minus(b))).isEmpty() && a.minus(a.minus(b).union(b)).isEmpty()
    prop least: forall (s: Self) -> s.lowest().isEmpty() == s.isEmpty() && s.lowest().minus(s).isEmpty()
    // With `least`: the least place and the rest are parts of the set that share none and leave none out.
    prop partitions: forall (s: Self) -> s.minus(s.lowest().union(s.minus(s.lowest()))).isEmpty()
    prop staysWithin: forall (s: Self, within: Self) -> s.up(within).minus(within).isEmpty()
    // `up` then `down` gives back each place that was kept, and no other.
    prop restores: forall (s: Self, within: Self) ->
        s.up(within).down().minus(s).isEmpty() && s.minus(s.up(within).down()).up(within).isEmpty()

pub data BitArray:
    BitArray(words: Array of u64)
```

- **Providers.** `u32` has the places 0 to 31 and `u64` those from 0 to 63, one bit for each. `BitArray` has every place, 64 in each word, the lowest first; a word past the end of its array is empty. A program names the provider where it makes the first set, `u32.upTo(n)`. With no type named, `BitSet.upTo(n)` is a `BitArray`: a primitive type is no candidate of a choice point (`spec/type_system.md` §6.5).
- **What does not fit is an effect.** `upTo(size)` performs `Overflow` where `size` is more than the number of places, and `single(place)` where the provider has no such place. Neither drops a place. On `BitArray` both always give a set.
- **`up` takes its bound.** A place moves up only into `within`, so no provider's answer depends on its width. There is no complement, whose result would depend on it: `all.minus(s)` says which places are meant.
- **Different lengths.** Two `BitArray`s may have different numbers of words. `union` has the places of both, `up(within)` reaches the words that only `within` has, and `==` compares places, not words. `BitArray` therefore declares its `Eq`; it has no order and is not `Substitutive`.
- **Purity.** All members but `upTo` and `single` perform nothing, also through a bound `S is BitSet`, so an `unfold` whose step uses them can fuse with its `fold` (`spec/memory_management.md`). `isEmpty` is a member for that reason: `s == 0` at a type parameter is `fromI64(0)`, which performs `Overflow` (`spec/effects.md` Rule E3.6.c, item 2).
- **Cost.** On a word each operation is one to three instructions. On `BitArray` each operation that gives a set builds an array.
- **The laws.** Six props, stated with `minus` and `isEmpty`, since a provider owes no `Eq`. None is about `upTo` or `single`, which perform an effect that a prop may not (`E103`). The static prover decides none of the six for `u32`, `u64` or `BitArray`: it reads the operations of `Bits` and the elements of an array as unknown functions. They are open, not assumed, and nothing rests on them. A program's own provider is checked against them (`spec/properties.md` Rule P3.1.b): a law it breaks is `E102` where the prover finds the values, and a law left open is `W116`, unless the satisfaction writes `assume prop`. `modes/bit_set` runs them on sets at the word boundaries of each provider.
- **Replacement.** As for `Show`: a program's member given through a capability that extends `BitSet` replaces the prelude's with `W113` (§5).

**Rule S4.9.a (Limits of an integer type).** The least and greatest value of each integer type are static members of a capability that the integer types satisfy, the compiler providing the values:

```fixed
pub cap Limits:
    Self.fn min -> Self
    Self.fn max -> Self
```

A primitive type's name is the qualifier of its static members: `u64.max` is `18446744073709551615`, `i8.min` is `-128`. A name the program binds as a value is that value, not the type. `f32` and `f64` do not satisfy `Limits`. A guard that bounds an input is written with them: `if n > u64.max / 3: Overflow.overflow() else: …` (owner's decision of 2026-11-24, `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 8). The static prover knows `u64.max` and its kin as their values (Rule E3.6.d, item 2), so that the guard bounds `n` at a call too (Rule E3.6.e.4). Not built: `N.max` on a type parameter bounded by `Limits` (a call through its table); `u64.max` as a constant operand of Rule E3.6.d, item 1 (`u64.max + 1` is not `T025`).

The language has no 128-bit integers (owner's decision, fourth round of P6): the widest integer has 64 bits. The names `i128` and `u128` are reserved; a program that uses one, as a type or as a name it declares, gets `error[T032]: i128 is reserved; the widest integer type is i64`. They remain out of the language until decided again (owner's decision, fourth round of P6); OQ-CM7 is closed by Rule CM3.9, which specifies flat values up to eight words, not a 128-bit integer type. Ranges carried by types remain a separate open question (`spec/type_system.md` OQ-T3).

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 22.

**Rule S4.9.b (Parsing a number).** A number is read from its decimal text by a static member of a capability that the numeric types satisfy, the compiler providing it (owner's decision of 2026-11-24, `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 12):

```fixed
pub cap Parseable:
    Self.fn parse(text: String) -> is Result of (ParseError, Self) with Rounding
```

`parse` performs `Rounding` on `f32`, `f64` and `Decimal64` and through a bound, and nothing on the integer types and `BigDecimal` (`spec/effects.md` Rule E3.6.k).

`u64.parse(s)` is `Result.ok` of the value where `s` is decimal digits only, the whole string, leading zeros accepted (`"007"` is `7`), and the value is in the type's range; a signed type also accepts one leading `-` (`"-0"` is `0`). Anything else is a `Result.err` of a `ParseError` (Rule S4.9.e): `ParseError.OutOfRange` where the text is of that form but its value is outside the type (`"256"` as `u8`, `"-129"` as `i8`); `ParseError.Invalid` otherwise: the empty string, white space anywhere (`trim` it first, §3.7), a `+`, a `-` on an unsigned type (`"-1"` as `u8`), any other byte. The integer types satisfy it, and so do `f32` and `f64` (Rule S4.9.c) and `Decimal64` (Rule S4.20.b). The result is the prelude's `Result`: a program that declares a `cap Result` of its own cannot take it as that one (`T010`); the data type that holds it is the prelude's `Parsed` unless the program declares its own (Rule S4.9.d). `Parseable` is in the prelude for now, while the decision puts it in the standard library outside it: the compiler's modules (`std.io`) hold declarations without bodies or satisfactions (state: `docs/plans/implementation-plan.md`, Phase 4.2, item 35).

**Rule S4.9.c (Parsing a float).** `f64.parse(s)` and `f32.parse(s)` accept the whole string `-?digits[.digits][(e|E)-?digits]` (`digits` is one or more of `0`..`9`; owner's decision of 2026-11-25): `"1.5E3"`, `"007.250"`, `"-2.5e-1"`. Everything else is `Result.err(ParseError.Invalid)`, as for an integer: the empty string, a leading `+`, `.5`, `5.`, `1e`, `1e+5`, `inf`, `nan`, `_`, hexadecimal forms, a `,` for the point, white space or any other byte before, inside or after. The value is the decimal number rounded to the nearest value of the type, ties to even; an `f32` is rounded once, from the decimal text, not through `f64`. `"-0"` is negative zero. A number whose rounded magnitude exceeds the largest finite value of the type fails with `ParseError.OutOfRange` (no infinity): `"1.7976931348623158e308"` is the largest `f64` and `"1.7976931348623159e308"` is out of range, as `"-1e309"` is. A number below the least normal value rounds to the nearest subnormal, or to zero below half the least subnormal (gradual underflow, as IEEE 754 rounds): `"4.9e-324"` is the least `f64` subnormal and `"2.4e-324"` is zero *(author's choice: the decision says an underflow is zero; rounding to the nearest subnormal keeps the rule "nearest value" and reads back what `show` prints of a subnormal)*. A digit string of any length is read exactly before it is rounded.

**Rule S4.9.d (`Parsed`).** The prelude ships one data type for the result of `parse` (owner's decision of 2026-11-25), so that a program matches it with nothing declared:

```fixed
pub data Parsed of A:
    Ok(value: A)
    Err(error: ParseError)

pub Parsed satisfies Result of (ParseError, A):
    Ok as ok
    Err as err
```

`match u64.parse(s): Parsed.Ok(v) => … Parsed.Err(e) => …`; `fold` works as on any `Result`. `Err` holds why the text is not a number (Rule S4.9.e), the same type for every `Parseable` type. `Parsed` holds a value typed `is Result of (ParseError, A)` where nothing else does: a data type the program declares that satisfies `Result` at the same arguments is chosen before it, so a program that declares its own (`data Outcome of (E, A)` with `Outcome satisfies Result`) builds and matches `Outcome` as before. A variant pattern of the chosen type on any value typed `is Result of (E, A)` binds its fields at those arguments: on a parameter typed by the bound (`fn f(r: is Result of (ParseError, i8))`, or `R is Result of …`, where the type each caller passes is the one the pattern is compiled at, and a caller that passes another satisfier has the pattern read as that type's variant, as below; a capability's or a data type's parameter, `Self` among them, is not one, and nor is one whose bounds leave the pattern's arguments open, `r: R is Eq` matched with `Maybe.Just(x)`, which stays `T002`, since the body would fix them where no caller does), a `let`, a field, a call's result, and on a static member's anonymous result (`Self.fn mk(n: u8) -> is Result of (String, Self)`), `Outcome.Ok(k)` binds `k` to the satisfying type. Where the chosen type satisfies `Result` in two ways that both fit the bound and give it different arguments (`data Res of (P, Q)` with `Res satisfies Result of (Q, P)` and `Res satisfies Result of (P, Q)`, matched on `is Result of (String, K)`), the fields' types are not known: `error[T011]` at the pattern, ``declare `Res satisfies Result` once`` *(author's choice)*. A program's type that satisfies `Result` only at other arguments (`Result of (ArithmeticError, A)`) does not displace `Parsed`, and `Parsed` does not hold a `Result` whose error is not a `ParseError`. A variant pattern of another type than the one chosen (`Parsed.Ok` where the program's `Outcome` is chosen; the slice chooses one type per capability for the whole program, `docs/plans/implementation-plan.md`, Phase 4.2, item 35) matches the variant of the chosen type that implements the same constructor requirement: `Parsed.Ok(v)` is `Outcome.Good(v)` where `Parsed` maps `Ok as ok` and `Outcome` maps `Good as ok`, with its field patterns as written, at the top of a `match` and below it, guarded or not. This holds where one capability's constructors pair every variant of the two types with one of the other, at the same number of fields, and every capability that pairs them pairs them alike; otherwise (a variant of the chosen type no constructor maps, a trailing field with a default, two pairings) the `match` is not compiled: the backend reports `B005`.

**Rule S4.9.e (`ParseError`).** The error of `parse` is a type of its own (owner's decision of 2026-11-25), so that a program tells the failures apart by their variant, not by comparing text:

```fixed
pub data ParseError:
    Invalid       // the text is not in the type's grammar (Rules S4.9.b, S4.9.c)
    OutOfRange    // it is, and its value is outside the type

pub ParseError satisfies Eq      // derived
pub ParseError satisfies Show:
    fn show = match self:
        ParseError.Invalid => "not a number"
        ParseError.OutOfRange => "out of range"
```

`Invalid` takes precedence: `"12a"` is `Invalid` whatever the length of its digits. The empty string is `Invalid` *(author's choice: a variant of its own, `Empty`, is not built; a program that needs the difference tests `s == ""` before it parses)*. `ParseError` carries no position of the offending byte.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, items 22 (`max`, `min`) and 35 (parsing).

**Rule S4.9.k (The laws of the integers).** `Integral` is a tag with laws (owner's decision of 2026-12-23, `docs/decisions/P9-algebraic-props.md`): it adds no member to `Numeric` and `Ord`, as `RandomAccess` adds none.

```fixed
pub cap Integral extends Numeric + Ord:
    prop addCommutes: forall (a: Self, b: Self) -> a + b == b + a
    prop addAssociates: forall (a: Self, b: Self, c: Self) -> (a + b) + c == a + (b + c)
    prop addZero: forall (a: Self) -> a + 0 == a
    prop subtracts: forall (a: Self, b: Self) -> (a - b) + b == a
    prop mulCommutes: forall (a: Self, b: Self) -> a * b == b * a
    prop mulAssociates: forall (a: Self, b: Self, c: Self) -> (a * b) * c == a * (b * c)
    prop mulOne: forall (a: Self) -> a * 1 == a
    prop distributes: forall (a: Self, b: Self, c: Self) -> (a + b) * c == a * c + b * c
    prop shifts: forall (a: Self, b: Self, c: Self) -> a < b implies a + c < b + c
    prop scales: forall (a: Self, b: Self, c: Self) -> a <= b && 0 <= c implies a * c <= b * c
    prop grows: forall (a: Self) -> a < a + 1
    prop discrete: forall (a: Self, b: Self) -> a < b implies a + 1 <= b
    prop divides: forall (a: Self, b: Self) -> b != 0 implies a == (a / b) * b + a % b
    prop remainsBelow: forall (a: Self, b: Self) -> 0 < b implies a % b < b && 0 < a % b + b
    prop remainsAbove: forall (a: Self, b: Self) -> b < 0 implies b < a % b && a % b + b < 0
    prop remainsPositive: forall (a: Self, b: Self) -> b != 0 && 0 <= a implies 0 <= a % b
    prop remainsNegative: forall (a: Self, b: Self) -> b != 0 && a <= 0 implies a % b <= 0
    prop wrapAddCommutes: forall (a: Self, b: Self) -> a.wrappingAdd(b) == b.wrappingAdd(a)
    prop wrapAddAssociates: forall (a: Self, b: Self, c: Self) -> a.wrappingAdd(b).wrappingAdd(c) == a.wrappingAdd(b.wrappingAdd(c))
    prop wrapAddZero: forall (a: Self) -> a.wrappingAdd(0) == a
    prop wrapMulCommutes: forall (a: Self, b: Self) -> a.wrappingMul(b) == b.wrappingMul(a)
    prop wrapMulAssociates: forall (a: Self, b: Self, c: Self) -> a.wrappingMul(b).wrappingMul(c) == a.wrappingMul(b.wrappingMul(c))
    prop wrapMulOne: forall (a: Self) -> a.wrappingMul(1) == a
```

- A law speaks of an operation where it has a value (`spec/properties.md` Rule P4.2.a). `a + b` that overflows has none, so the laws hold of `u8` as of `i64`.
- The integer types satisfy `Integral`, compiler-provided, and hold the laws by construction, as they hold those of the order (Rule S4.8.a). `f32` and `f64` do not: `f64 satisfies Integral` is `T010`, since they have no `Ord`.
- A program's data type that satisfies it, or a capability that extends it, discharges each law as Rule S4.8.a says. The operators of a data type are outside the prover's fragment, so each is `E112` until the satisfaction writes `assume prop <law>` for it (`modes/integral`).
- Five are the laws of division (owner's decision of 2026-12-23). `/` truncates toward zero, so the remainder is nearer zero than the divisor and has the sign of the dividend. They determine `a / b` and `a % b` wherever `b` is not zero, and say nothing where it is.
- The six whose names start with `wrap` are the laws of the members that wrap (owner's request of 2026-12-27). Wrapping arithmetic is total, so they hold of every value. The prover uses them at an integer type, where a prop calls these members.
- What a literal other than 0 and 1 stands for is no law.
- **The laws are no evidence of a range** (owner's decision of 2026-12-30). `Integral` says that a type is no float and no decimal. Which integers the type has, and what a conversion of it gives, it does not say, so no effect and no check goes because of it (`spec/effects.md` Rule E3.6.e.13).

**Rule S4.9.k.1 (Products, for the prover).** The prover decides sums by itself and knows of a product only what a prop says. The prelude has four props at the top level (`spec/properties.md` Rule P4.3.b) that say it:

```fixed
prop signed: forall (a: N is Integral, c: N) -> 0 <= c implies
    a == 0 && a * c == 0 * c || 0 < a && a * c >= (0 + 1) * c || a < 0 && (a + 1) * c <= 0 * c
prop squares: forall (a: N is Integral) -> a < 1 + 1 || a * a >= (1 + 1) * a
prop ordered: forall (a: N is Integral, b: N, c: N) -> 0 <= c implies
    a == b && a * c == b * c || a < b && (a + 1) * c <= b * c || b < a && (b + 1) * c <= a * c
prop nonNegative: forall (a: N is Integral, b: N) -> 0 <= a && 0 <= b implies a * b >= 0 * b
```

- They follow from the laws of `Integral`, so they are no laws of it: a type that satisfies `Integral` has nothing more to discharge. Each is proved in the compiler's tests from `scales`, the ring's laws and the order, without the other three.
- Their instances for the products of a goal are premises of range goals and of props (`spec/effects.md` Rule E3.6.d, item 2; `spec/properties.md` Rule P7.2), in every file and in the prelude. They have no line in `props.lock`; the prover's version covers them.
- Their names are not in a program's scope, so a program may declare a prop `ordered` of its own.
- **What the compiler keeps** is the order in which laws are applied and the choice of instances. A product of sums is read as a sum of products by the law `distributes`, from the left to the right, one summand at a time. A quotient and a remainder are two unknown integers, of which the five laws of division say what is true. The compiler reads both from the text of the prelude. So is the constant that `ordered` takes for `b`, one that a premise compares `a` with. That the factors of a product may stand in any order, that equal products have one name, and that an instance naming a product the goal and its premises do not have is left out, is its own.

**Rule S4.9.o (Rounding to places).** `x.roundTo(n)`, a member of `cap Rounded`, is `x` rounded to `n` digits after the point:

```fixed
pub cap Rounded:
    fn fixed(places: u64) -> String         // the text: Rule S4.10.c
    fn scientific(places: u64) -> String
    fn roundTo(places: u64) -> Self with Rounding
```

It rounds to the nearest, and of two as near to the one whose last digit is even, as every operation here does. `f32`, `f64` and `Decimal64` satisfy it. At `Decimal64` the result is exact: `(2.675 is Decimal64).roundTo(2)` is `2.68`, and `19.99 * 1.21` rounded to 2 is `24.19`. A float type does not have most decimals, so there the result is the float nearest to the decimal that `fixed(n)` writes: `(2.675).roundTo(2)` is `2.67`, since the `f64` is below 2.675. NaN and the infinities stay as they are. It follows that `x.roundTo(n).fixed(n)` is `x.fixed(n)`, which `modes/decimal64_places` checks on values and no law states *(as built)*. The result is never beyond the range of the type, so no `Overflow` is performed. To round to tens or hundreds a program divides first: `(x / 100).roundTo(0) * 100`.

**Rule S4.9.p (The numbers of a type that rounds).** A type that satisfies `Precision` says which numbers it has:

```fixed
pub cap Precision:
    Self.fn radix -> u64
    Self.fn whole -> u64
    Self.fn places -> u64
```

They are `digits * radix^e`, for every integer `digits` from `-whole` to `whole` and every integer `e` from `-places` to a greatest one that is not negative. The type promises two things: each of its values is one of these or none of the numbers (a NaN, an infinity), and each member of the prelude's capabilities that gives a value of the type, `+`, `-`, `*` and `/` among them, gives the exact result where it is one of these, without an abort. IEEE 754 promises both.

| Type | `radix` | `whole` | `places` |
|---|---|---|---|
| `f32` | 2 | 2^24 | 149 |
| `f64` | 2 | 2^53 | 1074 |
| `Decimal64` | 10 | 10^16 | 398 |

The compiler reads the three to show that an operation performs no `Rounding`, `Overflow` or `DivideByZero` (`spec/effects.md` Rule E3.6.k), and it knows these numbers from nowhere else. A program's own type may satisfy it, and its effects are then removed the same way. Nothing checks the promise *(as built)*: no law states it, and Rule E3.6.k says what one that is wrong does. Each body is a constant; of one that is not, the compiler reads nothing.

### 4.10 `cap Show`

```fixed
pub cap Show:
    fn show -> String
```

Convert a value to a human-readable `String`. `Show` is a lawful capability: `show` on a value of a type parameter needs `T is Show` (`spec/type_system.md` Rule 5.1.3). It is not the diagnostic mechanism. `inspect` and `trace` print a value of any type with no bound (`spec/diagnostics.md`). Auto-derived for `data` types whose every field type satisfies `Show` (component-wise concat with constructor name and parens).

All primitive types (`bool`, integer types, `f32`, `f64`, `String`, `char`, `()`) satisfy `Show`. The prelude writes the `show` of the integers (decimal digits, after a `-` where the value is below zero), of `bool` (`true`, `false`) and of `char` (the character itself).

**Rule S4.10.a (The text of a float).** `show` of a finite `f64` gives the fewest significant digits, at most 17, that `f64.parse` reads back as the same value: for each count of digits, the decimal nearest to the value (the even last digit where two are as near), and of these the first that reads back. The digits are written out with at least one after the point where the value is at least 10⁻⁴ and below 10¹⁶ (`"10.0"`, `"0.30000000000000004"`), and otherwise as `d.ddde±xx`, with a sign and at least two digits in the exponent (`"1e+300"`, `"5e-324"`). Zero is `"0.0"`, or `"-0.0"`; the others are `"NaN"`, `"inf"` and `"-inf"`. An `f32` is shown as the `f64` of the same value. `parse` reads no `+`, so it does not read the text of a value from 10¹⁶ on.

**Rule S4.10.b (String interpolation).** (Owner's request and decisions of 2026-12-28, after Scala's.) A name that touches the opening quote of a string literal makes it an interpolated one (`spec/syntax_grammar.ebnf`, `INTERPOLATED_LITERAL`). Its value holds expressions between its texts:

```fixed
s"Hi $name, ${a + b} left, $$5"        // a String, each value as its `show` gives it
raw"C:\new\$file"                      // the same, and `\` is an ordinary character
sql"select * from t where id = $id"    // what the program's `sql` makes of it
```

- *`s` and `raw`* give a `String`. The type of each value satisfies `Show`; a type parameter needs the bound (`T022` otherwise). Each piece is added to the text so far (`spec/memory_management.md` Rule PR8.2.b), so the time is linear in the length of the result. Where a value comes first, its own text is the one that grows: `s"$text$n"` adds to `text` in place where nothing else uses it.
- *Any other prefix* is a function of the program without parameters. `sql"select $x, ${y} from t"` is `sql().text("select ").value(x).text(", ").value(y).text(" from t").done()`. A text without characters is left out. These are ordinary calls: `text` takes the source's characters, escapes not read, `value` states what it takes by its own bound, and `done` gives the result, which need not be a `String`.
- *Evaluation* is from left to right, and the effects of an expression are those of the code around the literal.
- `s`, `raw` and `f` (Rule S4.10.c) are not names: a variable `s` is no obstacle to `s"…"`, and a program cannot give them another meaning. `trace"…"` and `unreachable"…"` are the diagnostic sinks (`spec/diagnostics.md` Rule DG3.2).

Scala passes all texts and all values to one method. Fixed has no argument list of values of different types, hence one call for each piece.

**Rule S4.10.c (Layouts, `f"…"`).** (Owner's decisions of 2026-12-28, after Scala's `f` and C's `printf`.) `f"…"` is `s"…"`, but a value may have a layout right after it: `%`, a flag, a width, a point with a precision, and a conversion. The compiler reads the layout and replaces it with a call of the prelude; nothing reads a layout at run time.

| Layout | Text | The value |
|---|---|---|
| `$n%d` | `n.show()` | satisfies `Integral` and `Show` |
| `$n%x` | `n.hex()` | satisfies `Hexadecimal`, as each integer type does |
| `$x%.2f` | `x.fixed(2)`; without a precision, 6 | satisfies `Rounded`, as `f32`, `f64` and `Decimal64` do |
| `$x%.2e` | `x.scientific(2)`; without a precision, 6 | satisfies `Rounded` |
| `$a%s`, `$a` | `a.show()` | satisfies `Show` |

- *Width and flag.* `%5d` puts spaces before a text of fewer than 5 characters, `%-5d` puts them after it, and `%05d` puts zeros after the sign: `f"${-42}%05d"` is `-0042`. A width counts code points. A flag needs a width, `0` does not go with `s`, and a precision goes with `f` and `e` only.
- *`%%`* is one `%`. Any other `%` that is no layout after a value is `E006`, as is a layout that is none of these. A value of a type that its layout does not take is an error at the value.
- *`x.fixed(n)`* has `n` digits after the point, and no point where `n` is 0. *`x.scientific(n)`* has one digit before the point, `n` after it, and an exponent of at least two digits: `1.235e+04`. Both round the exact value of the number to the nearest, and of two texts as near take the one whose last digit is even, as C does: `(2.5).fixed(0)` is `2`, and `(2.675).fixed(2)` is `2.67`, since the float is below 2.675. The sign of a float stays where all digits are 0: `-0.00`; a `Decimal64` has no negative zero, so `(-0.004 is Decimal64).fixed(2)` is `0.00` *(author's choice)*. What is no finite number has its `show`, and `%06.1f` puts spaces before that and not zeros.
- *`n.hex()`* has small letters and no prefix. A negative integer gives its two's complement in the size of its type: `ff` for the `i8` -1.
- *`text.padLeft(w, c)`* and *`text.padRight(w, c)`* give a text of at least `w` characters, with as many `c` before or after `text` as that takes.

### 4.11 `cap Clone`

```fixed
pub cap Clone:
    fn clone -> Self
```

`clone` returns a value equal to the receiver (P6 D10): where `Self` also satisfies `Eq`, `x.clone == x`. `Clone` does not extend `Eq`, so the law is stated here and not as a `prop` of the capability.

**What `clone` is for** (owner's decision, fourth round of P6). `clone` copies the value to the heap, where it is counted by reference from then on: the result has the lifetime class `Heap` (`spec/memory_management.md` Rules MM3.1, MM5.5.a). It is the program's escape hatch for a value it knows will live long. The compiler otherwise picks the class of every value by its analysis, and copies a value out of a shorter-lived class where the analysis fell short (evacuation, Rule MM5.5); `clone` is that same step asked for by the program, at a place the program chooses. Called on a value right after it is built, it is the same as having asked for the value to be allocated on the heap: the compiler builds it there and copies nothing. It is never needed for ownership or for sharing, which plain use of a value already gives.

**Derived `clone`.** `T satisfies Clone` with no body derives it. The result is a `Heap` value equal to the receiver. Parts of the receiver that are already `Heap` cells are shared, with their counts raised, and not copied; a receiver that is wholly on the heap is returned itself (confirmed by the owner: the decision says where the result lives, and a copy of a cell that is already there would change nothing the program can observe). A `clone` is honoured as written: its result is a heap cell also where the program only reads it (`let q = p` lets the compiler choose; warning `W111`), `spec/memory_management.md` Rule MM5.5.a. Scalars, `()`, `String` and immediates are returned as they are.

**A written `clone`.** A satisfaction may give `clone` a body. This is how a program tunes memory management for a type: the body decides which parts are rebuilt and which are shared, for example rebuilding a compact copy of a value whose cells are scattered, or dropping a cache field. Its result is a heap cell, as Rule MM5.5.a says. The law above still binds it. A satisfier states its cost in a cost prop, as before: `prop cloneShares: constructs(clone) <= 0` for one that only shares, `prop cloneCopies: constructs(clone) <= size(self)` for one that rebuilds (`spec/cost.md` §4).

A type that must not be duplicated does not satisfy `Clone`.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 12.

`clone` on a value of a type parameter needs `T is Clone` (`spec/type_system.md` Rule 5.1.3).

**Relationship with ownership inference.** `.clone()` is never needed to satisfy ownership. Demands (`spec/quantities.md` §4.1) decide what each call needs: a `read` parameter borrows, an `own` parameter takes a counted reference, and an `exclusive` parameter given a shared value makes the compiler call the callee's shared version (Rule Q9.3). Nothing copies implicitly: a `fip fn` given a value its caller keeps refuses the call, and the program copies it itself with a function that is not `fip` (`spec/memory_management.md` Rule MM18.3); `.clone()` does not serve, as its result is shared. Values are immutable, so a copy is never observable and needs no `Clone`. `.clone()` remains for programs that want an independent value for their own reasons, for example a copying `clone` to bound how long a large structure is kept alive.

In current example code, `.clone()` was used defensively in places where borrow inference is expected to handle the duplication implicitly; the v0.4.5 sweep removed those calls.

**Derivation on request.** `Clone` is never derived silently. A `data` type whose every field type satisfies `Clone` gets the derived `clone` by declaring the satisfaction without a body (`Money satisfies Clone`). Without that declaration the type does not satisfy `Clone`, and that is how a type that must not be duplicated stays so. The prelude declares it for each of its own data types. The derived `clone` is the one described above: it builds only what is not yet on the heap, so for a receiver on the heap it states `constructs(clone) <= 0`. An immediate (`spec/compilation_model.md` Rule CM3.5) has no cell, so its derived `clone` builds nothing. Primitives satisfy `Clone` trivially. Capabilities do not auto-derive `Clone`, because the representation is not fixed. A satisfying type must opt in.

### 4.12 Cost contracts (provisional, deferred)

**Deferred to a future release** with cost props (`spec/cost.md` §1). Until then the prelude states none of these bounds and nothing checks them.

The core capabilities carry cost props (`spec/cost.md` §4). Every satisfaction must meet them (Rule CT6.3). A cost prop binds a satisfaction, not a satisfying type. Representation selection uses them (`spec/cost.md` §8). `n` is `size(self)` (`spec/cost.md` Rule CT5.1); `f` is the function argument, and `steps(f)` the cost of one call of it. The table is provisional while cost props are deferred (`spec/cost.md` §1); the prelude is written in Fixed (`compiler/src/main/resources/stdlib/prelude.fixed`).

| Capability | Member | `steps` | `constructs` | In place when exclusively owned |
|---|---|---|---|---|
| `Optional`, `Result`, `Pair`, `Ordering`, `Boolean` | constructors, accessors | `O(1)` | at most 1 | — |
| `Optional`, `Result`, `Boolean` | `fold` | `O(steps(f))` | `constructs(f)` | — |
| `Empty` | `empty`, `isEmpty` | `O(1)` | 0 | — |
| `Numeric` | arithmetic, `fromI64` | `O(1)` for the primitive types; no bound stated for user satisfactions | 0 for the primitive types | — |
| `Eq`, `Ord` | `eq`, `compare` | `O(n)` | 0 | — |
| `Show` | `show` | `O(n)` | `O(n)` | no |
| `Clone` | `clone` | at most `O(n)` plus the cost of cloning each element | at most `O(n)` plus what cloning each element builds; a sharing satisfier states `0` | no |
| `Folding` | `fold` | `O(1 + n * steps(f))` | `n * constructs(f)` | — |
| `Functor` | `map` | `O(n * steps(f))` | at most `n + n * constructs(f)` | yes: `constructs(map) − releases(map) <= n * constructs(f)` |
| `Filtering` | `filter` | `O(n * steps(f))` | at most `n` | yes |
| `Sized` | `size` | no bound stated (Rule S4.14.a) | 0 | — |
| `DenseIndexed` | `size` | `O(1)` | 0 | — |
| `RandomAccess` | `get` | `O(1)` | at most 1 | — |

The constant in `Folding.fold` covers the call on an empty receiver. The initial accumulator can be arbitrarily large even when `n = 0`, so the total-size threshold of Rule CT4.2 still applies. The callback runs zero times in this case.

Consequences already visible in `spec/type_system.md` §6.6: the built-in linked list does not satisfy `RandomAccess`, because it cannot meet its bounds, and the contiguous array does. `Clone` states the bound of a copying satisfier. A sharing satisfier is within it and says so with `constructs(clone) <= 0` (§4.11). `Map` and `Set` have no contracts yet (OQ-S2); a hash map needs a decision between its expected and its worst case (`spec/cost.md` OQ-CT4).

### 4.13 Arithmetic effects and their handlers

The prelude declares the effects of `spec/effects.md` Rule E3.6, their alias, and the handlers of Rule E3.6.h. The decision is the owner's (P6, fourth round, "Integer overflow and division"); the names `Arithmetic`, `ArithmeticError`, `arithmeticOrNone`, `arithmeticOrError`, `widen`, `rounded` and `nearest` are the author's choice, and `Rounding` is the owner's (2026-12-31).

```fixed
pub effect Overflow:
    fn overflow -> !

pub effect DivideByZero:
    fn divideByZero -> !

pub effect Rounding

pub type Arithmetic = Overflow + DivideByZero + Rounding

pub fn rounded(x: A) -> A with Rounding = ...                       // `x`, marked
pub fn nearest(body: () -> A with Rounding + E) -> A with E = ...   // the value of `body`, unmarked

pub data ArithmeticError:
    Overflowed
    DividedByZero

pub ArithmeticError satisfies Eq          // derived
pub ArithmeticError satisfies Show        // derived
pub ArithmeticError satisfies Clone

pub fn arithmeticOrNone(body: () -> A with Overflow + DivideByZero + E) -> is Optional of A with E =
    handle body():
        Overflow.overflow() => Optional.none
        DivideByZero.divideByZero() => Optional.none
        return(v) => Optional.some(v)

pub fn arithmeticOrError(body: () -> A with Overflow + DivideByZero + E) -> is Result of (ArithmeticError, A) with E =
    handle body():
        Overflow.overflow() => Result.err(ArithmeticError.Overflowed)
        DivideByZero.divideByZero() => Result.err(ArithmeticError.DividedByZero)
        return(v) => Result.ok(v)

pub fn widen(body: () -> A with E) -> A with Overflow + E = ...   // typed and compiled by the compiler
```

- **Rows.** `E` is a row variable (`spec/effects.md` Rule E8.2): the other effects of `body` pass through. A `body` that performs only one of the two arithmetic effects is accepted, since its row is a sub-row of the parameter's (Rule E4.4).
- **To an optional value.** The result of `arithmeticOrNone` is the function's choice point (`spec/type_system.md` Rule 5.1.2); `Maybe` is the prelude's canonical satisfier of `Optional` (§3.5).
- **To a result.** The prelude has no data type named `Either`; the result capability it names is `Result` (§4.2). `Result` has no canonical satisfier, so a program that calls `arithmeticOrError` declares a data type with a `pub` satisfaction of `Result`: the result is the choice point of a prelude function, for which a private satisfaction is no candidate (`spec/type_system.md` Rule 8.6.a).
- **`widen`** (not built: `docs/plans/implementation-plan.md` row 22) is a form, not a handler: it computes the arithmetic of `body` at the next wider integer type and narrows the result once (`spec/effects.md` Rule E3.6.h). Its body is supplied by the compiler, as `inspect`'s is (§5); at `i64` and `u64` it needs a 128-bit integer type, which the language does not have (`T026`; §4.9).
- **`Rounding`** is a mark without an operation (`spec/effects.md` Rule E3.6.k), so no handler clause names it. `rounded(x)` is for a member of a program's own type that rounds, and `nearest(() -> …)` for code that shows or draws a rounded value where its row may not say so. The two handlers let it pass: in `arithmeticOrNone(() -> x / y)` with floats it is in `E`, since the optional holds a rounded value. The bodies of both functions are moves of their argument, which compile to nothing.
- **At `main`** `Overflow` and `DivideByZero` are handled by the runtime, which ends the program with the position of the operation (`spec/effects.md` Rule E3.6.j).

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 22.

### 4.14 `cap Sequencing`

```fixed
pub cap Sequencing:
    fn head -> is Optional of Part
    fn tail -> Self
    Self.fn cons(h: Part, t: is Sequencing of Part) -> Self
    Self.fn empty -> Self
```

An ordered sequence of `Part`s. `cons` and `empty` are its constructor requirements, so `Sequencing` is the least prelude capability that can build a sequence: a list literal `[e1, …, en]` is `S.cons(e1, … S.cons(en, S.empty))` through it (`spec/type_system.md` Rule 5.10), and its choice point is bounded by `Sequencing of E` at least. At a concrete expected type, a static constructor requirement call takes that type as its result: `Sequencing.cons(65, List.Cons(66, List.Nil))` returning `Bytes` is a value of that bound, which selects the byte array, not the list representation, and `Sequencing.empty()` returning `Bytes` is the empty flat buffer. `head` of an empty sequence is `Optional.none`, and `tail` of an empty sequence is the empty sequence, as the prelude's `List` satisfaction gives them (§5). `Empty` (§4.6) declares only `empty`. The shape is the one in `compiler/src/main/resources/stdlib/prelude.fixed`; cost contracts for it are not stated yet (§4.12). No requirement declares a row. The number of elements is no member of `Sequencing`: it is `size`, of `Sized` (Rule S4.14.a).

**Rule S4.14.a (The number of elements).** The number of elements of a collection has one name, `size`, the member of `Sized` (owner's decision of 2026-12-29: "One name, size, for all"). `Sequencing` does not extend `Sized`, as a sequence need not know its size. A function that needs both writes `is Sequencing of A + Sized of (A, u64)`.

- `size` performs nothing (owner's request of 2026-12-29; it revises "Declare it", P6 fourth round). The elements are in memory, each takes at least one byte of an address space of 2^64, and so their number is below 2^64. The language assumes this once, here, and proves it nowhere.
- A satisfaction that counts does so with `wrappingAdd`, which performs nothing and, by the assumption, never wraps. One that counts with `n + 1` performs `Overflow`, which the requirement does not allow (`E080`).
- `Sized` promises no cost. A `List` satisfies it, and its `size` visits each element; an `Array` reads its size. A program does not choose between the two: it asks for what it does with the value, such as `RandomAccess` for reads by position, and the compiler takes a representation that has it.
- The prelude's body for a `List` is `self.foldRight(0, (_x, n) -> n.wrappingAdd(1))`. A prop may read it (`spec/properties.md` Rule P4.2.c), so `forall (a: List of u64, f: u64 -> u64) -> a.map(f).size == a.size` is `proved`. What runs is the generated loop.

**Rule S4.14.b (The tail that `cons` is given).** `S.cons(h, t)` takes a `t` of any type that satisfies `Sequencing` of the element. Where its type is `S`, `t` itself is the tail. Else its elements are first put into a new value of type `S`, in order, with the members of the two types: the caller does it, so the `t` that a `cons` receives always has the type of the satisfaction. Reading `t` takes one `head` and one `tail` for each element, so an array given as the tail of another type costs `O(n^2)`. Where the compiler knows that `S` is the built-in array, it allocates one array and stores the elements in it. In generic code, where it calls `cons` through a table, it calls `S.cons` for each element, which is `O(n^2)` if `S` turns out to be an array.

**Rule S4.14.c (`Sequencing` of the built-in array).** The members are written in the prelude, for every element alike. `head` is `get(0)`. `tail` and `cons` build one array and copy the elements as a block, in `O(n)`. References among the elements move into the new array where the old one is held alone, and are counted once more where it is shared. `empty` is an array of size 0. A program that takes a sequence apart with `head` and `tail`, or builds one with `cons`, asks for `Sequencing` alone and gets a `List`; the array is selected only with a bound such as `RandomAccess` (Rule S4.16.a).

A list literal is not built at an array type (`spec/type_system.md` Rule 5.10): it is a `List`, and `T002` or `T010` where an array is wanted. When it is built at an array type, it is to be one allocation and `n` stores. The `n` calls of `cons` that §4.14 describes give the same value and would cost `O(n^2)`.

**Rule S4.14.d (A stated size).** (Owner's decision of 2026-12-30.) The generator `ofSize` says how many elements a value has, as `ofSides` does for the sides of a `Grid` (Rule S4.16.f):

```fixed
fn ofSize(n: u64) -> cap of (C is Sized of (A, u64)) =
    prop long: Self.size() == n
```

`-> is Counts + ofSize(256)` states it of a result, and `w: is Values + ofSize(25)` requires it of a parameter (`spec/effects.md` Rule E3.6.e). It is in the prelude until the standard library has modules (`docs/plans/implementation-plan.md`, item 59).

**Rule S4.14.e (A sequence that can be folded).** (Owner's decisions of 2027-01-01.)

```fixed
cap FoldingSequence extends Sequencing + Folding:
    Self.fn indices(n: u64) -> Self of u64
```

`indices(n)` holds the numbers below `n`, from 0 on, in order. `FoldingSequence.indices(n).fold(init, f)` is the loop over them: it builds no list, and in `f` the element is known to be below `n` (`spec/effects.md` Rule E3.6.d, item 4).

- `Sequencing` does not extend `Folding`, and no type has `FoldingSequence` because it has both: it says so with `satisfies`. `List` and `Array` do.
- `indices` is not a member of `Sequencing`. A type may satisfy `Sequencing` for one element type alone, as a program's own bytes do (Rule S3.7.a), and such a type has no `Self of u64`. It cannot satisfy `Folding` either (`spec/type_system.md` Rule 5.3).
- `List.indices(n)` is an `unfold`, which fuses in every package that folds it (`spec/type_system.md` Rule 7.4.b.1). A builder that a library writes need not fuse in the packages that import it. `Array.indices(n)` is a `tabulate`: the array is built.

### 4.15 `cap Decimal`, `cap ExactDecimal` and `data BigDecimal`

A decimal number, the number of JSON (owner's decisions of 2026-12-01,
`docs/decisions/P6-resolution-round-2026-11-20.md`, "`Json` numbers and the capability `Decimal`"
and "`Decimal`: names and the prelude's candidate"). ECMA-404 gives a notation and no limits; the
capability reads it, shows it, compares and converts values, and has no arithmetic: a later version
with exact arithmetic replaces its inside without changing its surface. `Decimal` takes three of its
members from the capabilities it extends: `fromI64` from `FromInteger` (§4.9), `parse` from
`Parseable` (Rule S4.9.b) and `toF64` and `toF32` from `ToFloat` (Rule S4.9.j), so a type that
satisfies `Numeric` too has one member of each name (user's request of 2026-12-30). A satisfier may
round (`Decimal64`, §4.20); `ExactDecimal` is the decimal of any precision (Rule S4.15.f).

```fixed
pub cap Decimal extends FromInteger + Parseable + ToFloat:
    Self.fn fromU64(n: u64) -> Self with Rounding
    Self.fn fromF64(x: f64) -> is Optional of Self with Rounding
    fn toI64 -> is Optional of i64
    fn toU64 -> is Optional of u64
    fn isInteger -> bool

pub cap ExactDecimal extends Decimal

pub data BigDecimal:
    SimpleInt(value: i64)
    Split(coefficient: i64, exponent: i32)
    Large(negative: bool, digits: Array of u8, exponent: i64)

pub BigDecimal satisfies ExactDecimal
pub BigDecimal satisfies FromDecimal
pub BigDecimal satisfies Show       // the canonical text
pub BigDecimal satisfies Eq         // derived: equality of values, by Rule S4.15.a
pub BigDecimal satisfies Ord        // `compare` is by value; `lt` and `le` from it
```

`BigDecimal` satisfies `PartialOrd` through `Ord`: `<` and `<=` are `compare` read as `Less` and as not `Greater` (§4.8). Its `Eq` is derived, field by field, so `a == b` is identity of representations, and so is `Substitutive`: it holds for every value a program can build: the prover may take it as identity (§4.7.a). The laws of §4.8 hold for canonical values, the only ones a program can build (Rule S4.15.a, `E111` otherwise); Rule S4.15.d makes them premises.

`BigDecimal`'s `toF64` and `toF32` perform `Rounding`, and its other members perform nothing.
`fromI64` is `FromInteger`'s, declared `with Overflow + Rounding`: a call through a bound
(`D.fromI64(n)` with `D is Decimal`) has that row, and a call on `BigDecimal` itself performs
nothing, as its body performs nothing (`spec/effects.md` Rule E3.6.c). `BigDecimal` is the prelude's one satisfier
of `ExactDecimal`; at a choice point bounded by `Decimal` alone, `Decimal64` is a candidate beside it
(Rule S4.15.f).

**Rule S4.15.a (One value, one representation).** A `Split` or `Large` stands for its coefficient
(`coefficient`, or `digits` read as an integer, most significant first, and negated where `negative`)
times ten to its `exponent`. A value takes the first variant that can hold it: `SimpleInt` for every
integer in `i64`, zero among them (zero has no sign); `Split` for a value that is not such an integer
and whose coefficient without trailing zeros fits `i64` and whose exponent fits `i32`; `Large` for
everything else, a coefficient beyond `i64` or an exponent beyond `i32`, the digits from 0 to 9, the
first and the last not zero. `1`, `1.0`, `10e-1` and `0.1e1` are `SimpleInt(1)`; `1.5` is
`Split(15, -1)`; `1e19` is `Split(1, 19)`; `9223372036854775808` (one beyond `i64`) and
`1e2147483648` are `Large`. So the derived `Eq`, field by field, is equality of values. Both
invariants are props of the data type, `splitCanonical` and `largeCanonical`, each a call of a
predicate of the same name that the prelude writes (`spec/properties.md` Rule P3.2.c):
`splitCanonical(coefficient, exponent)` holds where the coefficient has no trailing zero and, for an
exponent from 1 to 18, the coefficient times ten to it leaves `i64`; `largeCanonical(negative,
digits, exponent)` holds where the coefficient leaves `i64` or the exponent leaves `i32`, each digit
is from 0 to 9, and the first and the last are not zero. The prover reads the first and takes the
second as an unknown truth value, since a prop cannot yet speak of the elements of an array
*(author's choice)*. The owner's bound `u8 + between(0, 9)` on the digits is not built: a refinement
is not yet a type argument (`E107`), so the digits are `u8` and their range is part of the invariant.

Each invariant is checked where a value is built (`spec/properties.md` Rule P3.2.a), in the
prelude's code as in a program's; nothing is trusted. So a program's `BigDecimal.Split(150, -2)` is
`E111` (refuted), its `Split(15, -1)` is `1.5`, and it may build a `Large` in the branch of an `if`
that calls `largeCanonical` on the same three fields, else `E111`. `parse` and the conversions build
every value in the variant given above. So `Ord`, `Eq` and `Substitutive` agree on every value there
is (owner's decision of 2026-12-01).

**Rule S4.15.b (`parse`).** `BigDecimal.parse(text)` (or `ExactDecimal.parse`, or `D.parse` for `D is ExactDecimal`) reads the whole string as
an ECMA-404 number and nothing more: `-?`, then `0` or a digit 1-9 and digits, then optionally `.`
and digits, then optionally `e` or `E`, an optional `+` or `-`, and digits. A leading `+`, a leading
zero (`01`), `.5`, `5.`, `1.e5`, `Infinity`, `NaN`, white space, `_` and any other byte are
`ParseError.Invalid`. A text whose value needs an exponent of its last significant digit beyond
`i64` is `ParseError.OutOfRange` (`1e9223372036854775808`, `0.1e-9223372036854775808`), whatever
the length of its digits; zero is zero whatever its exponent (`0e99999999999999999999` is `0`). The
exponent is never expanded into digits: `1e999999999999` takes the room of its one digit. The limit
of the type is the `i64` exponent of `Large`, for every value (it replaces the `i32` limit of item 4
of the decision). Every satisfier of `Decimal` reads this grammar; one that rounds rounds the value
it reads, and has limits of its own (`Decimal64`, Rule S4.20.b).

**Rule S4.15.c (`show`).** The canonical text of the value, which `parse` reads back to the same
value and `f64.parse` reads (Rule S4.9.c): a `-` for a negative value, then, with `k` significant
digits and the point after the first `n` of them, ECMAScript's choice of form (`Number::toString`)
applied to the exact digits *(author's choice for the threshold)*: where `k <= n <= 21`, the digits
and `n - k` zeros (`100000000000000000000`); where `0 < n <= 21`, the digits with the point inside
(`1.25`); where `-6 < n <= 0`, `0.`, `-n` zeros and the digits (`0.000001`); else the first digit,
a point and the others if any, `e`, a `-` if negative, and `n - 1` (`1e21`, `1.5e-7`), never a
`+`. The notation is not kept: `1.0` and `10e-1` print as `1`. Every `i64` prints as its `show`.

**Rule S4.15.d (Order).** `compare` is by value: `-1e30 < -1e29`, `1.25 < 1.5`, `1` equals `1.0`. Its laws (§4.8) are premises wherever a prop names `BigDecimal`, as `BigDecimal.StrictPartialOrd.transitive` and the rest, `assumed` without an `assume` in the program (the one exception to Rule S4.8.a's `E112`), trusted: `props.lock` writes them `assumed` with the reason `trusted: the prelude's compare and ==, checked by modes/decimal_laws` (owner's decision of 2026-12-01, evening, item 7). The test `modes/decimal_laws` checks, over hostile texts (`1`, `1.0`, `10e-1`, `-0`, the ends of `i64` and one past each, `1e19`, exponents past `i32`, long digit runs differing in the last digit, one value as `Split` and as `Large` candidates), that `a == b` exactly where `compare` gives `Equal`, that `compare` is antisymmetric in sign, and transitivity over every triple. For the prover a `BigDecimal` is an opaque value, its comparisons uninterpreted, since it does not read the body of `compare`; a type whose derived order rests on it offers no laws.

**Rule S4.15.e (Conversions).** `fromI64` is `SimpleInt`, and `fromU64` is exact and total.
`fromF64(x)` is the shortest decimal that reads back to `x`, the digits `x.show()` prints (§4.10):
`fromF64(0.1)` is `0.1`, not the binary value; `none` for NaN and the infinities, zero for negative
zero. `toI64` and `toU64` are `some` only for an integer in the type's range (`1e2` is `100`, `1.5`
and `-1` as `u64` are `none`). `toF64` is the `f64` nearest the value, ties to even, as `f64.parse`
rounds its text (Rule S4.9.c), the infinity of the value's sign above the largest finite value (it
was `none` before `Decimal` extended `ToFloat`), and zero of the value's sign below half the least
subnormal; `toF32` is the nearest `f32`, rounded once from the decimal, not through `f64`.
`isInteger` holds for an integer, zero among them.

**Rule S4.15.f (Exact and rounding decimals).** `Decimal` states no precision (user's request of
2026-12-30): `Decimal64` satisfies it and rounds to sixteen digits (§4.20), so `D.parse(t)`,
`D.fromU64(n)` and `D.fromF64(x)` at `Decimal64` and at `BigDecimal` give different values for an
input of more digits. The members that differ are those whose requirement is `with Rounding`, and
`Decimal64`'s bodies perform it where `BigDecimal`'s do not. So a choice point bounded by `Decimal`,
of which `Decimal64` is a candidate beside another, is not decided by its score: the program chooses,
as the manifesto requires of candidates with different results (`spec/type_system.md` Rule 6.5.5.a,
which holds for every capability). `ExactDecimal` extends `Decimal` with no member of its own: it is
the bound for code that needs every digit, and a type that satisfies it promises that its `parse`,
`fromI64`, `fromU64` and `fromF64` keep them. The prelude's one candidate there is `BigDecimal`, which
performs no `Rounding` in the four. The compiler does not refuse a satisfaction of `ExactDecimal` that
does *(author's choice)*; beside `BigDecimal`, such a type makes the program choose, by the same rule.
`fn price() -> is Decimal with Rounding = Decimal.fromU64(7)` is `E064`;
`fn price() -> is ExactDecimal with Rounding = ExactDecimal.fromU64(7)` is a `BigDecimal`. A call
through the bound has the requirement's row (`spec/effects.md` Rule E3.6.c, item 2), so the second
declares `Rounding` too: a capability cannot restate the member of another without the effect. A
program that wants the row empty names the type, `BigDecimal.fromU64(7)`.

**Rule S4.15.g (Literals).** A literal at `BigDecimal` is the decimal written, exactly (§4.9): `7`,
`-1.25`, `6.02214076e23`, `1e400`. It performs nothing. `fromDecimal(digits, exponent)` is the
canonical value of `digits` times ten to `exponent` (Rule S4.15.a); it never rounds, and performs
`Overflow` where the exponent of that value is beyond an `i64`, which the body asks of an `exponent`
above 9223372036854775788. A literal of more digits than an `i64` holds keeps them all: its
`fromText` `parse`s them (`modes/big_decimal_literal`).

**As built.** The members are Fixed code in the prelude (`stdlib/prelude.fixed`). `parse` reads the
bytes of the text (Rule S3.7.c) and copies the digits once, into the array of a `Large` or a
temporary one; `show` writes bytes that are `ascii()`. `compare` compares the exponents and the arrays of
digits, not texts. `toU64` reads the text that `show` gives, `toF64` and `toF32` round the digits once
with the code of `f64.parse`, and `fromF64` reads the text of the number. A program's own data type that satisfies `Decimal` writes its bodies in the same way. Not
built: `Ord` and `Substitutive` in `Json.Number`'s bound, which wait for the equality work. State:
`docs/plans/implementation-plan.md`, Phase 4.2, item 39.

### 4.16 `cap Indexed` and `type Map`

```fixed
cap Indexed of (Index, Value):
    fn get(key: Index) -> is Optional of Value

type Map = Indexed
```

`Map of (K, V)` and `Indexed of (K, V)` name the same capability with the same arguments (Rule 5.8).
A satisfaction written under either name supplies the same `get` member. The key can have any type.
Lookup returns `some` for a present key and `none` for an absent one. Neither name requires a size,
dense keys, construction, insertion or a particular lookup cost. A separate law must connect lookup
to `Sized` before an optimiser can use a size bound to rule out `none`.

**Rule S4.16 (Dense lookup).** A collection opts into zero-based dense lookup by satisfying the following capability directly or through `extends`.

```fixed
type DenseIndex = Numeric + PartialOrd

cap DenseIndexed of (A, I is DenseIndex) extends Indexed of (I, A) + Sized of (A, I):
    prop validIndex: forall (c: Self, i: I) ->
        0 <= i && i < c.size() implies c.get(i).fold((_) -> true, () -> false)
```

The index and size share type `I`. `Sized` requires `Numeric`, which also provides the zero literal.
`PartialOrd` provides both comparisons. Every position in the half-open interval from zero to
`size()` has a value. The law says nothing about negative, incomparable or out-of-range keys.
It imposes no lookup cost and assumes no particular division semantics.
The law observes the present branch of `Optional.fold` directly because a satisfaction can override `isDefined` (§4.1).
A compiler eliminating a fallback must establish that the actual fold cannot invoke it (Rule P9.2).

The compiler records `validIndex` per satisfaction, which has to discharge it (Rule S4.16.i): code takes from it that a position below the size has a value. The compiler shows it of the bodies of `get` and `size` where it can. One that stays open is `error[E112]`, unless the satisfaction explicitly writes `assume prop validIndex`. The compiler never supplies this assumption from the two parent bounds.

**Rule S4.16.a (Constant-time lookup).** `RandomAccess` is a tag over dense lookup, with one law: `get` takes constant time. It adds no member.

```fixed
cap RandomAccess of (A, I is DenseIndex) extends DenseIndexed of (A, I)
```

A satisfaction supplies `get` and `size` through `DenseIndexed`. The law is the `RandomAccess` row of §4.12, the cost prop `steps(get) is O(1)`. The prelude does not write it, because cost props are deferred to a future release (`spec/cost.md` §1; owner's decision of 2026-12-22). Until then the law is the promise of whoever writes the satisfaction: a collection whose `get` walks its elements should satisfy `DenseIndexed` and not `RandomAccess`, and nothing reports one that claims it.

**Rule S4.16.b (A present value or an abort).** `DenseIndexed` has one member with a body:

```fixed
effect OutOfBounds:
    fn outOfBounds -> !

fn boundsOrNone(body: () -> A with OutOfBounds + E) -> is Optional of A with E

    fn at(index: I) -> A with OutOfBounds = self.get(index).fold((v) -> v, () -> OutOfBounds.outOfBounds())
```

`at` is `get` with its absent branch as an abort, so a wrong index is never read as a default value. `OutOfBounds` is abortive and built like `Overflow` (`spec/effects.md` §3.6). `boundsOrNone` gives the result back as an `Optional`. At `main` it ends the program with status 101 and `fixed: panic: index out of bounds at` the position of the operation; for the body above that position is the prelude's, except on the built-in array. There the compiler puts the body in the place of the call, with `self` and `index` the call's own, so the abort names the position of the call; the `Optional` between `get` and `fold` is not built (`spec/memory_management.md` Rule MM3.4), and what remains is one comparison with the size. The operation carries no payload, because the index type is generic. A satisfaction may write its own `at`, which must agree with `get`. It has to have a value at each position: with `0 <= index && index < self.size()` as a premise, its body performs no `OutOfBounds`, or it is `error[E112]` at the `at`. The same holds of the `at` of a `Grid`, with `x < self.width() && y < self.height()`. That it gives the value `get` gives is not checked. Where the prover shows the index in range, the built-in array reads it without a test (Rule S4.16.e).

**Rule S4.16.c (Building and replacing by position).**

```fixed
fn within(c: C is Sized of (A, I)) -> cap of (I is Integral) =
    prop inside: 0 <= Self && Self < c.size()

fn indexBelow(n: N is Integral) -> cap of N =
    prop inside: 0 <= Self && Self < n

cap Updating of (A, I is Integral) extends DenseIndexed of (A, I):
    Self.fn tabulate(size: I, f: (I is indexBelow(size)) -> A) -> Self
    fn set(index: I is within(self), value: A) -> Self
    prop built: forall (n: I, f: I -> A) -> 0 <= n implies Self.tabulate(n, f).size() == n
    prop kept: forall (c: Self, i: I, v: A) -> 0 <= i && i < c.size() implies c.set(i, v).size() == c.size()
    prop ended: forall (c: Self, i: I) -> i < 0 || c.size() <= i implies c.get(i).fold((_) -> false, () -> true)
```

`tabulate(n, f)` has size `n` and holds `f(i)` at each position `i`. It calls `f` at positions only: its signature says so, each call of `f` in the body of a satisfaction proves it, and what is passed for `f` may use it (`spec/effects.md` Rule E3.6.e, "A parameter of a function that a member takes"). So a type of one cell, whose `tabulate` calls `f(0)`, has to say what it holds for a size of 0. The built-in array is allocated before `f` is called; where it does not fit in memory, and always for 2^63 elements or more, the program stops with `out of memory`. `set(i, v)` holds `v` at `i` and is otherwise its receiver. Its costs are those of §4.12. State of the implementation: the prelude's built-in `Array of A` satisfies `Updating of (A, u64)` and `RandomAccess of (A, u64)`, its members provided by the compiler, for every `A` but a resource: numbers, records, strings, lists, functions, other arrays. An array runs no release, so an array of a resource, or of a type that holds one, is `B005`, and generic code that would keep one is `E085` at the call that gives it the resource. Code generic over `A` may hold, read and build such an array; how an element lies in it is `spec/compilation_model.md` Rule CM3.6. A bound of those capabilities selects it (`fn ramp(n: u64) -> is RandomAccess of (f32, u64) + Updating of (f32, u64) = Updating.tabulate(n, (i) -> i.toF32())`). Its elements are packed: a `bool` in one byte, 0 or 1, a data type without references that fits 8 bytes in 1, 2, 4 or 8, a larger record in 8 bytes for each of its words, and anything over eight words, or recursive, as one reference; `set` writes in place when the array is held alone and copies it once otherwise.

`Sequencing` is satisfied for the same elements (Rule S4.14.c). `==`, the order and `show` are those of the elements (Rule S4.7.f). `clone` gives the same array.

`set` has no failure to report: the index is refined (owner's decision of 2026-12-24), so each call proves `0 <= i && i < a.size()` or is `E107` at the index (`spec/effects.md` Rule E3.6.e, "A parameter of a capability's method"). What proves it:

```fixed
fn stored(a: Own, i: u64) -> Own = if i < a.size(): a.set(i, 7) else: a        // a test
fn bumped(a: Own, i: u64) -> Own with OutOfBounds = a.set(i, a.at(i) + 1)      // a read that ran
fn swapped(a: Own, i: u64, j: u64) -> Own with OutOfBounds =
    let (x, y) = (a.at(i), a.at(j))
    a.set(i, y).set(j, x)                                                      // `set` keeps the size
fn made() -> Own = zeros(4).set(3, 1)                                          // the size it was built with
fn root(a: Own, i: u64 is within(a)) -> u64 is within(a) with OutOfBounds + Diverge = ...   // a refinement
```

A program that wants the abort writes it: `if i < a.size(): a.set(i, v) else: OutOfBounds.outOfBounds()`. The built-in array stores with no test. A type that satisfies `Updating` defines `set` for a position only, and what it does elsewhere is not observable. Its body has the refinement as a premise (the same rule), so a type around an array passes the index on without a test:

```fixed
data Boxed:
    Boxed(cells: Array of u64)

Boxed satisfies Updating of (u64, u64):
    fn size = self.cells.size()
    fn get(i: u64) = self.cells.get(i)
    Self.fn tabulate(n: u64, f: u64 -> u64) = Boxed.Boxed(Updating.tabulate(n, f))
    fn set(i: u64, v: u64) = Boxed.Boxed(self.cells.set(i, v))       // i < self.size() is i < self.cells.size()
```

**Rule S4.16.d (Little-endian reads).** (`docs/plans/phase-5.1-numeric-arrays.md` §4.4.)

```fixed
cap LittleEndian:
    fn u16Le(at: u64) -> u16 with OutOfBounds
    fn f32Le(at: u64) -> f32 with OutOfBounds
```

`u16Le(at)` and `f32Le(at)` read the value whose little-endian bytes start `at` bytes into the receiver's storage. A read that does not end within the storage aborts with `OutOfBounds`. The built-in `Array of A` satisfies it for every element type it holds: on an `Array of u8` the storage is the bytes; on an `Array of f32` it is the elements' own little-endian layout, so `f32Le(4)` is element 1. An array whose elements hold references has no bytes to read: every read of it aborts, so no program sees an address. Raw X-ray and CT data is `u16` or `f32` little-endian; other widths and big-endian are not specified yet.

**Rule S4.16.e (A read in range has no test).** (`docs/plans/phase-5.1-numeric-arrays.md`, slice S5.) For `a.at(i)` with `a` a binding or a field read on one, the static prover is asked for `0 <= i && i < a.size()`, under the premises of `spec/effects.md` Rule E3.6.d, item 2, and these:

- `a.size()` is one value wherever it is written, since a value never changes. This premise also holds for a range goal of an arithmetic operation.
- Where a `let` binds `a` to `tabulate(n, f)`, its size is `n`; to `b.set(i, v)`, it is `b`'s size; to another binding, that binding's size.
- In the lambda `f` of `tabulate(n, f)`, the position is below `n`, as the signature states (Rule S4.16.c), and `n` is below 2^63: the array is allocated before the first call of `f`, and one of 2^63 elements never is (Rule S4.16.b). So `i * 2` in `f` has no overflow check, whatever `n` is.
- An `if` or a `match` in the index, or in a `let` the index names, has the value of the branch taken, under that branch's conditions, as the result of a `fn` has (`spec/effects.md` Rule E3.6.e.4).

For `a.u16Le(i)` and `a.f32Le(i)` (Rule S4.16.d) the goal is that the last byte is in range: `0 <= i && i + 1 < a.size()` and `0 <= i && i + 3 < a.size()`. The storage of an array has at least one byte for each element, so the goal is enough for every element type, and exact for `Bytes`.

Where the goal is proved, the read on the built-in array compiles to a load with no test. The size that `tabulate` and `set` give is a law of every type (Rule S4.16.i), and each type's `tabulate` is proved to pass positions, and that of a grid to give the sides it takes; that the count is below 2^63 is true of the built-in array alone. A read without a test rests on none of a program's laws: the proof records the `tabulate` and `set` calls it relies on, and the read keeps its test in a version where one of them builds another type. A read through a capability table always keeps its test. The goals are decided and recorded as range goals are (Rule E3.6.e).

Where the goal is proved, the read performs no `OutOfBounds` either, and the effect leaves its row as `Overflow` does (`spec/effects.md` Rule E3.6.e). This holds on every type, known or not: each satisfaction discharges `validIndex`, and an `at` of its own has a value at each position (Rules S4.16.b and S4.16.i). Two reads keep the effect:

- one whose proof takes that the count of a `tabulate` is below 2^63, where the type built is not known to be the built-in one: no law states that;
- `u16Le` and `f32Le` on a type that is not known to be the built-in array: `LittleEndian` has no law.

The goal reads one body; what only the caller knows serves Rule S4.16.g. A position in rows is proved where the body knows the size: with `let img = Updating.tabulate(n * n, f)`, `if x < n && y < n: img.at(y * n + x) else: 0.0` has no test.

```fixed
fn total(a: Image) -> f64 with Rounding = upto(a.size()).fold(0.0, (s, i) -> s + a.at(i))       // no test, no `OutOfBounds`
fn past(a: Image, i: u64) -> f64 with OutOfBounds = if i <= a.size(): a.at(i) else: 0.0          // tested
fn counts(raw: Bytes) -> f64 with Rounding + OutOfBounds =
    upto(raw.size() / 2).fold(0.0, (s, i) -> s + raw.u16Le(i * 2).toF64())                       // no test; `Bytes` is a bound, so the effect stays
```

**Rule S4.16.f (Values by column and row).** (`docs/plans/phase-5.1-numeric-arrays.md` §4.5.)

```fixed
fn columnOf(g: G is Grid of A) -> cap of u64 =
    prop inside: Self < g.width()

fn rowOf(g: G is Grid of A) -> cap of u64 =
    prop inside: Self < g.height()

fn ofSides(w: u64, h: u64) -> cap of (G is Grid of A) =
    prop sides: Self.width() == w && Self.height() == h

cap Grid of A:
    Self.fn tabulate(width: u64, height: u64, f: (u64 is indexBelow(width), u64 is indexBelow(height)) -> A)
        -> Self is ofSides(width, height) with Overflow
    fn width -> u64
    fn height -> u64
    fn at(x: u64, y: u64) -> A with OutOfBounds
    fn set(x: u64 is columnOf(self), y: u64 is rowOf(self), value: A) -> Self
    fn pixels -> is RandomAccess of (A, u64)
    prop kept: forall (g: Self, x: u64, y: u64, v: A) -> x < g.width() && y < g.height() implies
        g.set(x, y, v).width() == g.width() && g.set(x, y, v).height() == g.height()
```

`x` is the column, below `width`, and `y` the row, below `height`. `tabulate(w, h, f)` holds `f(x, y)` at each position and calls `f` at positions only, as that of `Updating` does (Rule S4.16.c); it performs `Overflow` where `w * h` is not a `u64`. What it returns has the sides `w` and `h`: the body of each satisfaction proves it, or is `E107` (`spec/effects.md` Rule E3.6.e, "The result of a capability's method"). `at` tests each coordinate against its own side and aborts with `OutOfBounds`, so a column past the edge is never read from the next row, as `a.at(y * w + x)` on a flat array would. `set(x, y, v)` holds `v` there and is otherwise its receiver. Its coordinates are refined as the index of `Updating.set` is (Rule S4.16.c): each call proves `x < g.width` and `y < g.height`, by a test, by a `g.at(x, y)` that ran, or by what built `g`, or is `E107` at the coordinate. `pixels()` is the same values by position, row after row: its size is `width * height` and `(x, y)` is at `y * width + x`. It copies nothing.

A grid is not a `DenseIndexed`: that capability has one index, and a grid read by one is `pixels()`. Its costs are those of `RandomAccess` and `Updating` (§4.12).

The prelude satisfies it with a data type written in Fixed:

```fixed
data Raster of A:
    Raster(width: u64, height: u64, cells: Array of A)

    prop full: forall (r: Self) ->
        if r.width == 0: r.cells.size() == 0
        else: r.cells.size() / r.width == r.height && r.cells.size() % r.width == 0
```

A bound of `Grid` selects `Raster` unless the program declares a type of its own that satisfies it (rule 4 of `spec/type_system.md` Rule 6.5.5). `set` writes in place where the raster and its cells are held alone, and copies the cells once otherwise. The element types are the built-in array's.

`full` says that `cells.size()` is `width * height`, in a form whose own arithmetic cannot overflow. It is an invariant (`spec/properties.md` Rule P3.2.a): a program that calls the constructor proves it, or the call is `E111`. `Raster.Raster(1, c.size(), c)` is accepted and `Raster.Raster(2, 2, c)` is not. The prover does not relate a product by a constant to a division, so `Raster.Raster(n, 7, Updating.tabulate(n * 7, f))` is `E111` too; `Grid.tabulate(n, 7, …)` builds that value.

The array under a `Raster` is read with no test: its index follows from the two coordinates and `full`. The tests of the coordinates go where Rule S4.16.e or S4.16.g proves them, with these premises:

- The goal of `g.at(x, y)` is `x < g.width && y < g.height`: a read with one coordinate proved makes both tests.
- Where a `let` binds `g` to `tabulate(w, h, f)`, its `width` is `w` and its `height` is `h`; to `b.set(x, y, v)`, they are `b`'s.
- In the lambda `f` of `tabulate(w, h, f)`, `x` is below `w` and `y` below `h`, as the signature states, and in a `Raster` `w` and `h` are below 2^63, since the `w * h` cells, at least one, are allocated before the first call of `f`.

A read of a program's own grid runs that type's `at`, whatever is proved.

```fixed
type Image = Grid of f32

fn mirrored(img: Image) -> Image with Overflow =
    Grid.tabulate(img.width, img.height, (x, y) -> img.at(img.width - 1 - x, y))      // no test, no effect
```

**Rule S4.16.g (A read proved at a call).** (The same plan, slice S5b.) A read whose index the body does not prove in range may be proved at a call (`spec/effects.md` Rule E3.6.e.5). The callee is a `fn`, or the body of the program that a member runs on the type of its receiver (`spec/effects.md` Rule E3.6.e.4). The compiler builds a version of the callee without the tests that the call proves, and that call runs it; a proof that rests on the caller's own caller holds in the caller's version for that one. Every other call keeps the version with the tests: a call that proves nothing, a call in a cycle, a call of a member through a bound, whose body is not known there, a function used as a value, a call of a baseline version, which reads through a capability table, a `fip fn`. The same version leaves out the checks of the operations that the call proves (`spec/effects.md` Rule E3.6.e.6). A callee has at most two such versions, one for each set of entries proved, in the order the calls are lowered; a call that proves a further set runs the version that leaves out the most tests of those it proves, or the tested one *(author's choice)*. As in Rule S4.16.e, a proof counts only where the calls it takes for ones of the built-in array build that array, in the caller and in the callee.

```fixed
fn cell(img: Image, n: u64, x: u64, y: u64) -> f64 with Overflow + OutOfBounds = img.at(y * n + x)
fn corner(n: u64) -> f64 with Overflow + OutOfBounds =
    let img = Updating.tabulate(n * n, f)
    if n > 0: cell(img, n, n - 1, n - 1) else: 0.0       // runs the version of `cell` without the test
```

**Rule S4.16.h (An index already read).** (The same plan, slice S7.) On the built-in array, `a.at(i)` has no bounds test where, in the same function and on every path to it, an earlier `a.at(i)` read the same value `a` at the same value `i`. That read had its own test or was proved in range; one that fails does not continue, and the size of an array value does not change. So `let c = h.at(b)` and then `h.at(b) + c` test `b` once. The array that a `set` returns is another value, whose first read tests again. The row keeps `OutOfBounds`.

**Rule S4.16.i (The laws of a size).** (Owner's request of 2026-12-24.) A program's data type that satisfies `DenseIndexed`, `Updating` or `Grid`, or a capability that extends one, discharges `validIndex`, that and `built`, `kept` and `ended`, or `Grid`'s `kept`, as Rule S4.8.a says of the laws of an order: `proved`, `E102` where refuted, `E112` until the satisfaction writes `assume prop <law>` for it. The compiler shows a law from the bodies, once they are typed, by the goals of Rule S4.16.e:

- `validIndex`: each value that `get` returns is `Optional.some`, a `get` of a type that has the law at a position of its own wherever this one is a position, or stands where the position is known not to be one.
- `built`: the value that `tabulate` returns has the size of its first argument. For a grid this is no law: the signature of its `tabulate` states it (Rule S4.16.f).
- `kept`: the value that `set` returns has the size of `self`, or both its sides, in each branch.
- `ended`: each value that `get` returns is `Optional.none`, a `get` of a type that has the law at a position that is one only where this one is, or stands where the position is known to be one.

The size of a value is what the body of `size`, `width` or `height` gives, as a term over the fields of `self`: `b.size()` is `b.cells.size()` for the type above. A size that reads itself, of a part of the value or through another type's size, is no such term, and is not known. A field with the name of a side is that field, and not the side. A law that these do not show goes to the static prover as any prop does.

The laws hold of every satisfaction, so a goal of `E107` takes the size of what `tabulate` and `set` give on any type, and the sides of a grid. It takes that the count of a `tabulate` is below 2^63 from the built-in types alone: no law states that. A law that is assumed and false makes such a goal wrong, as any assumed claim does (`spec/properties.md` Rule P7.8.a).

A type that writes its own `at` may let a read past its end return, and so may one that satisfies a program's capability with a member named `at`, `get`, `size`, `set`, `tabulate`, `width` or `height`, whose default may be what runs: nothing is taken from the bodies of such a type, and its laws are assumed. The body of its `set` therefore has no premise from the refinement, since a call may have proved it by such a read. The same holds of a type with `DenseIndexed` and no `Updating`, and of every type that satisfies `Grid`, whose `at` has no default: each tests or proves a position that it passes on. *(Author's choice.)*

**Rule S4.16.j (Bytes read as numbers).** (Owner's decision of 2026-12-30.) The prelude's `U16s` and `F32s` read the bytes of an array as `u16` or `f32` values, little-endian, by position:

```fixed
data U16s:
    U16s(bytes: Array of u8)

U16s satisfies RandomAccess of (u16, u64):
    fn size = self.bytes.size() / 2
    fn get(i: u64) =
        if i < self.bytes.size() / 2: Optional.some(self.bytes.u16Le(i * 2)) else: Optional.none
```

`F32s` is the same with 4 bytes and `f32Le`. The bytes are not copied. Bytes left after the last whole value are not part of it. A read is an `at`, so where its position is proved it performs no `OutOfBounds` (Rule S4.16.e), on every type, which a call of `u16Le` on a `Bytes` cannot promise:

```fixed
fn total(counts: is RandomAccess of (u16, u64)) -> f64 with Rounding = upto(counts.size()).fold(0.0, (s, i) -> s + counts.at(i).toF64())

total(U16s.U16s(Console.readAll()))
```

The constructor takes the packed array, `Array of u8`, which is what `Console.readAll` gives; a parameter typed `Bytes` may be of another type, and is `T002` there. Only the constructors make these types: no bound selects one, so `is RandomAccess of (u16, u64)` as the type of a field is still the packed array.

### 4.17 Resources: `AffineResource`, `Resource of E` and `effect Cleanup of T`

The prelude declares the compiler-recognized resource capabilities and the cleanup row entry of `docs/plans/resource-ownership.md` (implementation plan, item 52). They follow the prelude's other declarations, so earlier prelude spans do not move.

```fixed
singular cap AffineResource
singular cap Resource of E extends AffineResource:
    fn release -> () with E
effect Cleanup of T
```

- Both capabilities are singular (`spec/type_system.md` Rule 8.4.e). `AffineResource` alone permits disposal without cleanup. `Resource of E` requires a `release` whose row is the effect row `E`; a type satisfying it also satisfies `AffineResource` through `extends`. A program capability that extends either one passes it on: a type satisfying `cap Closeable extends Resource of Console` owns, releases and cleans up exactly as with `Resource of Console`, under the coherence of Rule 8.4.e. Ownership never weakens through the affine bound: cleaning up a value passed at `T is AffineResource` performs `Cleanup of T`, which for a mandatory resource is its `E`.
- `E` is an effect row given as an `of` argument: one effect (`Resource of Console`), several in parentheses (`Resource of (File of FileHandle + Fail of IOError)`, `spec/effects.md` §8.4), or `()`.
- `Cleanup of T` is a row entry, not an operation. It stands for the effects of cleaning up a value of type `T` and is written (`fn discard(consume x: T) -> () with Cleanup of T`) or inferred after typing. Where `T` is known it is the structural cleanup row of `T` (`spec/effects.md` §8.4). A written one is never an unused effect (`W081`).

### 4.18 `cap Monoid`, `Folding.foldMap` and `cap Parallel`

A monoid is a way to combine two values, with a value that changes nothing.

```fixed
cap Monoid extends Eq:
    Self.fn zero -> Self
    fn combine(other: Self) -> Self
    prop associates: forall (a: Self, b: Self, c: Self) -> a.combine(b).combine(c) == a.combine(b.combine(c))
    prop zeroLeft: forall (a: Self) -> Self.zero.combine(a) == a
    prop zeroRight: forall (a: Self) -> a.combine(Self.zero) == a

cap Folding:
    fn fold(consume init: R, f: (R, Part) -> R) -> R
    fn foldRight(consume init: R, f: (Part, R) -> R) -> R
    fn find(pred: Part -> bool) -> is Optional of Part =
        self.fold(Optional.none, (found, x) -> found.fold((_) -> found, () -> if pred(x): Optional.some(x) else: found))
    fn foldMap(f: Part -> (M is Monoid)) -> M = $combined(self, f)

fn $combined(parts: C is Folding of A, f: A -> (M is Monoid)) -> M =
    parts.fold(M.zero, (acc, x) -> acc.combine(f(x)))
```

**Rule S4.18.a (`foldMap`).** `foldMap(f)` combines `f` of each part, in order, from `zero`. The effects of `f` are those of the call. The program chooses the way to combine by the type that `f` returns: `words.foldMap((w) -> w.show())` joins text.

- `combine` performs no effect, so `u64` with `+`, which can perform `Overflow`, is no monoid. A program declares a type for the operation it wants, such as a `Sum` over `wrappingAdd`.
- The prelude gives `Monoid` to `String` (`""` and `concat`), with the laws assumed since the compiler provides `concat`, and to `Order` (`Equal`, and the first that is not `Equal`), so that comparisons by one key after another are one `foldMap`.
- A type that does not write `find` gets the one above. It calls `pred` on the parts in order, up to the first that `pred` accepts, and on none after it. A list also stops there.
- A type of a program that satisfies `Folding` need not write `fold` and `foldRight` (`spec/type_system.md` Rule 7.4.l).

**Rule S4.18.b (The laws of a monoid).** A type that satisfies `Monoid`, or a capability that extends it, discharges `associates`, `zeroLeft` and `zeroRight` as Rule S4.8.a says of the laws of an order. The laws are equations of values by `==`. The prover reads the bodies of `zero` and `combine` (`spec/properties.md` Rule P4.2.b): a law that holds is proved, and one that does not is `E102` with the values that break it, for example a `combine` that takes the mean. A law it cannot decide is `E112` until the satisfaction writes `assume prop <law>` for it, then `assumed`; so is a `combine` over `wrappingSub`, of which no law speaks. The laws of a `combine` that calls itself, as the append of a list does, are shown by induction (`spec/properties.md` Rule P7.2.d). The compiler relies on these laws: where equal values are one value (`Substitutive`), it may compute a `foldMap` over a range or an array in runs and combine their results, with the same result (`spec/quantities.md` Rule Q5.13.a, site 3). An assumed law that does not hold gives a result that may differ from run to run.

**`cap Parallel`** (owner's decision of 2026-12-25; `docs/plans/parallel-lanes.md`). A program that wants its work done in lanes, and wants to be told where that is not possible, asks with these calls (`spec/quantities.md` Rule Q5.13.e).

```fixed
cap Parallel extends Functor + Folding:
    fn parMap(f: Part -> B) -> Self of B
    fn parFoldMap(f: Part -> (M is Monoid)) -> M
```

**Rule S4.18 (Same result).** `parMap(f)` equals `map(f)`, and `parFoldMap(f)` equals `foldMap(f)`, aborts included. The row of `f` is a lane row (`spec/quantities.md` Rule Q5.13.a.1); any other row is `E113` at the call.

- Computations that are not the same function over many parts are for `par`, which is syntax and no member: `par f(a(x), b(y))`. It has no function form, since a tuple has two elements (`spec/type_system.md` Rule 5.12), so a function could return the results of two sides at most.
- `parFoldMap` needs the props of `Monoid` `proved` or `assumed`, which Rule S4.18.b asks of every satisfaction. Where one is assumed and does not hold, the result may differ from the sequential one.
- `f` may not keep a counted part of its argument, nor a counted value made outside it, in its result: `words.parMap((w) -> Entry.Entry(w, 1))` is `E113` (`spec/memory_management.md` Rule MM17.3). It may read them, and build a new value from them: `words.parMap((w) -> w.concat("!"))` and `people.parFoldMap((p) -> p.name.concat("!"))` run in lanes over arrays of strings and of records with strings (`spec/memory_management.md` Rule PR8.5).
- There are no task handles. A `fork` whose `join` comes later could be joined twice, or never, and its value would cross threads outside a fork.
- `race` is not one of these: its result depends on timing, so it performs `Concurrent` (`spec/effects.md` Rule E4.7).

**Rule S4.18.c (Who satisfies `Parallel`)** *(owner's decision of 2026-12-29)*. A type satisfies `Parallel` where its own shape can be shared out: an array by position, a tree by its subtrees. Neither member has a default body, and a `List` does not satisfy `Parallel`: its parts come one after another, so lanes would need another data structure first, and no call builds one without saying so. A program that asks for `is Parallel of A` does not get a list.

- **The built-in array.** `parMap` is `par Updating.tabulate(…)` (Rule Q5.13.e.2 there), and `parFoldMap` halves the range of positions down to one element.
- **A type of the program's own** asks for `Parallel` and gets the members from its shape (`spec/type_system.md` Rule 7.4.m): each field that holds parts is a lane. `Tree satisfies Parallel` is all that a tree writes, with no `Folding` or `Functor` beside it. A type shaped like a list, with one field of itself in each variant, is `T010`.
- **Where the shape does not say it**, the type writes the members over `par`. A rose tree, `data Rose of A: Rose(value: A, kids: List of (Rose of A))`, has all its subtrees in one field, so its shape has no two lanes. A type may write one member and get the other.

```text
Tree satisfies Parallel:                        // as the compiler writes them for a tree
    rec fn parMap(f: Part -> B) =
        match self:
            Tree.Leaf => Tree.Leaf
            Tree.Node(l, x, r) => par Tree.Node(l.parMap(f), f(x), r.parMap(f))
    rec fn parFoldMap(f: Part -> (M is Monoid)) -> M =
        match self:
            Tree.Leaf => M.zero
            Tree.Node(l, x, r) => par joined(l.parFoldMap(f), f(x), r.parFoldMap(f))

fn joined(a: M is Monoid, b: M, c: M) -> M = a.combine(b).combine(c)
```

Planned after these: `parFind(pred)`, which equals `find(pred)`: the lowest position wins, not the first in time.

### 4.19 The module `std.stream`

Streams: values made one at a time, as they are asked for (`spec/type_system.md` §7.7). The source is [`compiler/src/main/resources/stdlib/stream.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/compiler/src/main/resources/stdlib/stream.fixed).

```fixed
data Step of (E, A):
    Done
    Emit(head: A, rest: Stream of (E, A))

codata Stream of (E, A):
    step: Step of (E, A) with E + Diverge
```

**Rule S4.19.a (A step gives an element or the end).** `Step` has no variant for "nothing yet". A stage that drops elements looks for the next one before it answers, and may never find it, so `step` has `Diverge`. `E` is what a read of the stream performs: a function given to a stage runs when an element is read, and not when the stage is made.

| Function | Gives |
|---|---|
| `empty()` | no element |
| `range(from: u64, until: u64)` | `from`, `from + 1` and so on, below `until` |
| `iterate(x, f)` | `x`, `f(x)`, `f(f(x))` and so on, without an end |
| `repeatEval(f)` | what `f()` gives, called for each element, without an end |
| `emits(xs: List of A)` | the elements of `xs` |
| `map(s, f)` | `f(a)` for each element `a` |
| `filter(s, keep)` | the elements that `keep` holds of |
| `take(s, n)`, `drop(s, n)` | the first `n` elements; the ones after them |
| `takeWhile(s, keep)`, `dropWhile(s, skip)` | the elements before the first that `keep` does not hold of; those from the first that `skip` does not hold of |
| `scan(s, z, f)` | `z`, then each `f(state, a)`: one element more than `s` |
| `zipWith(s, t, f)` | `f(a, b)` for the elements at one position, until either ends; `s` is read first |
| `append(s, t)` | the elements of `s`, then those of `t` |
| `flatMap(s, f)` | the elements of each stream `f(a)`, one stream after the other |
| `fold(s, z, f)` | `f` over the elements from the first, beginning with `z` |
| `parFoldMap(s, f)` | `f(a)` of all elements, joined by `combine`, computed in lanes |
| `foreach(s, f)` | nothing: calls `f` for each element |
| `toList(s)` | the elements as a list |
| `head(s)` | the first element, or `Maybe.Nothing` |

**Rule S4.19.b (What is read).** A stage reads nothing before an element of its own is asked for, and `take(s, n)` reads no more than `n` elements of `s`. A stream is a value and not a position in one: read twice, it runs its effects twice.

**Rule S4.19.c (Consumers).** The last five rows of the table are functions with `E + Diverge`. All but `head` read `s` to its end. They are functions and no satisfaction of `Folding` or `Sequencing`, whose members have no row for what a read performs. They are called as `s |> fold(z, f)`.

**Rule S4.19.d (`parFoldMap`).** `s |> parFoldMap(f)` gives what `s |> fold(M.zero, (acc, a) -> acc.combine(f(a)))` gives, aborts included, for a type `M` that is a `Monoid`. It runs in lanes, or it is `E113` at the call with the reason (`spec/quantities.md` Rule Q5.13.e.3), as it is written with `par fold(…)`, which a program may write too: the elements need positions that are known before one is read, as those of `range(0, n) |> map(g) |> take(k)`. A plain `fold` of such a stream with an operation that is known to be associative may run in lanes too, without the promise.

**Rule S4.19.e (`Concat`).** `Stream` satisfies `Concat`: `s.concat(t)` is `append(s, t)`, for two streams of one row and one type of element, and reads nothing. It satisfies no other capability of the prelude; `docs/plans/streams.md` says what each would need.

### 4.20 `data Decimal64`

IEEE 754-2008 decimal64 (user's request of 2026-12-30), written in Fixed in the prelude: a decimal
number of sixteen significant digits and exponents of its last digit from -398 to 369, so from
`1e-398` to `9.999999999999999e384` in magnitude. A value is one `u64` in the interchange encoding
whose coefficient is a binary integer (BID), so a `Decimal64` is an immediate: a data type of one
variant and one field has the layout of its field. Its arithmetic gives the results of IEEE 754
rounded to the nearest, without its special values: an infinity is `Overflow`, a division by zero is
`DivideByZero`, and there is no NaN and no negative zero.

```fixed
pub data Decimal64:
    Decimal64(bits: u64)

    prop canonical: forall (d: Self) -> decimal64Canonical(d.bits)

pub fn decimal64Canonical(bits: u64) -> bool = ...

pub Decimal64 satisfies Eq              // derived: equality of values, by Rule S4.20.a
pub Decimal64 satisfies Substitutive
pub Decimal64 satisfies Ord             // `compare` by value; its laws assumed (Rule S4.20.d)
pub Decimal64 satisfies Show            // the canonical text of Rule S4.15.c
pub Decimal64 satisfies Precision       // radix 10, whole 10^16, places 398 (Rule S4.9.p)
pub Decimal64 satisfies Rounded         // `fixed`, `scientific`, `roundTo` (Rules S4.10.c, S4.9.o)
pub Decimal64 satisfies Limits          // ±9.999999999999999e384
pub Decimal64 satisfies Numeric
pub Decimal64 satisfies FromDecimal     // `1.5 is Decimal64` (§4.9)
pub Decimal64 satisfies Decimal         // and so `Parseable` and `ToFloat` (Rule S4.20.f)
```

`Decimal64` satisfies `Decimal` and not `ExactDecimal`, since it rounds (Rule S4.15.f). It is a
candidate for the choice point of `Json.Number`, beside `BigDecimal`: a program that builds its
numbers from `Decimal64` (`Json.Number(Decimal64.fromI64(30))`) has numbers of sixteen digits, which
`Decimal`'s members read (`n.toI64()`, `n.toF64()`), and the program chooses between the two (§3.2,
`spec/type_system.md` Rule 6.5.5.a). `fromI64` is the one member of `FromInteger` that `Numeric`
and `Decimal` share (§4.9). It is a candidate at a choice point bounded by `Numeric`, `Parseable`,
`ToFloat`, `Limits` or `Decimal` (§5, "Bare bounds").

**Rule S4.20.a (One value, one encoding).** Bit 63 is the sign. Where bits 62 and 61 are not both
1, the exponent plus 398 is in bits 62 to 53 and the coefficient in the low 53 bits; else the
exponent plus 398 is in bits 60 to 51 and the coefficient is 2^53 plus the low 51 bits. The value is
the coefficient times ten to the exponent, negated where the sign is set. Each value has one
encoding: the coefficient is at most `9999999999999999` and has no trailing zero, except at the
greatest exponent, 369, where a value of more digits needs them (`9.999999999999999e384` is
`9999999999999999e369`, `1e384` is `1000000000000000e369`); zero is 0 times ten to 0 without its
sign. The encodings of IEEE 754 for NaN, the infinities, negative zero, a coefficient beyond
`9999999999999999` and a value with trailing zeros are not values. So the derived `Eq`, field by
field, is equality of values, and `Substitutive` holds. The invariant is the prop `canonical`, a
call of the prelude's predicate `decimal64Canonical` (`spec/properties.md` Rule P3.2.c). The prover
takes it as an unknown truth value, as it takes the bit operations, so a program's
`Decimal64.Decimal64(b)` is `E111`, except in the branch of an `if` that calls
`decimal64Canonical(b)`. The prelude's code builds every value in that branch too.

**Rule S4.20.b (Rounding, `parse` and `show`).** Every result is the exact value rounded once: to
sixteen significant digits, to the nearest, of two as near the one with an even last digit; and
where the value is below `1e-398` in magnitude, to a multiple of `1e-398` (gradual underflow), and
so to zero below half of it. `parse` reads the ECMA-404 grammar of `Decimal` (Rule S4.15.b): no
leading zero (`"007"` is `ParseError.Invalid`), an exponent with an optional sign (`"1e+5"` is
`100000`), a digit string of any length, and `ParseError.Invalid` for anything else. A
text whose rounded value exceeds `9.999999999999999e384` in magnitude is `ParseError.OutOfRange`;
`"-0"` is zero. `show` is the text Rule S4.15.c gives for the value, the one `BigDecimal` prints: `1.50` prints
`1.5`, `1e21` and `1.5e-7` as written, and `Decimal64.parse(t).show()` equals
`BigDecimal.parse(t).show()` for a text whose value has at most sixteen digits and is in range.

**Rule S4.20.c (Arithmetic).** `+`, `-`, `*` and `/` round the exact result by Rule S4.20.b. A
result whose rounded magnitude exceeds `Decimal64.max` performs `Overflow`; `/` by zero performs
`DivideByZero`, `0 / 0` too. `%` is the remainder of the quotient truncated toward zero: the sign of
the dividend, exact, and `DivideByZero` by zero (C's `fmod`, not the `remainder` of IEEE 754).
The four perform `Rounding`, and `%`, which is exact, does not (`spec/effects.md` Rule E3.6.k).
`negate` performs nothing. `fromI64` rounds to sixteen digits and performs `Rounding` alone, though
the requirement declares `Overflow` too. What the prover shows to be exact performs nothing
(`spec/effects.md` Rule E3.6.k, which holds for every member below too). A call on a `Decimal64` (`x.negate()`, `-x`,
`Decimal64.fromI64(n)`) performs what the body performs, as a call of a program's member does
(`spec/effects.md` Rule E3.6.c), and a literal at the type performs nothing. A decimal has no modulus, so
each `wrapping…` member is its `saturating…` member: a result beyond the range is the greatest value
of its sign *(author's choice)*, and neither performs `Rounding`, as a float's do not; `wrappingDiv` and `saturatingDiv` by zero perform `DivideByZero`,
and `wrappingRem` is `rem`. The `checked…` members are the defaults of §4.9.

**Rule S4.20.g (Literals).** A literal at `Decimal64` is the decimal written, rounded by Rule S4.20.b:
`19.99`, `-0.10` (which is `-0.1`), `5`, `2.5e-7`. `fromDecimal(digits, exponent)` is `digits` times
ten to `exponent`, rounded once; it performs `Rounding`, and a literal, which calls it, never does. `Overflow` it performs where `exponent` is above 365, unless the
prover shows that it is not, so `1e365` is a value and `1e366` performs `Overflow`, though a
coefficient of one digit fits up to 384 *(as built)*. A literal of more than sixteen digits is rounded once, without a word
*(as built)*: `1234567890.123456789` is `1234567890.123457`.

**Rule S4.20.h (No quantum).** IEEE 754 gives a decimal a *quantum*, the place of its last digit, zeros
included: `1.5` and `1.50` are equal and differ in it. `Decimal64` keeps no zeros at the end
(Rule S4.20.a), which is what makes `==` the equality of values and `Eq` and `Substitutive` derivable.
So there is no `sameQuantum`, which would compare what a value does not have, and no `quantize(x, y)`,
which rounds `x` to the quantum of `y`: `1.00` is `1` here, so `quantize(x, 1.00)` would round to an
integer without a word. What both are used for is said with a count of digits: `x.roundTo(2)` for
the value, and `x.fixed(2)` or `f"$x%.2f"` for a text with its zeros, `1.50` (Rules S4.9.o and S4.10.c).

**Rule S4.20.d (Order).** `compare` is by value: by sign, then by magnitude with the exponents
aligned; `-1 < 0`, `0.1 < 0.25`, `1e384 < 9.999999999999999e384`. The laws of §4.8 are written
`assume prop` in the satisfaction, and `modes/decimal64_order` checks them over every triple of
seventeen values: both encodings, zero written two ways, the least and the greatest magnitude. For the prover a `Decimal64` comparison is uninterpreted.

**Rule S4.20.e (Floats).** `toF64` is the `f64` nearest the value, ties to even: the value of
`f64.parse(x.show())` (Rule S4.9.c) where it is `ok`, and infinity of the value's sign where it is
`ParseError.OutOfRange`, above the largest finite `f64`; zero of the value's sign below half the
least subnormal. `toF32` is the nearest `f32`, rounded once
from the decimal.

**Rule S4.20.f (`Decimal`'s other members).** `fromU64(n)` rounds `n` to sixteen digits, as
`fromI64` does (`Decimal64.fromU64(u64.max)` is `18446744073709550000`). `fromF64(x)` is
`Decimal64.parse(x.show())`: the shortest decimal that reads back to `x`, rounded to sixteen digits
(`fromF64(0.1)` is `0.1`, `fromF64(1.7976931348623157e308)` is `1.797693134862316e308`), `none` for
NaN and the infinities, zero for negative zero; every finite `f64` is in range. `toI64` and `toU64`
are `some` only for an integer in the type's range (`1e19` is `none` as `i64` and
`10000000000000000000` as `u64`), and `isInteger` holds for an integer, zero among them. `parse`,
`fromU64`, `fromF64`, `toF64` and `toF32` perform `Rounding`, and the others perform nothing.

**As built.** The members are Fixed code in the prelude (`stdlib/prelude.fixed`, the functions
`$d64…`) over `u64` alone, with no allocation. Coefficients are aligned by powers of ten from a
`match`, divided by constant powers of ten (which the backend turns into multiplications), tested
for a trailing zero by a multiplication and a rotation, and multiplied in limbs of eight digits;
`/` is a long division in steps of up to nineteen digits; `toF64` takes the exact path of Clinger
where coefficient and exponent allow it. `parse` reads the bytes of the text once and `show` writes
bytes that are `ascii()`. The tests are `modes/decimal64_text`, `decimal64_arithmetic`,
`decimal64_convert`, `decimal64_order`, `decimal64_literal` and `decimal64_places`. State and measurements:
`docs/plans/implementation-plan.md`, Phase 4.2, item 60.

## 5. Prelude satisfactions

The prelude declares these satisfactions, all `pub`. A satisfaction must define every member of its capability that has no default body, by a mapping, a method, auto-derivation (`spec/type_system.md` §7.4) or a built-in. The typer rejects one that leaves a member out (`spec/type_system.md` Rule 6.1.1, P6 D17). The comments say where each member comes from.

```fixed
pub List satisfies Sequencing:
    Cons as cons
    Nil as empty
    fn head -> is Optional of Part = ...    // members of `cap Sequencing` (§4.14) without a
    fn tail -> Self = ...                   // default; the prelude gives them bodies (by `match`)
pub List satisfies Sized of (A, u64):
    fn size -> u64 = ...                    // counts the elements (Rule S4.14.a)
pub List satisfies Folding              // auto-derived from variants (Rule 7.4.a)
pub List satisfies Functor              // auto-derived per Rule 7.4.c; the active type
                                        // parameter is `A` (List has only one)
pub Array satisfies Folding:            // the built-in array: by position, from the first
    fn fold(init: R, f: (R, Part) -> R) = ...
    fn foldRight(init: R, f: (Part, R) -> R) = ...
pub Array satisfies Functor:            // `Updating.tabulate` over the positions
    fn map(f: Part -> B) = ...
pub Array satisfies Parallel:           // both members (Rule S4.18.c)
    fn parMap(f: Part -> B) = ...
    fn parFoldMap(f: Part -> (M is Monoid)) = ...
pub List satisfies Filtering:           // not auto-derived: §7.4 derives no `Filtering`
    fn filter(pred: Part -> bool) -> Self = ...

pub Json satisfies Show                 // auto-derived (§4.10): every field satisfies Show (§3.2)
pub Json satisfies Eq                   // auto-derived (§4.7): every field satisfies Eq (§3.2)

pub BigDecimal satisfies ExactDecimal   // built in (§4.15): the compiler provides every member,
pub BigDecimal satisfies Show           // `show` (the canonical text)
pub BigDecimal satisfies Eq             // and `compare`; `eq` is auto-derived (Rule S4.15.a)
pub BigDecimal satisfies Ord

pub Decimal64 satisfies Eq              // derived (Rule S4.20.a); Fixed code in the prelude (§4.20):
pub Decimal64 satisfies Substitutive    // `compare`, `show`, `parse`, `toF64`, `toF32`, `min`,
pub Decimal64 satisfies Ord             // `max`, every member of `Numeric` but the `checked…`
pub Decimal64 satisfies Show            // and those of `Decimal` (`fromI64` in `Numeric`'s block)
pub Decimal64 satisfies Limits
pub Decimal64 satisfies Numeric
pub Decimal64 satisfies Decimal

pub Tuple satisfies Pair:
    Tuple as pair                       // `first` and `second` are the accessors of Rule 7.4.d
pub Tuple satisfies Functor             // auto-derived per Rule 7.4.c with right-bias:
                                        // the active type parameter is `B` (the second
                                        // projection). `tuple.map(f: B -> B') -> Tuple of (A, B')`.

pub Maybe satisfies Optional:           // §3.5
    Just as some
    Nothing as none                     // `fold` auto-derived (Rule 7.4.a); `map` (Rule 7.4.c)

pub Order satisfies Ordering:           // §3.6
    Less as lt
    Equal as eq
    Greater as gt                       // `fold` auto-derived (Rule 7.4.a)

pub bool satisfies Boolean              // built in: `yes` is `true`, `no` is `false`,
                                        // `fold` branches on the value

pub Nat satisfies Folding               // auto-derived from Zero + Succ

pub String satisfies Eq                 // built in, like the `Ord` of the integer types (§4.9)
pub String satisfies Ord
pub u64 satisfies Ord                   // and so `i8` … `i64`, `u8` … `u32`: built in (§4.9)
pub f64 satisfies Float                 // and `f32`: built in (Rules S4.9.f, S4.9.h)
pub bool satisfies Eq
pub char satisfies Eq
pub char satisfies Ord

pub u32 satisfies BitSet                // and `u64`, `BitArray` (Rule S4.9.n)
pub BitArray satisfies Eq               // by places, not by words

pub String satisfies Clone              // Clone is derived only on request (§4.11):
pub List satisfies Clone                // each declaration, without a body, asks for the
pub Maybe satisfies Clone               // derived `clone`. `Json` declares none until its
pub Tuple satisfies Clone               // fields carry `+ Clone`.
pub Order satisfies Clone
pub Nat satisfies Clone
```

`bool` has no variants, so no mapping can implement `Boolean`'s constructor requirements, and a `satisfies` block admits no `Self.fn` definition (`spec/syntax_grammar.ebnf` §9). The satisfaction is therefore built in, like the `Numeric` satisfactions of the primitive numeric types (§4.9). (Earlier drafts wrote `bool satisfies Boolean of Self` with `Self` mapped to both `yes` and `no`. `Boolean` has no `of` parameter, and one subject cannot implement two requirements.)

The right-bias commitment for `Tuple satisfies Functor` is **normative** (not commentary): per Rule 7.4.c, the active type parameter for auto-derived Functor on a multi-parameter `data` is the rightmost non-phantom one. Combined with Rule 5.4.a/b (right-aligned positional substitution for `Self of B`), this means `tuple.map(f)` consistently maps over the second projection across the spec, the example corpus, and the typer.

**Bare bounds.** A prelude data type with variants is never a candidate for a choice point through
its satisfaction of a capability that Rule 7.4 derives from fields, `Show`, `Eq` or `Ord`, or that extends one of them, whether
the satisfaction is derived, written, or provided by the compiler (`Json satisfies Show`,
`ParseError satisfies Show`, `BigDecimal satisfies Ord`): a bare `is Show` or `is Ord` is not made
ambiguous by them, and is `String`. A satisfaction of another capability counts (`BigDecimal
satisfies ExactDecimal` makes `BigDecimal` a candidate for `is Decimal + Show + Eq + Ord + Substitutive`), as does `Clone`,
which is derived only on request *(author's choice)*. So `Decimal64` is a candidate at a choice
point bounded by `Numeric`, `Parseable`, `ToFloat`, `Limits`, `Rounded` or several of them, the prelude's one,
and canonical there: the result of `fn three() -> is Numeric + ToFloat with Arithmetic = Numeric.fromI64(3)`
is a `Decimal64` where the program declares no data type of `Numeric`, and was `E060` before. Where
it declares one, the two give different results, since `Decimal64` rounds, and the program chooses
(Rule 6.5.5.a of `spec/type_system.md`). It is no candidate
for a bare `Show`, `Eq` or `Ord`, as `BigDecimal` is none. At a bound that reaches `Decimal` and not
`ExactDecimal`, and at `FromDecimal` alone, `BigDecimal` and `Decimal64` are both candidates, and the program chooses for the
same reason (Rule S4.15.f).

**Canonical satisfaction.** A satisfaction is *canonical* when it is declared in its capability's own package. The term means exactly rule 5 of the disambiguation in `spec/type_system.md` Rule 6.5.5 (rule 4 puts a data type of the program's own before it): when representation selection finds two candidates of different data types with equal scores, neither of them the program's own, the canonical one wins. It gives no other preference. A program that declares its own satisfying type competes with the canonical one on score, and wins a tie (rule 4). In the prelude, `Maybe` is canonical for `Optional`, `Order` for `Ordering` and `Tuple` for `Pair`. `Parsed` is the prelude's satisfaction of `Result of (ParseError, A)` (Rule S4.9.d); for a `Result` with another error type there is none, and a program that constructs one through the capability declares a satisfying data type (`examples/03_option_result.fixed` shows the pattern), or the choice point has no viable candidate (`spec/type_system.md` §6.5.3). Until representation selection is built, a type the program declares comes before `Parsed` (Rule S4.9.d); for `Optional`, `Ordering` and `Pair` a program's own satisfying type and the prelude's are both candidates, which the slice does not compile (`B005`).

Canonicity never chooses between two satisfactions of the same type and capability. Those differ in results, and only `using` and the scope decide between them (`spec/type_system.md` Rule 8.4). The prelude's satisfactions are always in scope (Rule 8.4).

**A program's replacement of a built-in member** (owner's decision of 2026-12-01, evening, item 12). A program's satisfaction of a capability of its own that reaches one the type already has from the prelude (built in, derived, or declared here) may give the prelude's member a body, written in the block or by a default of that capability: `cap Loud extends Show: fn show -> String = "loud"` with `u8 satisfies Loud`. The program's member is then the type's member in the whole program, on every path: a direct call, a bound, a table, the derived members of a data type that call it on a field of that type (`show`, `==` and the order; a derived `clone` returns its receiver, §4.11), every place the compiler calls the member itself, and over a body the prelude writes for the member (`ParseError`'s `show`); each such block is `warning[W113]` (`spec/reports.md`), whose hint names a wrapper `data` type as the way to keep the prelude's. The laws of the capabilities the block reaches are obligations of the block, as for any declared satisfaction. It does not reach a member the prover, constant folding or a trusted law reads by its built-in meaning on a primitive: `eq` and the orders on a primitive other than a float and on `String` (`error[E066]`, Rule S4.9.f), the members of `ToInteger`, which the prover takes to keep the value (`error[E066]`), the members of `Bits`, `SignedBits`, `BitSize`, `BitComposition` and `BitRotation` on built-in integers (`error[E066]`, Rule S4.9.m), the members of `Numeric` and `Limits` on every primitive (`error[E066]`; on a float too, whose `+` and literals run the compiler's arithmetic: owner's decision of 2026-12-03, item 13, since it is not needed for soundness but a choice of reach and cost, which can be widened later without breaking a program), and the members of `Float`, which the trusted laws of the prelude's `Ordered` read (`error[E066]`). A static member is replaced as an instance member is (`Self.fn parse(text: String) -> ... ` in `u8 satisfies MyParse`, or a default `Self.fn yes -> Self` of `cap Yes extends Boolean`), and `u8.parse(s)` and `bool.yes()` run it; a call of a static member through a bound (`T.parse(s)`) runs the type's member, the program's where it replaces the compiler's. A block whose capability gives a member a default that another block of the type writes claims nothing: the written body runs, and only its block is `W113`. Satisfying the prelude's capability itself again (`u8 satisfies Show`) stays `E066`. The prelude capabilities a primitive satisfies, and which side each falls on: `Show`, `Clone` (on request), `Text` and `Concat` (`String`), `BitSet` (`u32`, `u64`) and the instance members of `Boolean` (`bool`) are replaced with `W113`; `Parseable`, whose member is static, with `W113` too; `Eq`, `StrictPartialOrd`, `PartialOrd`, `Ord` and `Substitutive` (which has no members) are `E066` on an integer, `char`, `bool` and `String`, and `W112` on a float (Rule S4.9.f); `Numeric`, `Limits`, `ToInteger`, `Float`, `Bits`, `SignedBits`, `BitSize`, `BitComposition` and `BitRotation` are `E066`. On a data type of the prelude every replaced member is `W113`, `eq` and the order included, whose laws are then decided as on a program's data type. The printed form of `inspect` and `trace` is not `show` (`spec/diagnostics.md` §4), so a replaced `show` does not change it.

**Diagnostic sinks.** The prelude also declares the two diagnostic sinks:

```fixed
pub fn inspect(x: T) -> T = ...           // body supplied by the compiler
pub fn trace(message: String) -> () = ... // body supplied by the compiler
```

Being a sink is a property of these two declarations (`spec/diagnostics.md` Rules DG3.1, DG3.2): `inspect` takes a value of any type with no bound, and the message of `trace` must be a string literal, `trace("…")` or, with values, `trace"…$x…"`. A program that declares its own `inspect` or `trace` hides the prelude's (`warning[W060]`, `spec/type_system.md` Rule 4.3.a) and gets an ordinary function.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 5.

## 6. Migration from earlier drafts

Earlier drafts (`docs/plans/implementation-plan.md` line 352) classified `List`, `Ordering`, `Pair`, `Json` all as data types. The corrected classification:

| Was        | Now                                                                 |
|------------|---------------------------------------------------------------------|
| `data List`     | unchanged (still data)                                             |
| `data Json`     | unchanged (still data)                                             |
| `data Pair`     | replaced by `cap Pair` + new `data Tuple` (its canonical satisfier, §5) |
| `data Ordering` | replaced by `cap Ordering`; `data Order` is its canonical satisfier (§3.6) |

### 6.1 What changes in user code

- **`Pair { first: a, second: b }` destructure patterns.** These are struct-destructure patterns (`spec/pattern_matching.md` Rule M3.6.b) and require a single-variant data type. Replace with `Tuple { first: a, second: b }` if the pair is a `data Tuple` value. If the binding is `is Pair of (A, B)` (a cap-bound), use the accessor methods instead: `let a = p.first` and `let b = p.second`.
- **`Pair(a, b)` construction.** Replace with `Tuple(a, b)` for direct construction. To construct via the cap (so the compiler can pick the representation), write `Pair.pair(a, b)`.
- **`is Pair of (A, B)`.** Continues to work — `Pair` is now a cap, so `is Pair` is the natural form.
- **`match ord: Ordering.Less => ... | Ordering.Equal => ... | Ordering.Greater => ...`.** No longer valid on a cap. Rewrite as `ord.fold((_) -> ..., (_) -> ..., (_) -> ...)` or, on a value whose type is `Order`, match on `Order.Less`, `Order.Equal` and `Order.Greater`.

### 6.2 Why the change

`Pair` and `Ordering` are abstract — there's no specific layout the compiler should commit to. Treating them as caps lets:
- a program pick another representation of `Ordering` than the prelude's `Order` where usage favours it (`spec/type_system.md` §6.5)
- a key-value map use whatever pair layout is most efficient for its backing storage
- foreign data types implement these caps without needing to be a literal `Tuple` or built-in enum

`List` and `Json` are *concrete* — programmers really do match on `Cons`/`Nil` and on the six JSON variants. They stay as data.

## 7. Cross-references

| Document | Relationship |
|---|---|
| [`spec/type_system.md`](type_system.md) | Auto-derivation rules (Rule 7.4); cap classification (§6.4); satisfaction resolution (§8) |
| [`spec/pattern_matching.md`](pattern_matching.md) | Match restricted to data types (Rule M3.4.c); `Tuple` matchable, `Pair` not |
| [`spec/effects.md`](effects.md) | I/O effects (`Console`, `FileSystem`, …) — separate module |
| [`spec/cost.md`](cost.md) | The contract language of §4.12; viability and scoring of representations |
| [`spec/compilation_model.md`](compilation_model.md) | Capability tables are built from these declarations (Rule CM4.2); the standard library is a package (§6) |
| [`docs/plans/implementation-plan.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md) | Phase 5 deliverables; the prelude source is [`compiler/src/main/resources/stdlib/prelude.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/compiler/src/main/resources/stdlib/prelude.fixed), with [`io.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/compiler/src/main/resources/stdlib/io.fixed) beside it |
| [`examples/03_option_result.fixed`](https://github.com/Constructive-Programming/fixed/blob/main/examples/03_option_result.fixed) | `data Maybe satisfies Optional`, `data Outcome satisfies Result` — typical user satisfactions |

## 8. Open questions

- **OQ-S1 — Built-in `Show`.** Closed: every primitive type satisfies `Show` (§4, and in the compiler).
- **OQ-S2 — Map/Set.** Lookup is specified in §4.16. Construction, updates, concrete map implementations, their cost contracts and `Set` remain open.
- **OQ-S3 — `String`.** Settled by the owner (fourth round of P6): `String` is a type, and a refinement of it is written `String is minLength(3)` or, with the same meaning, `String + minLength(3)` (`spec/type_system.md` Rule 6.3.0). No capability `Stringlike` is introduced.
