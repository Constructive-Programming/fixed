# Fixed Type System

> Part of the [Fixed specification guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/specification.md) · [documentation guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/README.md).

**Status:** Draft v0.5.85
**Specifies:** typing of Fixed source as defined by `spec/syntax_grammar.ebnf` v0.4.39.
**Last revised:** 2027-01-02

**Changes from v0.5.84.** Rule 7.4.b.1, as built: the compile of an importer fuses with the code of imported packages where `--fuse-imports` asks for it.

**Changes from v0.5.83.** §5.7, item 3 (owner's decision of 2027-01-02): a member that the literal's default type lacks is looked up in the capabilities in scope, and the one that declares it becomes the literal's bound. Before, `3.dbl()` was `T001` where `u64` has `dbl` and `i64` lacks it, also with a `u64` expected.

**Changes from v0.5.82.** §5.7, item 3: a member called on a literal bounds it by the capability that declares the member. Before, as built, `3.xor(x)` with `x: u64` was `T010` ("u64 does not satisfy SignedBits").

**Changes from v0.5.81.** Rule 7.4.b.1 (owner's decision of 2027-01-01): what is done, and not promised, where a structure crosses from one package to another.

**Changes from v0.5.80.** §5.7 (user's requests of 2027-01-01): a literal with a point or an exponent (`1e3` too) at a data type or a type parameter calls a member of `std.prelude.FromDecimal` (`spec/stdlib.md` §4.9), with any number of digits, and is `T010` at a type that does not satisfy it. Before, it was accepted and refused by the backend (`B005`) at every instance but `f32` and `f64`. The type of a literal is one that satisfies `FromInteger`, no longer `Numeric`, so `BigDecimal` and a type parameter bounded by `Decimal` have literals, `-0` among them; an arithmetic operator still needs `Numeric`. `T023` for a literal beyond the range of `f32` or `f64` and for an exponent of more than nine digits.

**Changes from v0.5.79.** New Rule 5.4.c: `Self of B` where `Self` is known by a bound. Before, as built, it kept the elements of `Self`, so a value could be given a type with other elements than it has, and `map` on a choice point or on an anonymous result left its element type open (`T005`). §6.5.1: a capability that a member call adds to a choice point has the elements of that choice point. Rule 7.4.b.1, condition 1: the prelude's `indices` is a builder in every package.

**Changes from v0.5.78.** Rule 7.7.d, item 7: codata fuses across packages in a release link.

**Changes from v0.5.77.** Rule 5.8: a value known by a bound gives another bound the arguments that its own writes, through an alias and through `extends`. Before, as built, only a bound that names the same capability was compared, so `first(cells)` with `first(a: C is DenseIndexed of (A, u64)) -> A` and `cells: is RandomAccess of (Cell, u64)` typed as a `u64` where one was expected. A capability without an `of` clause has the `Part` of the one that extends it there; before, `total(Optional.some(9))` with `total(c: C is Folding of u64)` was `B005`.

**Changes from v0.5.76.** Rule 6.5.5.a holds for every capability, a program's own included, and is read from the rows (owner's decision of 2026-12-31, on the effect `Rounding`, `spec/effects.md` Rule E3.6.k): candidates give different results where one of them rounds in a member that gives a `Self`. Before, the prelude's `Decimal` and `ExactDecimal` were named by the rule. So two candidates of `is Numeric`, one of them `Decimal64`, are `E064` too; before, a score decided. Rule 5.13, item 2: `Rounding` in a constant.

**Changes from v0.5.75.** New Rule 6.5.5.a (user's request of 2026-12-30, after the manifesto: "If a capability has more than one candidate, with distinct results or effects, the program must disambiguate"): a choice point whose candidates give different results, `BigDecimal` and `Decimal64` at a bound of `Decimal` (`spec/stdlib.md` Rule S4.15.f), is not decided by score; the program chooses, by the type of the values it builds, by a pin in the lock file or by the narrower bound `ExactDecimal`, else `E064`. Rule 4.1.a: a value of a data type that the program gives a field-local choice point restricts it to that type, as a body restricts a function's result (Rule 5.1.2); two such types leave no viable candidate. §8.5, case 3, says so.

**Changes from v0.5.74.** Rule 7.4.h, case 1 (owner's decision of 2026-12-31): an integer that falls at each call, or rises at each, ends the calls, wherever it starts and whatever bounds it, since it has finitely many values and an operation that leaves them aborts. So `fn spin(n: u64) -> ! with Overflow = spin(n + 1)` needs no `Diverge`, as `spin(n - 1)` did not, nor does a counter whose test may miss its end (`if i == n`), or whose bound an effect gives. That makes the measures simpler: a side of a comparison that no parameter gives counts as 0, a next value needs no test of its own, and 0 is no limit. Rule 7.4.i: so it is for an `unfold`.

**Changes from v0.5.73.** New §7.7, Rules 7.7.a to 7.7.d: `codata`, a type given by its observations; `unfold` makes its values, `T036` is a `build` used too early, and known values fuse.

**Changes from v0.5.72.** Rule 7.4.h, case 1 (owner's decisions of 2026-12-31): a measure may read the elements of a tuple and the fields of a record, the size of any value that a call passes, and the **weight** of a value, by which a recursion on the smaller elements of a list ends. A generic function is judged at the types it is called with. Before, each of these was `T027`. Rule 7.4.i: an `unfold` ends by the same check as a recursive function, in place of two shapes of its own. So its step may count towards any bound of Rule 7.4.h and take a part or a lighter value of the seed, and a bound that an effect gives (`if i < Src.next()`) leaves `Diverge` in the row, which it did not before. An `unfold` that would end only by the abort of an operation whose effect is in the row (`build(k - 1)` without a test for 0) needs no `Diverge`, as such a function did not. What v0.5.62 says of the `unfold`, a next value that a test compares, holds of a recursive function too.

**Changes from v0.5.71.** Rule 6.3.4 (owner's decision of 2026-12-31): says that a capability with value parameters is planned; no rule changes.

**Changes from v0.5.70.** Rule 7.4.i, shape 1 (owner's decision of 2026-12-30): a guard may include the number it compares with, so `if n < 2` serves as `if n <= 1` does. Before, the step needed `Diverge`.

**Changes from v0.5.69.** Rule 6.3.3 (owner's decision of 2026-12-30): an argument of a refinement may be arithmetic, also on parameters: `ofSides(n / 2, n / 2)`.

**Changes from v0.5.68.** Rule 6.3.0, "What may stand before `is`" (owner's decision of 2026-12-30): `Self` may.

**Changes from v0.5.67.** Rule 6.3.4 (owner's decision of 2026-12-30): nothing satisfies an alias that is a bound, so `One satisfies Both` with `type Both = Ca + Cb` is `T010`. Before, the compiler took such a block and checked nothing in it.

**Changes from v0.5.66.** §6.3.3, "A parameter as an argument" (owner's decision of 2026-12-30): in the function type of a parameter of a capability's member too, static or not.

**Changes from v0.5.65.** Rule 6.3.4 (new; owner's decision of 2026-12-30): no type satisfies a refinement, so `One satisfies Above(5)` is `T010`. Before, the compiler took such a block and read nothing of it.

**Changes from v0.5.64.** Rule 7.4.b.1 (owner's decision of 2026-12-30): the exception of v0.5.64 is gone. A step whose reads are proved in range has an empty row now, so it fuses as any other.

**Changes from v0.5.63.** Rule 7.4.b.1 (owner's request of 2026-12-30): as built, a step whose only effect is `OutOfBounds` fuses where each of its reads is proved in range.

**Changes from v0.5.62.** Rule 7.4.i, shape 1 (owner's request of 2026-12-29): a counter may also go to any value that the guard compares with it, `let p = e` and `if p < i`, so a walk whose next position is read from memory ends without `Diverge`.

**Changes from v0.5.61.** Rule 7.4.i, shape 1 (owner's request of 2026-12-29): an unsigned counter may also go to a remainder of itself, `x % c`, so Euclid's algorithm written with `unfold` ends without `Diverge`.

**Changes from v0.5.60.** §5.4, as built: `Self` in the type of a field is the data type with its own parameters, and `Self of B` has `B` for the last ones. Before, a field of type `Self` took no value (`T002`).

**Changes from v0.5.59.** The notes on the implementation name the files where they are now (`docs/plans/architecture.md`). No rule changes.

**Changes from v0.5.58.** Rules 7.3.a to 7.3.c, as built: the default of an `of` value parameter is a literal, a literal that is no value of its parameter's type is `T002`, a constructor call takes the values from the type expected of it, else the defaults, and `b.lo` is the literal that the type of `b` has. Where the type leaves it open, `b.lo` is `T005` in code that runs. Before, a call built a type without its values, so no value of `Bounded of (i64, 0, 10)` could be made, and `b.lo` was not found.

**Changes from v0.5.57.** Rule 6.3.0: a cap-generating function may be made of others (`spec/properties.md` Rule P3.4).

**Changes from v0.5.56.** Rules 7.4.n and 4.3.d are the owner's decisions of 2026-12-30: what takes a function that can be given itself out of its value performs `Diverge`, for now, and a second parameter of one name is an error. Rule 4.3.d: `_` names a parameter of a lambda only.

**Changes from v0.5.55.** New Rule 7.4.n: a function that can be given itself, through data or through an effect, needs no function that calls itself by name to run for ever; what uses such a field or operation performs `Diverge`. It closes OQ-T5, which had accepted the gap. Rule 7.4.h says so. Rule 4.3.d: two parameters of one function with one name are `T003`; before, both names meant the last one.

**Changes from v0.5.54.** Rule 7.4.b.1, condition 1: a consumer may hand its parameter to another consumer, and may call a member with an empty row before the fold. So `upto(n).foldMap(f)` builds no list.

**Changes from v0.5.53.** New Rule 7.4.m (owner's decision of 2026-12-29): a data type that asks for `Parallel`, and whose shape can be shared out, gets `parMap` and `parFoldMap`. Before, it was `T010`. Rule 7.4.l: a satisfaction of `Parallel` asks for `Folding` too. Rule 7.4.h.2, as built: a member of a generic type that calls itself on a field needs its mark; before, a missing `rec` was not found there and a written one was `W118`.

**Changes from v0.5.52.** Rule 6.5.0 agrees with `spec/compilation_model.md` Rule CM3.4 (owner's decision of 2026-12-29).

**Changes from v0.5.51.** Rule 6.3.0, "What may stand before `is`", as built: a refinement among the bounds of a type parameter, `N is Numeric + between(0, 150)`, is established at each call as one of a known type is. Before, nothing checked it.

**Changes from v0.5.50.** Rule 5.1.2, as built, and Rule 5.13, item 1: the body of a `fn` or a constant fixes its anonymous result (a constant `is Show` of an integer was invalid code); where that is not built, `B005`.

**Changes from v0.5.49.** New Rule 10.2.1: a primitive type that is expected of a generic call reaches its arguments. §6.6: the linked list satisfies `Sized` (`spec/stdlib.md` Rule S4.14.a).

**Changes from v0.5.48.** Rule 5.13 (owner's decision of 2026-12-27, `docs/decisions/P11-metaprogramming.md`, §5): the body of a constant may perform `Diverge`, `Overflow`, `DivideByZero` and `OutOfBounds`, and is then computed or an error, `E114`. A constant of an integer type or `bool` that the compiler computes is a literal constant, so it may be the argument of a refinement (Rule 6.3.3).

**Changes from v0.5.47.** Rule 7.4.b.2: the guarantee is for `para` too. Rule 7.4.g: when a call of `para` builds functions.

**Changes from v0.5.46.** New Rule 7.4.h.2 (owner's decision of 2026-12-28, `docs/decisions/P13-recursion.md`): a recursive function is written `rec fn`, and the compiler warns of each.

**Changes from v0.5.45.** Rule 7.4.g (owner's decision of 2026-12-28): a callback of `para` takes, beside each recursive field, a function that folds it. Before, it took the folded result, so that a search visited every node. Rule 7.4.b.3: when the `para` of linear data runs in bounded native stack.

**Changes from v0.5.44.** Rule 6.3.0, "What may stand before `is`": a refinement of the elements of an array is built (`spec/effects.md` Rule E3.6.e.11).

**Changes from v0.5.43.** Rule 7.4.b.3 (owner's request of 2026-12-28): the derived `show` of a type whose last field is of the type itself runs in bounded native stack.

**Changes from v0.5.42.** Rule 7.4.k, item 4 (owner's decision of 2026-12-28): the automatic `==`, `compare` and `show` are default bodies of the prelude. No program changes its result.

**Changes from v0.5.41.** Rule 7.4.l, item 4: the `foldRight` of linear data runs in bounded native stack.

**Changes from v0.5.40.** New Rule 7.4.l (owner's decision of 2026-12-27): a data type that asks for `Folding` gets `fold` and `foldRight`. Before, it was `T010`. Rule 7.4.h, case 1: the parts that a member of a list gives its callback are parts of the list, so a function may recurse on the children of a node that are in a `List`.

**Changes from v0.5.39.** Rule 5.1.1 (owner's decision of 2026-12-27, `docs/decisions/P12-effect-rows.md`): the effects of a function are an ordinary part of its type. A function type without `with` in a parameter has an unnamed row variable, as an anonymous bound there is an unnamed type parameter.

**Changes from v0.5.38.** Rules 7.4.b, 7.4.i and 7.4.i.1 (owner's decision of 2026-12-27): the step of an `unfold` takes a second parameter, `build`, and calls it where the part made from another seed stands. Before, it returned a value of the type with seeds in place of its children. `unfoldN` takes `end` before the step. A step may skip a level, return a finished value, look at what `build` returns, or be a parameter. Rules 7.4.b.1 to 7.4.b.3 say which steps each guarantee is for.

**Changes from v0.5.37.** New Rule 5.1.4 (owner's decision of 2026-12-27): a function type owns the type parameters that only its own parameters speak of, and each call of a value of that type chooses them. A lambda with a bound on a parameter is generic, as a `fn` is. OQ-T8 is new.

**Changes from v0.5.36.** New Rule 7.4.k (owner's decision of 2026-12-27, `docs/decisions/P11-metaprogramming.md`, §7): a default body that uses `self.foldFields` or `self.foldFieldsWith` is a derivation, which each data type that asks for the capability gets.

**Changes from v0.5.35.** Rule 5.1.1, item 1: an anonymous bound on a parameter of a lambda, and one inside a function type of a parameter, is a type parameter (whose, Rule 5.1.4 says). Before, both stayed bounds that any satisfying type fits: `(a: is Eq, b) -> a == b` took `1` and `"x"`, and a call with an integer stopped the compiler.

**Changes from v0.5.34.** Rule 6.3.3 (owner's decision of 2026-12-27, `docs/decisions/P11-metaprogramming.md`, level 0): the parameters of a function type may have names, and a refinement of one may name an earlier one.

**Changes from v0.5.33.** OQ-T5 names what is decided about its lanes: no `Diverge` for now, and an attribute first (`docs/decisions/P11-metaprogramming.md`, §9). No rule changes.

**Changes from v0.5.32.** Rule 8.6.a: a private satisfaction of `Resource` or `AffineResource` by a public data type governs the owners of its values in every package, and the effects of its release are public.

**Changes from v0.5.31.** New Rule 5.13 (owner's decision of 2026-12-26): constants, a `let` with its type at the top level. Rule 6.3.3: which of them an argument of a refinement may be. Rule 8.6: `pub let`.

**Changes from v0.5.30.** Rule 7.4.h, case 1 (owner's decision of 2026-12-26): a line of parameters is a measure like the others, so that a function may recurse on a part of one parameter at one call and of another at the next, as a merge of two lists does, or on parts and counters. An integer parameter may fall below 0 in the last call. The limit of 65536 assignments of parameters (`T005`) is gone.

**Changes from v0.5.29.** Rule 7.4.h, case 1 (owner's decisions of 2026-12-26): a recursion is also accepted by measures of counters, integers made of the parameters: a count up to a bound, several counters in one function, and a cycle of several functions. OQ-T4 follows. Before, each needed `Diverge`.

**Changes from v0.5.28.** Rule 7.4.h, case 1 (owner's decision of 2026-12-26): a call is also smaller where the static prover shows that an integer it passes is at least 0 and below the caller's parameter. Before, a recursion that counts down an integer needed `Diverge`.

**Changes from v0.5.27.** Rule 7.4.h: a static member called by its capability's name that returns `Self` is an edge to the body of the data type the call builds, where the typer knows it. Before, it was an edge to every body, so the `tabulate` of a type around an array was `T027`.

**Changes from v0.5.26.** Rule 6.3.3 (owner's decision of 2026-12-24): in a capability's method an argument of a refinement may be `self`.

**Changes from v0.5.25.** Rule 8.4.c: a second unnamed satisfaction of one pair in one package is `E066`. Before, the compiler took one of the two without a message.

**Changes from v0.5.24.** Rule 6.3.3 (`docs/decisions/P9-algebraic-props.md`, stage 3; owner's decision of 2026-12-23, which revises the fourth round of P6): an argument of a refinement may be a parameter of the same signature. Rule 6.3.0: a refinement of a data type speaks of its fields (`Self.width`) and is written on a parameter, on a parameter of a function type and on a result. OQ-T3 is narrowed to what is left.

**Changes from v0.5.23.** §8.5, item 1: a data type expected at a constructor call is the choice also where its arguments are not known yet. Before, `Updating.tabulate(…)` as the field `cells: Array of A` of a generic constructor was a choice point, and a program type that satisfies `Updating` could be built where the field holds an array.

**Changes from v0.5.22.** §6.5.1: an abstract constructor call passed straight to a bounded parameter (`doubled(Updating.tabulate(3, f))` with `a: is RandomAccess of (f32, u64) + Updating of (f32, u64)`) is a choice point that takes the parameter's bounds, as when the value is bound with `let` first; before, a parameter with a bound beyond the call's own capability was `T010`.

**Changes from v0.5.21.** §6.5.1: two bounds of a choice point that reach one capability through `extends` have its arguments unified, so a later use fixes the type of a literal the value was built from; a member called on a choice point adds the one capability in scope that declares it, and several are `T001` with a hint that names them.

**Changes from v0.5.20.** Owner's decision of 2026-12-21 (`docs/plans/phase-5.1-numeric-arrays.md`, slice S3, decision D7): Rule 5.8.a, an alias of several capabilities written bare as a type is its anonymous bound (`b: Bytes` is `b: is Bytes`), and `Alias.m(…)` is the static member `m` of the first of its capabilities that declares it, at the alias's bound; §6.5.1, an abstract constructor call that nothing expects is a choice point whose bound set the uses in its enclosing function add to, as a list literal's (Rule 5.10, case 3).

**Changes from v0.5.19.** Rule 7.4.h.1 extends totality checking to implicit cleanup dependencies, including resources carried by suppressed failures. Generic structural cleanup follows stored fields after substitution and ignores phantom arguments. Rule 7.4.h: a default a type's `satisfies` block runs reads the capability's parameters at the satisfaction's arguments, and is the type's body for a derived member too: `T satisfies K of u8` with `K`'s default `eq` comparing `self.k() == other.k()` is no longer `T027`, and `T satisfies K of T` is `` `T.eq` calls itself``.

**Changes from v0.5.18, twenty-eighth part.** Rule 7.4.h: a call through a generic data or capability parameter is followed through the concrete type arguments at constructor sites and successful instantiations as well as call sites, including nested functions and indirect forwarding; a type parameter with no recorded instantiation now reaches every body of the member instead of silently dropping the edge. Thus `W.sz -> Box.read -> W.sz` is `T027` when `hide` is nested in `W.sz` or behind 20 forwarding calls past the inference depth; the fallback remains finite and conservative (unknown arguments reach every body).

**Changes from v0.5.18, twenty-seventh part.** Rule 5.7: a member call on a literal whose type is not yet solved looks the member up in the capabilities of the literal's default type; each that declares it becomes a bound of the literal, which a later use may still solve and the default otherwise solves. So `let z = 2.0` followed by `z.sqrt()` is typed, and `takesF32(z)` after it or before it makes `z` an `f32`; before, the call was `T001` ("member sqrt of a numeric literal"), and now a member that the default type lacks is `T001` naming it ("member sqrt of i64") (coordinator's queue, item 51).

**Changes from v0.5.18, twenty-sixth part.** Rule 7.4.h: a static member called on a primitive type's name (`f64.pi`, `u64.parse(s)`) is an edge to that type's member, the compiler's or a program's replacement of it; before, it reached every body of a member of that name, so a `satisfies` block whose static `pi` or `parse` called the primitive's (`Self.fn pi -> Fx = Fx.Fx(f64.pi)`) was `T027` (coordinator's queue, item 50).

**Changes from v0.5.18, twenty-fifth part.** Rule 7.4.h: a type parameter that only a function's result names takes the type the call's context expects, where any other takes its argument's; before, a call through a bound on it reached every type's body, so `W.fromI64` of a generic `W` written as `W.W(lift(n))` was `T027` (coordinator's queue, item 45).

**Changes from v0.5.18, twenty-fourth part.** Rule 7.4.h: a nested function is a node per instantiation as a top-level one, in any function's body, a type's, a default's or another nested one's: `M.add` declaring `fn h(a: is Numeric)` and calling `h(7 is u8)` is no longer `T027`, and `h(self)` still is; and a nested function's instantiation in a default a type runs is the type's, so a cycle through it is `T027`, as the default's own reports were not seeing it (coordinator's queue, item 40).

**Changes from v0.5.18, twenty-third part.** Rule 7.4.h: an anonymous bound in a parameter (`a: is Numeric`) is a type parameter (Rule 5.1.1, item 1), and its function a node per instantiation as with a named one: `M.add` calling `sum(7 is u8)`, with `fn sum(a: is Numeric)`, is not recursive, and `M.add` calling `sum(self)` is (coordinator's queue, item 36).

**Changes from v0.5.18, twenty-second part.** §5.7 and Rule 7.4.h: a program's data type that satisfies `Numeric` takes integer literals, each its `fromI64`, an edge of the call graph, so `Self.fn fromI64(n: i64) -> M = lit(M.M(n))` with `fn lit(a: T is Numeric) -> T = a + 1` is `` `M.fromI64` and `lit` call each other`` (coordinator's queue, item 28).

**Changes from v0.5.18, twenty-first part.** Rule 7.4.h: a generic function is a node of the call graph per instantiation that its calls give it with closed types, bounded in depth and number, else one node for every caller; and point 1 counts a field read of a parameter, or of a strict sub-value of it, as a strict sub-value (coordinator's decision of 2026-12-08). A helper used at several levels of a program's types runs again.

**Changes from v0.5.18, twentieth part.** Rule 7.4.h: an arithmetic operator (`+`, `-`, `*`, `/`, `%`, prefix `-`) is a call of `Numeric`'s member, an edge as the member call is, so `a + a` with `a: is Numeric`, run on a program type whose `add` calls back, is `T027` (coordinator's queue, item 26).

**Changes from v0.5.18, nineteenth part.** Rule 7.4.h, calls through a bound (owner's decision of 2026-12-04, item 15, second change): a call of a capability's member on a value of a type parameter or a bound is an edge to the bodies of the types the callers pass there, followed through generic callers, and to every body of the member where the type is not known; before, a call through a capability table was no edge, and `W satisfies Sz: fn sz = size(self)` compiled and never returned (coordinator's queue, item 23).

**Changes from v0.5.18, eighteenth part.** Rule 5.11, item 6: every later phase reads `e` through `e is T`: the totality check of Rule 7.4.h, the premises of guards, the quantities, the static prover's fragment and the backend's calls (coordinator's queue, item 25).

**Changes from v0.5.18, seventeenth part.** Rule 7.4.h, the measure of descent (owner's decision of 2026-12-04, item 15, first change): each call of a cycle is smaller, equal or unknown, and a cycle is structural when every way round it has a smaller call and no unknown one, along one line of parameters (size-change termination); it replaces "every call passes a strict sub-value" and refuses nothing that was accepted (coordinator's queue, item 22).

**Changes from v0.5.18, sixteenth part.** Rule 5.11 built: the ascription `e is T` parses (grammar §13) and is typed; `T001` for a type name not in scope *(author's choice)*; the `T029` hint of Rule 5.9.a gives the `is` form (coordinator's queue, item 21).

**Changes from v0.5.18, fifteenth part.** Rule 7.4.h: a function nested in a default a type runs is the type's too, so a cycle through it is `T027` (coordinator's queue, item 18).

**Changes from v0.5.18, fourteenth part.** Rule 5.9.a narrowed by the owner's decision of 2026-12-04 (decisions file, item 14 of "the open choices of the equality work"): `()` only for a parameter with no bound; a bound of any kind is `T029`.

**Changes from v0.5.18, thirteenth part.** Rule 5.9.a: a data type's argument that inference leaves unsolved is `()`, or `T029` where its bound has a static member (coordinator's queue, item 16, *author's choice* for an argument a field holds).

**Changes from v0.5.18, twelfth part.** §5.4: `Self.m(…)` in a primitive's `satisfies` block is built: the primitive's member, the program's body where it writes one (coordinator's queue, item 13).

**Changes from v0.5.18, eleventh part.** Rule 7.4.h: a default body a program's `satisfies` block runs is also that type's body, so a cycle between a written body and a default is `T027` (coordinator's queue, item 12).

**Changes from v0.5.18, tenth part.** §5.4: `Self.m(…)` calls a static member of `Self`, in a `cap` body and in a `satisfies` block; before, it was `T001`. Rule 7.4.j counts it as `C.m(…)` is counted.

**Changes from v0.5.18, ninth part.** Rule 7.4.h: a derived call on a struct literal is read as on its constructor; before, a cycle through one was not seen.

**Changes from v0.5.18, eighth part.** Rule 5.3: with no type parameter a member or an `extends` clause uses, a clause's only type parameter is `Part`; a bound's arguments at a call are those the satisfaction gives.

**Changes from v0.5.18, seventh part.** Rule 7.4.h: a call through a derived member on a constructor or a tuple of strict sub-values of one parameter descends; before, a structural recursion through a wrapper was `T027`.

**Changes from v0.5.18, sixth part.** Rule 5.3: its opening paragraph and the rule are one statement, `Part` being the first non-phantom type parameter of the `of` clause; `Part` in a `Part`-less capability is `T034` at each use, and a type without arguments does not satisfy a capability without an `of` clause whose members use `Part` (`T010`). Rule 6.1: built (*as built*), and a `satisfies` body and a call read a capability's parameters at the arguments the satisfaction gives them.

**Changes from v0.5.18, fifth part.** Rule 6.1: a default or written body that replaces a built-in member of a primitive or prelude type is that type's member on every path, with `W113` (`spec/stdlib.md` §5).

**Changes from v0.5.18, fourth part.** Rule 6.1: a default body that uses `Part` is built (*as built*); before, the typer left `Part` unsolved in it and the backend refused it (`B005`).

**Changes from v0.5.18, third part.** Rule 6.1: the backend compiles a capability's default bodies (*as built*).

**Changes from v0.5.18, second part.** §4.3, Rule 5.1.3: `<` and `>` are members of `StrictPartialOrd`, `<=` and `>=` of `PartialOrd` (`spec/stdlib.md` §4.8, three tiers); `T is StrictPartialOrd` is the bound `<` needs.

**Changes from v0.5.18.** Rule 6.2.g: the merge item requires a `Substitutive` result type (`spec/stdlib.md` §4.7.a), which replaces the stand-in.

**Changes from v0.5.17.** §4.3, Rule 5.1.3: the comparison operators are members of `PartialOrd` (`spec/stdlib.md` §4.8, the ladder of equality and order); `T is PartialOrd` is the bound `<` needs.

**Changes from v0.5.16.** Rule 4.3.a, as built: the compiler gives `W060` at each top-level declaration that takes a prelude name; the help line waits for `use std.prelude.<Name> as …` (Rule 4.3.e), which is not built.

**Changes from v0.5.15.** Rule 6.2.f (owner's decision of 2026-11-30, item 5): the one-member short form `{Foo -> bar}` counts instance methods only, the capability's own and those it inherits through `extends`; static members are not counted.

**Changes from v0.5.14.** Rule 6.2.e (owner's decision of 2026-11-30, item 3): a qualified call of a member that the receiver's bound excludes is `warning[W062]`; one the bound renames, called by its own qualified name, is not.

**Changes from v0.5.13.** Rule 5.7's range check (owner's decision of 2026-11-30, item 7): a literal of a prop body at a type parameter is also checked against each integer type an instantiation the program writes gives that parameter, `T023` there (`spec/properties.md` Rule P4.2).

**Changes from v0.5.12.** Applies the owner's decision of 2026-11-26, evening, "The sum of capabilities", items 3 (step 2), 4, 5 and 6, and of 2026-11-27, "Equality", items 3 and 4 as far as a merge needs them: the merge item `m == Other.n` of a block (Rule 6.2.g, grammar v0.4.19), step 2 of Rule 6.2.b, the equivalence a satisfaction states, in its short form `prop m == Other.n` or written out, or by a body that delegates (Rule 6.2.h), and the restated member with two bodies, which compiles where they are shown equivalent (Rule 6.2.c). New diagnostics: `E069`, `E108`, `W061`. The stand-in for `Substitutive` (Rule 6.2.g) is marked as such.

**Changes from v0.5.11.** Applies the owner's decision of 2026-11-26, evening, "The sum of capabilities" (`docs/decisions/P6-resolution-round-2026-11-20.md`), items 1 to 3 (steps 1 and 3), 6, 7 and 8 in part: §6.2 defines `A + B` as a symmetric sum (Rule 6.2), member identity (Rule 6.2.a), the resolution of a name that several members answer to, `E067` (Rule 6.2.b), a child's member of a parent's name, `W069` and `E068` (Rule 6.2.c), one capability at two instantiations (Rule 6.2.d), the qualified call `C.m(x, args)` (Rule 6.2.e), and the block that renames or excludes members (Rule 6.2.f, grammar v0.4.18). The diamond rule of v0.5.11 and its `T013` are retired. Rule 5.10 names `E067` where it named `E061`, which keeps its one meaning, an ambiguous satisfaction (Rule 8.4.b).

**Changes from v0.5.10.** Applies decision P8 (`docs/decisions/P8-pbt-repositioning.md`) as the owner amended it on 2026-11-25: usage weights come from benchmark and test runs instead of test builds (§6.5.1); scope and cross-references name the falsifier (§1, §12); Rule 7.4.i names an open prop instead of a `tested` one.

## 1. Scope

This document defines the **typing rules** for Fixed: how the parser's untyped trees become typed trees, how capabilities and data types relate, how `of` application works, and how constructor calls resolve to concrete representations.

It does **not** define:

- QTT quantity inference (0/1/ω, erasure, linearity) — see `spec/quantities.md`.
- Effect-row inference and evidence-passing compilation — see `spec/effects.md`.
- `prop` static verification, the falsifier `fixed falsify` and the runners — see `spec/properties.md`.
- `match → fold` desugaring and exhaustiveness checking — see `spec/pattern_matching.md`.
- Memory management (lifetime classes, regions, Perceus reference counting) — see `spec/memory_management.md`.
- How choice points are bound at link, summaries, the lock file and the profile file — see `spec/compilation_model.md` §8. §6.5 gives the selection rules.
- How code is compiled for a value whose representation is not known where it is used (baseline versions, witnesses, clones), and the package ABI — see `spec/compilation_model.md`.
- Cost contracts on capability members — see `spec/cost.md`.

## 2. Dependencies

- `spec/syntax_grammar.ebnf` v0.4.12 — every syntactic form referenced here is defined there.
- `spec/compilation_model.md` — choice points and their binding at link (§8), witnesses (§4), packages (§6).
- `spec/diagnostics.md` — `inspect`, `trace` and interpolation in diagnostic sinks.
- `examples/01_basics.fixed` … `examples/11_properties.fixed` — every rule in this document is anchored to at least one example.

## 3. Two worlds: types and capabilities

Fixed makes a hard distinction between what the **programmer writes** and what the **compiler tracks internally**:

| Surface (programmer) | Internal (compiler) |
|---|---|
| **Capabilities** — what a value can *do* (`Sequencing`, `Numeric`, `Folding`) | **Types** — concrete representations the compiler chose |
| Capability bounds: `is Cap`, `N is Cap` | Type variables, type-class dictionaries |
| `data` declarations: closed sets of variants | Tagged unions / structs |
| `of` application | Type application |

A user never names "the type" in the conventional sense. Where the user of a declaration supplies the type, it is a type parameter (Rule 5.1.1). Where nobody does, the compiler chooses a concrete representation for the bound, once per program (a *choice point*, §6.5). Code that handles the value without knowing the representation receives a witness for it (`spec/compilation_model.md` §4). For the rest of this document, "type" refers to the compiler's internal view; "capability" is the user-facing thing.

## 4. Identifier scoping

### 4.1 Type-variable introduction (resolves Q8)

**Rule 4.1.** An `UPPER_IDENT` in a type-binding position introduces a fresh type variable iff that name is not already bound in the enclosing scope. A **type-binding position** is any of:

- `IDENT is Bound` (named alias) — anywhere in a function signature, cap method signature, data variant field, or `of` argument list.
- A bare `UPPER_IDENT` in an `of` argument list (declares a type parameter; phantom-ness is inferred per §5.9).
- A free occurrence of `UPPER_IDENT` that does not refer to a globally-declared cap, data, type, or effect.

Subsequent occurrences of the same `UPPER_IDENT` within the same signature **refer to the same type variable**. Intra-signature shadowing is a **compile error**.

**Rule 4.1.b (Re-binding).** In the binder positions (`IDENT is Bound`, a bare name in the `of` clause of a `data`, `cap` or `effect` declaration, and a row variable, `spec/effects.md` Rule E8.1), a name that an enclosing signature, the package or the prelude already binds is `error[T004]: <Name> is already bound in an enclosing scope`. A signature that states its own variable again adds bounds to it (`-> N is positive()`). In a position that is not a binder, a bound name is a reference: `x: List of u8` uses `List`. (Stated in v0.5.5 with §4.3; the compiler already reports `T004` for `IDENT is Bound`.)

**Scope.**

- For `fn`: the entire signature (parameters + return type + `with`-clause).
- For `cap` / `data` / `effect`: the entire body (including `extends` clauses).
- For nested `fn`: each inner function has its own scope; type variables introduced in the outer signature are still visible.

**Type variables of variant fields (Rule 4.1.a, closes OQ-T2).** A type variable introduced in a field of a `data` variant, and not declared in the data type's `of` clause, is local to the data declaration. The same holds for an anonymous bound written as a field's type. Such a variable is not a parameter of the data type. It is a **choice point** (Rule 5.1.1, item 2): one representation for every value of the data type, chosen once per link unit. No cell stores a witness for it.

```fixed
data Color:
    Red
    RGB(red: N is Numeric, green: N, blue: N)   // N: one choice for all Colors

data Color2 of N is Numeric:                   // N: chosen by each user of Color2
    RGB2(red: N, green: N, blue: N)
```

A user who wants to choose writes the variable in `of`. A program may also choose by what it builds: a value of a data type that a constructor call gives the field restricts the choice point to that type, as a body that constructs data restricts a function's result (Rule 5.1.2): `Json.Number(Decimal64.fromI64(30))` makes every Json number a `Decimal64`. Two such calls that give two data types leave no viable candidate (§6.5.3) *(as built, `E064`, Rule 6.5.5.a, where the bound is one of candidates that give different results; another bound is not decided by the slice, `B005`)*. Rules 5.9, 7.4.c and 7.4.d speak of `of` parameters, and a field-local variable is not one. It is never phantom, because it occurs in a field. It is never the target of an auto-derived `Functor`. An accessor of its field returns a value of the choice point's type.

Reason: a per-value variable would need a witness in every cell. A per-use variable is an `of` parameter, which the user can already write.

**Examples.**

```fixed
// `examples/01_basics.fixed:35`  —  N introduced once, referenced twice
fn fibIter(n: N is Numeric) -> N: ...
//          ^introduces      ^refers

// `examples/05_phantom_types.fixed:122`  —  U introduced once, referenced 3x
fn add(a: is Quantity of U, b: is Quantity of U) -> is Quantity of U: ...
//                       ^introduces, then 2 refs

// `examples/02_collections.fixed:135`  —  N introduced inside the `of`
fn sum(numbers: is Folding of (N is Numeric)) -> N: ...

// Cap method type variables introduced by free UPPER_IDENT, no explicit
// `<R>` needed (the bare `R` is a fresh type variable per Rule 4.1):
cap Folding:
    fn fold(consume init: R, f: (R, Part) -> R) -> R   // R introduced once at first use
```

**Non-example.** The following is rejected:

```fixed
fn bad(x: N is Numeric) -> N =
    fn inner(x: N is Numeric) -> N: ...      // ERROR: N already in scope
```

### 4.2 Term-variable scoping

`let pat = expr` binds the names in `pat` for the rest of its enclosing block. There is no `let-in`; bindings flow through the block sequentially. A function parameter is in scope for the entire function body (and for nested `fn` definitions, since nested functions can capture).

### 4.3 Scopes and the prelude (Rule 4.3)

Decided by the owner (`docs/decisions/P6-resolution-round-2026-11-20.md`, fourth round, "Shadowing of prelude names"): a program may declare a name that the prelude declares and then means its own entity; the prelude's stays reachable by a path; syntax and derivation always mean the prelude's entities; the same holds for a name brought in by `use` (S1); a local type-level binder that would hide a prelude type is an error (S2). Choices the owner did not state are marked.

**Rule 4.3 (Scope order).** A name at a site means the first of these that declares it:

1. a **local binder**: a type variable of the enclosing signature or declaration (Rule 4.1), a row variable (`spec/effects.md` Rule E8.1), a parameter, a `let` or pattern binder, a lambda parameter, a nested `fn` (§4.2);
2. the **package**: its top-level declarations, in any of its files, and the names that the `use` declarations of the site's file bring in;
3. the **prelude**, the package `std.prelude` (Rule 4.3.e).

**Rule 4.3.a (Hiding a prelude name).** A package may declare at top level a name that the prelude declares: a data type, a capability, an effect, a type alias or a function. In the package the name then means the package's declaration (level 2). The compiler warns at the declaration. The warning `W060` is confirmed by the owner and is always given for a hidden name. Selecting a named satisfaction with `using` (Rule 8.4.c) hides no name and gives no warning.

```text
warning[W060]: `List` hides the prelude's data type `std.prelude.List` in this package
  --> shapes.fixed:3:1
   = help: the prelude's stays reachable: `use std.prelude.List as PreludeList`
```

As built (`docs/plans/implementation-plan.md`, Phase 4.2, item 23), the warning is given at the declaration, whose span begins at its keyword, for a data type, a capability, an effect, a type alias or a function, and the help line is left out until `use std.prelude.<Name> as …` (Rule 4.3.e) is built; the `W060` of Rule 4.3.b waits for `use` of another package's names.

A warning sets no exit code (`spec/reports.md` Rule RP5.5). The declaration is valid, `pub` or private.

**Rule 4.3.b (A `use` that brings in a prelude name; S1).** A name that a `use` brings into a file for an entity other than the prelude's own, and that the prelude also declares, means the imported entity in that file, with `W060` at the `use`. `use geometry.List as Polyline` brings the entity in under another name and hides nothing.

**Rule 4.3.c (One meaning per name in a package).** The specs said nothing about collisions inside level 2 *(author's choice)*:

- Two top-level declarations of a package with one name are `error[T003]: duplicate definition`, as today.
- A top-level declaration of the package and a name that a `use` brings into one of its files: `T003` at the `use`, naming both.
- Two `use` declarations of one file that bring in one name for two different entities: `T003` at the second. Bringing in the same entity twice is allowed.

A `use … as …` resolves each case. A named satisfaction's name is a type-level name of its package (Rule 8.4) and follows these rules.

**Rule 4.3.d (Local binders; S2).** A type-level local binder (a type variable introduced by Rule 4.1, an `of` parameter, a row variable) whose name the prelude declares as a data type, capability, effect or type alias is `error[T004]: <Name> is already bound in an enclosing scope`, by Rule 4.1.b, as re-binding a name of the package or of an enclosing signature is: the prelude is the outermost enclosing scope. So `fn f(x: List is Show)`, `data Box of Maybe` and a row `with Order` are errors; `fn f(x: List of u8)` is a use of `List`, not a binder. Value-level binders are outside this rule *(author's choice)*: a parameter, `let` or pattern binder named like a prelude function hides it in its scope, as it hides a function of the package (§4.2, `spec/pattern_matching.md` §3.2), with no warning. Two parameters of one `fn` or of one lambda have different names: the second is `error[T003]: duplicate definition: parameter x` (owner's decision of 2026-12-30). `_`, which only a lambda takes for a parameter, names nothing, so any number of them may be `_`.

**Rule 4.3.e (The prelude's path).** The prelude is the package `std.prelude`, beside the standard modules such as `std.io` (`README.md`, `use std.io.Console`), and every prelude declaration has the path `std.prelude.<Name>` *(author's choice of the path)*. A package that hides a prelude name reaches the prelude's entity by importing it under another name (grammar v0.4.15, `UseRename`):

```fixed
data List of A:                          // warning[W060]: hides std.prelude.List
    Node(items: is Sequencing of A)

use std.prelude.List as PreludeList

fn toPrelude(xs: List of u8) -> PreludeList of u8 = ...
```

`use std.prelude.List` without `as` in that package is `T003` (Rule 4.3.c). A `use` of a prelude name that nothing hides is allowed and changes nothing. A type is never written with a path in a signature or an expression: `use … as` is the one way to name a hidden entity *(author's choice: the grammar's type references are single names, and a path in an expression would read as a field access)*.

**Rule 4.3.f (Names in diagnostics).** A diagnostic names an entity by the name that means it at the site. Where that name means another entity there, it prints the entity's path: `std.prelude.List` for the prelude's, `geometry.List` for another package's. It never prints a name of the compiler's own making. Where a fix needs an entity the site cannot name, the help line gives the `use … as …` that makes it nameable:

```text
error[T022]: `show` needs the bound std.prelude.Show on T
   = help: `use std.prelude.Show as PreludeShow`, then write `T is PreludeShow`
```

**Rule 4.3.g (Syntax means the prelude).** There is no rebindable syntax. Whatever is in scope:

- a list literal is built through `std.prelude.Sequencing` (Rule 5.10); a string literal is a `String`, a character literal a `char`, `true` and `false` are `bool`, a tuple is the prelude's tuple, `()` is the unit, and a numeric literal takes a primitive type or goes through `std.prelude.FromInteger`'s `fromI64` or `std.prelude.FromDecimal`'s `fromDecimal` (Rule 5.7);
- `==` and `!=` call `std.prelude.Eq`; `<` and `>` call `std.prelude.StrictPartialOrd`, `<=` and `>=` `std.prelude.PartialOrd`, which a satisfaction of `std.prelude.Ord` takes from its `compare` and `std.prelude.Ordering` (`spec/stdlib.md` §4.8); `+`, `-`, `*`, `/`, `%` and prefix `-` call `std.prelude.Numeric`; prefix `!` calls `std.prelude.Boolean` (`spec/stdlib.md` §4.5–§4.9); arithmetic performs `std.prelude.Overflow` and `std.prelude.DivideByZero` (`spec/effects.md` Rule E3.6);
- the built-in `show` of the primitive types is `std.prelude.Show`, and the derivation rules (§7.4; `spec/stdlib.md` §4.7, §4.8, §4.10, §4.11) derive the prelude's capabilities (`Folding`, `Functor`, `Show`, `Eq`, `Ord`, `Clone`) and nothing else;
- the diagnostic sinks are the prelude's `inspect` and `trace` (`spec/diagnostics.md` Rule DG3.1); a package's own `inspect` is an ordinary function.

Consequences:

- **`==` on a value of a package's type** finds the satisfaction of (`T`, `std.prelude.Eq`): derived for a data type whose fields satisfy it (§7.4), or declared. A package with its own `cap Eq` declares it as `T satisfies PreludeEq` after `use std.prelude.Eq as PreludeEq`. There, `T satisfies Eq` satisfies the package's own `Eq`, which `==` never calls. The same holds for `<` and `>` and `StrictPartialOrd`, `<=` and `>=` and `PartialOrd`, arithmetic and `Numeric`, `show` and `Show`.
- **A package's own capability named like a prelude capability is never derived**, and never connects to syntax.
- **A package's own `effect Overflow`** is not what arithmetic performs, and a clause for it handles no arithmetic.

**Rule 4.3.h (Interactions).**

- **List literals.** A package's own sequence type, named `List` or otherwise, takes list literals only by satisfying `std.prelude.Sequencing`: it is then a candidate at a literal's choice point (Rule 5.10, case 3) and an expected type a literal can have (case 1). Declaring `List` does not make literals the package's lists.
- **Ascription.** The type in `e is T` is resolved by Rule 4.3 like any name: `[1, 2] is List of u8` in a package that declares `List` names the package's `List`, and is valid only if that type satisfies `std.prelude.Sequencing` (otherwise `T010`, Rule 5.10, case 1). `[1, 2] is PreludeList of u8` names the prelude's.
- **Satisfactions and `using`.** The capability of a `satisfies` declaration and of a `use … satisfies` tail is resolved by Rule 4.3, so it is the package's capability where the package hides the prelude's. The prelude's satisfactions stay always in scope (Rule 8.4) whether or not their names are hidden: hiding changes what a name means, not which satisfactions exist. `Maybe satisfies Optional` keeps serving `std.prelude.Optional`, and never a package's own `cap Optional`.
- **Visibility.** A declaration hides a prelude name in its own package whether it is `pub` or private (§8.6); `pub` decides only who else may name it.
- **Exports.** A package that exports `pub data List` hides nothing in its importers. An importer means the prelude's `List` by `List` until it writes `use geometry.List`, which hides the prelude's there with `W060` (Rule 4.3.b), or `use geometry.List as Polyline`, which hides nothing. A signature of `geometry` that mentions its `List` means `geometry.List` in the importer whatever the importer's scope, and the importer's diagnostics print `geometry.List` where `List` means another entity (Rule 4.3.f).

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 23.

## 5. Type expressions

The grammar of type expressions is defined in `spec/syntax_grammar.ebnf` §10. This section defines their meaning.

### 5.1 Capability bounds (`is`)

`is Cap` denotes "satisfies the capability `Cap`."

Two forms:

| Form | Meaning |
|---|---|
| `is Cap` | Anonymous bound: each occurrence in a signature is a *fresh* abstract type. In a parameter position it is a type parameter; in a result or field position it is a choice point (Rule 5.1.1). |
| `IDENT is Cap` | Named alias: every occurrence of `IDENT` in the signature refers to the *same* type variable, all of which must satisfy `Cap`. |

**Composition (§10 grammar `CapBoundChain`):** `is C1 + C2` means "satisfies both `C1` and `C2`." `+` is associative and commutative; `is C1 + C2` ≡ `is C2 + C1`.

```fixed
fn count(c: is Folding) -> u64                          // anonymous: any Folding
fn fibIter(n: N is Numeric) -> N with Arithmetic + Diverge  // named: input and output share type
fn evenDoubled(numbers: C is Filtering of (N is Numeric) + Functor of N) -> C
//              ^reused C    ^reused N as element type
```

#### 5.1.1 Binding times (Rule 5.1.1)

An abstract type is bound at one of three times.

1. **Per use: a type parameter.** A named bound (`x: T is C`, `-> R is C`), an `of` parameter (`data D of T`), and an anonymous bound in a parameter position (`c: is Folding`). The user of the declaration picks the type: the caller of a function, or the writer of `D of u8`. The witness is a hidden parameter (`spec/compilation_model.md` Rule CM4.3). An anonymous bound inside a function type, and one on a parameter of a lambda, is a type parameter too; Rule 5.1.4 says who picks the type. The omitted `with` clause of a function type in a parameter is an unnamed row variable in the same way (`spec/effects.md` Rule E8.5).
2. **Per link unit: a choice point** (Rule CM8.1). An anonymous bound in a result position (`-> is C`) or in a field (`xs: is Sequencing of Json`). A type variable local to a `data` variant field (Rule 4.1.a). An abstract constructor call whose type is not a type parameter of the enclosing function (`Optional.some(42)` where `is Optional of u64` is expected, §8.5); a list literal whose type no concrete expected type or ascription fixes is one (Rule 5.10). There is one choice for the whole program. It is made at application link from summaries (Rule CM8.4) and bound by the linker (Rule CM8.2).
3. **Per package: a choice point whose values never leave the package.** This is decided when the package is compiled (§6.5). It is an optimisation of item 2 and is not visible in the language: the program means the same thing either way.

Nothing is bound per value: no cell stores a witness.

Reason: whoever supplies a value of a type parameter knows its type. A choice point has no such user. The package that declares it cannot see how the rest of the program uses it, so the choice waits for the link step, which sees the summaries of every package.

#### 5.1.2 Result types (Rule 5.1.2)

The signature decides who picks the representation of a result. The body cannot change the calling convention.

- **`-> is C` (anonymous).** The result is a choice point owned by the function. The caller treats the value as opaque: it may use only the members of `C`. No witness travels with it: the witness of the choice point is bound at link (`spec/compilation_model.md` Rule CM4.5). All values the body returns have one type. If the body constructs data directly, that data type is the choice point's only candidate. An abstract constructor call for the result is the choice point (§8.5).
- **`-> R is C` (named, `R` in no parameter type).** `R` is an ordinary type parameter: the caller picks it and passes its witness. A body that returns a concrete data type where `R` is expected is a type error: `Maybe.Just(x)` is a `Maybe`, not an `R`. An abstract constructor call for `R` stays abstract. It resolves at the caller, through the capability table in `R`'s witness.
- **A requirement whose result is `-> is C`** (`fn compare(other: Self) -> is Ordering`) follows the first case, with one difference: the choice point is owned by the requirement and shared by every satisfaction's implementation of it, so that a call through a capability table knows the type of the result without a witness. An implementation that constructs data directly restricts the choice point to that data type; two implementations that restrict it to different types leave no viable candidate (`E060`, §6.5.3).

```fixed
fn parse(s: String) -> is Optional of u64 = ...     // the function's choice point
fn emptyOf() -> R is Optional of u64 = Optional.none // the caller picks R
fn wrong() -> R is Optional of u64 = Maybe.Nothing    // ERROR: Maybe is not R
```

Reason: if the convention followed from the body, a change to a body could change the ABI (`spec/compilation_model.md` Rule CM6.7).

As built, for the first case (`typer/Results.scala`): the program is checked with each such result known by its bound alone. Then the result of a top-level `fn` or a constant gets the type of the values its body returns, and the program is checked again with it. Values of two types, `if b: 1 else: "a"`, are `T002`. Where a value of another type than the one the compiler takes for the bound would stand in a field, in a list, or be the result of a capability's member, of a nested `fn`, or of a `fn` or constant that a package exports, it is `B005`, with the type to write: `spec/compilation_model.md` Rule CM4.5.

#### 5.1.3 Operations on a type parameter (Rule 5.1.3)

A value whose type is a type parameter or a choice point has the members of its bounds and nothing else. `show`, `==`, `!=`, `<`, `<=`, `>`, `>=` and `clone` are members of `Show`, `Eq`, `StrictPartialOrd` (`<`, `>`), `PartialOrd` (`<=`, `>=`) and `Clone` (`spec/stdlib.md` §4). On a value of an unbounded type parameter, each of them is a type error, `error[T022]`; the compiler prints "`==` on a value of type T needs the bound `Eq`" with the hint "write the bound: `T is Eq`". Write `T is Show`, `T is Eq`, `T is StrictPartialOrd` for `<` and `>`, `T is PartialOrd` for `<=` and `>=` (or `T is Ord`) or `T is Clone`. The same holds inside a type: `show` on a `List of T` needs `T is Show`, because the derived `Show` of `List` calls the `Show` of its element.

A value of an unbounded type parameter can only be moved: bound to a name, passed, returned, stored in a field or captured. Nothing else may be done with it, except to hand it to a diagnostic sink (below).

```fixed
fn keep(x: T) -> T = x                          // allowed: moves x
fn label(x: T) -> String = x.show               // ERROR: T has no bound Show
fn label(x: T is Show) -> String = x.show       // allowed
```

Diagnostics have their own mechanism. `inspect(x)` and `trace"…$x…"` accept a value of any type, with no bound. They write to the diagnostic channel, and their text never becomes a value the program holds (`spec/diagnostics.md`, Rules DG3.1–DG3.6). `Show` stays a lawful capability and is not the diagnostic mechanism.

Reason: a function of type `T -> T` has one implementation only if it cannot inspect `T`. Baseline code has no table to call for an unbounded `T` (`spec/compilation_model.md` Rule CM4.3).

#### 5.1.4 Generic functions as values (Rule 5.1.4)

A type parameter belongs to the smallest function type that alone speaks of it, if it does so in its parameters. Each call of a value of that type picks the type. There is no syntax for it (no `forall`): where the parameter is written decides.

```fixed
fn both(f: (is Show) -> String) -> String = f(1).concat(f("a"))    // f's own: each call of f picks
fn twice(f: (T) -> T, s: String) -> String = f(3).show().concat(f(s))   // f's own
fn apply(f: (T is Show) -> String, x: T) -> String = f(x)          // x has it too: the caller of apply picks
fn labelled(pre: String) -> (is Show) -> String = (a) -> pre.concat(a.show())   // the result's own
```

1. **Where it is spoken of** is the signature: the types of the parameters, the result and the bounds of other type parameters. The body does not count, since an importer sees none. A type parameter that only the result of a function type names (`f: (u64) -> T`) belongs to the enclosing function. One in the row of a function type does too, but for `Cleanup of T`. A function type that is an argument of another type (`List of ((is Show) -> String)`) owns none: the caller of the enclosing function picks (OQ-T8).
2. **A lambda** given for such a type knows its parameters by their bounds only: `both((a) -> a.show())` is accepted and `both((a) -> a == a)` is `T022`. A lambda whose own annotations have a bound or a new type variable, with no expected type, is generic: `let f = (a: is Show) -> a.show()` takes a value of another type at each call. Without an annotation a parameter has one type, which the uses decide (`let f = (a, b) -> a == b`). So it is for a lambda that is called where it is written.
3. **Other functions.** A named `fn`, nested or not, a generic value and the result of a call can be given for a generic function type, if they accept what it promises: a bound they need beyond its bounds is `T010`. A generic function given for a function type at one type (`(u64) -> String`) is used at that type.
4. **The type does not leave the function.** What a call picks cannot be part of a type outside of the function: with `fn run(g: (is Show) -> R) -> R`, `run((a) -> a)` is `T002`.
5. **Two such types are one type** if their type parameters, in the order they are written, have the same bounds and the rest is equal.
6. **Resources.** The function may be called with a resource, so its row has `Cleanup of T` for each type parameter `T` it owns, whether or not the program writes it: the function releases what it drops, and a call performs the effects of the release at the type it picks (`spec/effects.md` Rule E8.4.b).

At run time a generic function is a closure that takes the witness and the tables of its own type parameters at each call (`spec/compilation_model.md` §4.3).

### 5.2 `of` application

`Cap of A` applies `A` to `Cap`'s first type parameter. Multi-parameter caps use a tuple: `Cap of (A, B)`.

```fixed
cap Sized of (Part, Size is Numeric)           // declares two params
fn sizeOf(c: is Sized of (i64, u64)) -> u64    // applies both
```

`of` arguments may be:

- Type expressions (`i64`, `String`, `Cap of A`, `N is Numeric`, …). A bare `UPPER_IDENT` at a declaration site introduces a type parameter, whose phantom-ness is inferred per §5.9.
- Value expressions when the corresponding parameter is a value-param (see §6.3 for data, §5.4 for `Self of B`).
- Literal values at type-application sites (so `Bounded of (i64, 5, 10)` parses).

### 5.3 The `Part` pseudo-parameter

Inside a `cap` body, the bare identifier `Part` refers to the cap's element-type parameter: the first non-phantom type parameter of the cap's `of` clause (Rule 5.3). If the cap declares no `of` clause, `Part` is the cap's single implicit element-type parameter.

```fixed
cap Folding:                                   // no `of` — Part is the implicit element type
    fn fold(consume init: R, f: (R, Part) -> R) -> R

cap Sized of (Part, Size is Numeric):          // Part named explicitly in `of`
    fn size -> Size
```

**Rule 5.3.** For a `cap` declaration with an `of` clause, `Part` resolves to the **first non-phantom type parameter** in that clause, or, with none, its only type parameter, everywhere in the cap: in its members' signatures, in its default bodies, and in a `satisfies` block of it, where it is the argument the block's clause gives that parameter (`T satisfies Coll of u8`: `u8`); a call reads it at the argument the satisfaction or the bound gives (`c: T is Coll of u8`), and a generic bound's arguments are those the satisfaction gives (`c: C is Coll of A` at `Two satisfies Coll of u8`: `A` is `u8`, not `Two`'s last argument). If no such parameter exists (two or more phantom type parameters, or only value parameters), the cap is **`Part`-less**: each use of `Part` inside it is `error[T034]`. A parameter the `of` clause itself names `Part` is that parameter. In a cap without an `of` clause, `Part` is the satisfying type's last argument, so a type without arguments (a primitive, or a data type without parameters) does not satisfy a cap whose members use `Part`, directly or through `extends`: `T010` at the `satisfies` declaration.

*As built:* a parameter is non-phantom where a member's signature or an `extends` clause of the cap uses it (`Members.partParam`); a clause with one type parameter has it as `Part` whether used or not, `T034` names the parameters to write in its hint, and a bare `extends` of a cap without an `of` clause has a `T010` hint that writes the arguments; the inference of Rule 5.9 is not built, and a parameter used only in a `prop` or in another parameter's bound does not count. A cap without an `of` clause that an `extends` clause gives its element type (`cap Bytes extends Pick of u8`) has that `Part`, so a type without arguments may satisfy it. A `satisfies` clause that names an alias of several caps reads their parameters fresh in its bodies.

### 5.4 `Self` and `Self of B`

Inside a `cap` body, `Self` refers to the type implementing this capability. Inside a `data` declaration, `Self` refers to the data type itself (with all its `of` arguments fixed), in a prop and in the type of a field: in `data Tree of T`, the variants `Leaf` and `Node(l: Self, x: T, r: Self)` are those with `Tree of T` written out, for the derived members and in every message too. Inside a `satisfies` block, `Self` refers to the satisfying type. `Self.m(…)` calls the static member `m` of that type: in a `cap` body, the satisfying type's, through its table as `C.m(…)` does (`Self.fn nine -> Self = Self.fromN(9)`); in a `satisfies` block, the satisfying type's own, for a primitive too (`Self.parse(s)` in `i8 satisfies Tagged`: the program's `parse` where its block writes one, the compiler's otherwise).

`Self of B` denotes "the same container shape as `Self`, but with element type `B`" — used for higher-kinded returns:

```fixed
cap Functor:
    fn map(f: Part -> B) -> Self of B          // B introduces a fresh type variable
```

**Rule 5.4.a (single-arg).** `Self of B` is well-formed only when `Self` has at least one non-phantom type parameter. The application substitutes `B` for `Self`'s **rightmost non-phantom type parameter** — the right-bias convention, consistent with Rule 7.4.c (Functor auto-derivation maps over the rightmost). Other parameters are preserved.

**Rule 5.4.b (multi-arg, resolves OQ1).** `Self of (B1, B2, ..., Bk)` substitutes `B1..Bk` positionally over the **last `k` non-phantom type parameters** of `Self` (right-aligned positional substitution). The arity `k` must be at most the number of non-phantom parameters of `Self`; supplying more is a compile error.

```fixed
data Tuple of (A, B):
    Tuple(first: A, second: B)

// Tuple satisfies Functor (right-bias: over B):
//   fn map<B'>(f: B -> B') -> Self of B'
//   = fn map<B'>(f: B -> B') -> Tuple of (A, B')

data Triple of (X, Y, Z):
    Triple(a: X, b: Y, c: Z)

// `Self of (Y', Z')` substitutes the last 2 non-phantom params:
//   = Triple of (X, Y', Z')
```

**Rule 5.4.c (`Self` known by a bound).** Where `Self` is known by a bound, `Self of B` is that bound with `B` for the `Part` (Rule 5.3) of each of its capabilities: `map((x) -> x.show())` on `is Optional of u64` gives `is Optional of String`. Where `Self` is a choice point (§6.5.1), `Self of B` is another choice point, and the two have one representation, since `Self of B` is the same shape with other elements. So what a use requires of either holds for both. In `let ys = FoldingSequence.indices(5).map(f)`, a read `ys.get(2)` makes an array of the numbers too; and if one of them has to be a type that lacks a capability the other needs, the program is `T010`.

**Rationale for right-bias.** Earlier drafts (≤ v0.4.4) substituted left (first non-phantom). That rule was inconsistent with Rule 7.4.c, which auto-derives Functor over the rightmost type parameter, and with the corresponding stdlib commitment (`Tuple satisfies Functor` over the second projection — see `spec/stdlib.md` §5). v0.4.5 unifies the conventions: every "active parameter" choice in Fixed is right-biased.

```fixed
cap BiFunctor of (A, B):
    fn bimap<A2, B2>(f: A -> A2, g: B -> B2) -> Self of (A2, B2)
```

**Rule 5.4.c (the `self` receiver value).** Inside an *instance method body* (a `fn name(...)` with an optional default body declared in a cap, or an `fn name(...) = body` declared in a `satisfies` block), the lowercase identifier `self` is an **implicit binder for the receiver value** — the value the method was called on. Its static type is `Self` (the cap's abstract receiver type at cap-declaration sites; the satisfying type at `satisfies` sites). The capital `Self` continues to denote the *type*; lowercase `self` denotes the *value*.

`self` is **only** bound in instance method bodies. In static method bodies (`Self.fn name(...) = body`) there is no receiver, so `self` is unbound — using it is a compile error. Outside method bodies, `self` is a normal identifier with no special meaning.

```fixed
cap Optional:
    fn isDefined -> bool = self.fold((_) -> true, () -> false)
    //                     ^^^^ receiver value, type Self

    Self.fn none -> Self                  // static — no `self` available
    fn map<B>(f: Part -> B) -> Self of B  // declaration only, no body
```

Inside a `match`/`fold` discriminator, `self` is the natural scrutinee:

```fixed
Maybe satisfies Optional:
    fn isDefined = match self:
        Maybe.Just(_) => true
        Maybe.Nothing => false
```

This rule supersedes any earlier convention in the example corpus that used capital `Self` as a value (e.g., older versions of `examples/03_option_result.fixed`). Such uses were corrected in the v0.4.5 sweep; capital `Self` as a value-position identifier is no longer supported.

### 5.5 Arrow types and the unit type

| Syntax | Meaning |
|---|---|
| `A -> B` | Function from `A` to `B` |
| `(A, B) -> C` | Function from a 2-tuple `(A, B)` to `C` (curried by the typer if the call site curries) |
| `() -> R` | Function from unit to `R` (zero-arg function) |
| `A -> B with E` | Arrow type carrying effect row `E` (defined in `spec/effects.md`) |
| `()` | The unit type. The unit value is also written `()`. Single-element type and value. |

### 5.6 The never type `!` and `unreachable` (resolves Q16)

`!` is the **never type** — the type of expressions that do not return. It is a **subtype of every type**: an expression of type `!` is valid wherever an expression of any other type is expected.

Two ways to obtain `!`:

- `unreachable` — keyword expression, with an optional message: `unreachable("…")` (`spec/syntax_grammar.ebnf` §13). Reaching it at runtime is a panic. The message is a diagnostic sink (`spec/diagnostics.md` Rule DG3.2).
- A function returning `!` — by convention, an effect operation that does not return (e.g., `Fail.fail`).

```fixed
// examples/03_option_result.fixed:64  —  `Fail.fail` returns `!`
effect Fail of E:
    fn fail(error: E) -> !

// examples/11_properties.fixed, Part 5  —  `unreachable` used where `N` is expected
fn median(...) -> N =
    collection.get(mid).fold((v) -> v, () -> unreachable)
```

A body under a written `-> !` must itself have type `!`: `fn f() -> ! = "five"` is `T002` ("expected !, got String; a `-> !` body must not return").

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 42.

### 5.7 Numeric literal polymorphism (resolves Q10)

`INT_LITERAL` carries the polymorphic type `is Numeric`. `FLOAT_LITERAL` likewise, further constrainable to the floating-point sub-cap the standard library declares, `Float` (`spec/stdlib.md` Rule S4.9.f), by a member call (3 below).

The typer resolves the concrete representation from context:

1. The expected type at the literal's position (function parameter, return position, an ascription `e is T` (Rule 5.11), the element type of a list literal (Rule 5.10), comparison operand).
2. Operand-unification: in `a + 1`, `1` resolves to whatever `a`'s type is.
3. A member call on the literal (`z.sqrt()` with `let z = 2.0`, `2.0.sqrt()`, or qualified, `Float.sqrt(z)`, Rule 6.2.e), where the member is not `Numeric`'s: the member is looked up in the capabilities of the literal's default type (below), and each one that declares it becomes a bound of the literal (`Float` for `sqrt`; this is the floating-point sub-cap above). Where the default type has it through another that extends it, the bound is the one that declares it: `Bits` for `xor`, and not the `SignedBits` of `i64`, so `3.xor(x)` takes a `u64`. Where the default type lacks the member and exactly one capability in scope declares it, that one becomes the bound, as at a choice point (§6.5.1): with `u64 satisfies Dbl`, `takesU64(3.dbl())` types. A capability that takes arguments, or whose members use `Part`, is not looked up so *(a limit of the typer)*: its member on a literal not yet solved is `T001`. The call does not fix the type: a later use still may, in either order, so `z.sqrt()` with `takesF32(z)` makes `z` an `f32`; with nothing to fix it the default applies, which has the bound. The type a later use fixes, or the default, is `T010` at the call where it lacks the bound: `4.sqrt()` with no other use of the `4` is "i64 does not satisfy Float". A member that the default type lacks and that no capability in scope declares, or several do, is `T001` naming the default: "not found: member … of i64".

If still unresolved, **defaults** apply:

- `INT_LITERAL → i64`
- `FLOAT_LITERAL → f64`

A data type that satisfies `FromInteger` (`spec/stdlib.md` §4.9) is such a type too, `Numeric` or not: `5 is M` and the `1` of `a + 1` with `a: M` resolve to `M`, each `M.fromI64` of the literal, and `x < 3` with `x: BigDecimal` compares with `BigDecimal.fromI64(3)`. `2.5 is M` is `M.fromDecimal(25, -1)` where `M` satisfies `FromDecimal`, as `Decimal64` and `BigDecimal` do, and so is `2.5` at a type parameter `N is Numeric + FromDecimal`. A literal that an arithmetic operator takes, `1 + 2` or `1 + x`, resolves to a type that satisfies `Numeric`, and is `T002` at another. At a data type or a type parameter that does not satisfy `FromDecimal` it is `T010` at the literal.

A literal with an exponent is a float literal, whatever its value: `1e3` is an `f64` by default and `T002` at `i64`. An integer literal that meets a float literal takes the float type: `3 + 2.5` is `f64`. A float literal at an integer type is a type error (`T002`).

An integer literal outside the range of the integer type it resolves to is an error, `error[T023]`, reported at the literal; at a type parameter the range is that of `i64`, because the literal reaches the type through `fromI64` (`spec/stdlib.md` §4.9). A type that satisfies `FromDecimal` takes a literal of any number of digits, through `fromText`. A float literal at `f32` or `f64` whose nearest value is infinite is `T023` too, and so is one whose exponent has more than nine digits, at any type *(a limit of the compiler)*. A leading `-` belongs to the literal for this check, so the most negative value of a signed type is valid. This is a fact about the source text. A literal of a prop body at a type parameter is also a condition of the prop, which speaks of the types its literals fit (owner's decision of 2026-11-30, item 7): it is checked again at each instantiation that the program writes and that gives the parameter an integer type, and at each refinement of an integer type by the generator whose prop it is, and is `T023` there where it does not fit (`spec/properties.md` Rule P4.2). Arithmetic whose operands are all constants is evaluated at compile time, and a result outside the range of its type, or a constant division by zero, is `error[T025]` at the operation, for the same reason (`spec/effects.md` Rule E3.6.d, item 1). What arithmetic does at run time when a result leaves the range is `spec/effects.md` §3.6: it performs the effect `Overflow`, or `DivideByZero` for a zero divisor.

### 5.8 Type-alias `of`-distribution (resolves OQ6)

A type alias `type T = C1 + C2 + ... + Cn` is a bag of capabilities. When applied with `of` arguments, the application **distributes** over each constituent.

**Rule 5.8.** `is T of (X1, X2, ..., Xk)` where `type T = C1 + ... + Cn` is equivalent to:

- For each `Ci` that has at least one non-phantom type parameter: `Ci of (X1, ..., Xk)` (positional substitution per Rule 5.4.b, capped at `Ci`'s declared arity).
- For each `Ci` that has no type parameters: `Ci` unchanged.

```fixed
type ArrayLike = Sequencing + RandomAccess + Sized + Empty

// `is ArrayLike of A` distributes to:
//   Sequencing of A + RandomAccess of A + Sized of A + Empty
// (Empty has no type parameters; passes through unchanged.)
```

A direct alias such as `type Map = Indexed` preserves capability identity. A bound or satisfaction written as `Map of (K, V)` means `Indexed of (K, V)`, including the identity of its members.

If a constituent `Ci` declares more type parameters than the alias receives, the unspecified parameters remain **abstract** (fresh type variables introduced at the use site, scoped to the same signature).

`of`-distribution applies before `extends`-flattening: an alias's `of` arguments are propagated to its constituent caps before those caps' inherited members are inlined into the obligation set.

A value whose type is known by a bound, an anonymous one or that of a type parameter, satisfies another bound at the arguments that its own gives, through aliases and through `extends`. With `type Cells = Updating of (Cell, u64)`, a value of `is Cells` is a `DenseIndexed of (Cell, u64)`; where `DenseIndexed of (u64, u64)` is wanted, it is `T010`. A capability without an `of` clause has the `Part` of the one that extends it (Rule 5.3): a value of `is Optional of u64` is a `Folding of u64`. A capability that several parts of the bound reach holds at the arguments of each.

**Rule 5.8.a (An alias of capabilities written bare).** Where a type is written, the name of an alias of two or more capabilities, with or without `of` arguments, is its anonymous bound: `fn f(b: Bytes) -> Bytes` is `fn f(b: is Bytes) -> is Bytes` (owner's decision of 2026-12-21). Each occurrence is a bound of its own, as each `is` is (§5.1): in `fn f(b: Bytes, c: Bytes)`, `b` and `c` may have different types, and a function that compares them names one type, `fn f(b: B is Bytes, c: B)`. An alias of one capability (`type Map = Indexed`) is that capability, as above. A static call qualified by such an alias, `Bytes.cons(h, t)`, is the static member of that name of the first capability of the alias whose `extends` chain declares it (`Sequencing.cons`), and where nothing else is expected its result is a value of the alias's bound, so `Bytes.empty()` builds what `is Bytes` selects. *(As built: the alias must be declared with `type`; `T001` where none of its capabilities declares the member.)*

### 5.9 Phantom type parameters (inferred)

A type parameter declared in the `of` clause of a `data`, `cap`, or `effect` declaration is **phantom** if it is unused at runtime — that is, if it does not appear in:

1. Any constructor field type (for `data`).
2. Any method-signature parameter or return type (for `cap` / `effect`).
3. The signature of any inherited member (transitively via `extends`).
4. Any `prop` expression in the declaration.
5. The signature of any default-bodied method's body (for `cap`'s default implementations per Rule 6.1).

Phantom type parameters are erased at runtime (quantity 0). They serve only to distinguish instances at the type level — e.g., `Door of Locked` vs `Door of Unlocked`.

**Rule 5.9 (Phantom inference).** Phantom-ness is **inferred by the typer**, not declared via syntax. The grammar carries no `phantom` keyword (removed in v0.4.1). A type parameter `X` is phantom iff none of (1)–(5) above transitively reference `X`.

**Rule 5.9.a (An argument nothing fixes).** A data type's type argument that nothing in the program fixes once inference ends is `()` where its parameter has no bound at all: a phantom parameter by its erasure (`P.P(3)` for `data P of A: P(n: u8)` is a `P of ()`), or a plain parameter of which no value is built (`Mb.Nothing` passed to `fn count(x: Mb of A)`); no program can observe the choice. Where the parameter has a bound of any kind (instance members only, a static member, a prelude capability such as `Numeric` or `Clone`, a law-only capability) it is `error[T029]` at the smallest expression whose type holds the variable (`Mb.Nothing`, not the function it is passed to), ``cannot infer the type argument of `Mb` here, which must satisfy Named; ascribe a type``, with the hint ``for example `Mb.Nothing is Mb of T`, with a `T` that satisfies Named`` (the expression is written where it is a name or a constructor without arguments, `e` otherwise); it is not reported where a failed satisfaction (`T010`) on that expression already explains why nothing fixes it. An unconstrained variable is harmless and a constrained one is ambiguous, the line Haskell draws, and this is the same error as the empty list of Rule 5.10. Neither case built before, and widening the rule later breaks no program *(owner's decision, 2026-12-04, item 14)*. An empty list's element type keeps its own `T029` (Rule 5.10).

**Distinction from quantity-0 `of` value-params (§7.3.b).** Both phantom type parameters and `of` value-params are quantity 0 (erased at runtime), but they live at different levels:

| | Phantom type parameter | `of` value parameter |
|---|---|---|
| What it is | A *type* | A *value* (of some type) |
| What you supply at the use site | A type: `Door of Locked` | A value: `Bounded of (i64, 5, 10)` |
| What you can extract | Nothing — the parameter has no associated value | A compile-time constant via `b.lo` |
| Runtime presence | None — purely a type-level discriminator | None — materialised on access as a static constant |

Both are erased; only the value-param has an extractable value.

**Examples.**

```fixed
// State, Tag are phantom (unused at runtime); Value is non-phantom (used in Tagged's field).
data Tagged of (Tag, Value):
    Tagged(value: Value)

cap Door of (State):                            // State is phantom
    Self.fn new -> Self
    fn name -> String

cap Sized of (Part, Size is Numeric):           // both Part and Size are non-phantom
    fn size -> Size                              //   (Size appears in fn signature; Part is referenced
                                                 //    by `Part`-using inheritors via §5.3)
```

### 5.10 List literals (Rule 5.10)

**Rule 5.10.** A list literal `[e1, …, en]` builds a sequence of its elements, in order, through the constructor requirements `cons` and `empty` of the prelude capability `Sequencing`. It means `S.cons(e1, S.cons(e2, … S.cons(en, S.empty)))`, where `S` is its type, and every inner call is at `S` too, although the prelude types the tail of `cons` as `is Sequencing of Part` (`spec/stdlib.md` §4.14). It is an abstract constructor call (§8.5), and its type is decided as for one:

1. **A concrete expected type** `T`: a parameter, field or result typed `List of u8`, or an ascription (Rule 5.11). The literal has type `T` and is built through the satisfaction of (`T`, `Sequencing`) that Rule 8.4 resolves (§8.5, case 1). A `T` with no such satisfaction is a type error (`T010`).
2. **A type parameter `R` of the enclosing function.** The literal stays abstract and is built through the capability table in `R`'s witness (§8.5, case 2). The bounds of `R` must include `Sequencing` (`T010` otherwise).
3. **Otherwise**: an anonymous bound in a result or a field, a bound on a parameter of the function the literal is passed to (`total([1, 2, 3])` with `xs: is Folding of u64`; `binarySearch(sorted, 7)` with `sorted: C is ArrayLike of (A is Ord)`), or no requirement at all. The literal is a **choice point** (Rule 5.1.1, item 2; `spec/compilation_model.md` Rule CM8.1). Its bound set is `Sequencing of E`, where `E` is the element type, together with every capability the context requires of it. Selection binds it at application link by the rules of §6.5, like every other choice point, or at package compile when its values never leave the package (Rule 5.1.1, item 3). With no requirement from context the bound set is `Sequencing of E`: the least a literal needs to be built, since `Sequencing` is the prelude capability that declares both `empty` and `cons` (`Empty` declares only `empty`).

**What the context requires.** The typer gathers it within the enclosing function, as obligations on the literal's type: the expected type at the literal, and the bounds of every parameter its value reaches through `let` bindings and calls. `let sorted = [1, 3, 5]` followed by `binarySearch(sorted, 7)` requires `ArrayLike of i64`. A member called on the value adds a bound (owner's decision, fourth round of P6): where the member is not one of the bound set so far, the capability that declares it joins the bound set, applied to the element type where it takes one. *(Author's choice: the member is looked up among the capabilities in scope, the prelude's included; if several capabilities that are not related by `extends` declare a member of that name, the call is ambiguous (`E067`, Rule 6.2.b), and the program ascribes a type or passes the value where one of them is required.)* An ascription on a value bound to the literal fixes it as an ascription on the literal does: in `let xs = [1, 2]` followed by `f(xs is List of u8)`, the literal is a `List of u8` (case 1). So `let xs = [1, 2, 3]` followed by `xs.fold(0, (a, x) -> a + x)` gives the bound set `Sequencing of i64 + Folding of i64`, as `total(xs)` with `xs: is Folding of i64` does. A bound set that no type in the pool satisfies is the error of every choice point (§6.5). Where the typer unifies the types of several literals (the branches of an `if`, the elements of a list of lists), they are one choice point, with the union of their bound sets. A literal that a function with an anonymous result returns is that function's choice point (Rule 5.1.2, case 3 of §8.5): its bound set is the signature's together with `Sequencing of E`, and uses inside the function add nothing, since the result is opaque.

**Elements.** Each element is typed against the element type `E`, and is evaluated left to right, as arguments are (`spec/quantities.md` Rule Q9.2). Integer and float literals among the elements take `E` (Rule 5.7): in `[1, 2, 3] is List of u8` each element is a `u8`, and in `[1, 256] is List of u8` the `256` is `T023`. If nothing fixes `E`, the defaults of Rule 5.7 apply, so `[1, 2, 3]` alone is a choice point bounded by `Sequencing of i64`. An empty literal `[]` whose element type nothing fixes is `error[T029]: cannot infer the element type of []; ascribe a type`, with the form `[] is List of u8` in the help (owner's decision, fourth round of P6). The language has no variance, so no element type would serve every use; the rule may be revisited if variance is added.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 19.

Reason: a list literal names no type, so the representation of its value has no user, which is what a choice point is (Rule 5.1.1). Fixing it to `List` would make every literal a linked list whatever the program does with it.

### 5.11 Type ascription (Rule 5.11)

**Rule 5.11.** `e is T` (grammar `AscribedExpr`, `spec/syntax_grammar.ebnf` §13) fixes the type of the expression `e` to `T`.

1. **Typing.** `e` is checked against `T` as its expected type (§10.2), and `e is T` has the type `T`. `T` must fit the context as the type of any expression must (§10.4): equal to a concrete expected type, a satisfier of an expected anonymous bound (`T010` otherwise), or, where the expected type is a type parameter `R`, `R` itself and nothing else (Rule 5.1.2: `[1] is List of u8` where `R is Sequencing of u8` is expected is `T002`).
2. **Not a conversion.** An ascription generates no code and changes no value. It decides only what inference would otherwise leave open: the defaults of Rule 5.7, a choice point of the enclosing function that selection would decide (§6.5), and the `of` arguments of a constructor call, which come from the type it is constructed at (Rule 7.3.c). An `e` whose type is already another type is a mismatch (`T002`): `xs is Vec of u8`, where `xs` is a `List of u8`, is an error, not a copy. So is an opaque value of another function's choice point: `parse(s) is Maybe of u64`, where `parse` returns `-> is Optional of u64`, is `T002`, because only the link step chooses that representation (Rule 5.1.2).
3. **`T` is a type, not a bound.** `T` is a data type or a primitive type with its `of` arguments, a tuple or function type, `!`, or a type parameter in scope. An anonymous bound (`is C`), a named bound (`A is C`), `cap …`, or the name of a capability or of a type alias of capabilities, written as `T` or anywhere inside it (`List of (B is Show)`, `List of Show`), is `error[T024]: an ascription names a type, not a bound` *(author's choice: a requirement on a value is written in a signature, where it already has a meaning)*.
4. **One rule for every expression.** The ascription is not a form for lists:
   - a list literal: `[1, 2, 3] is List of u8` is case 1 of Rule 5.10, and no choice point is made;
   - an integer or float literal: `255 is u8`, `1.5 is f32`; the type replaces the default of Rule 5.7, and the range check of `T023` applies at it; `-128 is i8` is valid, because the ascription applies to the negated literal (grammar §13);
   - a string, character or boolean literal: each has one type (`String`, `char`, `bool`), so an ascription can only restate it, and another type is `T002`;
   - an abstract constructor call: `Optional.some(1) is Maybe of u64` resolves by §8.5, case 1, instead of becoming a choice point;
   - any other expression: the ascription checks its type, and fixes the literals inside it that take their type from it (`(n + 1) is u8` needs `n` to be a `u8`).
   - a type name that is not in scope (`1 is Nowhere`) is `error[T001]: not found: type Nowhere` *(author's choice: an ascription introduces no type parameter, as a signature does)*.
5. **Ascriptions and pins.** An ascription fixes a type in the source and removes the choice point. A pin in the lock file (Rule 6.5.5, rule 1) fixes the choice of a choice point at link and leaves the source generic. A program that depends on a representation uses one or the other.
6. **Transparent to later phases.** Since `e is T` is `e` at a type fixed in the source, every phase that reads the shape of an expression reads `e` through it: an ascribed argument descends as `e` does and an ascribed callee is the function it names (Rule 7.4.h), so `total(t is L)` and `(total is L -> u64)(t)` recurse structurally; an ascribed scrutinee is the binding `e` names, for the premises of guards (`spec/pattern_matching.md`); an ascribed callee and an ascribed `let`-bound lambda are counted as `e` is (`spec/quantities.md` §9, Rule Q5.7); an ascription in a prop body is inside the static prover's fragment where `e` is (`spec/properties.md` Rule P4.2); and `(g is A -> B)(x)`, with `g` a top-level function, calls `g`.

A type annotation on a `let` (`let x: T = …`) is not admitted (P6 amendment M18).

State of the implementation: built, points 1 to 4 (`typer/Ascriptions.scala`; the phases after the typer read `e` through it); a choice point that an ascription removes waits for Rule 5.10's cases 2 and 3 (`docs/plans/implementation-plan.md`, Phase 4.2, item 19).

### 5.12 Tuples (Rule 5.12)

**Rule 5.12.** A tuple expression has exactly two elements: `(a, b)` is `Tuple(a, b)`, of type `Tuple of (A, B)` (`spec/stdlib.md` §3.3), and `()` is the unit. A tuple expression, a tuple pattern or a tuple type in value position with three or more elements is `error[T031]: a tuple has two elements; declare a data type with named fields`. The parameter list of a function type (`(A, B, C) -> D`) and the arguments of `of` (`Cap of (A, B, C)`) are lists, not tuples, and are not limited. (Owner's decision, fourth round of P6: "C for now. Let's make Tuple a proper HList … later on"; see OQ-T7.) A one-element tuple expression `(e,)`, pattern `(p,)` or type `(T,)` in value position is `error[T031]`, with the message "a tuple has exactly two elements; without the comma, `(x)` is `x`"; the grammar keeps the form so that the message can be given (owner's decision of 2026-11-24, `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 11). Parentheses around one expression or pattern without a comma group it, and `()` is the unit, as an expression and as a pattern.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 34.

### 5.13 Constants (Rule 5.13)

```fixed
let width: u64 = 16 * 4
pub let table: is Sequencing + Folding of Ellipse = [ellipse(2.0, 0.69, 0.0), ellipse(-0.98, 0.6624, 18.0)]

fn covered(x: u64) -> bool = x < width
```

**Rule 5.13.** A top-level `let name: T = e` (grammar `ConstDecl`) declares the constant `name`. It means the function `fn name() -> T = e`, called wherever `name` is written: the same types, bounds, choice points and proofs hold for both, and neither can be told from the other by what a program prints. From this follows:

1. **The type is written** *(author's choice)*. No declaration at the top level has a type that another body decides, so a change inside `e` cannot change what a reader of `name` is checked against, and an importer reads `T` from the interface. `T` may be an anonymous bound: the constant is then a choice point, as a function's result is (Rule 5.1.2), and `e` fixes it: `let limit: is Show = 120` is an integer that the program may only show. The part of a type may be such a bound too, `is Folding of (is Show)`. A type variable with a name is another thing, the caller's (Rule 5.1.2, second case): `let ts: is Folding of (T is Show) = [1, 2]` is `T010`, since `T` is not known to be the type of `1`.
2. **It has no effect.** The effect row is empty: a use of `name` performs nothing. `e` itself may perform four effects, since the compiler runs it and sees whether one of them happens: `Diverge`, `Overflow`, `DivideByZero` and `OutOfBounds`. `Rounding` in `e` counts as nothing: the constant is the value that `e` gives (`spec/effects.md` Rule E3.6.k). Any other effect in `e` is `E080` at the constant. A `handle` inside `e` is no effect of `e`. Arithmetic on literals is checked here (`T025`, §5.7).

   A constant whose `e` performs one of the four is **computed or it is an error**, `E114: `name` has no value`, with the reason: the arithmetic overflows, a division is by zero, an index is out of bounds, or the limit on steps is reached (`spec/compilation_model.md` Rule CM5.9). The error is given where the constant is declared, used or not, so an importer never meets it.

   ```fixed
   rec fn gcd(a: u64, b: u64) -> u64 with Diverge + DivideByZero = if b == 0: a else: gcd(b, a % b)
   let step: u64 = gcd(48, 36)        // 12
   let none: u64 = 1 / gcd(0, 0)      // E114: it divides by zero
   ```
3. **It does not depend on itself.** A constant whose value needs that value, directly or through other constants and functions, is `T027`; `Diverge` does not admit it. The order in which constants are written means nothing.
4. **It is used by its name**, without `()`. `name(x)` calls the value of `name`, and is `T007` if that is no function; `x |> name` passes `x` to it.
5. **Scope.** The name is a value name of the top level (§4). A parameter, a `let` of a body, a nested `fn` or a name bound by a pattern hides it as it hides a function. Two declarations of one name are `T003`.
6. **A literal constant** is one whose type is a primitive type and whose value is a literal, a negated number, another literal constant, or `+`, `-`, `*`, `/`, `%` on integers of these kinds; and every other constant of an integer type or `bool` that the compiler computes. A use of it is that literal, at that type. So the static prover knows its number (`spec/effects.md` Rule E3.6.j), and it may be the argument of a refinement (Rule 6.3.3). Arithmetic on floats is no literal: its result is rounded, and the prover works with exact numbers.

   The value of the second kind is needed before the types of the file are checked, so the compiler works in stages: it checks the constant with what it reaches, runs it, puts the literal in, and goes on. If the value cannot be computed, and the constant is the argument of a refinement, that is `E114` at the argument; so is a constant whose own code needs that refinement. An error in the code of the constant is reported as itself. If it is no argument of a refinement, it is a constant that is no literal, as before.
7. **It may be `pub`** (Rule 8.6). The interface has the type, and the literal of a literal constant (`spec/compilation_model.md` Rule CM7.1).

When the value is computed, and where it is kept, is no matter of the type system: `spec/compilation_model.md` Rule CM5.9 says that the compiler computes it where it can, `spec/memory_management.md` Rule PR3.2.b that it is then static data.

State of the implementation: built (`typer/ConstantUses.scala`, the uses are replaced before names are resolved; `driver/ConstantPhases.scala`, the stages and `E114`).

## 6. Capability declarations

### 6.1 Members

A `cap` declaration may contain three kinds of members (see grammar §4):

- **Instance methods** (`fn name(...) -> T`): called on a value satisfying the cap.
- **Static methods** (`Self.fn name(...) -> Self`): called on the cap or a satisfying type. Used to declare *constructor requirements*: any type satisfying the cap must provide these.
- **Properties** (`prop name: expr`): invariants the type must uphold (see `spec/properties.md`).

Instance and static methods may carry an optional body (v0.4):

```fixed
cap Optional:
    Self.fn some(value: Part) -> Self
    Self.fn none -> Self
    fn fold<R>(onSome: Part -> R, onNone: () -> R) -> R

    // Default implementations — types satisfying Optional may override.
    fn isDefined -> bool = self.fold((_) -> true, () -> false)
    fn orElse(other: Self) -> Self = self.fold((_) -> self, () -> other)
```

**Rule 6.1 (Default method bodies / extension methods).** A cap method's optional body acts as both a *default implementation* — used when the satisfying type does not provide its own — and an *extension method*: every type satisfying the cap automatically gets the method as a callable, even without writing one in `satisfies`. Bodies may use `self` (the receiver value, lowercase — see Rule 5.4.c), `Self` (the receiver's type), `Part`, and other in-scope cap members (including the cap's `Self.fn` constructor *requirements* and abstract method *requirements*, which are guaranteed to be provided by the satisfying type).

*As built:* the backend compiles a default body once per satisfying type, with `Self` that type and the capability's parameters at the arguments the satisfaction gives it, through `extends` too; a member a satisfaction of the type writes, in any of its blocks, replaces the default. It runs on a data type and on a primitive, called directly and through a bound, specialised and through a table (`modes/default_bodies`). A default that uses `Part` of a capability without an `of` clause, its implicit element type (§5.3), is typed with `Part` one rigid type, in its signature and in its members' calls on `self`, and is compiled with it the satisfying type's last argument (`modes/default_part`: the prelude's `List` and a program's generic data type, directly and through a bound). A default, or a body written in a block of a program's capability, that gives a built-in member of a primitive, `String` or a prelude data type a body is that type's member on every path, with `W113`; the members the prover or constant folding read by their built-in meaning stay `E066` (`spec/stdlib.md` §5; `modes/replaced_members`). `Part` in a capability with an `of` clause is its first parameter its members use (Rule 5.3), in a member's signature, a default body, a `satisfies` body and a call, directly and through a bound (`modes/part_of`). A `satisfies` body reads the capability's parameters, through `extends` too, at the arguments the block's clause gives them, and a call on a data type whose clause names the type's own parameter (`Box satisfies Holds of A`) reads it at the receiver's argument; the prover reads a default body's parameters at the satisfaction's arguments too.

#### 6.1.1 Default body typing (Rule 6.1.1) — resolves X5

A cap method's default body is type-checked in **two phases**, layered to balance early error detection against per-satisfaction precision.

**Phase 1 — Abstract-Self typing (declaration time).** The body is type-checked once when the cap is declared, treating `Self` as an opaque type with the cap's declared methods available, `Part` as an opaque element type, and abstract method requirements visible by their declared signatures. The body must type-check using only what the cap promises. This catches:

- Method-call mismatches against the cap's declared interface
- Type errors against the abstract `Self` (e.g. calling a method the cap does not declare)
- Argument-arity mismatches against `Self.fn` constructor requirements

A body that fails Phase 1 is a compile error against the cap declaration, not against any particular satisfying type.

**Phase 2 — The satisfaction meets the requirements (cap-closure phase).** When a `Type satisfies Cap` declaration is processed, the satisfying type's members are checked against the cap's **requirements**, not against the cap's default bodies:

- Coverage: every member of the cap that has no default body must be defined in the `satisfies` block, mapped to a variant (Rule 8.1.b), auto-derived (§7.4) or built in. A satisfaction that leaves one out is rejected (P6 D17).
- Types: the satisfying type's signatures must be assignable to the cap's declared signatures (cap-closure rejects the satisfaction otherwise).
- Effects: a satisfying method's effect row must be contained in the row its requirement declares. A default body calls the requirement through the capability table (`spec/compilation_model.md` Rule CM4.2), so an effect the requirement does not declare would be performed behind the default body's back.
- Contracts: a satisfying method must meet the cost props and the `fip` modifier of its requirement (`spec/cost.md` Rule CT6.3).

A satisfaction that fails Phase 2 is a compile error against the *satisfaction*, with the satisfying type named in the diagnostic.

The default body itself is not checked again. It is compiled once, as a baseline version that takes the witness of `Self`, with the demands of the table convention (`spec/quantities.md` Rule Q4.1.e, Rule Q5.12). A clone of it for a known satisfying type is analysed again by the specialiser, which may then borrow or reuse where the baseline could not; that is an optimisation and cannot fail.

**Why two phases.** Phase 1 catches obvious bugs early and gives cap authors actionable errors at the cap-declaration site, without requiring N satisfying types to be in scope. Phase 2 states what a default body may assume about every satisfying type, so a package can satisfy a capability of another package without seeing that capability's default bodies. Earlier drafts re-checked each default body per satisfying type for quantities and effects; that needed the body wherever a satisfaction was declared.

```fixed
cap Optional:
    Self.fn some(v: Part) -> Self
    Self.fn none -> Self
    fn fold<R>(onSome: Part -> R, onNone: () -> R) -> R
    fn isDefined -> bool = self.fold((_) -> true, () -> false)
    //                     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
    //   Phase 1 typing: self : Self (abstract); fold available with declared signature; OK.
    //   Phase 2 (per satisfaction): if Maybe.fold runs at quantity ω with no effects (typical),
    //     isDefined inherits the same and passes; if a satisfying type's fold runs with an
    //     effect, isDefined for that satisfaction is rejected unless `with` is widened.
```

### 6.2 `extends` and the sum of capabilities

`cap A extends B + C` declares that any type satisfying `A` must also satisfy `B` and `C`. `A` has the members of `B` and `C` besides its own.

```fixed
cap Optional extends Functor + Folding: ...    // examples/02_collections.fixed:58
```

**Rule 6.2 (The sum of capabilities).** `A + B` on capabilities is a symmetric sum, as traits compose (N. Schärli, S. Ducasse, O. Nierstrasz, A. P. Black, "Traits: Composable Units of Behaviour", ECOOP 2003): commutative, associative and idempotent. A sum is the set of the capabilities its summands name, closed under `extends`: `A + B` and `B + A` are one bound, and `A + A` is `A`. A value of type `is A + B` carries one satisfaction for each capability of the set. Where a sum is written does not matter: a bound, an `extends` clause and a `type` alias of capabilities are sums alike. No result depends on the order in which a sum is written (owner's decision of 2026-11-26).

**Rule 6.2.a (Member identity).** A member is identified by the capability that declares it and its name. A member that a sum reaches through two `extends` paths is one member: with `cap L extends Base` and `cap R extends Base`, `is L + R` has one `Base.m`. Two members of one name that two capabilities declare are two members, and the sum keeps both: nothing is an error until a use cannot tell them apart (Rule 6.2.b). (This replaces the diamond rule of v0.5.11, which required the signatures of a name inherited from two parents to be compatible; its `T013` is retired, and the number is not reused.) The typer records at each call the member it chose, and every later phase, the static prover included, reads that member, never a lookup by name: to the prover two members of one name are two functions, `Cap.member`, a member and its restatement (Rule 6.2.c) are one, and where the receiver reaches the member's capability at two instantiations (Rule 6.2.d) the function names the instantiation, `Holder.put[u8]`. (At v0.5.11 the prover named a member call after its written name, so `forall (x: Self, a: u8, b: u16) suchThat a == 1 && b == 1 -> x.k(a) == x.k(b)` was proved with `A.k(u8)` and `B.k(u16)` two members; it is open now.)

**Rule 6.2.b (A name that several members answer to).** At a use `x.m(args)`, `x.m` or `T.m(args)`, the candidates are the members named `m` that the receiver's type reaches: the sum of a type parameter or of an anonymous bound, a capability, or the satisfactions of a concrete type.

1. Of the candidates, those whose parameter types accept the arguments are kept; if exactly one is kept, it is chosen. Only the types of the arguments count, never the type the context expects of the result. Inside a generic function the choice is made once, where the function is defined, against the bound: an instance at a type that has further members of that name changes nothing.
2. Where the receiver's bound carries merge items (Rule 6.2.g) that join every kept member into one, the use is that one member, and the compiler picks one of the kept members (owner's decision, item 3: a program is never forced to choose between equivalent members). The choice by cost belongs to representation selection, which is not built: the compiler takes the member declared first, which does not depend on the order in which the sum or the item is written. Every type passed to the bound carries the proof that the bodies are equivalent (Rule 6.2.h), so the pick is not observable.
3. Otherwise the use is `error[E067]`. Its help names the ways out: a qualified call where the members' capabilities differ (Rule 6.2.e), a block that renames one of them in the bound (Rule 6.2.f), and a merge item (Rule 6.2.g). A name that no use reaches ambiguously needs nothing.

```text
error[E067]: `push` names 2 members here, and the arguments do not choose between them: Stack.push, TaskQueue.push
  hint: qualify the call (`Stack.push(x, …)` or `TaskQueue.push(x, …)`), or rename one in a block of the bound (`{Stack push -> other}`), or merge them in a block of the bound (`{TaskQueue push == Stack.push}`) where they are equivalent
```

`E067` is a name error (class `5`, `spec/reports.md` Rule RP5.5). The use has type `!`, so that no candidate's result is taken. The candidates are taken in the order of their declarations, so that a use no candidate accepts reports the errors of the first declared *(author's choice)*. A data type's own field comes before the members of its capabilities, and its derived `fold` and `para` (Rule 7.4) after them: neither is a member of a capability, and the rule applies among the members of its capabilities *(author's choice; `Tuple`'s field `first` serves `t.first` beside `Pair.first`, and `xs.fold(0, f)` on a `List` is `Folding.fold`, not the derived `fold`)*. A program's capability and the prelude's that declare a member of one name are two members: with the program's own `cap Show` and `u64 satisfies Show`, `x.show()` on a `u64` is `E067`, and `Show.show(x)` (Rule 6.2.e) names the program's.

A body in a `satisfies` block defines the member of its name that the capability declares itself, else the one member of that name that the capability's `extends` chain reaches; a body that several such members answer to is `E067` at the body, and the capability that declares the member meant is satisfied in a declaration of its own *(author's choice)*. Every member of the chain needs a body, a default, a derivation or a declaration of its own: a body named `fold` in `X satisfies Optional` defines `Optional.fold`, and `Folding.fold` is defined in `X satisfies Folding`, as the prelude does for `Maybe` (`examples/03_option_result.fixed`).

**Rule 6.2.c (A child that declares a name of its parent).** A member that a capability declares with the name of a member its `extends` chain reaches, and with the same signature (the parent's parameters read at the arguments of the `extends` clause, the member's own type parameters matched by position), restates it: the two are one member. With another signature there is no special rule, and Rule 6.2.b applies at each use. Where the parameter types are the same and only the result differs, no argument can tell the two apart, and the child's declaration gets `warning[W069]` *(author's choice, owner's item 6)*:

```text
warning[W069]: Sub.get takes the parameter types of Base.get with another result: no argument tells them apart, so a use of `get` that reaches both is ambiguous
```

Where a type gets two bodies for one member through its satisfactions, a body written in each of two, or, where it writes none, a parent's default and a child's default that restates it, the owner requires a proof that the bodies are equivalent (item 6), in the forms of Rule 6.2.h: a prop of a satisfaction of the type, `prop size == Sized.size` in `R satisfies Buffer` or written out, whose two calls name the two bodies by the capabilities that give them (the satisfaction's capability for a written body, the declaring capability for a default). With a prop that is `proved` or `assumed` the program compiles, and a call runs the body of the satisfaction of the member's own capability, else that of the capability declared first *(author's choice; the choice by cost is not built)*. Without one, each satisfaction that gives one of the bodies is `error[E068]` (class `6`), naming the bodies, the form of the prop and, where a prop states it, its status. A body that delegates is not a proof here: a call of the restated member is a call of the member itself *(author's choice)*. A body the type writes replaces the defaults *(author's choice)*. A member that restates two members of its parents at once restates neither: their equivalence is stated by a merge item in a bound (Rule 6.2.g).

```text
error[E068]: R gets 2 bodies for Sized.size: the body in `R satisfies Sized`, the body in `R satisfies Buffer`; a proof that they are equivalent is required; only a proved or assumed prop counts, and prop R.Buffer.size==Sized.size is open
  hint: state it in one of the satisfactions: `prop size == Buffer.size` (or `assume prop`), or keep one body
```

**Rule 6.2.d (One capability at two instantiations).** `Folding of u8 + Folding of String` is two summands, and Rule 6.2.b chooses between their members; `Folding of u8 + Folding of u8` is one. A block on one of them names its members apart: `{Folding of u8 fold -> foldBytes} + Folding of String`. A type may satisfy one capability at two instantiations (Rule 8.4), and coverage and `E068` count each instantiation's members apart. The backend keeps a type's bodies and tables per capability, so it does not compile such a type yet: `B005` at the type's last satisfaction in the program where its satisfactions reach one capability at two instantiations, directly or through `extends`. (Before, it ran one instantiation's body for the other's calls.) Where one satisfaction reaches through `extends` a capability that another satisfies at other arguments, the members of that instantiation are not checked for coverage yet *(a limit of the typer; the backend refuses the type)*.

**Rule 6.2.e (A qualified call).** `C.m(x, args)`, where `m` is an instance member that capability `C` or its `extends` chain declares, is the member `m` of `C` on the receiver `x`: the candidates are the members named `m` on `x`'s type that `C`'s chain reaches, by the names `C` gives them, whatever names a block in `x`'s bound gives them (Rule 6.2.f) *(author's choice: qualification reaches a member however a bound names it)*, and Rule 6.2.b chooses among them with `args`. `x` must have `C` (`T010`, or `T022` on an abstract type); without a receiver the call is `T006`, and where no member of `C`'s chain serves `x` it is `T001` (`Stack.top(())`). `Stack.push(x, 1)` on `x: is Stack + TaskQueue` is `Stack.push`, and `Optional.fold(o, f, g)` still chooses between `Optional.fold` and `Folding.fold`, which `Optional`'s chain both reach; `Folding.fold(o, 0, f)` names the latter. A static member of that name comes first: `C.m(…)` is a static call where `C` has one *(author's choice)*. Where every summand of the receiver's bound that reaches the member excludes it (Rule 6.2.f), by a block in the bound or in the summand's `extends` chain, the call still reaches it and is `warning[W062]` (owner's decision of 2026-11-30, item 3): `fn f(x: is Stack + {TaskQueue -push}) -> is Stack + {TaskQueue -push} = TaskQueue.push(x, 1)` compiles and warns `` `TaskQueue.push` calls a member the receiver's bound excludes (`-push` on TaskQueue): drop the exclusion from the bound, or drop the call ``. A member the bound renames, called by its own qualified name (`TaskQueue.push(x, 1)` with `{TaskQueue push -> enqueue}`), gives no warning *(author's reading, which the owner recorded)*. A qualified call is the member call it names in code and in a prop body alike, and the typer records the member it chose for every later phase: the static prover reads `Stack.top(Stack.push(x, v))` as `x.push(v).top` through `Stack`'s members, and the check of Rule 7.4.j follows the call.

**Rule 6.2.f (A block: alias and exclusion).** A summand may be a block, the capability first, then items separated by commas (grammar `AdaptedCap`): `fn f(x: is Stack + {TaskQueue pop -> popFront, push -> pushFront, -head, -tail})`. `m -> n` is an alias: through this bound the member is named `n`, and `m` no longer names it. `-m` is an exclusion: through this bound the member has no name. For a capability with exactly one instance method its name may be left out: `{Foo -> bar}` is `{Foo foo -> bar}`. The count is of instance methods, the capability's own and those it inherits through `extends`; static members are not counted (owner's decision of 2026-11-30, item 5): `cap Made: Self.fn make() -> Self; fn value -> u8` takes `{Made -> v}`, and a capability with one own and one inherited instance method does not. Exclusion and alias change names only. The type must still satisfy the whole capability, and a value of the bound passes where the whole capability is wanted; the capability's default bodies and props are untouched, and a prop follows the member, not its local name. A block is allowed wherever a sum of capabilities is written: a bound, `extends`, a `type` alias of capabilities; a name an `extends` block gives is the name the extending capability's own bounds, satisfactions and props use. The canonical bound set (§6.5) is unchanged by a block: `Stack + {TaskQueue pop -> popFront}` selects among the same candidates as `Stack + TaskQueue`. Items name members as the capability names them, through its own `extends` blocks. A satisfaction of a capability whose `extends` has a block writes bodies under the names the block gives, and must still define every member of the chain: a member a block excludes is defined in a satisfaction of its own capability, and a missing one is reported as `Cap.member` (`Q does not satisfy C: missing Sized.size`). A block is not written after `satisfies`, which names the capability itself (`T005`). A restatement (Rule 6.2.c) compares names as the capability's chain gives them: `cap C extends {Sized size -> count}` with `fn count -> u8` restates `Sized.size`. An item that names no member of the capability, the short form on a capability without exactly one instance method (`` `-> k` renames the one instance method of a capability, and Kid has 2 ``), and a member named twice in one block are errors (`T001`, `T001`, `T003`); a capability written twice in one sum with a block on either is `T003`, since the two are one summand *(author's choice)*. A block on a name that is not a capability is `T005`. A block may also carry merge items (Rule 6.2.g), which change no name.

**Rule 6.2.g (The merge item).** A function states that two members are one through its bound (owner's decision, item 4): `fn total(x: is Sized + {Buffer size == Sized.size}) -> u64 = x.size`. The item `m == Other.n` in the block of capability `C` names member `m` of `C`, by `C`'s names, and member `n` of `Other`; `Other` must be in the bound's set (closed under `extends`). Through the bound the two members are one: a use that both accept takes one of them (step 2 of Rule 6.2.b). Matching is by member identity (Rule 6.2.a), never by the text of a name. The item is an error, `error[E069]` (class `6`), where the two cannot be one:

- they are one member already;
- their signatures differ, parameters or result, read at the bound's arguments, the members' own type parameters matched by position (item 5);
- the result type is not structural: picking either body is unobservable only where equal values cannot be told apart (decision of 2026-11-27, "Equality", items 3 and 4). The result type must satisfy `Substitutive` (`spec/stdlib.md` §4.7.a): the integer types, `bool`, `char`, `String`, `()`, a tuple of them, a data type whose `Eq` is derived and whose every field type is `Substitutive`, a type with a declared `Eq` that satisfies it in its package (Rule S4.7.b), and a type parameter or bound that has it; a float, a type not solved yet, and a type whose `Eq` a satisfaction declares without `Substitutive` are not (`E069`: "… is not Substitutive").

An item that no use takes is `warning[W061]`; passing a value of the bound to another merging bound is a use. A type passed to the bound must carry the proof (Rule 6.2.h) for each item: a concrete type without it is rejected where it is passed, `error[E108]` (class `11`), whose message names the missing proof and, where a prop states it, its status; a value of a type parameter or of a bound is accepted where its own bound carries the same item, and is `E108` otherwise. At a choice point (§6.5) a candidate without the proof is not viable. A merge item is written in a bound or a `type` alias of capabilities, not in `extends` (`T005`) *(author's choice: the decision states it on the function)*.

```text
error[E108]: Ring is passed where Buffer.size and Sized.size are one member, without a proof that they are equivalent on it; only a proved or assumed prop counts, and prop Ring.Buffer.size==Sized.size is open
  hint: state it in a satisfaction of Ring: `prop size == Sized.size` (or `assume prop`), or let one body delegate to the other
```

**Rule 6.2.h (The equivalence a type states).** A type states that its bodies of two members are equivalent in its satisfactions (owner's decision, item 5), in one of three forms:

1. The short form, the notation of the merge item: `prop size == Sized.size` or `assume prop size == Sized.size` in `Ring satisfies Buffer`, where `size` is the member of the satisfied capability. It means its written-out form, `forall (self: Ring, p1: P1, …) -> Buffer.size(self, p1, …) == Sized.size(self, p1, …)`, a binder for each parameter of the members. Its name is `size==Sized.size` (`Ring.Buffer.size==Sized.size` in the verdict and in `props.lock`). Written elsewhere than in a satisfaction it is `E069`; a member it names that the type does not have is `T001` or `T010`.
2. The prop written out in exactly that shape, under any name, either side first, the first binder of the satisfying type as written (`Self`, or the type at its own parameters), no `suchThat`. Another shape, a hypothesis added or a binder at a narrower type, is an ordinary prop and states no equivalence.
3. A body that delegates, `fn size = Sized.size(self)`, its parameters passed in order, to a member of another identity: proved by reading it, with no prop and no run of the prover.

A prop of forms 1 and 2 has the status and the `props.lock` line of any prop (`spec/properties.md` Rule P7.7): `proved`, `assumed`, open or `failed`. Only `proved` and `assumed` count, as for a refinement (§8.5.1, `spec/properties.md` Rule P7.8.a), and an `assumed` one counts in the verdict line as assumed. To the static prover each call of the prop names the body its qualifier labels on the type, apart from the member itself, and the prover takes as premises the definitions of those bodies that the satisfactions write, where they are in its fragment (`spec/properties.md` Rule P7.2): `fn size = self.n` in both satisfactions proves the prop. Where a member's row is not empty, the prop is refused for it, `E069`: such members merge by delegation only. `Sized.size` in the prop is the satisfaction Rule 8.4 resolves at the prop's site *(author's choice, decided)*; a site that selects another satisfaction by `using` does not inherit an equivalence stated for the default one (named satisfactions and `using` are not built, Rule 8.4).

**When the check runs.** The typer runs before the static prover, in rounds (`spec/effects.md` Rule E3.6.e). It records each type passed to a merging bound and each type with two bodies for one member, with the equivalences each satisfaction states; only the last round's records count. A need that no satisfaction states is reported by the typer; one that a prop states is decided after the prover, from the prop's verdict. No round accepts a merge on a status not yet known, and a unit with an error stops before the backend, so no program is built in which two bodies not shown equivalent are one member.

The members of a capability's tables are its own, then those of each capability its `extends` chain reaches, depth first in the order written, each name once at its first occurrence (`spec/compilation_model.md` Rule CM4.3). A table therefore holds one member of a name that several members of its chain answer to, and a call of another of them through that table is `B005` *(a limit of the backend, not of the rule; a function lowered at a known type calls the type's body and needs no table)*.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 47.

### 6.3 Sugar: `cap Name(params)`

A capability with value parameters is sugar for a function returning a capability:

```fixed
cap Between(min: N is Ord, max: N) of N:
    prop inRange: min <= Self && Self <= max

// is equivalent to

fn between(min: N is Ord, max: N) -> cap of N =
    prop inRange: min <= Self && Self <= max
```

Both forms produce a *cap-generating function* (see `spec/properties.md` for the prop semantics; this document treats `fn -> cap` as a regular function whose return type happens to be a refinement capability).

#### 6.3.0 Use-site bridge: `cap of T` ↔ `RefinementCall` (Rule 6.3.0) — resolves C3

A function `fn f(args) -> cap of T` (or `fn f(args) -> cap extends C`) is a **cap-generating function**. Its declaration site uses the `cap`-prefixed return-type form (per grammar `FnReturnType` and `CapType`). Its **use sites** in `is`-bound position do **not** repeat the `cap` keyword — instead, they call the generator by name as a `RefinementCall`:

```fixed
fn between(min: N is Ord, max: N) -> cap of N =
    prop inRange: min <= Self && Self <= max

// Use site — call the generator by name, no `cap` keyword:
fn validateAge(age: u8 is between(0, 150)) -> u8 = age
//                       ^^^^^^^^^^^^^^^^ RefinementCall (per grammar §10)
```

Per the grammar (`syntax_grammar.ebnf` §10 — `CapBound = CapRef | RefinementCall | PrimitiveType`), a `RefinementCall` is exactly `LOWER_IDENT "(" ArgList? ")"` — the lowercase generator name applied to value-args. The result is a refinement cap that the typer treats as if it were a Marker-classified cap with the generator's prop body as obligation. That body may end in such calls itself, joined with `+`, whose obligations it then has too (`spec/properties.md` Rule P3.4).

**What may stand before `is`** (owner's decision, fourth round of P6). A refinement applies to any type that is already known, not only to a type parameter: a primitive type (`u8 is between(0, 150)`), a declared type (`Bytes is validUtf8()`), an applied type in parentheses (`(List of u8) is nonEmpty()`); grammar `RefinedType`. Where the name before `is` is a type in scope and every bound of the chain is a refinement call, the form refines that type and binds no name, so Rule 4.3.d (`T004`) does not apply to it. Without parentheses an `is` after `of` belongs to the argument: `List of u8 is positive()` refines the element. (Both readings confirmed by the owner.) As built, the parser reads a primitive type before `is` (`u64 is between(0, 150)`, the same tree as `is u64 + between(0, 150)`), `Self` in the signature of a capability's member (`Self is ofSides(width, height)`), and a data type in scope before `is` and refinement calls (`Volume is sized(w, h, d)`), not yet a parenthesised type; of the refinements of an element, those of an `Array` of integers are built (`Array of u8 is ascii()`, `spec/effects.md` Rule E3.6.e.11); where a refinement is established, `spec/effects.md` Rule E3.6.e ("Where a refinement is established", as built). A type parameter, named or not, may have refinement calls among its bounds (`age: N is Numeric + between(0, 150)`, `distance: Distance is between(0, 1000)` where `Distance` is no declared type, `a: is Show + between(0, 9)`): the refinement is of the value of that parameter of the signature, and not of another one of the same type `N`. Item 12 of the same rule says how it is proved.

**Two spellings** (owner's decision, fourth round of P6). A chain that starts with a known type and continues with refinement calls only means the same refinement: `String + minLength(3) + maxLength(32)` is `String is minLength(3) + maxLength(32)`. Both are accepted, in a signature and on the right of a `type` alias (`type Username = String is minLength(3) + maxLength(32)`). The alias names the refined type: it has every member of `String`, a `Username` passes where a `String` is wanted, and a `String` passes where a `Username` is wanted once the props are `proved` or `assumed` (§8.5.1). A chain that mixes a type with a capability (`String + Show`) stays an error: `+` otherwise joins capabilities only. No capability stands in for `String` (`spec/stdlib.md` OQ-S3).

**Higher-order positions.** A generator's *type* is written `cap of T` (grammar `CapType`): `(N, N) -> cap of N` is the type of a parameter that carries a generator. Such a parameter cannot be applied in a bound: Rule 6.3.3 admits a parameter as an argument of a generator, not as the generator, whose props would then be unknown where the signature is read.

Rule 6.3.0 establishes the equivalence:

```fixed
fn f(...) -> cap of T = body      ≡      f as a value of type (...) -> cap of T
```

Both forms type-check identically; the `cap`-prefixed return form is preferred when declaring a generator directly, the higher-order `cap of T` form is required only when a function value (parameter, binding, return) carries a generator's *type*.

#### 6.3.1 Cap identity (Rule 6.3.1) — resolves X7

Two cap-generator applications produce the **same cap** iff:

1. They invoke the same generator (after `type`-alias expansion to the underlying generator), and
2. Their value-args are equal under symbolic comparison (literal equality for literals; equal-binding identity for in-scope bindings, conservatively).

Different generators always produce different caps even if their prop bodies are syntactically identical. Equality is **nominal** at the (generator-name, value-args) tuple, not structural over prop bodies.

```fixed
fn between(lo: N is Ord, hi: N) -> cap of N = prop r: lo <= Self && Self <= hi
fn altBetween(lo: N is Ord, hi: N) -> cap of N = prop r: lo <= Self && Self <= hi
// Even though the bodies match, `between(0, 10)` and `altBetween(0, 10)`
// are *different* caps. A value of one is not assignable to a binding of the other.

type altBetween = between
// `altBetween` is now a type-alias for `between`, so `altBetween(0, 10)` *is*
// `between(0, 10)` (same generator after alias expansion).
```

Type-arg equivalence follows the standard type-equivalence rules (§5).

This nominal rule is decidable, predictable, and forward-compatible: a future relaxation to structural prop equivalence (e.g., via SMT) would only widen the equivalence relation and never break existing assignment compatibility.

#### 6.3.2 Auto-derivation on cap-generator returns (Rule 6.3.2) — resolves L4

Cap-generator returns are **Marker** classification (per §6.4 — no methods, only `prop` obligations). Auto-derivations from §7.4 (Functor, Folding, accessors, etc.) **never apply** to a cap-generator's return cap. Auto-derivation operates on the *base type* the refinement narrows, not on the refinement cap itself.

```fixed
// `is Functor of (i64 + between(0, 10))` — Functor auto-derives over the
// underlying `i64`'s structure (well, `i64` isn't a Functor-bearing type;
// substitute a List-of-i64 here). The `between(0, 10)` refinement adds an
// obligation but does not change which auto-derivations apply.

// `is pairConstraint(0, 100)` where `pairConstraint(lo, hi) -> cap of (X, Y)`
// returns a multi-param refinement — does **not** auto-derive Functor.
// Programs needing Functor over a multi-param refinement must declare a
// named cap with explicit type parameters; Rule 7.4.c then applies normally.
```

Right-bias (Rule 7.4.c) is therefore irrelevant to cap-generator returns: there is no auto-derivation site to apply it to.

#### 6.3.3 Termination of cap-generator value-args (Rule 6.3.3) — resolves L5

Type-checking a signature that mentions `f(arg1, arg2, ...)` (a cap-generator call in `is`-bound position) requires evaluating the value-args at compile time so the resulting prop obligations can be discharged. Termination is guaranteed by restricting what may appear as a value-arg.

**v0 rule (Fixed v0.4.5).** A cap-generator value-arg expression is admissible iff every leaf is one of these forms and every internal node is a closed-form arithmetic operator over them:

| Admissible leaf | Example |
|---|---|
| `LiteralExpr` per the grammar — primitive literals (`0`, `1024`, `"abc"`, `true`, `'c'`, `()`) | `between(0, 100)` |
| `LOWER_IDENT` bound by a `let` whose initializer is itself a v0-admissible expression (transitively) | `let upper = 150` then `between(0, upper)` |
| `LOWER_IDENT` bound by a `let` whose initializer is another v0-admissible binding | `let lo = 0; let upper = 150; between(lo, upper)` |

| Admissible internal node | Example |
|---|---|
| Closed-form arithmetic over admissible operands: `+`, `-`, `*`, `/`, `%` (compile-time constant-foldable; a result that does not fit its type, or a division by zero, is `T025`, §5.7) | `between(0, 2 * upper)` |

Not admitted in v0:
- Function calls (`config.maxAge()`)
- Field access on bindings (`config.max`)
- `match`/`if` expressions
- Capability-method calls

A top-level constant is admitted however its value is computed (Rule 5.13, item 6): `let width: u64 = widest()`, then `below(width)`. So a program that needs one of the forms above gives it a name at the top level.

**A parameter as an argument** (owner's decision of 2026-12-23, `docs/decisions/P9-algebraic-props.md` §4; it revises "Let's start with constants", fourth round of P6). A leaf may also be a parameter of the signature the refinement stands in:

- on a parameter, and on a parameter of its function type, one written **before** it: `fn pick(n: u64, i: u64 is below(n)) -> u64`, `f: (u64 is below(n)) -> f64`. The parameters of a function type may have names, and then one written before it **in the same function type** too: `f: (k: u64 is below(n), i: u64 is below(k)) -> f64`. Such a name hides one of the `fn`, is in scope in the rest of that parameter list and nowhere else, and is no part of the type: `(k: u64) -> u64` is `(u64) -> u64`, a lambda names its parameters as it likes, and a function type written elsewhere (a field, a result) may have names too, which only a reader uses;
- on the result, any parameter: `-> Volume is sized(width, height, depth)`;
- on a parameter of a capability's method, one written before it, or `self`: `fn set(index: I is within(self), value: A) -> Self`;
- on a parameter of a function type that a member of a capability takes, static or not, the same: `Self.fn tabulate(size: I, f: (I is indexBelow(size)) -> A) -> Self`.

The argument stands for the value of that parameter in the call. It is a premise about it in the body, and an obligation with the argument passed for it at the call (`spec/effects.md` Rule E3.6.e, "Where a refinement is established"). Nothing is evaluated, so the termination argument of this rule is unchanged. A refinement with a parameter takes no part in the identity of a type (Rule 6.3.1 compares only refinements that are part of one) nor in the choice of a representation, and is erased. A later parameter is `T001`, since it is not in scope yet; any other value of the run is an error: `T005` where a name is not a parameter (`refinement argument side is not a parameter`). The relaxation earlier versions planned ("any total expression") stays withdrawn as a plan; it would also have to say what `Diverge` and effects mean in such an expression (Rule 7.4.h).

**Arithmetic as an argument** (owner's decision of 2026-12-30). An argument may be `+`, `-`, `*`, `/`, `%` or a negation on integer literals, constants and parameters of the signature: `-> is Image + ofSides(n / 2, n / 2)`, `a: is Line + ofSize(n * 2 + 1)`.

- It is on whole numbers, as in a prop, and performs nothing: `below(n - 1)` admits no value where `n` is 0, and `n + 1` does not overflow. Only the test of a requirement with an `else` computes it, in the type of `n`, so that the function has to declare the effect (`spec/effects.md` Rule E3.6.e.16).
- A parameter in it is of a primitive integer type or an alias of one; any other is `T005`. So is a parameter whose type is a type parameter, `N is Integral` too.
- `/` and `%` divide by a constant. A divisor that is not one is `T005`, and 0 is `T025`.
- Of constants alone it is the literal that it gives: `below(2 * 3)` is `below(6)`.

**As built.** An argument is a literal, signed or not, a top-level constant, a parameter, arithmetic on these, or `self` in a capability's method. A local `let` is not read.

**Aliases with value parameters.** A type alias may take value parameters (`type PortRange(min: u16, max: u16) = u16 + between(min, max)`; grammar `TypeAliasParams`). The alias is expanded where it is used, and the rule above is checked on the expansion: `PortRange(1024, 2048)` is `u16 + between(1024, 2048)` and is legal; `PortRange(lo, 9000)` with `lo` an earlier parameter of the signature is `u16 + between(lo, 9000)` and is as legal as it. Inside the alias's own declaration its parameters stand for the constants of each use. (Owner's decision, fourth round of P6.)

```fixed
// accepted:
fn validateAge(age: u8 is between(0, 150)) -> u8 = age
let upper = 150
fn validateAge2(age: u8 is between(0, upper)) -> u8 = age   // upper is a literal-initialized binding
fn clamp(lo: i64, hi: i64, x: i64) -> i64 is between(lo, hi) = ...   // parameters of the signature

// rejected (a value of the run):
let upper = config.maxAge()
fn validateAge3(age: u8 is between(0, upper)) -> u8 = age   // error: neither constant nor parameter
fn pick(i: u64 is below(n), n: u64) -> u64 = ...   // error: n is written after i
```

#### 6.3.4 Nothing satisfies a refinement (Rule 6.3.4)

*(Owner's decision of 2026-12-30.)* A capability has no arguments of its own. `cap Above(n: u64)` is sugar for a function that generates a refinement (§6.3), so `Above(5)` refines a type, as `u64 is above(5)` does, and is nothing that a type satisfies. A `satisfies` declaration names a capability without such parameters; a value in its `of` clause is another thing (`cap Fix of (n: u64, A)`, `One satisfies Fix of (3, u8)`). Anything else is `error[T010]`, at the name after `satisfies`: a refinement with its arguments, whatever they are (`One satisfies Above(5)`, `u64 satisfies above(5)`), the same without them (`One satisfies Above`), and a primitive or data type.

A capability with value parameters, `cap Row(s: Schema)`, that types satisfy at an index is planned for stage 5 of `docs/decisions/P10-indexed-types.md` *(owner's decision of 2026-12-31)*. Until then this rule holds.

An alias of several capabilities, or of one with its arguments, is a bound (§5.8) and not a capability, so `satisfies` does not take it either *(owner's decision of 2026-12-30)*. The hint names the two ways to write it: one `satisfies` for each capability, or a capability that extends them. An alias of a capability's name alone (`type Map = Indexed`) is that capability, and a type satisfies it.

```fixed
type Both = Ca + Cb
One satisfies Both: …                 // error[T010]

One satisfies Ca: …                   // one for each
One satisfies Cb: …

cap Whole extends Ca + Cb             // or one for all, by a capability
One satisfies Whole: …
```

A condition with a value belongs to a member. Its satisfactions are then checked where their bodies return (`spec/effects.md` Rule E3.6.e):

```fixed
fn above(n: u64) -> cap of u64 =
    prop big: n <= Self

cap Mk:
    fn mk(i: u64) -> u64 is above(5)

One satisfies Mk:
    fn mk(i: u64) -> u64 = if i < 5: 5 else: i      // `= 0` is E107
```

### 6.4 Capability classification

Every cap declaration is assigned exactly one **classification** based on its member shape. The classification drives representation selection (§6.5) and the legal operations on values bounded by the cap.

| Classification | Detection rule | Examples |
|---|---|---|
| **Sum** | At least one `Self.fn ctor(...) -> Self` constructor requirement plus one `fn fold<R>(...)` member | `Optional`, `Result`, `Expr` |
| **Product** | Exactly one `Self.fn ctor(...) -> Self` constructor requirement, plus accessor methods (`fn field -> T`) and no `fold` | `Config` (when expressed as a cap), `Message` |
| **Recursive** | Any `Self.fn` constructor requirement whose parameter list contains `Self` or a bound on the declaring cap itself | `Sequencing` (via `cons(h: Part, t: is Sequencing of Part) -> Self`) |
| **Capability-only** | No `Self.fn` constructor requirements; only instance methods | `Folding`, `Functor`, `Filtering`, `Sized`, `RandomAccess` |
| **Marker** | No methods at all (possibly with `prop` declarations) | Refinement caps `between(lo, hi)` |

A cap may belong to multiple of these categories transitively via `extends` (e.g., `Sequencing` is recursive *and* capability-only via the inherited members of `Folding`). The classification of the **declaring** cap is the union: the compiler treats it as "having sum/product/recursive shape" exactly when its own declared members trigger the rule.

**Note.** Refinement caps generated by `fn name(...) -> cap of T` are always **Marker** caps. They add `prop` obligations but no methods, and impose no representation constraints. A value `N is between(0, 100)` is still represented as `N`.

**Tags are data, not caps.** A pure type-level tag — a state label (`Locked`, `Open`) or a unit tag (`Meters`, `Seconds`) used only as a phantom `of` argument (§5.9) — is a unit `data` type (§7.1), not a memberless cap. Caps declare requirements; a tag provides nothing and satisfies nothing. Marker caps exist for `prop`-only refinements, which carry obligations.

### 6.5 Representation selection

The representation-selection pass decides each **choice point** (Rule 5.1.1, item 2; `spec/compilation_model.md` Rule CM8.1): which concrete representation a bound with no user gets.

Selection is **staged**. A choice point whose values never leave the package is decided when the package is compiled (Rule 5.1.1, item 3). Every other choice point is decided when the application is linked, from the summaries of every package (`spec/compilation_model.md` Rules CM8.3, CM8.4). The linker then binds the choice (Rule CM8.2). A package is compiled once, to code that works for every choice, and nothing is recompiled when a choice changes. The procedure below is the same at both stages; where they differ, the text says so.

**Where a representation is chosen (Rule 6.5.0).** Each choice point is decided once, for every value it covers: all results of one function with an anonymous result type, all values of one data type for a field-local variable, all values built by one abstract constructor call with an anonymous type. Code that knows the choice uses the layout directly. All other code (a baseline version, `spec/compilation_model.md` Rule CM3.1; another package) uses the value through its witness, or through per-type accessors when the layout of a data type depends on the choice (Rule CM3.7). Selection never changes because a function was cloned, and a clone changes the layout of private values only, which no other code can meet (Rule CM3.4). A type parameter is never selected: its user supplies it (Rule 5.1.1, item 1).

#### 6.5.1 Inputs

For each choice point, the pass collects:

- **Bound set.** The bounds declared at the choice point, closed under `extends` (§6.2) and alias distribution (§5.8). The values of a function's anonymous result are opaque to their users (Rule 5.1.2), so no use outside the function can add a bound. Inside a function, a choice point that nothing expects takes what its uses require (owner's decision of 2026-12-21): a list literal that is a choice point of its own (Rule 5.10, case 3), whose bound set is `Sequencing of E` together with those requirements, and an abstract constructor call with no expected type (`let c = Updating.tabulate(n, f)`, `let b = Bytes.empty()`), or one passed straight to a parameter whose type is a type parameter with bounds (`first(Updating.tabulate(n, f))`), whose bound set is its capability's, or its alias's (Rule 5.8.a), together with them. Passing `c` where `is RandomAccess of (u8, u64)` is wanted adds that bound, so a candidate that lacks it is not viable (§6.5.3). The bounds that meet on a choice point agree on their arguments: a capability two of them name has its arguments unified, and so has one they both reach through `extends`, where they can be. With `Updating.tabulate(8, (_i) -> 9)`, that bound makes the literals `u8` and `u64`, because `Updating` and `RandomAccess` are both `DenseIndexed`. A member called on the value that no capability of the bound declares adds the capability in scope that does (`c.u16Le(0)` adds `LittleEndian`), for the elements the bound has (`xs.map(f)` on a `Sequencing of u64` adds `Functor of u64`), not counting one that only restates it. If several unrelated capabilities declare the member, none is added: the call is `T001`, and the hint names them. A member of `Show`, `Eq`, `StrictPartialOrd`, `PartialOrd`, `Ord` or `Clone` adds no bound; it is checked against the type selected, as on any value whose type is not yet known.
- **Usage vector.** Which members of the bound set are called on its values, with what weight. At link, the usage vectors in the summaries are added along the edges "passed on to `g`, parameter `i`" (`spec/compilation_model.md` Rule CM8.3), so usage is whole-program, and no body is read. The weight is the first available of: a production profile, benchmark/test usage (`spec/properties.md` Rule P7.9), and the static weights of the summary.
- **Cost contracts.** The cost props of the capabilities in the bound set, and the claims each candidate makes for its members (`spec/cost.md` §4.4).
- **Measured costs.** Where they exist, the cost of each member per (satisfaction, size class, target), from the profile file of the target or the reference cost table a package ships in its interface (`spec/compilation_model.md` Rule CM8.6). These are measurements, so they enter only decisions among correct alternatives (`spec/properties.md` Rule P7.8).
- **Quantity context and lifetime class**, as the package compile records them (§7.3.b, `spec/quantities.md`; `spec/memory_management.md` §5, §20). The class, not the quantity, decides placement: only `Heap` and `Region` values need representations compatible with reference counting. The pass may demote any class to `Inline`, never promote it; an `Inline` value that is not an immediate is copied out to a cell where code that does not know its type meets it (`spec/memory_management.md` Rule MM3.1).

#### 6.5.2 Candidate pool

The candidates are **satisfactions**, from two sources:

- **Declared satisfactions.** A `T satisfies C` for some C in the bound set, or inherited by one. At package compile, the pool is the satisfactions the package can see. At link, it is the satisfactions of the link unit that count at the choice point (Rule 8.6).
- **Built-in candidates**: the §6.6 pool. Each carries a precondition expressing which bound sets it can satisfy.

**Two satisfactions of the same pair are never ranked.** If the link unit holds several satisfactions of one (type, capability) that count at the choice point, Rule 8.4 picks the one that serves it at the site that created the choice point, by levels 1–4 there. If they do not decide, that data type does not enter the pool: no satisfaction is resolved at link (Rule 8.4.b), and selection never meets two satisfactions of one pair (`spec/compilation_model.md` Rule CM8.4, `spec/cost.md` Rule CT8.1). Only that satisfaction enters the pool for that type. Two satisfactions of one pair differ in results, not in speed, so the score must not choose between them. The pool therefore holds at most one candidate per data type and capability.

Per Rule 6.6, built-in and declared candidates have **equal priority**; the score of Rule 6.5.4 and the disambiguation of Rule 6.5.5 choose.

#### 6.5.3 Viability filter

A candidate is **viable** for the bound set iff every C ∈ bound set is satisfied by:

- (a) a satisfaction of the candidate that Rule 8.4 resolves at the choice point (data types), or
- (b) the candidate's inherent structural properties (built-ins), or
- (c) an auto-derivation rule of §7.4 (`Folding`, `Functor`, accessors, …, for data types), or
- (d) a default body declared on the cap method itself (Rule 6.1 — extension methods).

Refinement caps (Marker class, §6.4) are viable iff their `prop` obligations verify under the candidate's representation. Only `proved` and `assumed` props count. An open prop does not make a candidate viable, whatever the falsifier found (`spec/properties.md` Rule P7.8).

**Cost contracts.** A candidate is not viable if one of its members fails a cost prop of a capability in the bound set (`spec/cost.md`). This is the decisive use of contracts: a capability that promises a constant-time `get` is never satisfied by a candidate whose `get` is linear.

**Refined fields.** A candidate whose variant refines a constructor-requirement parameter (Rule 8.1.a) is viable only if every abstract constructor call of the choice point passes arguments of the refined field types. The package records those argument types in the summary of the choice point, so that the link step can check them without bodies.

If zero candidates are viable, the choice point has no representation: `error[E060]: no representation satisfies <bound set>`, listing each cap and the candidates that came closest. At package compile this is a compile error. At link it is a link error (`spec/compilation_model.md` Rule CM8.4). **This is the only error selection can report**, besides candidates that give different results and that the program does not choose between (`E064`, Rule 6.5.5.a).

#### 6.5.4 Scoring (Rule 6.5.4)

Each viable candidate gets a **score** in `[0, 10]`; higher is better.

**Measured score.** Use the target CPU cycles per call weighted by usage, or the application's cost function at link (`spec/cost.md` Rules CT8.2–CT8.2.b). For minimum cost `b > 0`, score each candidate `10 × b / cost`. When `b = 0`, every zero-cost candidate scores 10 and the others score 0.

**Fallback score.** Use the static fallback for the whole choice point if there is no positive usage, if any viable candidate lacks a required measurement for a used member, or if the objective is unavailable for any candidate. Measured and fallback figures are never mixed within one choice point. The fallback is a weighted linear combination over these dimensions:

- **Allocation cost**: the lower of two scores (`spec/cost.md` §8). One is the placement score of the value's lifetime class (`spec/memory_management.md` §3.1: `Inline` > `Static` > `Frame` / stack `Dest` > `Region` > `Heap`, with packed candidates charged for expected copy-out of escaping subtrees, §16.2). The other is derived from the candidate's bounds on `constructs − releases` for the members of the bound set, each weighted by its usage.
- **Access fit**: derived from the candidate's bounds on `steps` for the members of the bound set, each weighted by its usage (the bound-class table, `spec/cost.md` §8). It measures how far the candidate beats the contracts. A candidate that breaks one is already gone (§6.5.3).
- **Memory footprint**: total bytes including headers, padding, and discriminator tags, per typical instance.
- **Locality**: a property of the candidate's layout. Contiguous layouts score higher. Pointer-chased layouts lose cache lines and amortise across allocator slabs.

**Provisional weights and tie threshold (resolves C4).** The scoring *mechanism* is normative: a measured score where data exists, a fallback weighted sum otherwise, a tie threshold ε, and a Lipschitz bound `K < ε` on the fallback score. The *numeric values* below are **provisional**. They were chosen before any backend or benchmark existed and become normative only once calibrated against measured workloads. Until then every implementation uses them, so that two implementations choose alike:

| Dimension | Weight | Range of raw score |
|---|---|---|
| Allocation cost | 0.30 | 0–10 (derived: `spec/cost.md` §8; lower allocation cost ⇒ higher raw score) |
| Access fit | 0.30 | 0–10 (derived: `spec/cost.md` §8) |
| Memory footprint | 0.15 | 0–10 (smaller is higher) |
| Locality | 0.15 | 0–10 (cache-friendly ⇒ higher) |

Each candidate's raw scores per dimension are normalised to `[0, 10]` and combined as a weighted sum. The PGO dimension of earlier drafts, weight 0.10, is gone: measured data now replaces the fallback score instead of adding to it. The other weights are unchanged, so the maximum fallback total is `9.0`.

**Selection hysteresis.** The tie threshold is `ε = 0.5`. At link, a viable pin takes precedence. Otherwise Rule 6.5.5 retains a viable recorded choice under the same objective and configuration while its current score is within `ε` of the best. This applies to measured and static fallback scores alike. A change of choice appears in the lock file diff (Rule CM8.5).

**Marginal score stability.** Adding one written capability bound, including its inherited members, changes a candidate's static fallback score by at most `K = 0.36` under the current weights, holding all existing scoring inputs fixed (`spec/cost.md` Rule CT8.2). This meets the provisional Lipschitz bound `K ≤ 0.4 < ε`.

Suppose the recorded choice led every other viable candidate by at least `ε`. After adding one bound, suppose both comparisons use static fallback, existing scoring inputs are unchanged, the recorded choice remains viable and no new candidate becomes viable. Each remaining rival can gain at most `2K` relative to the recorded choice. Its lead over that choice is therefore at most `2K − ε = 0.22 < ε` with the current weights. In the absence of an overriding pin, Rule 6.5.5 retains the recorded choice.

Outside these conditions, apply Rule 6.5.5 normally. The marginal bound gives no guarantee of retention.

A revision of the numeric values must keep `K < ε`. A program that depends on a specific representation pins it in the lock file (Rule 6.5.5, rule 1), or constructs the data type directly (§8.5).

#### 6.5.5 Disambiguation (Rule 6.5.5)

Selection never halts on a tie. Among the viable candidates, the first rule that decides is applied:

1. a **pin** written by the user in the lock file, if the pinned candidate is viable;
2. the **choice recorded** in the lock file for the same objective and configuration (Rule CM8.5), while its current score is within ε of the best score;
3. the **highest score**;
4. a data type declared by **the program itself**, the root package of the link unit (at package compile: the package being compiled), before one of a library or of the prelude (owner's decision of 2026-11-25: what the program declares is what it gets, and the canonical type is the default for a program that declares none; that this rule stands after the score and not before it is the *author's choice*);
5. the satisfaction declared in the **capability's own package**, where the capability is the first capability of the bound set in canonical bound order (§6.5.8);
6. **declaration order**, for candidates declared in one package; otherwise the qualified name.

"Canonical satisfaction" means rule 5 and nothing more. Built-in candidates (§6.6) count as declared in the standard library package, in the order of the §6.6 table, before the source declarations of that package.

These rules rank candidates of *different* data types. Two satisfactions of the same (type, capability) never reach them (§6.5.2, Rule 8.4).

Rules 1 and 2 apply at link, where the lock file is. A choice point decided at package compile has no lock file, and rules 3–6 decide it. Such a choice is invisible to the program (Rule 5.1.1, item 3).

The only error is zero viable candidates (§6.5.3), and the one of Rule 6.5.5.a.

Reason: a tie between correct candidates is a question of speed, not of meaning, so stopping the build for it gives the user work without protecting anything. The lock file makes the outcome reproducible and visible instead.

**Rule 6.5.5.a (Candidates that give different results).** The rules above choose among candidates that give the same results, so only speed is at stake. The manifesto requires more where they do not: "If a capability has more than one candidate, with distinct results or effects, the program must disambiguate which candidate is selected" (user's request of 2026-12-30). The effect `Rounding` tells where they do not (owner's decision of 2026-12-31; `spec/effects.md` Rule E3.6.k). A candidate **rounds** in a capability where some member of it

- gives a `Self`, or a type that contains one, by its signature in the capability;
- is declared there `with Rounding`; and
- performs `Rounding` in the body that the candidate has for it (`spec/effects.md` Rule E3.6.e.4 says what a body performs; one whose body is not at hand, in a package without it, is taken to perform what the member declares).

So `Decimal64` rounds in `Decimal` and in `Numeric`, and `BigDecimal` in neither. Where a choice point has several viable candidates and one of them rounds in a capability of its bound set, inherited ones included, the candidates give different results: rules 2 to 6 do not apply, and the program chooses in one of three ways:

1. it builds the values of the choice point from one candidate: a function's body that constructs a data type (Rule 5.1.2), or a constructor call that gives a value of a data type to a field-local choice point (Rule 4.1.a);
2. a pin in the lock file (rule 1), at link;
3. it writes a narrower bound, which only one of the candidates satisfies: `-> is ExactDecimal`, whose one prelude candidate is `BigDecimal` (`spec/stdlib.md` Rule S4.15.f).

Otherwise the choice point is `error[E064]` (class 16, `spec/reports.md` Rule RP5.5), at the first use of the choice point in the program, naming the candidates and these three ways. So is one whose values the program builds from two of its candidates. A program that never meets the choice point (it builds no `Json.Number` and matches none) is not affected.

```fixed
fn total(j: Json) -> String = match j:
    Json.Number(n) => n.show()              // E064 if nothing below builds a number
    _ => "none"

fn price() -> Json with Rounding = Json.Number(Decimal64.fromI64(1999))   // every Json number is a Decimal64
```

A capability of a program is no different:

```fixed
cap Mean:
    Self.fn of2(a: f64, b: f64) -> Self with Rounding
    fn text -> String

data Exact:                        // keeps both numbers
    Exact(a: f64, b: f64)

data Near:                         // keeps (a + b) / 2.0, so its `of2` rounds
    Near(m: f64)

fn mean(a: f64, b: f64) -> is Mean with Rounding = Mean.of2(a, b)     // E064: Exact and Near
```

What a member that gives no `Self` returns is not asked: `show` and `toF64` read a value, and two candidates that hold the same value may be read alike or not without the choice being one of meaning *(author's choice)*. The rule sees rounding only. Candidates that differ in another way, such as two orders of a set, are told apart by the laws of their capability or not at all.

*As built:* the backend slice reports `E064` before it lowers the program, for a constructor call or a pattern of a variant with such a field and for a top-level `fn` whose body leaves such a result to selection; the link step reports it at a choice point of the program with no viable pin. A package's interface says of each satisfaction whether it rounds (`spec/compilation_model.md` Rule CM7.1), so the link reads no body.

#### 6.5.6 Commit

An **early choice** (package compile) is compiled into the package's code: code that knows it uses the layout directly.

A **late choice** (application link) is committed by the link step. The object code of each package refers to the witness operations, table entries and accessors of the choice point as undefined symbols. The linker binds them to the chosen satisfaction (`spec/compilation_model.md` Rules CM8.2, CM3.7), with no hidden parameter, no indirect call and no recompilation. The link step records the choice in the lock file (Rule CM8.5). In a release build the specialiser then builds clones for the chosen types (Rule CM8.7).

Either way, the choice is recorded with its witness: the value witness and the capability tables that code without knowledge of the representation uses (`spec/compilation_model.md` §4). Later passes see the concrete representation where the choice is known to them, and the witness elsewhere.

The arguments of every abstract constructor call bound to the choice point fit the chosen variant's fields. Viability guarantees this (§6.5.3, refined fields), so a commit never reports a type error.

#### 6.5.7 Phase placement

At **package compile**, selection of the choice points that do not escape runs after:

| Runs after | Provides input to selection |
|---|---|
| Namer (§10.1), typer | Symbol table, choice points and their bound sets |
| Capability closure (§6.2), alias distribution (§5.8) | Closed bound sets |
| Static prover (`spec/properties.md`) | Refinement-cap viability |
| QTT quantity inference (§7.3.b) | Quantity context |
| Lowering to polymorphic Core; demand and memory inference | Lifetime classes, escape facts |
| Cost checker (`spec/cost.md`) | Cost contracts met by each satisfaction |

It writes the summaries of the remaining choice points into the interface tier.

At **application link**, selection of the remaining choice points runs on summaries, before the generation of accessors (`spec/compilation_model.md` Rule CM3.7) and of clones (Rule CM8.7).

| Consumes selection output | How |
|---|---|
| Specialisation (`spec/compilation_model.md` §5, Rule CM8.7) | Clones are keyed by the witnesses of the chosen representations; selection is not repeated for a clone |
| Match-to-fold desugaring, Perceus insertion, code generation | Use the representation where the choice is early; use the witness and the symbols bound at link where it is late |

#### 6.5.8 Caching, the lock file and SCC unification

Bound sets are **canonicalised**: sorted, deduplicated, alias-expanded and `extends`-flattened. Selection depends on the choice point's canonical bound set, usage vector, quantity context, lifetime class, candidate pool, written bounds used for fallback, target, measured inputs, objective identity, viable pin and eligible prior choice (Rule CM8.5). Two choice points that agree on all of these get the same result. A choice point is never re-scored when none of them changed. The canonical order of a bound set is also the order of capability tables among a function's hidden parameters (`spec/compilation_model.md` Rule CM4.3).

The lock file records, per choice point of the application, the chosen satisfaction, its score, the objective identity, the scoring mode and any fallback reason. It also holds any pin the user wrote (`spec/compilation_model.md` Rule CM8.5). Continuous integration builds from the lock file and does not re-measure.

Mutually recursive `data` types (§7.5) form a strongly-connected component on the data-dependency graph. Their field-local choice points are selected **once per SCC**, not once per member. All members of a recursive group adopt one representation strategy: a co-recursive group with one shared header layout when its values are `Heap`. A future relaxation may allow per-member representations within an SCC when the inter-member references are in tail position only.

#### 6.5.9 Open questions

- ~~**Cross-function rep flow.**~~ Resolved in v0.4.3. A generic function has no representation of its own (`spec/compilation_model.md` §3, §5).
- ~~**Ties created by a dependency.**~~ Resolved in v0.5.0. A tie no longer halts (Rule 6.5.5). A satisfaction that a dependency adds changes a choice only if it wins by more than ε, and the change shows in the lock file.
- ~~**Heuristic stability.**~~ Resolved: the lock file's hysteresis (Rule 6.5.5, rule 2), and `K < ε` for the fallback score (Rule 6.5.4).
- **Stack-allocated recursive data** (deferred). Recursive `data` declarations whose `of` value-params are concrete and bound the recursion depth could be added as a sixth built-in candidate (stack-flat struct), competing alongside the heap-allocated co-recursive group. Targeted for v0.5+ once the pass is implemented and the win is measured against a representative workload.

### 6.6 Built-in representation candidates (resolves OQ4)

The compiler maintains a set of **built-in representation candidates** — concrete types known to the compiler that satisfy specific capability combinations without any user-written `satisfies` declaration. These are part of the candidate pool during representation selection (§6.5).

The illustrative set for v0.2:

| Built-in representation | Satisfies (when type parameters are filled) |
|---|---|
| Linked list of `T` | `Sequencing of T + Folding of T + Sized of (T, u64) + Empty + Filtering + Functor` |
| Contiguous array of `T` | `Sequencing of T + Folding of T + RandomAccess of (T, u64) + Sized of (T, u64) + Empty + Filtering + Functor` |
| Hash map of `K × V` | `Map of (K, V)` (when `K` satisfies `Hash + Eq`) |
| Auto-tagged-union for a sum cap | The sum cap's full method set (auto-implemented from the cap's `Self.fn` constructor requirements) |
| Auto-flat-struct for a product cap | The product cap's full method set |

**Rule 6.6 (priority).** During representation selection, built-in candidates have **equal priority** to user-`satisfies`-mapped data types. If a user-defined data type can satisfy the same bound set, it competes alongside the built-in candidates. The score of Rule 6.5.4 and the disambiguation of Rule 6.5.5 choose among them. For rule 4 of Rule 6.5.5, a built-in candidate counts as declared in the standard library package.

The full list of built-ins is implementation-defined and may grow with the compiler's capability-recognition library; the table above is normative only for the categories listed.

## 7. Data declarations

### 7.1 Variants and fields

A `data` declaration introduces a closed set of named variants. Two forms (grammar §6):

```fixed
data Direction:                              // unit variants (indented form)
    North
    South
    East
    West

data Color:                                  // mixed variants
    Red
    Green
    Blue
    RGB(red: N is Numeric, green: N, blue: N)

data Config(host: String, port: u16, debug: bool)              // single-ctor sugar (paren form)
```

Fields may have **default values**:

```fixed
data Bounded of (N is Numeric + Ord, lo: N = 16, hi: N = 24):
    Bounded(value: N)
    // ...
```

A variant constructor call passes arguments **positionally**, with trailing arguments using their declared defaults if omitted.

**Rule 7.1.a (A data type with no body is empty).** `data Metres`, with no body, declares a type with no variant and so no value (owner's decision, fourth round of P6). No expression builds one, a `match` on one can never run, and its count is 0 (`spec/reports.md` Rule RP4.1). Its use is as a type argument that tags another type and is never built: `Length of Metres`, a state marker. A type with one value is written with its variant: `data Unit: Unit`. Like `!` it has no value, but it is an ordinary named type: it is not the result of a function that does not return, and it does not unify with every type. Built (parser; a `match` on such a value is written with a wildcard case, since the grammar's `MatchCaseList` needs one case; `fold` is not derived for it).

**Rule 7.1.b (One member on the line).** After the `:` of a `data`, `cap`, `effect` or `satisfies` declaration, the body is either exactly one member on the same line (`data One: Only`, `cap Named: fn name -> String`, `effect Abort: fn abort() -> !`, `Box satisfies Show: fn show = "box"`) or an indented block. Several members on one line are not a form: there is no separator for them (owner's decision, fourth round of P6; grammar `DataBodyItemList` and its siblings). Built, for these four declarations and likewise for the one case of a `match` and the one clause of a `handle` (grammar `MatchCaseList`, `HandlerClauseList`).

### 7.2 Recursive data

A `data` declaration is recursive iff at least one variant has a field whose type mentions the data type itself (transitively). Recursive data gets a lifetime class like any other value; recursion alone does not force heap allocation (see `spec/memory_management.md` §5).

```fixed
data Tree of A:
    Leaf(value: A)
    Branch(left: Tree of A, value: A, right: Tree of A)
    Empty
```

### 7.3 `of` value-params at the type level (resolves N1)

Non-`phantom` `of` parameters with a type annotation (e.g., `lo: N = 16`) are **type-level indices**: different supplied values produce **distinct types**.

```fixed
data Bounded of (N is Numeric + Ord, lo: N = 16, hi: N = 24):
    Bounded(value: N)
    prop inRange: forall (b: Self) -> b.lo <= b.value && b.value <= b.hi

// Two distinct types — values are not assignable across them:
//   Bounded of (i64, 0, 10)
//   Bounded of (i64, 5, 100)
```

**Rule 7.3.a (Defaults at type-application sites).** Missing trailing args at a type-application site take their declared defaults; positional only.

```fixed
Bounded of N                ≡  Bounded of (N, 16, 24)       // both defaults
Bounded of (N, 5)           ≡  Bounded of (N, 5, 24)        // hi default
Bounded of (N, 5, 30)       — exact application
Bounded of (N, , 30)        — INVALID: no positional skip in v0.2
Bounded of (N, hi=30)       — INVALID: no named application in v0.2
```

Omitting an arg with no declared default is a compile error (`T006`).

An argument is a literal, a negative number included, or the name of a value parameter in scope, as in `next: Chain of (A, by)` in the declaration of `Chain of (A, by: u64)`. A default is a literal (`T005` for any other expression). Each is checked against the type of its parameter, with the type arguments put in: `Bounded of (u8, 0, 300)` is `T002`, "300 is not a value of hi, a u8", and so is `Bounded of (N, N)`. Two types with different values are different types; `Bounded of N` and `Bounded of (N, 16, 24)` are one.

**Rule 7.3.b (QTT for of value-params).** `of` value-params are quantity 0 by default — type-level, erased at runtime: no value stores them. Where the value of the parameter is statically known, the compiler materialises it as a compile-time constant at access sites (so `b.lo` in `b.lo <= b.value` becomes the constant for `b`'s type). So `b.lo` may be read wherever the type of `b` has its value: with `b: Bounded of (i64, 0, 10)`, `b.lo` is the literal `0` at the type `i64`, in code and in props, for the checks and effects around it too. Where the type leaves the value open, which is so in the members that `Bounded satisfies …` gives, and at `Bounded of (N, lo, 9)` with `lo` a parameter of the function, `b.lo` is `T005`, "lo is not known here", in code that runs (`spec/compilation_model.md` Rule CM4.4 has what would be needed). A field of the name `lo` is the field. See `spec/quantities.md` for the full rule. Note that the "non-phantom" qualifier present in earlier drafts was redundant — `phantom` only ever applied to type parameters; all `of` value-params are erased uniformly.

**Rule 7.3.c (Constructor calls).** A variant constructor call passes only the variant's **declared fields** positionally. The values of the data type's `of` value-params come from the type at which the variant is being constructed:

```fixed
let x = Bounded.Bounded(5) is Bounded of (i64, 0, 10)
//                 ^value=5, lo=0, hi=10 from the ascribed type (Rule 5.11)
```

That type is the one expected of the call: an ascription, the declared type of a parameter, a result or a field. Where none is expected, or one that is not known to be of the data type, the values are the defaults, as in `Bounded of N`: after `let y = Bounded.Bounded(20)`, `y` is a `Bounded of (i64, 16, 24)`. A parameter without a default stays open until a use of the value fixes it. The invariants of the type are checked at the call with these values (`spec/properties.md` Rule P3.2.a).

### 7.4 Auto-derived capabilities (resolves OQ3)

A `data` declaration automatically satisfies certain capabilities based on its variant shape and field types. Auto-derivation requires no `satisfies` declaration; the compiler synthesises the implementation.

**Rule 7.4.a (Folding).** Every `data` declaration with at least one variant gets an auto-derived `fold<R>` method. The fold takes one callback per variant, in declaration order, with parameter list mirroring the variant's field list. Recursive `Self`-typed fields are pre-folded to `R` before the callback runs.

**Rule 7.4.a.1 (Functor-mediated recursion in `fold`).** A field of type `F of Self` (or transitively `F1 of (F2 of (... of Self))`) where every `Fi` satisfies `Functor` (auto-derived per Rule 7.4.c, or explicit via `satisfies`) is also pre-folded: the callback receives `F of R` (resp. `F1 of (F2 of (... of R))`) — every element in the wrapping `Functor` chain has been folded element-wise to `R`. This generalises catamorphism through composed-Functor-wrapped recursive positions.

```fixed
data Json:
    Null
    Bool(value: bool)
    Number(value: BigDecimal)
    String(value: String)
    Array(elements: List of Json)                          // List satisfies Functor
    Object(fields: List of (Tuple of (String, Json)))      // List ∘ (Tuple of (String, _)) — both Functors

// Auto-derived fold:
//   fn fold<R>(
//       onNull:   () -> R,
//       onBool:   (b: bool) -> R,
//       onNumber: (n: BigDecimal) -> R,
//       onString: (s: String) -> R,
//       onArray:  (elements: List of R) -> R,
//       onObject: (fields:   List of (Tuple of (String, R))) -> R,
//   ) -> R
```

The Functor composition is computed by the typer at fold-derivation time: for each recursive position, walk outward through Functor-satisfying type constructors until either `Self` is reached (apply 7.4.a.1) or a non-Functor wrapper is encountered (the field is left unfolded — the callback receives the original type and recursive descent must be expressed by the user via stdlib helpers or other folds).

```fixed
data Expr:
    Lit(value: f64)
    Add(left: Expr, right: Expr)
    Mul(left: Expr, right: Expr)
    Neg(inner: Expr)

// Auto-derived:
//   fn fold<R>(
//       onLit: f64 -> R,
//       onAdd: (R, R) -> R,
//       onMul: (R, R) -> R,
//       onNeg: R -> R,
//   ) -> R
```

Auto-derived `fold` is the canonical eliminator and the destructuring path for any `is`-bounded view of the data. `match` works directly on `data` values too (per `spec/pattern_matching.md`); `fold` is what the typer emits for capability-bounded views.

**Rule 7.4.b (Unfolding).** A recursive `data` declaration `T` (any variant has at least one field of type `Self`, transitively) gets an auto-derived static member `unfold` (anamorphism), which builds a value of `T` from a seed:

```fixed
fn unfold(seed: S, step: (S, (S) -> Self with E) -> Self with E) -> Self with E
```

`T.unfold(s, step)` is `step(s, build)`, where `build(s2)` is `T.unfold(s2, step)`. That is the whole meaning (owner's decision of 2026-12-27):

```fixed
fn countdown(n: u64) -> List of u64 =
    List.unfold(n, (k, build) -> if k == 0: List.Nil else: List.Cons(k, build(k - 1)))
```

1. The constructors in a step are ordinary constructors, and no variant is special. A branch ends the structure where it does not call `build`.
2. `build` is an ordinary function. A step may call it any number of times, look at what it returns, pass it to another function, or return `build(s2)` alone, which **skips** a level: `if k % 2 == 0: build(k - 1) else: List.Cons(k, build(k - 1))`. `build` is the name in this rule and in diagnostics; the program names the parameter as it likes.
3. A child may be **finished**, a value that `build` did not make: `Tree.Node(build(k - 1), k, Tree.Leaf)`. So may the whole result, which ends the structure in an existing value: `if k == 0: old else: List.Cons(k, build(k - 1))`.
4. The step is any function: a lambda, a named function, or a parameter. A function that unfolds with a step it receives has `Diverge` in the rows of `step` and `build` (Rule 7.4.i):

```fixed
fn hylo(s: S, step: (S, (S) -> Tree of A with Diverge) -> Tree of A with Diverge, leaf: R, node: (R, A, R) -> R) -> R with Diverge =
    Tree.unfold(s, step).fold(node, () -> leaf)
```

5. Effects are performed in the order in which the step performs them: arguments run from left to right, as in any call, and those of `build(s2)` where it stands. *Exception (author's choice):* the arithmetic effects and `Diverge` may be met in another order, since the compiler may run the other fields of a constructor before its children.

The guarantees depend on the form of the step. The form is read at the call, in a lambda (or an `if` between lambdas) whose `build` has no type annotation:

| Step | `Diverge` (Rule 7.4.i) | Native stack for linear data (Rule 7.4.b.3) | Fusion (Rule 7.4.b.1) |
|---|---|---|---|
| Every child of a returned constructor is `build(…)` | none if the seed runs out | bounded | guaranteed |
| The same, and branches that return `build(…)` alone | none if the seed runs out | bounded | guaranteed |
| The same, and branches that return a finished value | none if the seed runs out | bounded | not promised |
| A finished child beside a `build(…)`, a result of `build` that is looked at | none if every seed is in view and runs out | one frame per level | not promised |
| An effect other than the arithmetic ones and `Diverge` in the step, and a call in a field after a `build(…)` | none if every seed is in view and runs out | one frame per level | not promised |
| `build` passed to another function; a step that is not a lambda at the call | `Diverge` | one frame per level | not promised |

A constructor of a branch may hold its children inside another type, as in `Rose.Rose(k, seeds.map(build))` or a list literal of `build(…)`. In the fifth row the call must run after the child is built (item 5), so no loop can build the children last; a step that binds the value with `let` before the constructor is of the first form. The memory report lists each call that has one frame per level, with the reason (`spec/memory_management.md` §19). It is not a warning.

A step with one parameter, and an `unfoldN` with `end` after the step, are `error[T006]`, which shows the form to write. `T.unfold` followed by `fold` is a hylomorphism.

State of the implementation: `typer/Unfolding.scala` chooses the form before the bodies are typed. The first three rows of the table become a step that returns one layer, whose children are seeds, and a derived loop; the others become calls of a prelude function that is this rule as written.

**Rule 7.4.b.1 (Guaranteed fusion).** Recursion between functions is admitted only when structural, on an integer proved to fall, or under `Diverge` (Rule 7.4.h), so a loop in a Fixed program is usually a `fold`, and a counted loop is an `unfold` followed by a `fold`. The compiler therefore **must** remove the intermediate structure, with no allocation for it, when all of these hold:

1. The result of an `unfold`, of a conversion the compiler derives from one, such as `toNat`, or of a call of a function declared in the same package that does not reach itself and whose body is `let`s without effects followed by such an expression (a **builder**, as `fn upto(n) = List.unfold(…)`), or of the prelude's `FoldingSequence.indices(n)` on a `List` (`spec/stdlib.md` Rule S4.14.e), which is a builder in every package, is consumed by exactly one `fold`, either directly or as the argument of a call of a **consumer**: a function declared in the same package that does not reach itself and whose body, after `let`s without effects, consumes that parameter by such a `fold`, or as the argument of another consumer, and uses it nowhere else. A call of a member with an empty effect row, such as `M.zero`, is a `let` without effects here. So the `foldMap` that `Folding` gives a list is a consumer. A lane of a `par` (`spec/quantities.md` Rule Q5.13.e.1) is not: it stays a call of its own. Derived `map`s of a list may stand between the two, at the call, in the consumer, or as the body of a function between them (a **transformer**, `fn doubled(xs) = xs.map(…)`, whose body may itself be a chain of transformers, `fn twice(xs) = doubled(doubled(xs))`). Builders, consumers and transformers may be generic. (The builder clause and the `map`s: owner's decision, 2026-11-23; consumers and transformers, generic ones included: owner's decision, 2026-11-24, item 18.)
2. That result is used once (quantity 1, `spec/quantities.md` §5): nothing else observes it. Exclusive ownership is not required, because the structure is never built.
3. Both calls resolve to auto-derived `fold` / `unfold` / `unfoldN` (Rules 7.4.a, 7.4.b, 7.4.i.1) of a data type that is statically known at the call site, and the step of the `unfold` is of the first or the second form in the table of Rule 7.4.b: each branch returns a constructor whose children are all `build(…)`, or `build(…)` alone. The left fold that the prelude's `Folding` gives a list (`xs.fold(init, (acc, x) -> …)`, `spec/stdlib.md` §4.7) counts as auto-derived here (owner's decision, 2026-11-23), as does the catamorphism of Rule 7.4.a.

4. The producer and every intermediate transformation are **total, have empty observable effect rows, and cannot reach a language panic** before the fold interleaves them with the consumer. This is an internal analysis, independent of public effect rows; no public `Panic` effect is added. Specifically:
   - **Termination.** The traversal of an `unfold` must have its termination established (Rule 7.4.i), an `unfoldN` is bounded by its limit (Rule 7.4.i.1), and a builder or transformer is a non-recursive function (condition 1). An `unfold` whose termination is not established has traversal-induced `Diverge` in its row and is not fused. Unknown callbacks are not assumed total.
   - **Empty observable effect rows.** The step of the `unfold` or `unfoldN`, and the function of every `map` between it and the `fold`, have an empty effect row (owner's decision, 2026-11-23). With an effect there, fusion would change the order in which effects are performed: unfused, every step runs before the fold starts; fused, they alternate. A step or `map` function whose integer arithmetic can overflow or divide by zero performs `Overflow` or `DivideByZero` (`spec/effects.md` §3.6), so it is fused only when its row is empty again: the prover removes the effect (`spec/effects.md` Rule E3.6.e), or the function handles the effect itself (owner's decision, 2026-11-23: `docs/decisions/P6-resolution-round-2026-11-20.md`, "Fusion: three points (2026-11-23)"). An `unfoldN` whose step has an empty row has no `Diverge` of its own and is eligible for fusion, while one whose step has any effect (including `Diverge`) is not fused.
   - **No reachable language panic.** The step and every intermediate transformer, together with every known function or callback they call transitively, must be free of reachable language panics, including `unreachable` (Rule 5.6) and calls to an `impossible` constructor mapping (Rule 8.2). The analysis follows known callbacks and calls, and treats unknown callbacks, indirect table calls and unrecorded functions conservatively as possibly panicking. A panic path may be discharged only when relevant facts in the facts lane actually exclude that path: only `proved` or explicitly `assumed` props (`spec/properties.md` Rule P7.8), relevant to the value and path, may discharge it (`spec/properties.md` Rule P9.2). Unrelated, open or failed props never discharge a panic; assumptions are the programmer's explicit responsibility as in Rule P7.8.a. The fold's own functions may have effects and may panic; only the producer and transformations before the fold are required to be panic-free.

**Across packages** (owner's decision, 2027-01-01). Condition 1 names functions of the same package, so the rule promises nothing for a builder, consumer or transformer of another one: that package may ship no bodies, and the structure is then built, with the same result. The compiler fuses there where it can. *As built:* a release link that compiles the program as one does (`spec/compilation_model.md` Rule CM8.7, which also says what it leaves built). The compile of an importer does with the option `--fuse-imports` (Rule CM7.3.a there), and a `--dev` link of that package then has the loop. Without the option, neither does.

Outside this class the compiler is permitted, but not required, to fuse. A step or a `map` function that reads an array has an empty row where every read in it is proved in range (`spec/stdlib.md` Rule S4.16.e), so it is in the class.

The report's open questions are decided: effects by condition 4; panics by an internal may-panic analysis independent of public effect rows (owner approved issue 08; arithmetic panics remain governed by `Overflow` and `DivideByZero` and are excluded by the empty-row requirement, condition 4); the wording of condition 1 by the owner's decision of 2026-11-24 (`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 18), which adopts the report's proposed wording with consumers and transformers ("Consumers: a fold of a parameter", "Rule 7.4.b.1, condition 1"), generic ones included: condition 1 above. A generic builder, consumer or transformer is fused in its clone for the call's type arguments, where it is monomorphic; that clone is a mandatory specialisation (`spec/compilation_model.md` Rule CM5.5, item 1), so the guarantee holds in every build mode, `--no-specialise` included, at a call whose type arguments are known. In a baseline version, where they mention its own type parameters, the call is not required to fuse; a clone of that version for known types fuses it again *(author's choice: the guarantee holds where the types are known, as for the data type below; inlining a baseline version through its tables is not built)*. Where a fold of a fresh structure is left unfused, the memory report says so and why (`spec/memory_management.md` §19). A step or `map` function with an effect, an arithmetic one included, is not fused (condition 4). A step or `map` function with integer arithmetic has an empty row in two ways: the static prover proves its operations in range, or it handles the effect itself and is total again (`arithmeticOrNone`, `arithmeticOrError`, or, for `+`, `-`, `*` and negation, a `wrapping…` or `saturating…` member in place of the operator; their `/` and `%` still need a divisor proved nonzero or a handler); `docs/baselines/runtime-2026-11-24-arithmetic.md`, "Fusion". The prover's premises include the range of the elements a `map` function receives, where the list's builder is in view (`spec/effects.md` Rule E3.6.d, item 4): `upto(n).map((x) -> x + 1)` fuses, and `upto(n).map((x) -> x * 3)` fuses under a condition that bounds `n`; a `map` over a parameter does not see its elements (`docs/baselines/runtime-2026-11-24-ranges.md`). The compiler's flag `--no-fusion` turns fusion off, against the rule, for measurement.

State of the implementation: `docs/plans/implementation-plan.md`, Phase status, row 4, and Phase 4, "Fold specializer"; Phase 4.2, item 39. The internal may-panic analysis (`backend/Panics.scala`) covers `unfold`, `unfoldN`, builders, chains of transformers, known callbacks and transitive calls; `unreachable` and `impossible` constructor mappings lower to runtime panics (`backend/Lower.scala`), with facts-lane discharge and a panic entry in capability tables (`spec/type_system.md` Rule 8.2). Unknown callbacks and indirect table calls are conservative; a panic site outside those forms is not proven safe. Bounded `unfoldN` steps fuse when their seed invariants (`typer/UnfoldBounds.scala`) discharge the arithmetic they perform; `Fusion.alone` inlines the step of an unfused branching tree `unfold`/`unfoldN`, non-recursive leaf `end` values are elided, and a step with an effect in its row fuses with a fold only when it is tail-only (every step tail is a skipped level, `$skip`, or a non-recursive leaf), so producer and consumer never interleave. After fusion, `DirectEvidence` promotes handler evidence from bracket lookups to direct parameters.

**Rule 7.4.b.2 (Guaranteed specialisation).** When an argument of an auto-derived `fold` (including the prelude `Folding` left fold of a list), `para`, `unfold` or `unfoldN` of a statically known data type is a lambda or a statically known function, the compiler **must** compile the call with that argument inlined or passed explicitly to a specialised direct helper: no callback closure allocation and no indirect call per step at the site. The guarantee holds for each known argument individually, even where another callback argument is unknown; the known code and its captures are propagated through aliases, forwarded parameters, recursive loops, concrete clones and other higher-order sites where the code is statically known, and a statically known top-level function is called directly without a wrapper closure. Propagation also passes through a non-escaping wrapper lambda that captures a known closure, including a wrapper body that does more than call the capture and a captured closure with known captures of its own; the nested code structure is part of the helper and copy keys, and nesting is bounded (a repeated code on the nesting path or the implementation's finite depth bound stops it and passes the nested closure opaquely, keeping the program correct). A closure that escapes or is reached through a data structure is still built where it is used, and its call remains dynamic. The mandatory specialisation ignores the optional general copy controls (`--max-step-inline-size`, `--no-step-copies`) and runs in every build mode, with fusion on or off.

State of the implementation: `docs/plans/implementation-plan.md`, Phase status, row 4, and Phase 4, "Fold specializer"; Phase 4.2, item 37. `backend/Steps.scala` builds copies `g@k:code,…` that take captures explicitly and direct helpers `code@explicit` (named `code@explicit({nested})` when a capture propagates), propagates captures through non-escaping wrapper lambdas up to `Steps.maxCaptureDepth` levels or until a code repeats, inlines named-function wrappers and eliminates a non-escaping closure construction; copies of forwarders that feed a mandatory derived callback are mandatory too.

These two guarantees are **mandatory specialisations** (`spec/compilation_model.md` Rule CM5.5). They are part of code generation, not of profile-guided optimisation: they are not charged to the clone budget and hold in every build mode, including `--no-specialise`. In a baseline version whose data type is a type parameter, the data type is not statically known and neither guarantee applies; in a clone of it for a known type both apply again. The same holds for a call of a generic builder, consumer or transformer in a baseline version whose type arguments mention the version's own type parameters (Rule 7.4.b.1).

**Rule 7.4.b.3 (Native stack of derived members).** The derived `fold` (Rule 7.4.a), `para` (Rule 7.4.g), `unfold` (Rule 7.4.b, with a step of the first three forms in its table) and `map` (Rule 7.4.c) of **linear data** run in bounded native stack, whatever the length of the value. Data is linear when it has a variant without fields and a variant with a field of type `Self`, each variant's field of type `Self` is its last field, and no other field mentions the data type: `List` and `Nat` are linear. The result is the one the recursive definition gives; the method is the implementation's. `unfold` and `map` build the cells in order in a loop. `fold` combines from the last cell (Rule 7.4.a); the form adopted reverses the spine and then folds from the end in a loop. The reversal is in place only where the spine is exclusively owned; a shared spine is reversed into a copy, which is not `fip` (Rule MM18.1), since `fold` only borrows `self` (`spec/compilation_model.md` Rule CM4.6). `para` also runs in a loop where every callback is a lambda that calls the function of its recursive field on every path, uses that function for nothing else, and performs no effect but the arithmetic ones and `Diverge`. It then keeps every original sub-value alive for its callbacks on a stack of frames: one allocation per cell, and no reuse in place. Any other `para` calls itself where the callback calls the function: one native frame per level that is folded. As built, a call of the function in tail position takes none where the call of `para` has a version of its own for its callbacks, and one frame with `--no-specialise`.

The derived `show` runs as a loop over the last field where a variant's last field is of the type itself, also if other fields are of it. It counts the levels and adds their closing parentheses at the end. So a list takes no native stack for its length, and a tree takes a frame only for each level to the left.

The other derived members of other recursive data (trees, rose trees, snoc lists; a mutually recursive group derives none, Rule 7.5.a) take one native frame per level of the value; a level that a step skips takes none. Bounded native stack for them is not specified yet (`spec/memory_management.md` OQ-PR5).

The loop form of `fold` is adopted by the owner (P6, fourth round, decision 3).

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, items 16, 20 and 25.

**Rule 7.4.c (Functor over the rightmost type parameter).** A *named* `data T of (X1, ..., Xn)` declaration is auto-derived as `Functor of Xn` (the **rightmost type parameter** — right-bias convention) iff:

1. `Xn` is non-phantom and is a type parameter (not a value parameter).
2. `Xn` has no bound. `map` may produce any element type, and `Functor`'s signature has no place for a bound on it.
3. Every occurrence of `Xn` in a variant field is **reachable**: it is `Xn` itself, or it lies inside the last argument of a data type that derives `Functor` by this rule, with no other argument of that type mentioning `Xn`. A recursive occurrence of `T` at its own parameters is reachable.

A type that fails condition 2 or 3 derives no `Functor`, and the diagnostic names the field that blocks the derivation. The types excluded by condition 3 are: `Xn` in an argument that is not the last (`Tuple of (Xn, u64)`), `Xn` as the result of a function (`u64 -> Xn`), `Xn` as a function parameter, and a type that refers to itself at other arguments (`M of (B, A)` inside `M of (A, B)`). The user may write `T satisfies Functor:` by hand for any of them. Deriving through a function result, by composing `f` after the field, is planned (`docs/plans/implementation-plan.md`, Phase 4.2). (Owner's decision, fourth round of P6.)

This rule applies to **named** data types only. Anonymous caps produced by cap-generator calls (e.g., `pairConstraint(0, 100)`) are never auto-derived per Rule 6.3.2 — refinement caps add prop obligations, not method surfaces.

The auto-derived `map` is implemented as a `fold` that re-builds each variant with the function applied to fields of type `Xn`, leaving fields of other types untouched. The map's range type substitutes `Xn` with the supplied target type:

```fixed
data Maybe of A:
    Just(value: A)
    Nothing
// Auto-derived:
//   fn map<B>(f: A -> B) -> Maybe of B   (= Self of B)
```

**Rule 7.4.d (Accessors for product-shaped data).** A single-variant `data T(field1: T1, ..., fieldn: Tn)` (or equivalently `data T:` followed by an indented `T(field1: T1, ..., fieldn: Tn)` variant) automatically gets accessor methods:

```fixed
fn field1 -> T1
fn field2 -> T2
...
```

These accessors are auto-implemented and require no `satisfies` declaration.

**Rule 7.4.e (Marker / refinement caps are never auto-derived).** Marker caps (no methods) and refinement caps generated by `fn -> cap` impose `prop` obligations only; they are never auto-derived. Satisfaction is by static verification (see `spec/properties.md`), not by code synthesis.

**Rule 7.4.g (Paramorphism — `para`).** Every recursive `data` declaration (any variant has at least one field of type `Self`, transitively) gets an auto-derived `para<R>` method (paramorphism). The `para` shape mirrors `fold` (Rule 7.4.a): one callback per variant. For each recursive field the callback takes two arguments: the original subtree, then a function without parameters that folds the subtree and gives its result.

```fixed
data Tree of A:
    Leaf(value: A)
    Branch(left: Tree of A, value: A, right: Tree of A)
    Empty

// Auto-derived:
//   fn para<R>(
//       onLeaf:   (value: A) -> R,
//       onBranch: (left: Tree of A, leftResult: () -> R with E,
//                    value: A,
//                    right: Tree of A, rightResult: () -> R with E) -> R with E,
//       onEmpty:  () -> R with E,
//   ) -> R with E

fn has(t: Tree of u64, x: u64) -> bool =      // takes one path of the tree
    t.para((v) -> v == x,
        (_, inLeft, v, _, inRight) -> if x < v: inLeft() else: if x > v: inRight() else: true,
        () -> false)
```

A subtree is folded where the callback calls its function, and not before:

- A subtree whose function is not called is not folded, and the effects of its callbacks are not performed. So `has` above takes as many steps as the tree is deep, and `xs.para((h, _, rest) -> p(h) || rest(), () -> false)` stops at the first element that `p` accepts.
- The effects of a subtree happen at the call. Two calls of one function fold the subtree twice: bind the result with `let` where it is used twice.
- The function is an ordinary value. A callback may pass it on (`par sum(left(), right())` runs both folds at once) or return it.

Where every callback calls its functions on every path, the compiler may fold the subtrees first and pass the results (Rule 7.4.b.3). No program can tell the difference, since it does so only where no callback has an effect that shows the order.

Where every callback is known at the call (Rule 7.4.b.2) and does no more with the functions than call them, no function is built: each call of one is a direct call. Else the call builds a function for each recursive field of each value it folds, which costs several times what a `fold` does. The memory report lists such a call with the reason (`spec/memory_management.md` §19). It is not a warning.

Paramorphism subsumes catamorphism (the original-subtree arguments may simply be ignored) but enables structural decisions that depend on the *original* shape, not just the folded result, and a walk that ends early. Canonical use: peephole optimizers that rewrite based on local subtree shape (`Neg(Neg(x))` → `x`), or BST `insert` where one subtree is rebuilt and the other is preserved verbatim.

Fixed's auto-derived `para` is sound for any total-recursion `data` declaration; it produces no infinite descent because it dispatches on one constructor layer per call and the recursion is driven by the data's structure (just like `fold`).

**Rule 7.4.f (Caps with `Self.fn` constructor requirements require explicit `satisfies`).** A cap declaring any `Self.fn` constructor *requirement* (sum or product classification, §6.4) is **never** auto-derived. An explicit `satisfies` mapping is required to bind data variants to those requirements:

```fixed
data Maybe of A:
    Just(value: A)
    Nothing
// `Functor of A` is auto-derived (Rule 7.4.c).
// `Optional` requires an explicit mapping because it declares Self.fn some / Self.fn none:
Maybe satisfies Optional:
    Just as some
    Nothing as none
```

**Right-bias and ambiguity.** When right-bias does not uniquely determine the active type parameter (e.g., a cap declares no preferred parameter, or the data type has equally-positioned candidates), the compiler halts with the standard ambiguity error and copy-pasteable disambiguation suggestions per `docs/plans/implementation-plan.md` §"Right-bias and ambiguity resolution."

### 7.5 Mutual recursion across data declarations (resolves OQ2)

Two or more `data` declarations may recursively reference each other:

```fixed
data Tree:
    Branch(node: Node)
    Leaf

data Node:
    N(tree: Tree, value: i64)
```

**Rule 7.5.** Mutual recursion across `data` declarations is supported. The Namer pass enters all data symbols with lazy completers; the Typer pass forces them as needed, breaking cycles via fixed-point iteration on the data dependency graph (the same mechanism used for mutual `cap` declarations).

Representation: data types in a strongly-connected component of the data dependency graph are co-allocated. The compiler treats them as a single recursive group; when its values are `Heap`, refcount headers share one layout across the group, and the compiler may emit a unified tag space across the group when this enables better packing. Placement follows the lifetime class of each value. See `spec/memory_management.md` §15.

Self-recursion (a single data type referencing itself) is the trivial 1-element SCC and is handled by the same rule.

**Rule 7.4.h (Recursion between functions).** A named function that can reach itself in the static call graph of named functions is **recursive**: a direct call to itself, a cycle through other functions, or a call from a nested function or a lambda inside it that names it. A call of a capability's member through a bound, on a value whose type is a type parameter or a bound (`x.sz()` with `x: T is Sz`), or of a static member on a type parameter (`T.mk()`), is an edge to the body of that member of each type the calls of the function pass at that position, followed through generic callers: `fn outer(y: U is Sz) = size(y)` passes to `size` what its own callers pass to `outer`. A static member called by the name of its capability that returns `Self` (`Updating.tabulate(n, f)`) is an edge to the body of the data type that the call builds, where the typer knows that type, and outside a default body of the capability (Rule 7.4.j): so `Boxed.tabulate = Boxed.Boxed(Updating.tabulate(n, f))`, over a field that is an array, is not recursive, and `Boxed.tabulate = Updating.tabulate(n, f)` calls itself. A generic function is a function of the graph once for each instantiation the calls give it: a call whose arguments give each of the function's type parameters one closed type (a type parameter that only the function's result names, `fn lift(n: i64) -> T is Numeric`, takes the type the call's context expects there, and the types the calls pass at it are followed so too: `M.fromI64` written as `lift(n)` calls itself through `lift`, and `W.fromI64` of a `data W of (A is Numeric)` written as `W.W(lift(n))` reaches `lift` at `W`'s `A` and does not) (no type parameter, unsolved variable or bound left in it), with the caller's own instantiation carried into its arguments, is an edge to the function at that instantiation, whose calls through a bound reach the one body each type gives; an anonymous bound in a parameter (`a: is Numeric`) is one of those type parameters (Rule 5.1.1, item 1); a nested function is taken so too, at the instantiation of the function it is in (`M.add` declaring `fn h(a: is Numeric)` and calling `h(7 is u8)` is not recursive, `h(self)` is); `bracket` at `Section` and `bracket` at `Para` are two functions, so a helper used at two levels of a program's types (`Section.show = bracket(self.body)`, `Doc.show = bracket(self.first)`, or `A.show = bracket(B.B(1))` with `B.show = bracket(C.C(2))`) is not recursive *(coordinator's decision of 2026-12-08)*. Any other call is an edge to the function for every caller, whose type parameters stand for the types written at all those calls together, each taken once, followed through generic callers: so are a type argument of more than four levels and a function's thirty-third instantiation, where a polymorphic recursion (`deep(Box.Box(x), t)`) ends; that is sound, since the function for every caller has the edges of each type that reaches it *(author's choice for the bounds)*. A `satisfies` body of a generic data type or a parameterised capability is likewise a node per concrete instantiation of its data, capability, and method type parameters that its calls pass (within the same depth and width bounds): `Box.Box(self).sz()` inside `W.sz` enters `Box.sz` at `A = W`, so `a.sz()` reaches `W.sz` (`T027`, `` `Box.sz` and `W.sz` call each other``), and `size(Box.Box(self))` with `Box.sz` calling `size(a)` likewise closes the cycle through `size` at `Box of W`, `Box.sz` at `W`, and `size` at `W` (`T027`), while `Box.Box(K.K(self.n)).sz()` enters `Box.sz` at `A = K` and does not cycle. When a call passes an abstract, growing (deeper than four levels), or over-limit (thirty-third) type argument, the function's type parameter is marked unknown and calls through it conservatively reach every body of the member rather than silently dropping edges. A generic data or capability body's type parameters are followed through the concrete arguments recorded at its calls, its successful instantiations, and every constructor site of the data type, including constructors in nested functions and behind indirect forwarding, within the same depth bound; a generic body entered through an unresolved dispatch (`every`) with no recorded instantiation likewise reaches every body of its member instead of dropping the call, so `hide` nested in `W.sz` or behind 20 forwarding calls still closes `Box.read` and `W.sz`, while unrelated concrete instantiations and two implementations of `compare` reached through strict sub-values stay apart. An uninstantiated generic body does not make an edge to itself through a field of its parameter: the field is a strict sub-value, and its concrete instantiations carry the type argument (so a generic `Pair.compare` comparing `other.a.compare(self.a)` is not a cycle of `Pair.compare`). Where the type at a bound is not known statically (a function used as a value, an argument whose type the typer does not settle, a call inside a capability default body on an abstract parameter, or a type parameter degraded by the depth/width fallback), the call is an edge to every body of the member, each satisfying type's and the default. This is sound for whole-unit closed dispatch: at run time the call runs the body of the type the value has, and either that concrete instantiation is tracked directly or the fallback includes every body it could be. Limits of the finite analysis: inference of a receiver's concrete type through forwarding calls stops after 16 calls, and type arguments deeper than four levels or past a function's thirty-second instantiation are unknown; constructor type arguments come from the static type at the construction site, so an unsolved choice point or abstract bound stays unknown. Each unknown case reaches every body of the member, which is sound but may reject a program whose actual call does not reach the cycle. Calls through a closure value remain no edge. Open edge: a cycle across a package boundary where a generic library function or `satisfies` body is instantiated only in a downstream package is not visible until whole-program or summary-based checking is built. A function that is given itself, through data or an effect, is on no such cycle: Rule 7.4.n. `W satisfies Sz: fn sz = size(self)` with `fn size(x: T is Sz) -> u64 = x.sz()` is `` `size` and `W.sz` call each other``, and so it is through a generic caller of `size`; `V satisfies Sz: fn sz = size(self.w)`, with `w` a `W` whose `sz` reads a field, is not recursive *(owner's decision of 2026-12-04, item 15, second change)*. An arithmetic operator is a call of `Numeric`'s member, `+` of `add`, `-` of `sub`, `*` of `mul`, `/` of `div`, `%` of `rem` and prefix `-` of `negate` (not on an integer literal, `-1`, which is the literal `fromI64(-1)`), on its operands, and an integer literal is a call of `fromI64` at its type, and a comparison of the order's or of `eq` (below): on a value of a bound such a call is an edge as `a.add(b)` is, so `fn sum(a: is Numeric) -> u8 with Overflow = …a + a…`, with `M satisfies Numeric: fn add(other: M) -> M with Overflow = M.M(sum(self))`, is `` `M.add` and `sum` call each other`` *(coordinator's queue, item 26)*. A call on the `Self` of a capability's default body is Rule 7.4.j's. A call through a closure value that the function receives is not an edge of that graph. The prelude and the generated members obey the same rule. A call of a member that a data type derives from its fields (`show`, `==`, `!=` and the order, Rule 7.4) runs that member on each field, as a tuple's `==` and order run it on each element, so it is an edge to the body each field's type gives the member, through fields of fields, unless the type writes a body for it (for the order, for any of `lt`, `le`, `compare`): `T.compare` that compares `W.W(self) < W.W(other)`, with `data W: W(t: T)`, calls itself as `self < other` would. Such a call descends where it would on the constructor's or the tuple's arguments that reach the body: an argument built, by a constructor or a tuple of a type that derives the member, from strict sub-values of one parameter only, through any depth of such wrappers, is a strict sub-value of that parameter (`W.W(t) < W.W(t2)` and `(t, t).show()` on the tails of a list are structural; `(t, self).show()` and `W.W(L.Cons(h, t)).show()` are not) *(coordinator's decision of 2026-12-03)*. A struct literal (`W { a: t }`) expands to its single variant's constructor call (`W.W(t)`) and is read as its constructor; an invalid or untyped expression on which a member is called may run any body of a member of that name (`W { a: self }.show()` in `L.show` is `T027`, and so is a call on a `let` bound to a literal) *(coordinator's queue, item 10; typed and lowered 2027-01-01)*. A default body that a type's `satisfies` block runs, for a member the block does not write, is also that type's body, with `Self` and `self` the type: a cycle between a written body and such a default (`K satisfies C: Self.fn a -> Self = Self.b()` with the default `Self.fn b -> Self = Self.a()`, or `fn a = self.b()` with `fn b -> u8 = self.a()`) is the type's, `T027` (`` `K.a` and `K.b` call each other``); a call in a default itself still reaches the default, so a cycle of defaults alone stays the defaults' (Rule 7.4.j, or `` `C.a` calls itself`` for `fn a -> u8 = Box.B(0).a()`) *(coordinator's queue, item 12)*. A function nested in such a default is the type's too, once for each type that runs the default: `fn b -> u8 =` with `fn g() -> u8 = self.a()` in it, run by `L satisfies C: fn a = self.b()`, is `` `L.a`, `L.b` and `g` call each other``; so is a function nested in a written body, whose `self.b()` reaches the default the type runs *(coordinator's queue, item 18)*. Its instantiation at a type is the type's alone: `fn foo -> u8 =` with `fn h(a: is C) -> u8 = a.foo()` and `h(M.M(0))` is a cycle of `M.foo` and `h`, `T027`, though the default itself never reaches `M`'s body *(coordinator's queue, item 40: before, it was taken for the default's, not reported, and looped)*. Such a default reads its capability's parameters at the arguments the type's satisfaction gives them (Rule 5.3), and is the type's body for a member the type would otherwise derive from its fields: with `cap K of (A is Eq) extends Eq: fn k -> A` and the default `fn eq(other: Self) -> bool = self.k() == other.k()`, `T satisfies K of u8: fn k = self.n` runs `u8`'s `==` and is not recursive, while `T satisfies K of T: fn k = self` is `` `T.eq` calls itself``, and `U satisfies K of V` with `V satisfies K of U` is `` `U.eq` and `V.eq` call each other``. A call in a program capability's default on a value of an abstract parameter reaches every body of the member but that default itself, since each type that runs the default reports that cycle as its own; a cycle of such types' copies alone is the defaults' only where those defaults reach a cycle themselves *(2026-12-21: before, `T satisfies K of u8` was `` `K.eq` and `T.eq` call each other``)*. A recursive function is accepted in two cases and is otherwise an error.

1. **Structural recursion.** Each call of a cycle is read, for a fixed parameter position of each function of the cycle, as **smaller** (it passes, in the callee's position, a **strict sub-value** of the caller's: a variable bound by a pattern of a `match` (or of the parameter's own pattern) on the parameter, or on a strict sub-value of it; a field read of the parameter or of a strict sub-value of it, `self.k` or `self.k.n`, which names a part of the value as such a variable does; or a wrapper of such values as below). The field read that counts is that of a field of a single-variant data type, which returns the value stored in it; no other expression does: a member call, a capability's member that a representation gives (an auto-flat struct's), and a call of any kind return a value that need not be a part *(coordinator's decision of 2026-12-08)*, **equal** (it passes the caller's parameter in that position whole) or **unknown** (anything else). The recursion is structural when there are such positions, one line of parameters, for which no call of the cycle is unknown and every way round the cycle has at least one smaller call, that is, the equal calls alone close no cycle (size-change termination along one line; owner's decision of 2026-12-04, item 15). The declaration of a nested `fn` by its enclosing function runs nothing and is not one of the calls; each call or use of the nested `fn` is. `Tr satisfies Sized: fn left = via(self)` with `fn via(t: Tr) -> u64 = match t: Tr.Leaf => 7; Tr.Node(l, r) => l.left()` is structural: `left` passes `self` whole, `via` passes `l`, smaller; so is the same with `via` nested in `left`; `fn f(xs: L) = g(xs)` with `g` calling `f(xs)` is not, since no call around it is smaller. Such a function is total, and its row is unchanged. This is how a user writes a fold that the derivation does not provide: a traversal of a type that refers to itself at other arguments (`M of (B, A)` inside `M of (A, B)`), or through a position that the derived `fold` passes unfolded (Rule 7.4.a.1). The recursive call may be at other type arguments than the caller's.

   **Parts given to a callback** *(2026-12-27)*. Where a member of the prelude's `Folding`, `Functor` or `Filtering` is called on a parameter, or on a strict sub-value of one, whose type is a data type of the prelude (`List`, `Maybe`), and an argument is a lambda written there, the lambda's parameter for the part is a strict sub-value too: it is an element of that value. So `Rose.Rose(v, ks) => ks.fold(1, (n, k) -> n + size(k))` in `size` is structural. A member that a program's type satisfies is not read so: use the derived `fold` there.

   **Measures** *(owner's decisions of 2026-12-26)*. More generally, a cycle is accepted where its calls end by **measures**. A line of parameters, as above, is one: it does not rise at a call that is equal, and falls at one that is smaller. The other measures are integers: the weight of a value, below, an integer made of the parameters, or the negative of one, so that an integer that rises counts as one that falls. Such a measure gives each function of the cycle an integer: `m_f` for `f`. For a call of `g` by `f`, let `m_g'` be `m_g` with the arguments of the call in place of the parameters of `g`. The compiler shows of each call one of two things, or nothing:

   - the measure **does not rise**: `m_g' <= m_f`;
   - it **falls**: `m_g' < m_f`.

   A measure that rises at no call of the cycle, and falls at one or more, *removes* the calls at which it falls. The calls left may still make cycles; each is read in the same way, with measures of its own. The recursion ends if at last no cycle is left. *Why this is sound:* suppose that calls go on without end. From some call on, each of them is one that is made again and again, and those are the calls of one cycle. A measure that rises at none of these cannot fall for ever: a value has no endless chain of parts, a weight is 0 or more, and an integer made of the parameters has finitely many values, since each of its parts is of an integer type. So a removed call is not among them, and the calls left make no cycle. A measure is an integer, not a value of a machine type, so none of its own operations wraps. What a call passes is a value of a machine type: an operation that does not fit aborts there, and the call is not made *(owner's decision of 2026-12-31)*; its effect, `Overflow`, is in the row unless the prover shows that it always fits. That end may be far: `spin(n + 1)` on a `u64` makes up to 2^64 calls. What is known of a weight the compiler computes itself, by the rules below. Of the other integers the static prover shows it, as a range goal at the first argument of the call (`spec/effects.md` Rule E3.6.d, item 2): its premises are the conditions of the enclosing branches, the refinements in scope, the ranges of the operations evaluated before the call, and the props in scope, the laws of `Integral` among them. It is recorded in `props.lock` as every range goal is, and is asked only where neither a line of parameters nor a weight serves.

   - **One function that counts down.** `if b == 0: a else: gcd(b, a % b)` on `u64` has the measure `b`, by the law of the remainder, and `if p < i: root(parent, p) else: i` has `i`, by its condition. `fn f(n: i64) -> i64 with Overflow = if n == 0: 0 else: f(n - 1)` has `n` too: from below 0 it goes on to the least `i64`, where the subtraction performs `Overflow`, which aborts.
   - **One function that counts up.** `fn upTo(i: u64, n: u64) -> u64 with Overflow = if i >= n: i else: upTo(i + 1, n)` has the measure `i`, upwards. The test shows that `i + 1` fits; without it `Overflow` is performed at the end, and stays in the row.
   - **A next value that a test compares** *(owner's request of 2026-12-29, for `unfold`)*. In `let p = next(i); if p > i: walk(p) else: i` nothing is known of `p` but that it is greater than `i`, which is enough. The comparison and the call must name one `let`, since a name bound again may have another value.
   - **Several counters.** In `if y >= h: 0 else if x >= w: scan(0, y + 1, w, h) else: scan(x + 1, y, w, h)` the integer `y` rises at the first call, which it removes, and stays at the second; `x` rises there. So it is for any number of counters, and for `ack(m - 1, ack(m, n - 1))`. Of `f(x + 1, 0)` and `f(0, y + 1)` in one function each sets the other's counter back: every measure rises at one of them, and the function is `T027`.
   - **Several parts, and parts with counters.** To merge two sorted lists, a function calls `merge(t, ys)` with the tail of `xs`, or `merge(xs, u)` with that of `ys`: the line of the first list falls at one and stays at the other, where that of the second falls. A function that counts for each element of a list, `f(xs, i + 1)` and `f(t, 0)`, ends too. Of `f([1, 2], i + 1)` and `f(t, 0)` each sets the other back, which is `T027`.
   - **Several functions.** `even(i)` tests `i > 9` and calls `odd(i + 1)`, and `odd(i)` calls `even(i + 1)`: the `i` of both rises at each call. One falling call is not enough: where `p(n)` calls `q(n - 1)` and `q(n)` calls `p(n + 1)`, every measure that falls at one call rises at the other.
   - **Values within a parameter** *(owner's decision of 2026-12-31)*. What is said here of a parameter holds of each value that it always has in it: an element of a tuple, a field of a data type of one variant, and such a part of a part. So `go(St.St(s.k - 1, s.v))` under `s.k > 0` counts down by `s.k`, and one tuple may hold every counter of a loop. A field of one variant among several is read only at a call where a pattern has found that variant.
   - **The measures tried** are, in this order: each line of parameters; the weight of each value of a data type; and, each downwards and upwards, every integer, the sides `a` and `b` of each comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`) among the conditions known at a call of the cycle, and `a - b`. By the last a range ends that one call makes smaller at either end: `if i < n: f(if low: i + 1 else: i, if low: n else: n - 1, low) else: i`. Each is a measure of the function it is read in. Another function of the cycle has for its measure what it passes for it in its first call of a function that has one; where that is not made as a side is, next, it has the first parameter named there (`n`, where it passes `n / 2`), or else the measure is not tried.
   - **A side** is made of integer literals, `+`, `-` and `*` over
     - a parameter or a value within one, where a `let` stands for what it is bound to, and a name that a pattern binds for the part it names;
     - `size()`, `width()` or `height()` of one. At a call it is that of the argument, whatever expression this is, by the same laws and results as in any goal: `fill(a.set(i, v), i + 1)` up to `a.size()` is accepted, since `set` keeps the size.

     Anything else counts as 0: a measure needs no bound, so it does not matter what `count(xs)` or `Src.next()` is in `if i < count(xs)`, or whether it is the same at each call.
   - **The weight of a value** *(owner's decision of 2026-12-31)*. A call may pass a value that is no part of a parameter and still smaller: `sorted(t.filter((x) -> x < h))`, `go(rest(t))`, `go(t.map(f))`. Each value of a data type has a weight, which is what its constructors weigh together. A field *counts* if it can hold a value of a data type; an integer, a text, an array and a function have no weight. A constructor with no field that counts weighs 0. Another weighs as many as it has fields of the type itself, and at least 1. So a list weighs its length, and a tree with two branches at each node twice its nodes. There are two such measures: in one, a field of a type parameter does not count, in the other it does, and a list of trees weighs its length and what its trees weigh. It is a number of the compiler's own, with no limit, where `xs.size()` is a `u64`.

     The compiler finds a bound from above for the weight of an argument, over the weights of the names in scope:
     - a name bound by a pattern: the value taken apart weighs its constructor and its parts;
     - a constructor, a tuple or a list written out: its own weight and that of its fields;
     - an `if`, a `match` or a block: the largest of its branches, each with what its patterns show;
     - the derived `map`, and that of a list: what the receiver weighs. In the second measure, only where the new elements have no weight;
     - `xs.fold(init, step)` on a list and `foldRight`: `init` and the receiver, where the step adds at most one constructor, and in the second measure its element, to what it is given. The derived `fold`: the receiver, and what the steps give more for a variant without folded fields, where no step gives more than its variant weighs;
     - a call of a function whose body is known, the prelude's `filter` and `tail` among them: what its body gives. For a function that calls itself, that its result weighs no more than its first parameter, or another one, or all together, is supposed of its own calls, and shown of its body by induction on the calls.

     Of any other expression no weight is known. So a quicksort, a list of trees still to visit (`go(List.Cons(l, List.Cons(r, rest)))` for the tree `Node(l, r)`), and a recursion that makes one element of two are accepted.
   - **A generic function is judged at the types it is called with** *(owner's decision of 2026-12-31)*. In `rec fn up(i: N is Integral + Ord, n: N) -> N with Overflow + Rounding = if i < n: up(i + 1, n) else: i` the bound gives laws and no range, so it shows no end. Each instantiation is a function of the graph (above), and there `N` is a type whose values are known: at `u8`, `up` is what it would be with `u8` written out. An error names the type: `` where `N` is `i64` ``. A function that no code calls is judged with `u64` for each such parameter *(author's choice)*. A generic `pub fn`, which another package may call at any type, has only the lines and the weights, and is `T027` where it counts: a type of the package may satisfy `Integral` and have no last value.
   - **Not shown**, so `T027`: `up(i + s, n, s)` where nothing says that `s` is not 0; `up(i.wrappingAdd(1), n)` where nothing says that `i + 1` fits (under `i < n` it does); two values that change places while one falls, `go(St.St(s.v, s.k - 1))`; a list that a step chooses to start again, `t.fold(t, (acc, x) -> if x > h: acc else: List.Nil)`; and one child taken out of a node that is put back behind it, which leaves the weight of the list as it was.

2. **`Diverge`.** A function whose row has the effect `Diverge` may recurse without restriction: `fn spin(n: u64) -> ! with Diverge = spin(n)`. `Diverge` says that the function may not return. It has no operations and no handler removes it; it propagates to every caller, `main` included. A function with `Diverge` in its row is not total: its props are not proved by enumeration over it, it is never a fork site, and a cost bound on it is a bound per step, not on the call.

A recursive function that is neither is `error[T027]: <f> calls itself` (or `<f> and <g> call each other`, naming the cycle). The diagnostic must show the ways out, the one that fits the shape of the recursion first:

- `fold` (Rule 7.4.a), when every recursive call is on a field of the matched parameter and only its result is used;
- `para` (Rule 7.4.g), when the body also uses that field itself;
- `unfold`, when the function builds a structure from a seed;
- matching on the parameter, when the call would be structural if the argument were bound by a pattern;
- `with Diverge`, when the recursion is not on a sub-value at all. Where a call passes an integer, the diagnostic first says that the prover does not show that it always falls, or always rises, and suggests an `if` that tests it.

```fixed
rec fn total(xs: L) -> u64 with Overflow =      // accepted: structural on xs
    match xs:
        L.C(h, t) => h + total(t)
        L.E => 0
fn total(xs: L) -> u64 with Overflow =      // the same with fold; runs in bounded stack (Rule 7.4.b.3)
    xs.fold((h, rest) -> h + rest, () -> 0)

rec fn size(m: M of (A, B)) -> u64 with Overflow = // accepted: structural, at other type arguments
    match m:
        M.Leaf(a, b) => 1
        M.Flip(r) => 1 + size(r)

rec fn deep(p: T is Show, n: u64) -> String =   // accepted: `n` falls, and `n - 1` fits, since `n` is not 0
    if n == 0: p.show() else: deep(Pair.Pair(p, p), n - 1)
rec fn upTo(i: u64, n: u64) -> u64 with Overflow =   // accepted: `i` rises
    if i >= n: i else: upTo(i + 1, n)
rec fn meet(i: u64, n: u64) -> u64 with Overflow =   // accepted: from above `n` it ends by `Overflow`
    if i == n: i else: meet(i + 1, n)
rec fn climb(i: u64, n: u64, s: u64) -> u64 with Overflow =   // ERROR T027: `s` may be 0
    if i >= n: i else: climb(i + s, n, s)
rec fn climb(i: u64, n: u64, s: u64) -> u64 with Diverge + Overflow = …   // accepted
rec fn deep(p: T is Show, n: Nat) -> String =   // accepted: structural on n
    match n:
        Nat.Zero => p.show()
        Nat.Succ(k) => deep(Pair.Pair(p, p), k)
```

*(Confirmed by the owner; the measure of case 1 replaces, by the owner's decision of 2026-12-04, item 15, the rule that every call on the cycle passes a strict sub-value.)* A cycle through several functions is structural only when, along one line of positions, every way round it has a smaller call and no call is unknown; otherwise it needs the measures of case 1 or `Diverge`. Sizes that move from one position to another around the cycle (`p(a, b)` calling `q(b, t)` and `q(a, b)` calling `p(t, b)`) are not one line, and stay `T027`. A recursive function takes one native frame per level, except for a call of itself in tail position, which is a jump (`spec/memory_management.md` Rule PR7.3.a); the derived members of linear data do not (Rule 7.4.b.3), so `fold` remains the form to prefer for long lists. A function of type `-> !` that recurses needs `Diverge` like any other.

**Rule 7.4.h.1 (Implicit cleanup dependencies).** Include compiler-generated cleanup in the call graph of Rule 7.4.h. A scope that may discharge a mandatory obligation has an edge to its cleanup. Structural cleanup reaches the cleanups of stored components after type substitution. A type argument that occurs in no stored component creates no cleanup edge of its own. A release whose escaping failure may be suppressed has an edge to the cleanup of that failure's payload (Rules E3.3.a and Q7.6.b). Follow these dependencies transitively, including through helpers, inherited satisfactions, instantiated generic arguments and imported contracts. A failure handled entirely inside the release contributes no escaping payload edge.

Use the same termination criterion as for explicit calls. Traversing a strict stored subvalue can establish descent. Constructing a fresh resource, removing an entry from a queue that may grow, or moving an owner into a failure establishes no decrease by itself. For example, a release of `H` that can fail with a newly constructed `H` can start an unbounded chain even when no source call names `release`. Check mutual cycles the same way. An acyclic chain adds no `Diverge` merely because cleanup can fail.

When termination of a reachable cycle cannot be established, require `Diverge` under Rule 7.4.h (`T027` for undeclared recursion). A release declares it in the effect row of its `Resource` satisfaction. Propagate this effect through cleanup requirements and check callers under Rule E5.2. Unknown dispatch must retain possible cleanup edges. A compiler analysis limit cannot establish termination. The check applies before specialization, including when no handler inspects suppressed failures.

**Rule 7.4.h.2 (`rec fn`).** A function that calls itself, alone or through other functions, is written `rec fn`: a top-level or a nested function, a member of a `satisfies` block, a default body of a capability (`rec Self.fn` for a static member). Without the mark it is `error[T035]`, one for each function of the cycle. A `rec fn` that nothing leads back to is `warning[W118]`.

Each cycle of `rec fn`s is `warning[W117]`, at its first function: recursion is discouraged in Fixed, and a future version may not allow recursive calls at all. The hint shows how to write the function with `fold`, `para` or `unfold`. The warning is given whether the recursion is structural, counts, or is under `Diverge`.

```fixed
rec fn total(xs: L) -> u64 with Overflow =     // WARNING W117: write it with `fold`
    match xs:
        L.C(h, t) => h + total(t)
        L.E => 0
fn total(xs: L) -> u64 with Overflow = xs.fold((h, rest) -> h + rest, () -> 0)
```

What counts is a call that the program writes and that says what it calls. Not counted, so without a mark and a warning:

- the functions of the prelude, and a member that the compiler makes (Rules 7.4.l and 7.4.m);
- a call through a bound, `a.same(b)` with `a: F is Same`: the type of a caller gives its body. A member made of the fields of each type (Rule 7.4.k) needs no mark, and its recursion is that of the data;
- a default body that a type inherits. The member that the type writes is marked, where the default calls it and it calls the default;
- a cleanup that the compiler adds (Rule 7.4.h.1).

Rule 7.4.h still says which recursion is accepted. A function that it refuses is `T027` or `T028` alone.

**Rule 7.4.i (Termination of `unfold`).** A derived `unfold` produces a finite value only if every chain of `build` calls ends. An `unfold` whose termination is established adds no traversal-induced `Diverge` to its row; any effects performed by `step` itself (including `Diverge`) still pass through per `spec/effects.md` Rule E5.5.a. An `unfold` whose termination is not established performs `Diverge` (in addition to `step`'s own effects), like a recursive function under Rule 7.4.h; the rows of `step` and of `build` then include it too, since a call of `build` may not end. The check reads the **recursive seeds**: the arguments of the calls of `build` in the step, wherever they stand. Where `build` is passed to another function, or the step is not a lambda at the call, they are not in view, and termination is not established. Termination is established by a shape the static check proves or by a prop about the step that is `proved` or `assumed` (a facts-lane decision, `spec/properties.md` Rule P7.8.a); an open or failed prop does not remove the effect. State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 24.

The program states no measure (owner's decision, fourth round of P6). **The check is that of Rule 7.4.h, case 1** *(owner's decision of 2026-12-31)*: the step is read as a function of the seed that calls itself with each recursive seed, and termination is established, with the status `proved`, where the measures of that rule show that those calls end: `(i, build) -> if i >= hi: Nil else: Cons(i, build(i + 1))` counts up to `hi`.

So are `(k, build) -> if k < 2: Zero else: Succ(build(k - 1))`, Euclid's algorithm, `(pair, build) -> let (x, y) = pair; if y == 0: Nil else: Cons(y, build((y, x % y)))`, a next seed that a test compares, `(i, build) -> let p = parent.at(i); if p < i: Up(build(p)) else: First(i)`, and a step that matches the seed `xs` and returns `Cons(f(h), build(t))` for `Cons(h, t)`.

What Rule 7.4.h lists as not shown is not shown here. A counter of a type parameter's type in the `unfold` of a generic function is one of these, since the row of that function is one for all its calls *(author's choice)*. Such an `unfold` leaves traversal-induced `Diverge` in the row; the program declares it, uses `unfoldN` below, or assumes a prop (`assume prop`, `spec/properties.md`). A way to state a measure in the program is open (OQ-T4).

**Rule 7.4.i.1 (`unfoldN`).** Beside `unfold`, a recursive data type gets the derived member

```fixed
fn unfoldN(limit: u64, seed: S, end: Self, step: (S, (S) -> Self with E) -> Self with E) -> Self with E
```

It builds as `unfold` does, down to depth `limit`: `build` gives `end` at depth `limit`, without invoking `step`. A level that the step skips counts (in particular, at `limit == 0`, `step` is not called and `end` is returned directly). The traversal is bounded whatever seeds the step gives to `build`, so `unfoldN` adds no traversal-induced `Diverge` and needs no termination proof. However, bounding the number of calls to `step` does not bound the work inside `step`: every effect performed by `step` — including `Diverge` if `step` itself may diverge — still propagates per `spec/effects.md` Rule E5.5.a. `List.unfoldN(n, 0, Nil, (i, build) -> Cons(i, build(i + 1)))` is the list of the first `n` numbers. Fusion with a `fold` (Rule 7.4.b.1) applies to it as to `unfold`, subject to the same empty-row and panic-free requirements on `step` and any `map` transformations, with termination guaranteed by the limit. (Owner's decision, fourth round of P6. *Author's choices: the parameter `end`, and that `limit` bounds depth, not the number of steps.* `end` stands before the step by the owner's decision of 2026-12-27.) State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 24.

A default body of a capability that calls its own member through the table (`cap Sz: fn sz() -> u64 = self.sz()`) is Rule 7.4.j. What no cycle of named functions shows, a function that is given itself through data or an effect, is Rule 7.4.n. (Owner's decisions, fourth round of P6: first "enforce", then structural recursion and `Diverge` admitted.) State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 24.

**Rule 7.4.j (No recursion inside a capability).** Within a `cap` declaration, a default body may not reach itself through calls to members of the capability on `self` or on another value of type `Self`: directly, or through other default bodies of the capability or of the capabilities it extends, or through a nested function or a lambda inside them. Such calls are a member call on `self` or on a value of type `Self`; a comparison operator on such a value that calls the capability's own `eq` or `compare`; a static member called by the capability's name or by `Self` (`C.m(…)`, `Self.m(…)`, taken as a call on `Self` whatever its expected type); a member inherited through `extends`; the same member called through a derived member of a type around a value of type `Self` (`W.W(self) < W.W(other)`, Rule 7.4.h); and, in a capability that is extended, a call of a member that the extending capability restates with a default body (`cap Base: fn c() = self.a()` with `cap Sz extends Base: fn a() = self.c()`). This is `error[T028]: <C.m> calls itself through `self`` (or `<C.a> and <C.b> call each other through `self``), at the first such call of the cycle, in every case: neither a structural argument (Rule 7.4.h, case 1) nor `Diverge` in the row (case 2) admits it. A default body may still call members of `Self` that have no default body, and members whose default bodies do not lead back. The diagnostic must name the ways out:

- leave the member without a default body, so that each satisfaction gives one;
- write the default with members that do not call back;
- write it with `fold` or `para` of the data the capability exposes.

```fixed
cap Sz:
    fn sz() -> u64 = self.sz()                        // ERROR T028, also `with Diverge`
cap Sz:
    fn sz() -> u64                                    // accepted: no default body
    fn twice() -> u64 with Overflow = self.sz() + self.sz()   // accepted: `sz` has no default
cap Two:
    fn a() -> u64 = self.b()                          // ERROR T028: `Two.a` and `Two.b` call each other
    fn b() -> u64 = self.a()
```

The check reads the capability's declarations alone. A cycle among its default bodies is an error even if a satisfaction gives a body for one of the members on it and so breaks the cycle for that type *(confirmed by the owner; a later version may instead check each satisfaction, which would admit a pair of default bodies defined by each other with the rule "define either one", OQ-T6)*. A call on `Self` in a capability that others extend reaches every default body by which an extending capability restates the member; restatements by two capabilities that extend one base and not each other are read together, so a cycle that only a type satisfying both would run is an error too *(author's choice, owner to confirm; a check per extends chain would admit it)*. Calls through a value of another type bounded by the capability (`x: T is Sz`, `x: is Sz`) go through another table and are not on the graph (Rule 7.4.h).

The bodies of a `satisfies` block are ordinary functions under Rule 7.4.h *(confirmed by the owner)*: structural recursion on the data is how a user writes a fold for it, and a body whose receiver's type is known is an edge to the body it reaches, so a call of the same member on `self` unchanged is not structural and is `T027`. Not seen: a cycle that passes through a `satisfies` body and back into a default body (a default calls a member that the satisfaction gives a body, and that body calls the default). A cycle through a function that takes the value at a bound (`fn g(x: T is Sz) = x.sz()`) is seen under Rule 7.4.h. State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 24.

**Rule 7.5.a (Auto-derivation does not apply across non-singleton SCCs) — resolves L7.** Auto-derivations from §7.4 (`fold`/Rule 7.4.a, `unfold`/Rule 7.4.b, `Functor`/Rule 7.4.c, accessors/Rule 7.4.d, `para`/Rule 7.4.g) **are disabled** for `data` declarations whose dependency graph forms an SCC of size ≥ 2. Each member of such an SCC requires explicit `satisfies` declarations for any capabilities it must satisfy.

Rationale: auto-derivation operates on a single declaration's variants and fields; mutually recursive types require interleaved fold/para callbacks (Tree's fold needs Node's fold, and vice versa). Specifying that interleaving as a generated mutual-fold combinator is non-trivial and not justified by current example code; refusing auto-derivation for v0.4.5 keeps the spec simple. Singleton SCCs (a single self-recursive data type) continue to receive auto-derivations under §7.4 — including paramorphism (Rule 7.4.g) for self-recursive types like `Tree` or `Expr` in `examples/07_recursive_data.fixed`.

```fixed
data Tree:
    Branch(node: Node)
    Leaf

data Node:
    N(tree: Tree, value: i64)

// Tree and Node form a 2-element SCC. Rule 7.5.a disables auto-derived `fold`
// on both. To consume them, the user writes explicit satisfaction:
//
//   Tree satisfies Folding:
//       fn fold<R>(onBranch: ..., onLeaf: ...) -> R = ...
//   Node satisfies Folding: ...
```

**OQ-T1** (deferred, listed in §11): a *mutual-fold convenience* — generated `(Tree, Node).fold(...)` combinators emitted automatically for SCCs — is a backwards-compatible extension on top of Rule 7.5.a. Revisit if mutually-recursive data types become common in real programs and explicit `satisfies` proves to be friction.

**Rule 7.4.k (Derivations: `foldFields` and `foldFieldsWith`).** A capability says how a member is made of the fields of any data type: with a default body that takes `self` apart by one of two members.

```fixed
cap Same:
    fn same(other: Self) -> bool =
        fn field(a: F is Same, b: F, rest: () -> bool) -> bool = if a.same(b): rest() else: false
        self.foldFieldsWith(other, field, () -> true, (_, _) -> false)

data P:
    P(x: u64, y: u64)
P satisfies Same                    // P asks for the derivation
```

1. **`self.foldFields(field, end, variant)`** takes one value apart. For a value of variant `V(x: A, y: B)` it is `variant("V", 2, () -> field(0, "x", x, () -> field(1, "y", y, () -> end())))`: the name of the variant, the number of its fields, and a function that folds them.
2. **`self.foldFieldsWith(other, field, end, differ)`** takes two values of one type apart. For two values of one variant it is `field(x1, x2, () -> field(y1, y2, () -> end()))`, and for two variants `differ(i, j)`, with their positions in the declaration.
3. **What is left is called by the step.** The last argument of `field` is the fold of the fields after this one. A step that does not call it ends the fold. A recursive field is a field like the others: the step may call the member on it, which is structural recursion (Rule 7.4.h, case 1).
4. **A type asks for it.** The body belongs to each data type of the program that has a satisfaction of the capability, or of one that extends it, and does not write the member itself. A type without a satisfaction does not have the member. `==`, `compare`, `show` and `map` stay automatic; the first three are default bodies of the prelude of this form (`spec/stdlib.md` Rule S4.7.e).
5. **It means the `match`.** The body is the `match` on `self` written out for the type, and is checked, proved and compiled as if the program had written it: its effects are those of the member's row, its recursion is under Rule 7.4.h, and it has no cost of its own. A step that has bounds in its annotations, or is a named `fn`, is generic (Rule 5.1.4) and is called at the type of each field; one without is checked at each of them. So a field without the capability that the step's bound names is an error, `T010`, reported at the capability in the satisfaction. A generic type needs the bound in its declaration (`data Box of (A is Same)`).
6. **Laws.** The props of the capability are obligations of each type, as with a body that the type writes. The prover sees through a step that is a lambda without annotations and does not see through a named one.
7. **Where.** The two members exist only on `self`, in a default body of a capability or in a body that a satisfaction of a data type writes. Elsewhere, and with another number of arguments, the call is `T001`. The default body is checked at each type that asks for it, and not before. Primitive types and the types of the prelude have no such derivation: a satisfaction of one of them writes the member. A package's interface does not carry default bodies, so a type of another package writes it too.

**Rule 7.4.l (`Folding` for a type that asks).** A data type of the program that has a satisfaction of `Folding`, or of a capability that extends it, gets each of `fold(init, f)` and `foldRight(init, f)` that no satisfaction of the type writes:

```fixed
data Tree of A:
    Leaf
    Node(left: Tree of A, value: A, right: Tree of A)
Tree satisfies Folding              // no syntax of its own: a satisfaction without a body asks
```

1. **Parts.** A part is a value of the type's last parameter, `A` here. `fold` gives `f` the parts from the first field to the last, and `foldRight` from the last to the first. So for a `Tree` it is the order from left to right.
2. **Fields.** A field of type `A` is a part. A field of type `T of (…, X)`, where `X` holds `A` and the other arguments do not, holds the parts of each `X` in it: `T` must satisfy `Folding`, which the recursive fields of the type itself do. So `kids: List of (Rose of A)` and `List of (Maybe of A)` are folded through. A field whose type does not name `A` holds none.
3. **What cannot be folded.** In a tuple, a function, or an argument that is not the last, `A` has no `Folding` to find it. The type then gets neither member, and the satisfaction is `T010`, as it is for a type without a parameter. Where `T` does not satisfy `Folding`, the `T010` names `T`.
4. **It means the `match`.** The member is checked and gives the results of the `match` on `self` that a program could have written, under Rule 7.4.h. For linear data (Rule 7.4.b.3) both members run in bounded native stack: `fold` calls itself in tail position, and `foldRight` is the derived `fold` with a function for each variant, as that of `List` is. For other data (trees, snoc lists) a member has the stack that this `match` needs, one frame for each level that is not in tail position. The derived `fold` with a function for each variant (Rule 7.4.a) stays beside it.
5. `find` and `foldMap` come from the default bodies of the capability (`spec/stdlib.md` §4.18).

**Rule 7.4.m (`Parallel` for a type that asks)** *(owner's decision of 2026-12-29)*. A data type of the program that has a satisfaction of `Parallel`, or of a capability that extends it, gets each of `parMap(f)` and `parFoldMap(f)` that no satisfaction of the type writes, if its shape can be shared out. It needs no other declaration: `Parallel` extends `Folding` and `Functor`, whose members come from Rules 7.4.l and 7.4.a.

```fixed
data Tree of A:
    Leaf
    Node(left: Tree of A, value: A, right: Tree of A)
Tree satisfies Parallel             // `par Tree.Node(left.parMap(f), f(value), right.parMap(f))`
```

1. **Lanes.** Each field that holds parts (Rule 7.4.l, item 2) is one lane of a `par` (`spec/quantities.md` Rule Q5.13.e.1): `f(x)` for a field of type `A`, and the member itself for a field of the type. In a field of another type `T of X` the parts are found by the member of `T` where `T` satisfies `Parallel`, and by `map` or `foldMap` where it does not, so an array in a field is shared out by position and a list is one lane. A variant with one such field has no `par` of its own. A field without parts is kept as it is.
2. **Which shapes.** A type gets the members if one of its variants has two lanes or more, or a field whose type satisfies `Parallel`. In a type that contains itself only the fields that hold the type itself count here: a list has one such field in its variant, so a lane would take one part and leave all the others to the next, and it gets neither member. No variant may have more than eight lanes.
3. **The members it writes itself come first.** A type with its own `map` gets no `parMap`, and one with its own `fold` or `foldMap` no `parFoldMap`: the results have to be the same (`spec/stdlib.md` Rule S4.18), and the compiler cannot know what such a body does.
4. Where a member is not made, the satisfaction is `T010`, and the hint gives items 2 and 3. The type can write the member over `par` (`spec/stdlib.md` Rule S4.18.c).
5. **It means the code.** The member is checked as the `match` that a program could have written. A callback that may not run in a lane is `E113` at the program's call.

How the work is divided is no part of the rule: a program does not say in how many pieces. The runtime takes a lane only where the calls so far were long enough (`spec/quantities.md` Rule Q5.13.e.1).

**Rule 7.4.n (A function that can be given itself)** (owner's decision of 2026-12-30, for now). A computation can run for ever although no function calls itself by name: a value holds a function, and the function is given that value.

```fixed
data F:
    F(f: F -> u64 with Diverge)

fn app(x: F) -> u64 with Diverge =
    match x:
        F.F(f) => f(x)              // with `F.F((y) -> app(y))` this never returns
```

A field or an effect operation through which this can happen is a **knot**. **What uses a knot performs `Diverge`** (Rule 7.4.h, case 2): so the row of a function says of every function whether it may not end, and a function without `Diverge` in its row returns.

1. **The graph.** A data type leads to what the types of its fields mention, and an effect to what the signatures of its operations mention. A function type leads also to the effects in its row, and a capability to the data types that satisfy it, since a value of `is C` may be of any of them. An alias is read through. The **group** of a data type or an effect is all that it leads to and that leads back to it.
2. **A field is a knot** if a member of the group of its data type occurs in it left of an arrow at any depth, or in the row of an arrow; or as an argument of a data type, or of a capability that a data type satisfies, whose own fields use that parameter in such a place; or as an argument of a type parameter. So `f: F -> u64` is one, also inside a list or a tuple, and with `data Neg of X: N(g: X -> u64)` the field `n: Neg of F` of `F`. No knot is a recursion on the right of an arrow, `children: u64 -> Tree`, or in a data type that only holds its argument, `List of Tree`. *Double negation, `k: (F -> u64) -> u64`, is a knot here although such data alone could do no harm.*
3. **An operation is a knot** if its result holds a function whose row has an effect of the group, or if a parameter does in any way but as such a function itself: `fn ask -> (() -> u64 with Ask)`, and `fn put(f: (() -> u64 with Ask) -> u64)`. No knot is `fn fork(f: () -> u64 with Fork)`: a handler that runs `f` has to handle `Fork` again, and the function in which it does so calls itself, which Rule 7.4.h sees. A data type in the signature makes no knot of the operation, since its own field is one: `data Task: T(run: () -> () with Fork)`.
4. **To use a field** is to take it out of its value: a pattern other than `_` in its place, `x.f()`, and the derived `fold` and `para` of a data type that has one, which give it to their functions. To build a value, to pass one on, and to match it without that field performs nothing. **To use an operation** is to call it; its handler performs nothing by it.
5. The error is `E080` at the pattern or the call, where the row of the function has no `Diverge`; the hint names the knots of the program, since a function that calls itself may be the reason as well.

A function whose row has `Diverge` is never a fork site and may enter no lane of a `par` (`E113`, `spec/quantities.md` Rule Q5.13.a.1), a constant that uses a knot is computed or `E114` (Rule 5.13), and no prop may use one (`spec/properties.md`). *Why this is enough:* data in which no member of the group stands left of an arrow has an ordinary model, trees with a branch for each argument, so a function made of matches and folds over it returns; and an effect in a row is a parameter, its handler. `formal/Fixed/Divergence.lean` proves the other direction (`no_self_data`): where a knot can be used at all, not every function returns.

Not seen: a package compiles the use of a field `x: is C of D` by the data types that satisfy `C` as it sees them. A type of an importer that satisfies `C`, holds a function of its parameter, and is put into that field ties a knot that the row of the package does not show.

### 7.6 GADT-style equality constraints (deferred to v0.3, resolves OQ5)

Fixed v0.2 `data` declarations are **strictly parametric**: every variant of a `data T of (params)` declaration produces values of the same `T of (params)` instantiation.

If a variant field's type uses a non-parametric `of` argument (e.g., a `data Expr of A:` declaration whose `Add` variant is `Add(left: Expr of i64, right: Expr of i64)`), the field's type is interpreted **literally** — the variant constructs `Expr of A` containing an `Expr of i64` child, regardless of `A`. The typer does **not** narrow `A` to `i64` when matching the `Add` variant.

Per-variant type narrowing in match cases (the GADT feature in Haskell, OCaml, and similar languages) is queued for v0.3. When introduced, it will require explicit syntax distinguishing parametric from existentially-narrowed parameters (proposed direction: `data Expr where { LitInt :: Int -> Expr Int; ... }`-style or equivalent Fixed-flavoured syntax).

### 7.7 Codata: types given by observation (resolves plan ODQ #12)

A `data` type says how its values are built. A `codata` type says what can be asked of a value: each **observation** is computed when it is asked for, and again each time. So a value may stand for something without an end, such as a stream.

```fixed
data Step of (E, A):
    Done
    Skip(rest: Stream of (E, A))
    Emit(head: A, rest: Stream of (E, A))

codata Stream of (E, A):
    step: Step of (E, A) with E
```

**Rule 7.7.a (declaration).** `codata T of (…):` has one observation or more, each `name: Type` with an optional row. A parameter that stands in a row is a parameter for a row, and an argument for it is a row (`spec/effects.md` Rule E8.6). `codata` is a word before a type name at the start of a declaration, also after `pub`, and an identifier elsewhere. A codata type has no variant: `T.V(…)`, a `match` on a value of `T`, and the derived members `fold`, `para`, `show`, `==` and `compare` do not exist for it.

**Rule 7.7.b (`unfold`).** `T.unfold(seed, (s, build) -> …)` is the one way to make a value. It runs nothing: an observation runs the step on the seed. The step is a lambda written at the call (`T006` otherwise).

1. With one observation, the step gives its result. With several, each branch of the step ends in `T.T(e1, …, en)`, the results in the order of the declaration (`T006`). An observation runs the statements before that end and its own `ei`, and no other result.
2. `build(s2)` is the value made from the next seed. It may stand only as the result of an observation, or in one inside constructors, tuples and lists. Any other use is `T036`: `build(s).step` in a step asks for a result before there is one, which might never come. An observation of a value made by `unfold` therefore returns if the step does.
3. There is no `unfoldN`: a value has no depth to limit (`T006`).

**Rule 7.7.c (observation).** `x.name` runs the observation and performs its row. What it gives is **no part** of `x`: a function that calls itself on `rest` does not end by Rule 7.4.h, so a consumer of a whole stream has `Diverge`, as `total` below. An observation whose type can give a function its own value is a knot, by Rule 7.4.n.

```fixed
rec fn total(s: Stream of (E, u64), acc: u64) -> u64 with E + Diverge =
    match s.step:
        Step.Done => acc
        Step.Skip(r) => total(r, acc)
        Step.Emit(a, r) => total(r, acc.wrappingAdd(a))
```

**Rule 7.7.d (fusion).** Where a function of the program observes a codata value whose `unfold` the compiler knows, that value is not built: the step runs in place and the parts of its seed are variables. The value may come through any functions of the program, and the seed may hold other codata, so `range(n) |> filtered(p) |> mapped(f) |> total` is one loop without a cell. Effects are performed in the same order as without fusion, since only what an observation asks for runs.

1. A function that calls itself gets a copy for each form of the known values it is given. Two forms are the same if they differ only in values that a run computes.
2. A function that calls itself only as the last thing it does, and returns codata or data with codata in it, takes what follows its call along: its copy does that at each of its ends, where the result is known. So a stage may look for its next element in a recursive function that returns the step, and a `Step` needs no variant that says "nothing yet". The two forms give the same loops:

   ```fixed
   rec fn sought(s: Stream of (E, A), keep: A -> bool with E) -> Step of (E, A) with E + Diverge =
       match s.step:
           Step.Done => Step.Done
           Step.Emit(a, r) => if keep(a): Step.Emit(a, r) else: sought(r, keep)
   ```

   The search may not end, so the observation then has `Diverge` in its row: `step: Step of (E, A) with E + Diverge`.
3. A value is built where it is not known: it is chosen by a `fold` or a branch that joins before a call that cannot be copied, stored in data or a closure that is kept, returned from a function that stays (one that calls itself and then does more with the result), given to a closure or an imported function, or its form grows with each call. Such a value is one closure over the open parts of all its known stages, not one for each stage.
4. The clauses of a handler around a loop that fusion made are parameters of the loop, not looked up for each element, where the loop has one call and nothing it reaches reads another handler (`spec/effects.md` Rule E7.8).
5. The copies have bounds, so compilation ends. A bound that is met leaves ordinary code with the same result.
6. `--explain-memory` lists each value that is built and why, under `unfused` (`spec/memory_management.md` §19).
7. The compile of a package does not know the bodies of an imported one: there, a stage of that package is a closure. A release link knows them where the packages ship what it needs, and fuses the whole program (`spec/compilation_model.md` Rule CM8.7); a `--dev` link does not.

*As built:* `typer/Codata.scala` (Rules 7.7.b and 7.7.c), `backend/CodataFusion.scala` (Rule 7.7.d, with its bounds), `backend/DirectEvidence.scala` (item 4), `backend/Early.scala` and `backend/Instances.scala` (item 7). `backend/CodataLoops.scala` gives the loops that fusion makes the form in which lanes find them (`spec/quantities.md` Rule Q5.13.a, site 3), and the result of each is the same. `backend/LoopHints.scala` gives a fused loop one jump back and keeps LLVM from making vectors of a loop that only looks for the next element; neither changes what a program does. `--no-fusion` turns the pass off. Results at `docs/baselines/streams-2026-12-31.md`, decision at `docs/decisions/P14-codata.md`.

## 8. `satisfies`

A capability declares **what must exist**, not what does exist. The `Self.fn ctor(...) -> Self` declarations inside a cap body are **constructor requirements** — they specify that any type satisfying the cap must provide an implementation. Capabilities do not have constructors of their own; construction is always grounded in a concrete `data` type. A `satisfies` declaration is the mapping that names which data variants implement which cap requirements.

The same distinction applies to abstract methods: a cap declares `fn name(...) -> T` as a method requirement; the satisfying type provides the implementation (auto-derived where Rule 7.4 applies, or explicit per §8.3).

### 8.1 Mapping form

```fixed
data Maybe of A:
    Just(value: A)
    Nothing

Maybe satisfies Optional:
    Just as some
    Nothing as none
```

(`Optional` here is the full sum cap from `examples/06_functor_monad.fixed`, declaring `Self.fn some(value: Part) -> Self` and `Self.fn none -> Self` as constructor requirements. The simplified `Optional` in `examples/02_collections.fixed` has no `Self.fn` requirements and is satisfied by auto-derivation alone — see §7.4.)

**Rule 8.1.a (Variant-to-requirement).** Each `Variant as name` line provides a data variant as the implementation of one of the cap's `Self.fn` constructor requirements. The variant's field types must match (or be a refinement of) the corresponding requirement's parameter types, position by position. Trailing fields that declare a default value may be absent from the requirement: calling the requirement constructs the variant with those defaults.

A field may *refine* its parameter: `cons(h: Part, t: is Sequencing of Part)` may map to a variant whose `tail` is `List of A`, because `List` satisfies `Sequencing`. This stays sound because a call is typed against the variant it resolves to (§8.5): `Sequencing.cons(x, t)` resolving to `List.Cons` checks `t` against `List of A`, at the call site. A requirement call for a type parameter stays abstract and resolves at the caller. A requirement call that is a choice point admits only candidates whose fields its arguments fit (§6.5.3).

```fixed
cap TaskQueue:
    Self.fn empty -> Self

data SimpleQueue(tasks: List of (() -> ()) = List.Nil)

SimpleQueue satisfies TaskQueue:
    SimpleQueue as empty          // TaskQueue.empty constructs SimpleQueue(List.Nil)
```

**Rule 8.1.b (Coverage).** A complete `satisfies` declaration must map every `Self.fn` constructor requirement of the cap to a data variant (or, in the partial-satisfaction case below, to `impossible`):

```fixed
data Outcome of (E, A):
    Success(value: A)
    Failure(error: E)

Outcome satisfies Result:
    Success as ok
    Failure as err
```

Both of `Result`'s `Self.fn` constructor requirements (`ok` and `err`) are mapped; the satisfaction is total. Missing or duplicate mappings are compile errors.

### 8.2 `impossible` — partial satisfaction

A satisfying type may declare that a particular constructor requirement does not apply to it by mapping `impossible as name`. The satisfying type then provides no implementation for that requirement; calls to it through the capability surface compile to **runtime panics**.

A self-contained example. Define a sum-style cap with two requirements:

```fixed
cap Either of (L, R):
    Self.fn left(value: L) -> Self
    Self.fn right(value: R) -> Self
    fn fold<X>(onLeft: L -> X, onRight: R -> X) -> X

// A data type that is always the right side — for instance, a parse result
// from a trusted source where failure is impossible by construction.
data AlwaysRight of (L, R) (value: R)

AlwaysRight satisfies Either of (L, R):
    AlwaysRight as right
    impossible as left
```

Calling `Either.right(v)` at a position whose expected type resolves to `AlwaysRight` selects the `right` mapping and constructs an `AlwaysRight(v)`. Calling `Either.left(err)` at the same position has no implementation in `AlwaysRight` — the compiler emits a **runtime panic** at that call site.

**Rule 8.2 (Impossible — runtime panic semantics).** Mapping `impossible as name` records that this satisfaction provides no implementation of the constructor requirement `name`. The compiler does **not** statically verify that the requirement is unreachable. The capability table of the satisfaction holds, for `name`, an entry that panics with `panic: impossible constructor 'name' invoked on <SatisfyingType>`, followed by the satisfaction's name if it has one (`spec/compilation_model.md` Rule CM4.2). A call to `Cap.name(...)` that reaches this satisfaction, directly or through a witness, therefore panics. Another satisfaction of the same pair may implement `name` (Rule 8.4).

Static guarantees that the panic is unreachable are the user's responsibility, expressible as `prop` declarations on the surrounding code per `spec/properties.md`. For instance:

```fixed
fn unwrapRight(x: AlwaysRight of (L, R)) -> R =
    prop neverCallsLeft: ...     // user-supplied invariant ruling out Either.left
    x.fold((_) -> unreachable, (r) -> r)
```

Why runtime panic rather than static rejection? Static reachability analysis across `satisfies` declarations is non-trivial. The satisfactions are a closed set only once the link unit is known, so a static check would have to run when packages are linked, over calls made through witnesses. Runtime panic gives the same operational guarantee (the impossible constructor never returns a real value) without forcing the typer into expensive reachability reasoning. Users who want a static guarantee can add a `prop` (`spec/properties.md`); a verified prop discharges the panic per Rule P9.2.

### 8.3 Method-body form

A `satisfies` block may also provide explicit method definitions:

```fixed
Maybe satisfies Optional:
    fn isDefined = match Self:
        Maybe.Nothing => false
        Maybe.Just(_) => true
    ...
```

This is required when the auto-derivation rules (§7.4) cannot uniquely produce the cap's required methods (e.g., when multiple right-bias choices are available; see `docs/plans/implementation-plan.md` §"Right-bias and ambiguity").

### 8.4 Satisfactions, names and `using`

**Rule 8.4 (Satisfactions, names and `using`).** A package may declare a satisfaction for any data type and capability, including ones it does not own. A link unit may hold several satisfactions of one pair (data type, capability with its `of` arguments). Coherence per link unit, required by earlier drafts, is withdrawn.

A satisfaction may be **named**:

```fixed
Money satisfies Ord as ByAmount:
    fn compare(other: Self) -> is Ordering = self.amount.compare(other.amount)
```

(The word is `as`, the owner's decision of the fourth round of P6; earlier drafts wrote `named`. `spec/syntax_grammar.ebnf` §9.) A satisfaction's name lives with the type names of its package and is imported by `use` like one (`use shop.money.ByAmount`). An unnamed satisfaction has an automatic name (Rule 8.4.d), so every level of the resolution order below can choose it.

A satisfaction is **in scope** at a site where a `use` brings it in, or when it is declared in the site's own package. Derived satisfactions (§7.4), built-in ones (§6.6, and those the compiler provides for primitive types) and the prelude's satisfactions (`spec/stdlib.md` §5) are always in scope. A site **sees** a satisfaction that is in scope there; every other document uses "sees" in this sense. A `use` brings a satisfaction in with a `satisfies` clause:

```fixed
use shop.box.Box satisfies Optional           // the type and the satisfaction
use shop.money.ByAmount                       // a named satisfaction, by its name
use shop.money.ByAmount as ByValue            // renamed, like any other import
```

Without the `satisfies` clause, a `use` imports only the type, and its satisfactions are not in scope, except those that are always in scope.

**Resolution.** A site that needs the satisfaction of a pair (`T`, `C`) finds it by this order, innermost first. A site needs one when it calls a member of `C` on a value of type `T`, passes a `T` where `C` is a bound (the satisfaction becomes the witness), calls a constructor of `C` that resolves to `T` (§8.5), or applies a data type whose parameter is bound by `C` to `T` (Rule 8.4.a). The first level that names a satisfaction of the pair decides.

1. `using` at the call site: `sort(xs) using ByAmount`;
2. `using` in a type: `Set of Money using ByAmount`;
3. `using` at file or package scope;
4. the one satisfaction of the pair in scope: by `use`, by declaration in the site's package, or because it is always in scope.

Otherwise the site is ambiguous, and that is an error (`E061`) when its package is compiled (Rule 8.4.b). (Earlier drafts had two more levels. The sixth, "the only satisfaction of the pair in the link unit", could never decide: a site that sees one satisfaction is decided at level 4, and a site that sees several is not unique in the link unit. The fifth, "`using` in the application root, as the default of the link unit", decided only sites left open for the link, which no longer exist (Rule 8.4.b): in the application package the application root is the package scope, level 3.)

**Derived and unnamed satisfactions get no preference.** A derived satisfaction (§7.4, `spec/stdlib.md` §5) counts like a declared one, and an unnamed satisfaction like a named one. A pair that has a derived satisfaction and a named one in scope has two, and a site that no `using` decides is ambiguous. Declaring a named satisfaction for a pair that already has one therefore makes every site that sees both ambiguous until a `using` chooses. A `using` always names a satisfaction by a name. The one exception is between the two unnamed satisfactions of a pair: a written one shadows the derived one (`Default…` over `Derived…`, Rule 8.4.d).

**Rule 8.4.d (Automatic names).** A satisfaction declared without a name (`as X`) has an automatic name, and `using` selects it by that name. There are two prefixes, each followed by the name of the type and the name of the capability.

- `Default…` names the unnamed satisfaction of the pair: `DefaultMoneyOrd`.
- `Derived…` names the satisfaction the compiler derives for the pair (§7.4), where it derives one: `DerivedMoneyOrd`.

Three cases follow.

| The pair has | `DefaultMoneyOrd` is | `DerivedMoneyOrd` is |
|---|---|---|
| only the derived satisfaction | the derived one | the derived one |
| only an unnamed satisfaction with a written body (the compiler derives none) | the written one | not declared |
| both | the written one | the derived one |

In the third case the two are separate satisfactions, and `using DerivedMoneyOrd` selects the derived one. `Default…` shadows `Derived…`: a site that no `using` decides takes the written one, as it does today, where a written body replaces the derivation, and the two are not ambiguous with each other. A program should in general name `Default…`. Against a named satisfaction the rule above is unchanged: no preference. (Confirmed by the owner.) (Owner's decisions, fourth round of P6: the automatic name replaces the pair form `using Money satisfies Ord`; the two prefixes and the three cases are the owner's.)

1. The name of a primitive type is capitalised in the automatic name: `i64` gives `I64`. (Confirmed by the owner.)
2. Where the satisfaction states arguments of the capability, the name expands with `Of` and the arguments: `Packet satisfies Sequencing of u8`, with a written body, is `DefaultPacketSequencingOfU8`, beside `DefaultPacketSequencingOfChar`; the owner's example of the form was `DerivedListSequencingOfU8`. A satisfaction that leaves the arguments to its own parameters adds nothing. (Owner's decision.) Several arguments follow in written order with no separator, `Store satisfies Map of (String, u64)` is `DefaultStoreMapOfStringU64`; an argument that is itself an applied type is spelled the same way, `OfListOfU8` (confirmed by the owner).
3. (Confirmed by the owner.) A built-in satisfaction counts as derived: `i64 satisfies Eq` is `DefaultI64Eq` and `DerivedI64Eq`. So a scope with `using Loose` (Rule 8.4.c) returns to the built-in satisfaction with either name. A satisfaction the prelude declares with a body is `Default…` only.
4. *(Author's choice.)* An automatic name is in scope wherever its satisfaction is, and is exported and imported with it (`use a.b.Money satisfies Ord` brings its automatic names). A declaration that takes an automatic name of a satisfaction in scope is a collision (`T003`, Rule 4.3.c).

A `using` names satisfactions, and each name determines its pair. At the call site it covers every resolution made in the call expression, including its arguments, unless an inner `using` decides first. In a type it covers the whole type expression it is written in (`spec/syntax_grammar.ebnf` §10). A top-level `using` declaration in a source file applies to that file. Package scope is a `using` declaration in the file `package.fixed` at the root of the package. The application root is that file in the package that declares `main`. Its `using` declarations are the application package's package scope (level 3) and reach no other package: a site of another package is decided when that package is compiled (Rule 8.4.b). A level that names two satisfactions of one pair is itself ambiguous.

**The ambiguity error halts on purpose.** Two satisfactions of one pair differ in results, not in speed. The score, the lock file and declaration order (Rule 6.5.5) therefore never choose between them. The message states the level at which the ambiguity arose, suggests a named `using`, and lists as examples the satisfactions of the pair in scope:

```text
error[E061]: two satisfactions of (Money, Ord) are in scope, and nothing chooses between them
  --> report.fixed:12:5   (level 4: in scope by `use`)
   |   shop.money.ByAmount   (use at report.fixed:2)
   |   shop.money.ByDate     (use at report.fixed:3)
  help: write `using ByAmount` at the call, in the type, or at the top of the file
```

**Rule 8.4.a (The satisfaction is part of the type).** For a bound declared on a data type's own parameter (`data Tree of K is Ord`), the elaborated type records the satisfaction that served the bound: `Tree of Money[Ord = ByAmount]`. The record is invisible when the pair has only one satisfaction in the link unit. Two types that differ only in the recorded satisfaction are different types. Mixing them is a type error, `error[E062]`, that names both satisfactions and suggests `using`.

Reason: a value built under one satisfaction must not be used under another. A set ordered by one `Ord` and searched by another gives wrong answers, and its cells carry no record of the order. The type carries it instead.

A bound on a function's type parameter (`fn sort(xs: is Sequencing of (T is Ord))`) is not recorded in a type. The satisfaction is the witness passed for `T`, chosen at each call by the resolution order. A function whose result must keep its argument's satisfaction says so through a data type: `fn insert(s: Set of K, k: K) -> Set of K` returns the same `Set of K[Ord = …]` it received.

A field-local choice point (Rule 4.1.a) is bound once per link unit, so a satisfaction recorded inside it is fixed for the whole program. A `using` in a type can name a satisfaction only for the type's parameters, never for its field-local choice points.

**Rule 8.4.b (Ambiguity is an error where it occurs).** A site that sees several satisfactions of a pair, and that no level of Rule 8.4 decides, is `error[E061]` when its package is compiled, in a library as in an application. Nothing is left for the link: a package's interface records no open site, and the application link resolves no satisfaction site (`spec/compilation_model.md` Rule CM6.6). A site that sees no satisfaction of the pair is a type error, as before.

Besides the level and the satisfactions in scope (above), the diagnostic must suggest both ways out:

1. **Choose here.** A `using` at the call, in a type, at the top of the file, or in `package.fixed`.
2. **Let the caller choose.** Take the satisfaction as an explicit bound on a type parameter. The caller's site resolves the pair, and its choice reaches the function as an ordinary witness, bound per use (Rule 5.1.1, item 1).

```fixed
// package reports, which sees ByAmount and ByDate
fn sortAll(xs: List of Money) -> List of Money = sort(xs)
// error[E061]: two satisfactions of (Money, Ord) are in scope, and nothing chooses between them
//   help: write `using ByAmount` at the call, in the type, at the top of the file or in `package.fixed`,
//         or let the caller choose: `fn sortAll(xs: List of (T is Ord)) -> List of T`

fn sortAll(xs: List of (T is Ord)) -> List of T = sort(xs)   // accepted
```

*(Owner's decision, fourth round of P6, "No deferred sites". It withdraws the deferred sites of P6 D12, which left such a site open in a library and bound it at link. The removal of the fifth level and the rule for a choice point's pool (§6.5.2) are the author's consequences, confirmed by the owner.)*

**Worked examples.**

```fixed
data Money(amount: i64, date: Date)

Money satisfies Ord as ByAmount:
    fn compare(other: Self) -> is Ordering = self.amount.compare(other.amount)
Money satisfies Ord as ByDate:
    fn compare(other: Self) -> is Ordering = self.date.compare(other.date)

fn biggest(xs: is Sequencing of Money) -> is Sequencing of Money =
    sort(xs) using ByAmount                  // level 1

fn merge(a: Set of Money using ByAmount, b: Set of Money using ByAmount) -> Set of Money using ByAmount = ...

fn combine(
    byAmount: Set of Money using ByAmount,   // level 2: Set of Money[Ord = ByAmount]
    byDate: Set of Money using ByDate,       //          Set of Money[Ord = ByDate]
) -> Set of Money using ByAmount =
    merge(byAmount, byDate)
// error[E062]: Set of Money[Ord = ByDate] is not Set of Money[Ord = ByAmount];
//        help: pass a set built `using ByAmount`, or convert it explicitly
```

An application's `package.fixed` that holds

```fixed
use shop.money.ByAmount
using ByAmount
```

decides the sites of the application package (level 3). It decides no site of a library: a library that sorts `Money` and sees both satisfactions chooses, or lets its caller choose, when it is compiled (Rule 8.4.b).

**Rule 8.4.c (A satisfaction where one already exists).** A package's satisfaction of a (type, capability) pair that already has a built-in satisfaction (`i64 satisfies Eq`) or a satisfaction declared by the prelude (`List satisfies Show`) must carry a name:

```fixed
i64 satisfies Eq as Loose:
    fn eq(other: i64) = self / 10 == other / 10
```

An unnamed one is `error[E066]: <type> already satisfies <capability>; add `as X``. The rule covers every type of the prelude, not only the scalar types. A second unnamed satisfaction of one pair, with the same `of` arguments, in one package is the same error: both would have the one automatic name (Rule 8.4.d).

1. Where no `using` applies, the built-in or prelude satisfaction is the one in force. It is the default of its pair and is not ambiguous with a named one. (For a package's own types Rule 8.4.a is unchanged: a derived and a named satisfaction of one pair are ambiguous without a `using`.)
2. The named satisfaction is selected by `using` in every form of Rule 8.4: at a call site, in a type (`Set of i64[Eq = Loose]`), at file scope and at package scope (`package.fixed`, which in the application package is the application root). Scalar types have no narrower rule.
3. Where it is selected, the operators follow it. `==` and `!=` call its `eq`; `<`, `<=`, `>` and `>=` are built from its `compare`; every table entry of the capability is built from it. An operator and a table cannot disagree.
4. A specialised version in which it is selected calls its bodies in place of the machine instruction. Code where it is not selected is unchanged.
5. Selecting it is the stated intent of the program and gives no warning.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 4.

**Rule 8.4.e (Singular capabilities).** A capability declared `singular cap` has at most one satisfaction per data type, whatever its `of` arguments, and only the declaration of the data type may declare it: in a compilation unit, the unit that declares the `data`. The satisfaction is unnamed, and no `using` selects or replaces it. A second satisfaction (`Handle satisfies Resource of Console` beside `Handle satisfies Resource of Log`) is `error[E066]: <type> already satisfies singular capability <cap>`. A satisfaction of a type declared elsewhere, the prelude's types and the primitive types included, is `error[E066]: <type> cannot satisfy singular capability <cap> here`. Ordinary capabilities keep Rule 8.4. The prelude's `AffineResource` and `Resource of E extends AffineResource` are singular (`spec/stdlib.md` §4.17), so explicit and compiler-inserted release always use the same satisfaction, and a mandatory resource also satisfies `AffineResource` through `extends` without a second satisfaction. A satisfaction of a capability whose `extends` chain reaches a singular capability is a satisfaction of that capability too, with the arguments written along the chain: `H satisfies Closeable` under `cap Closeable extends Resource of Console` makes `H` a mandatory resource releasing with row `Console`. Such a satisfaction is foreign wherever a direct one would be (`E066`), and the satisfactions of one type that reach a singular capability must give it the same arguments and give each of its members at most one body; otherwise `error[E066]`. `H satisfies Resource of Console` beside `H satisfies Closeable`, where the child adds only its own members and relies on that `release`, is one satisfaction of `Resource`. Arguments compare as written, so the same row written in another order is a conflict. Across packages, a dependent package's satisfaction of a capability reaching a dependency's or the prelude's singular capability, for a type it does not define, is rejected the same way. *(Proposed in `docs/plans/resource-ownership.md`, "Singular capabilities", and agreed by the owner for item 52.)* As built: named satisfactions and `using` are not built yet (`P099`), so neither can reach a singular capability; per-package ownership of the type is checked per compilation unit.

### 8.5 Constructor resolution

A call `Cap.ctor(args...)` resolves by the **expected type** at the call site: the function's return type, a field type, or the parameter type at a call.

1. **A concrete data type** `T` (`fn f() -> Maybe of u64 = Optional.some(42)`). The call resolves to the variant that the satisfaction of (`T`, `Cap`) maps to `ctor`. `T` is fixed as soon as its data type is known: at the field `cells: Array of A` of a generic constructor, the call builds an `Array` while `A` is still to be solved. Rule 8.4 picks the satisfaction. If no satisfaction of the pair is in scope, the call is a type error. Where the satisfaction is built in without a variant mapping (`Array satisfies Sequencing of A`), a static constructor requirement call (`Sequencing.cons`, `Sequencing.empty`) takes the expected type `T` as its result, selecting `T`'s own representation (the array's flat buffer, not a default sequence); at an expected bound that reaches the capability (`Bytes`, Rule 5.8.a) it takes that bound.
2. **A type parameter** `R` of the enclosing function (`-> R is Optional of u64`). The call stays abstract. It resolves at the caller, through the capability table in `R`'s witness (Rule 5.1.2).
3. **An anonymous bound** (`-> is Optional of u64`, a field `xs: is Optional of u64`), a bound on a parameter of the function the call is passed to, or no requirement at all (Rule 5.1.1, item 2). The call is a choice point (Rule 5.1.1, item 2), and representation selection decides it (§6.5). If the body also constructs a data type directly for the same result, that type is the choice (Rule 5.1.2), and so is a data type that a constructor call gives a field-local choice point (Rule 4.1.a). Several satisfying types are not an ambiguity here: they are the candidates. The only failures are zero viable candidates (§6.5.3) and candidates that give different results, which the program does not choose between (Rule 6.5.5.a).

The call's arguments are typed against the requirement's parameters. In case 1 they are also typed against the variant's fields, which may refine the parameters (Rule 8.1.a). In case 3 that check is part of viability (§6.5.3). In case 2 the caller's type fixes the variant.

Direct data construction (`Maybe.Just(42)`) bypasses resolution: it always produces a value of the named data type, regardless of which caps are in scope.

#### 8.5.1 Refinement-narrowed expected types (Rule 8.5.1) — resolves X1, L1

When the expected type contains refinement caps (Marker classification, per §6.4) — typically produced by cap-generator calls per §6.3 — resolution proceeds in two stages: **strip, resolve, re-apply**.

**Stage A — Strip refinement caps.** Partition the expected bound set `E` into:
- `E_base` — caps with constructor requirements (sum, product, recursive, capability-only).
- `E_ref` — refinement caps (Marker class, including caps produced by cap-generators per Rule 6.3.0).

**Stage B — Resolve against the residual.** Run §8.5's resolution against `E_base` only. Refinement caps are obligation-only and have no satisfactions to filter against; including them in the expected type of §8.5 leaves no satisfying type.

**Stage C — Re-apply refinements as obligations.** The chosen constructor's result is a value of the satisfying type, which by virtue of having satisfied `E_base` is well-typed. The refinement caps in `E_ref` become **prop obligations** on that result, discharged by the verifier per `spec/properties.md` §7. For a refinement on a bounded integer type the obligation must be `proved` or `assumed` (`spec/effects.md` Rule E3.6.e, `E107`). If `E_base` is empty (the expected type is *only* refinement caps), resolution fails with `error[E065]: refinement caps have no constructors; the expected type must include a base capability with a constructor requirement`.

```fixed
fn tryMake(i: u64) -> is Optional of u64 + between(1, 99) =
    Optional.some(i)
//  ^^^^^^^^^^^^^^^^
//  Stage A: E_base = { Optional of u64 }, E_ref = { between(1, 99) }
//  Stage B: resolve `Optional.some(i)` against `is Optional of u64` →
//           a choice point (§8.5, case 3); say selection picks Maybe,
//           giving Maybe.Just(i).
//  Stage C: Maybe.Just(i) is a value of `Maybe of u64`. The `between(1, 99)`
//           prop becomes an obligation on i (i.e. 1 <= i && i <= 99), here,
//           where tryMake returns it (spec/effects.md Rule E3.6.e).
```

As written the example is `E107`: `between(1, 99)` is a refinement on a bounded integer type, which `spec/effects.md` Rule E3.6.e requires to be established in the facts lane where the value meets the refined type, and nothing in `tryMake` proves `1 <= i && i <= 99`. A test of `i` in an `if`, or `assume`, makes it valid.

This rule extends to nested refinements (e.g. `is Optional of (u64 + between(1, 99))` — the inner refinement `between(1, 99)` is stripped from the *type-arg* before resolving against `is Optional of u64`, then re-applied as an obligation on the contained value at use sites).

A refinement-only expected type (e.g. `is between(0, 10)` alone) is rejected: refinement caps must compose with at least one base capability (or a primitive type) so a constructor exists.

### 8.6 Visibility (Rule 8.6)

A declaration is private to its package by default. `pub` makes a `fn`, a constant (`pub let`, Rule 5.13), `data`, `cap`, `effect`, type alias or `satisfies` declaration public: other packages may name it (`spec/compilation_model.md` Rule CM6.2). A `use` declaration and a `using` declaration are never public.

There is no opaque-type feature. `pub data` exposes its variants and their fields. To hide a representation, make the capability public, keep the `data` private, and let its values leave the package as a choice point (`-> is C`, Rule 5.1.2):

```fixed
pub cap Stack:
    Self.fn empty -> Self
    fn push(x: i64) -> Self

data ArrayStack(items: is Sequencing of i64)    // private
ArrayStack satisfies Stack: ...                  // private

pub fn newStack() -> is Stack = Stack.empty     // the caller sees only Stack
```

**Rule 8.6.a (Private names in public signatures).** A public declaration must not name a private one in its signature, in the fields of its variants, or in its bounds (`error[E063]`). A public function that returns a value of a private data type declares the result as `-> is C`. Reason: an importer could not name the type, and an importer is compiled from the interface alone.

A private satisfaction is visible only in its package: it counts as a candidate for the package's own choice points (§6.5.2) and in the resolution of Rule 8.4 at the package's own sites, and nowhere else. A type that records it (Rule 8.4.a) may not appear in a `pub` signature, as a private data type may not (`E063`). There is one exception, for ownership: a private satisfaction of `Resource` or `AffineResource` by a `pub data` type governs every owner of its values, in every package (`spec/compilation_model.md` §6.2). Only a call of `release` by name stays in the package, and a private effect in the row of that `Resource` is `E063`. A `pub` satisfaction of a private data type is allowed. It makes the type a candidate at choice points of the whole link unit, and code outside the package then uses it only through the capability.

A private function needs no floor entry. A private data type needs no accessors (`spec/compilation_model.md` Rule CM3.7).

## 9. Effects (brief)

`effect E: fn op(...) -> T` declares a set of effect operations. A function that performs effects declares them in its `with` clause: `fn read() -> String with FileSystem`. Effect rows compose with `+`. This document does not specify effect inference, evidence-passing compilation, or handler semantics; see `spec/effects.md`.

For typing purposes here, an effect's operations are first-class methods on the effect type (e.g., `Console.printLine(s)` is a method call returning `()` and adding `Console` to the caller's effect row).

## 10. Type inference architecture

The typer is **bidirectional** with **prototype types** carried as expected-type arguments. The high-level shape is documented in `docs/references/scala3-compiler-reference.md` §4.3; this section records Fixed-specific decisions.

### 10.1 Two passes

1. **Index pass (Namer).** Walk all top-level declarations; create symbols for `cap`, `data`, `effect`, `type`, `fn`, and `satisfies` declarations with **lazy completers** for their bodies. This enables mutual recursion across declarations: a `cap A extends B` and `cap B extends A` (if both type-checkable) can refer to each other before either body is fully processed.
2. **Type pass (Typer).** Type each function body, forcing the lazy completers as needed.

### 10.2 Bidirectional checking

Every typed expression carries an **expected type (prototype)** flowing from the surrounding context. The typer's main entry is roughly:

```fixed
typed(expr, pt) → typed expression of type T such that T <: pt
```

Where `<:` is subtyping (§10.4). Prototypes may be:

- A concrete type (`u64`, `is Optional of A`, …)
- A function-application prototype (`FunProto`): "I am being called with these arguments."
- A selection prototype (`SelectionProto`): "I expect a member named `foo` here."
- The wildcard `?` (no expectation; pure type synthesis).

**Rule 10.2.1 (The expected type of a generic call).** The arguments of a call are typed from left to right, and each may fix the type parameters of the call. Where the result of the call is one of these parameters and a primitive type is expected, the parameter is that type before the arguments are typed. So a lambda among them may call the members of the type: in `fn size -> u64 = self.fold((_h, n) -> n.wrappingAdd(1), () -> 0)`, `n` is a `u64`, though the `0` comes after it. Any other expected type is compared with the result after the arguments are typed. *(Author's choice: an expected bound or data type may be a choice point, which the arguments decide.)*

### 10.3 `is`-bound flow

When typing an expression `e` against an expected type that includes a capability bound `is C`, the typer:

1. Synthesizes `e`'s natural type `T`.
2. Resolves the satisfaction of (`T`, `C`) by Rule 8.4 (directly, transitively via `extends`, or via auto-derivation §7.4).
3. Records the satisfaction so subsequent method calls on `e` can resolve to `C`'s methods.

An expression whose type is a choice point of its own (a list literal, Rule 5.10, case 3) has no natural type to synthesize. Its type is an inference variable until the enclosing function is typed; each bound it meets is recorded as an obligation on it, and at the end the obligations are its bound set.

### 10.4 Subtyping

Subtyping in Fixed is intentionally narrow:

- **`!` is a subtype of every type.** Expressions of type `!` are valid in any expression position.
- **A type satisfying a cap is a subtype of that cap-bound.** `Maybe of i64` is a subtype of `is Optional of i64` (assuming the satisfaction is in scope).
- **Capability bounds compose by intersection.** `is C1 + C2` is a subtype of `is C1` and of `is C2`.
- **Refinement caps strengthen, not weaken.** `N is Numeric + between(0, 100)` is a subtype of `N is Numeric`.
- **No structural subtyping on `data`.** Two `data` declarations with identical structure are distinct types.

## 11. Open questions

(All OQ1–OQ6 from v0.1 are resolved in this version; their resolutions are folded into the relevant sections above. OQ7 is pre-resolved and deferred to `spec/properties.md`.)

- **OQ-T1 — Mutual-fold convenience** (deferred). Generated combinators over the members of a mutually recursive SCC (§7.5); a backwards-compatible extension of Rule 7.5.a.
- ~~**OQ-T2 — Type variables of variant fields.**~~ Closed in v0.5.0 by Rule 4.1.a: such a variable, and an anonymous bound in a field, is a choice point bound once per link unit (P6 D3).
- **OQ-T6 — Mutually defined default bodies.** Rule 7.4.j rejects a capability whose default bodies define each other (`eq` by `ne` and `ne` by `eq`). Checking each satisfaction in its place would admit the pattern and report a satisfaction that leaves the cycle unbroken. Kept as a possibility by the owner; not planned.
- **OQ-T7 — Tuples as heterogeneous lists** (open direction). Rule 5.12 limits a tuple to two elements. The owner's direction for more: `Tuple` becomes a proper heterogeneous list (a head and a tail that is again a tuple, ending in the unit), so that one definition covers every size and capabilities are satisfied by induction on it, in place of one type per size. Open: the declaration, the flat layout of such a value, how members name a position, and what `(a, b)` means then.
- **OQ-T8 — Generic functions in data** (to do; owner, 2026-12-27). A field cannot hold a function that owns a type parameter (`data B: B(f: (is Show) -> String)`), alone or inside another type: it is `T005`. Nor can such a type be the argument of a data type, `List of ((is Show) -> String)`: an element is then a function at one type. Open: a data type at a generic argument, and how the typer finds one where nothing is annotated. A function that is generic over effects is `spec/effects.md` OQ-E4.
- ~~**OQ-T5 — Data that holds a function of itself.**~~ Closed in v0.5.56 by Rule 7.4.n: what uses such a field performs `Diverge`. The owner had accepted the gap ("Allow for now. Let's see if this becomes a problem later, not now", fourth round of P6); it became one with lanes, which rely on an end (`docs/decisions/P11-metaprogramming.md`, §9).
- **OQ-T4 — Stating termination of `unfold`.** The compiler finds the measures of an `unfold` and of a recursive function itself, by one check (Rules 7.4.h, case 1, and 7.4.i; owner's decisions of 2026-12-26 and 2026-12-31): parts of parameters, weights, integers, and the sides that it reads in comparisons. Rule 7.4.i.1 gives the bounded `unfoldN`. Open: a form in which the program states a measure that is none of those tried (`unfold(seed, step) decreasing m`, or a prop named at the call). The owner left it until a program needs it; it overlaps OQ-T3.
- **OQ-T3 — Dependent types for integer ranges** (open direction, not a decision). The owner's note on the arithmetic effects (P6, fourth round): "we might need to introduce dependent types as a better solution to 'raise integer size'. It might even start simplifying other parts of our system." The widening form `widen` (`spec/effects.md` Rule E3.6.h) fixes one wider type; a type that carried its range would let the result of `a * b` have the range the operands give it. The specs already show three places where values meet types: refinement capabilities with value parameters (§6.3, `cap Between(min, max)`, `fn between(min, max) -> cap of N`), `boundedPositive(lo, hi)` in `examples/11_properties.fixed`, and the static prover removing `Overflow` from an operation whose result range it proves from those refinements (`spec/effects.md` Rule E3.6.d). Nothing is designed. The first step is taken (owner, 2026-12-23, Rule 6.3.3): the bounds of a signature may name its own parameters, so `clamp(lo, hi, x) -> i64 is between(lo, hi)` and an index below the size of an array are written as refinements, which are obligations and premises and no part of the type. Still open: an argument that is an expression (`xs.size()`, `n + 1`), a refinement in a field, in a `let` or in a type argument, and a type that carries its range. `docs/decisions/P10-indexed-types.md` (proposed) designs the direction: types indexed by erased values, equal where the prover shows it, and capabilities indexed by a value, whose index decides which types representation selection may choose; shapes before ranges.

**Pre-resolved deferrals (lift into the indicated spec doc when drafted):**

- **OQ7 → spec/properties.md (deferred in v0.4.5).** Function-body postconditions are **deferred to a future release** per `spec/properties.md` §3.3 (re-opened in v0.2.1 of that doc). The original v0.4.4 resolution — that `result` is implicitly bound to the return value inside fn-body `prop` declarations — is no longer normative; the worked example below is retained for reference but does **not** type-check in v0.4.5. When postconditions are reintroduced, this OQ will be re-resolved and the `result` binder restored.

  ```fixed
  fn sort(collection: ...) -> C is Sorted =
      prop resultSameSize: result.size == collection.size
      //                     ^^^^^^ implicitly bound to the fn's return value
      collection.foldRight(...)
  ```

**Carried over from `docs/plans/implementation-plan.md` (Open Design Questions, not resolved here):**

- Effect handler composition syntax (plan ODQ #6). Defer to `spec/effects.md`.
- FFI boundary semantics (plan ODQ #5). Out of scope for the type system spec.
- Error-message wording rules (plan ODQ #4). Implementation-side, not normative for typing.

## 12. Cross-references

| Document | What it adds |
|---|---|
| [`spec/syntax_grammar.ebnf`](syntax_grammar.ebnf) | All syntactic forms cited above |
| [`spec/quantities.md`](quantities.md) | QTT inference, erasure, linearity, FBIP |
| [`spec/effects.md`](effects.md) | Effect rows, evidence passing, handler semantics |
| [`spec/properties.md`](properties.md) | `prop` semantics, static verification, the falsifier `fixed falsify`, `forall`/`implies` |
| [`spec/pattern_matching.md`](pattern_matching.md) | `match → fold` desugaring, exhaustiveness |
| [`spec/memory_management.md`](memory_management.md) | Lifetime classes, regions, Perceus RC insertion, drop specialization; consumes §6.5 output |
| [`spec/compilation_model.md`](compilation_model.md) | Witnesses, choice points, binding at link, lock file, packages; consumes §5.1.1, §6.5, §8.4 |
| [`spec/diagnostics.md`](diagnostics.md) | `inspect`, `trace`, interpolation in diagnostic sinks (Rule 5.1.3) |
| [`docs/references/scala3-compiler-reference.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/references/scala3-compiler-reference.md) | Reference patterns from dotc — bidirectional typing, Recheck pattern |
| [`docs/plans/implementation-plan.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md) | Phase plan, open design questions migrated above |
