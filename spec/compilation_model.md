# Fixed Compilation Model

> Part of the [Fixed specification guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/specification.md) · [documentation guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/README.md).

**Status:** Draft v0.3.73
**Specifies:** how Fixed v0.4.4 source becomes code: the baseline version of every function, the travel form and the rest form of a value, immediates, accessors, witnesses, specialisation (clones, budget, score, mandatory cases), build modes, packages and the package ABI, visibility, satisfactions in a link unit, the interface and body tiers, and the application link (choice points, summaries, selection, the lock file, the profile file, clones at link, the type table).
**Last revised:** 2027-01-02
**Why this document exists.** Until v0.3 of `spec/memory_management.md` the compilation model was implicit: lowering monomorphised every function from `main`, and code that could not be monomorphised (higher-order code, separate compilation) was a special case handled by class witnesses. This document reverses the default. Every function has one **baseline** version that is polymorphic and passes witnesses, in the style of Neut. Specialised versions are an optimisation added where the compiler can identify the types, ownership and classes that matter. A package cannot know how the rest of the program uses an abstract type it declares, so a choice of representation that depends on that use is made when the application is linked, from summaries, and bound by the linker: **decide late, compile early** (§8). The decisions behind it are recorded in `docs/decisions/P1`–`P6`.

**Changes from v0.3.72.** Rules CM7.3 and CM8.7, as built (owner's request of 2027-01-01): a release link that cannot compile a function of a program again calls it as its package compiled it, and compiles the rest as one. Before, one such function was enough for every package to be linked as compiled. No program changes its result.

**Changes from v0.3.71.** New Rule CM7.3.a (owner's decision of 2027-01-01): with `--fuse-imports`, the compile of a package copies the functions of imported packages by which its lists fuse. Rule CM7.1.a: such a package is stale when one of the bodies it copied changes.

**Changes from v0.3.70.** Rule CM6.3, as built: the code of a package tests for an abort after it calls a function that it is given. Before, a package in which nothing aborts had no such test, and its code ran on after an abort of the caller's function, so some programs printed wrong results. A program of one source, or one that a release link compiles as one (Rule CM8.7), had no such fault.

**Changes from v0.3.69.** Rule CM5.5, as built: bounded self-inlining also expands a function that calls itself only through another one, as a closure that a `fold` builds does, and such a function may walk a list or a tree. A call left in its expanded body does the work of a leaf in its place. Before, every self-call had to be direct. No program changes its result.

**Changes from v0.3.68.** Rules CM5.5 and CM5.7: the flags `--no-local-clauses`, `--no-loans` and `--no-frame-reuse`, each of which turns off one optimization, for differential testing and measurement.

**Changes from v0.3.67.** Rules CM7.3 and CM8.7, as built (owner's request of 2027-01-01): a release link fuses lists and other data that cross from one package to another. The part `fuse` names the derived members of a package for it, and is of version 4.

**Changes from v0.3.66.** Rule CM7.1: the ownership contract of a function has `memberUses`, the members that it calls on values of its type parameters.

**Changes from v0.3.65.** New Rule CM8.9: a release link uses again what earlier links made, where all that it was made from is the same. Rule CM8.8.a, as built: the link writes each dispatch function once, in a module of its own. No program changes its result.

**Changes from v0.3.64.** Rules CM7.3 and CM8.7, as built: a release link compiles every program as one whose packages ship the Core that it needs for that, with codata or without. The part `link` of a body tier, which served programs without codata, is gone. No program changes its result.

**Changes from v0.3.63.** Rules CM7.3 and CM8.7, as built: a shipped body tier has the Core that fusion of codata needs, and a release link fuses the codata of all packages of a program, in generic functions too. No program changes its result.

**Changes from v0.3.62.** Rule CM7.1, as built: an interface says which package a data type, a capability or a type alias that its declarations name is from, if it is another one; before, only an effect had that, and an importer took another such name for a type parameter.

**Changes from v0.3.61.** Rules CM7.3 and CM8.7, as built: a shipped body tier may say what a release link needs to compile its package again together with its callers, and where every package of a program says so, and the program gains by it, `fixed link` does that. No program changes its result.

**Changes from v0.3.60.** Rule CM8.4: whether candidates give different results is read from what each of them rounds (`spec/type_system.md` Rule 6.5.5.a), for every capability. Before, the rule named `Decimal` and `ExactDecimal`. Rule CM7.1: the interface says of each satisfaction whether it rounds.

**Changes from v0.3.59.** Rule CM8.4: a choice point whose candidates give different results (`spec/type_system.md` Rule 6.5.5.a, the prelude's `Decimal` without `ExactDecimal`) is decided only by a pin; without one it is `E064`, class 16. The statement that results do not depend on the selection now names that exception.

**Changes from v0.3.58.** Rule CM5.5: the first round of a loop may be a function of its own, so that the later rounds do without a check that no value a round makes can fail. The body of a small function that builds cells may take the place of its call where a cell of the caller is free for it. A handler whose clauses resume may be built with no saved continuation. A `fold` of a list that the same function writes out may be built with neither the list nor the loops. Rule CM5.8: a clone that is not built for this has the reason `holds a helper`. No program changes its result.

**Changes from v0.3.57.** New Rule CM3.10: how a value of codata is held.

**Changes from v0.3.56.** Rule CM4.3: a package keeps its evidence plumbing, also where its own code looks no handler up; code of another package may. A handler that resumes elsewhere is a border (`spec/effects.md` Rule E7.8, item 5).

**Changes from v0.3.55.** Rule CM7.2, as built: the compile of an importer checks its satisfactions against the props of an imported capability. A prop with `implies` or `if` no longer makes an interface unreadable. The format of the interface is unchanged.

**Changes from v0.3.54.** The notes on the implementation name the files where they are now (`docs/plans/architecture.md`). No rule changes.

**Changes from v0.3.53.** Rule CM4.4, as built: the values of an `of` clause are no part of the type that code is made for, so types that differ in them share their code, and the hidden argument is not built. An interface has the value parameters of a data type with their defaults (Rule CM7.1); before, it left them out.

**Changes from v0.3.52.** Rule CM7.3: a shipped body says what the proof of a check that it does not have needs (`spec/quantities.md` Rule Q5.13.a).

**Changes from v0.3.51.** Rule CM5.5 (owner's decision of 2026-12-30): the code of a program holds only the functions that run, and what limits a function put in the place of its calls is the code its copies add, not the number of its calls. Neither holds for a library.

**Changes from v0.3.50.** Rule CM3.6, as built: a part of an array is copied as a block by one runtime function, `fx_array_part`, for every element. It replaces `fx_bytes_slice`, `fx_bytes_cons` and `fx_bytes_empty`. Rule CM4.3: an entry of `Sequencing.cons` takes nothing for the type of its tail, which is the satisfying type.

**Changes from v0.3.49.** Rules CM4.2 and CM4.3 (owner's decision of 2026-12-29): every entry of a capability table takes one `Cleanup of T` for each type parameter of the member's own. Before, a member that built a recursive type at such a parameter was `B005` in a package, and others lost their results at an abort. As built: a frame of a continuation (`spec/memory_management.md` Rule MM18) reads its fields by the sizes that the witnesses give; before, a `multishot` operation in code that serves all types read a wrong field after a value of several words. In a clone, a type `C of T` with `C` known is the known type at `T`; before, it kept its old argument, and the compiler stopped or read a value in a wrong form.

**Changes from v0.3.48.** Rule CM7.1: an entry of `nonMultishotRowVars` can name the type parameter of the value that is held.

**Changes from v0.3.47.** Rule CM3.9, as built: a closure loads its captures before it joins the words of a flat parameter, so the copies for known callbacks (`spec/memory_management.md` §10.6) are made for a callback that takes a tuple, a `Maybe` or a record as well. Before, such a loop called the closure at each step, and a lane with such a call was `E113`. §7: in a linked program, a member that the compiler makes for a library's type calls itself by its own symbol; before, `fold` of such a type did not end.

**Changes from v0.3.46.** Rule CM5.5, item 5 (new; owner's request of 2026-12-29): the clones that the lanes of a `par` need are built in every build mode. Rule CM4.3: a recursive nested function that is only called takes its captures as parameters, and no closure of it is built.

**Changes from v0.3.45.** Rule CM3.4 (owner's decision of 2026-12-29, which changes item 3 of P2): a clone may use a layout of its own for a private value, one that never leaves code compiled for that layout. Rule CM3.6 agrees.

**Changes from v0.3.44.** Rule CM3.6, as built: the packed array holds an element of any type but a resource: of several words, a reference, or an instance whose layout only its witness gives. Before, an element that was no immediate was `B005`.

**Changes from v0.3.43.** Rule CM4.5, as built: the body of a top-level `fn` or a constant fixes its choice point; a value of another type than the one taken for a bound is `B005`.

**Changes from v0.3.42.** Rules CM5.5 and CM5.7, as built: bounded self-inlining and dominating pure-call sharing for small deterministic scalar-returning self-recursive functions (ordinary recursion and fused `unfold`/`fold` recurrences alike), turned off with `--no-recursive-inline` for differential testing and measurement.

**Changes from v0.3.41.** Rule CM4.3: handler evidence is a persistent linked list of 6-slot `fx_header` cells (`effect`, `op`, `clause`, `next`, `rest`, `seq`) with O(1) counted snapshots and no handler frame pointer or prompt field; evidence plumbing is statically gated and stripped when unused (`DirectEvidence`, `stripUnusedEvidence`); yielding functions are split into continuation frames dispatched by per-site monomorphic `fx.resume.<site>` (whole-program) or link-tagged closures (`ClosureLink`, package mode).

**Changes from v0.3.40.** Rule CM7.1: the exported effect declaration carries its uniform `modifier` (`linear`, `affine`, `multishot` or null) and each operation its effective `resumption` contract (or null for abortive `-> !`) in interface JSON and in the SHA-256 declaration identity. The exported ownership contract carries `nonMultishotRowVars`, the row variables across which an owned resource stays live (Rule Q7.6.d).

**Changes from v0.3.39.** New Rule CM7.1.a (decision D6 of `docs/plans/incremental-compilation.md`, 2026-12-29): a compiled importer is stale when what it reads of an interface has changed, and not when a source or a body has. Rule CM6.7: adding a satisfaction to a type that importers know is an ABI change, unless its capability is of the same package.

**Changes from v0.3.38.** Rule CM5.9 (owner's decision of 2026-12-27): a constant that may diverge or abort is computed or an error; arrays are computed; `--constant-steps`; a limit on nested calls. Rule CM7.1: the interface has the value of every computed constant that is an integer or a truth value. The size of a `List` takes no position, since it performs nothing (`spec/stdlib.md` Rule S4.14.a).

**Changes from v0.3.37.** Rule CM5.5, item 1: the mandatory copies for known callbacks are made for `para` too, whatever the number of variants of its type.

**Changes from v0.3.36.** Rule CM4.1 (owner's decision of 2026-12-28): a value witness has no operation `copy`. Its one use was the shared entry of a `fip fn`, which does not exist (Rule CM5.5).

**Changes from v0.3.35.** Rules CM3.6 and CM3.9, as built: a read or a write of an array's element is emitted as a load or a store, where the code knows the element's type, and no longer a call of the runtime. An array holds any value of one word that counts no reference, a data type that is an immediate among them.

**Changes from v0.3.34.** Rules CM3.8 and CM3.9 are built, for data with any number of variants, in generic code and across packages, and are the default: a value has the size its type has, and `--no-flat-values` turns that off for measurement. Rule CM3.9: a field is in its cell if it has at most min(8, 32/n) words, for a cell of n fields. The earlier rule read the fields from left to right, so that a field's form depended on the types of those before it. Rule CM4.1: a witness has the size of its type and a printer. OQ-CM19 is closed: the limit of eight words is measured. Rule CM3.9 says that structure alone decides a layout, so that a wrapper costs nothing. Rule CM5.4, as built: the operations that build, read and match a value whose layout a witness decides count in `removed`, as the rule says of accessor calls.

**Changes from v0.3.33.** Rule CM3.9, as built behind a flag (`--flat-values`) for data types with one variant: where the words of a value travel together, and what the compiler refuses until generic code is built.

**Changes from v0.3.32.** Rules CM3.8 and CM4.1: the size of a type is computed by one function, built in the compiler and in the runtimes; a witness has the size, and the record of a size that only a run finds is kept until the program ends. Rule CM3.9: what a call in tail position between functions costs for a value of several words.

**Changes from v0.3.31.** Rule CM4.3 (owner's decision of 2026-12-27, `docs/decisions/P12-effect-rows.md`): a function value captures no evidence and takes none. It reads the current handlers (`spec/effects.md` Rule E7.8).

**Changes from v0.3.30.** Rule CM4.3: a generic function that is a value takes the hidden parameters of its own type parameters at each call (`spec/type_system.md` Rule 5.1.4). A member's own type parameter with a bound takes its tables too; before, a call of such a member through a table was `B005`. A closure that takes less evidence than the row it is expected with is adapted; before, it stopped the compiler. Two type parameters that print the same have an evidence entry each: before, one `Cleanup of T` served both, and the second value was released as if it had the type of the first. A nested generic function or lambda computes a layout that its own type parameters decide itself; before, `B005`.

**Changes from v0.3.29.** New Rules CM3.8 and CM3.9 (owner's decision of 2026-12-27, which reverses item 2 of P2): every value has a known size, and data of up to eight words that does not contain itself is no cell, in generic code too. A size follows the form of the type: a product adds, and a sum takes its largest variant and a tag, which it writes into patterns that the type's cardinality shows to be unused. Not built: until it is, Rules CM3.3 to CM3.7 and CM4.1 describe the compiler. Closes OQ-CM7.

**Changes from v0.3.28.** Rules CM6.3 and CM7.1, as built: the interface lists the entries of its tables that a public function may call, and a type is refused at an import only if it lacks one of those. An array has its own members in the table that it gives a function of another package.

**Changes from v0.3.27.** Rules CM4.3, CM6.3 and CM7.1, as built: a public function with type parameters takes, at the border of its package, the witnesses and tables of all of them, in the order of their names, and an importer passes them and the evidence of the function's row; the interface writes the bounds of type parameters. Rule CM4.3: a row variable is a type parameter without a witness.

**Changes from v0.3.26.** Rule CM7.1, as built: the object code of a package exports the body of each member that a public satisfaction gives, under a name of its own, and an importer calls it; before, an importer used the derived `==` or `show` in place of a written one. The interface also lists, for every `pub data`, its satisfaction of `Resource` or `AffineResource`, private or not (§6.2).

**Changes from v0.3.25.** Rules CM5.5 and CM5.7: every build mode makes the copies `F#kept[…]` that lanes need (`spec/memory_management.md` Rule PR8.2.a), since without them a `par` could be an error in one mode and not in another.

**Changes from v0.3.24.** New Rule CM5.9 (owner's decision of 2026-12-26): the compiler computes the value of a constant. Rule CM6.2: `pub let`. Rule CM7.1: how the interface has a constant.

**Changes from v0.3.23.** Rule CM8.8.a, as built: in a program compiled from its source a dispatch function has the closures that can reach its calls (`spec/memory_management.md` Rule PR5.6.a); the link of packages goes by the kinds alone.

**Changes from v0.3.22.** Rule CM8.8.a, as built: the link gives the closures of packages their tags and writes their calls. A package's object code lists its closures, not its interface (Rule CM7.1), so changing one is no change of the interface's hash. The link compiles all packages and the runtime as one module (§8). Rules CM3.3 and CM4.2: no closure holds a code pointer.

**Changes from v0.3.21.** Rule CM8.8 and new Rule CM8.8.a (the owner's decision of 2026-12-26): closures take tags as variants do, one for each closure body, and the application link writes the functions that call them, so an executable has no call of unknown code but through a capability table. Rule CM7.1: the interface lists a package's closures. Rule CM4.2: only a package's object code has closures with two code pointers.

**Changes from v0.3.20.** "The runtime's data and the target": the frame area the IR names is thread-local, for parallel lanes (`spec/quantities.md` Rule Q5.13).

**Changes from v0.3.19.** Rule CM3.6, as built: the runtime function `fx_array_set_slot` is gone, since `set` is a store with no test (`spec/stdlib.md` Rule S4.16.c).

**Changes from v0.3.18.** Rule CM5.5: small functions compiled in the place of their calls are named beside the copies, charged nothing.

**Changes from v0.3.17.** Rule CM3.6, as built: the runtime function `fx_array_at_slot` is gone, since a tested read is the prelude's `at` (`spec/stdlib.md` Rule S4.16.b).

**Changes from v0.3.16.** Rule CM5.5: the copy `F#kept[…]` for a value its callers keep (`spec/memory_management.md` Rule PR8.2.a) is named beside the other borrowing copies, charged nothing; Rule CM5.7: `--no-specialise`, `--budget 0` and `--no-ownership-clones` build none.

**Changes from v0.3.15.** Rule CM3.6 states what is built of it: the packed array takes its stride from the element's witness in baseline code. Rule CM5.4: such a read or write of an element counts in `removed`.

**Changes from v0.3.14.** Rule CM4.3 covers cleanup evidence for suppressed resources. Rule CM7.1 requires release entry points and portable suppression and projection contracts.

**Changes from v0.3.13.** Rule CM5.5: the borrowing copy `F#lend` of a `fip fn` (`spec/memory_management.md` Rule MM18.3) is named beside the region copies: built in every mode, charged nothing (as built).

**Changes from v0.3.12.** The owner's ruling on question 70-1 (item 71), Rule CM5.5 item 2: a `fip fn` has no shared entry; a call that would need one is refused.

**Changes from v0.3.11.** Item 62, the region step, §5.5: the copies a `fip fn`'s region needs are not clones, built in every mode, uncharged.

**Changes from v0.3.10.** The owner's decision of 2026-12-16 ("compositional fip: A"; item 62, second step), Rule CM5.5 item 3: the clones a function that a `fip fn` reaches requests are mandatory too, on the type axis and the ownership axis.

**Changes from v0.3.9.** The owner's decision of 2026-12-16 ("compositional fip: A", Q2; item 62), §4.3: a nested `fip fn`'s direct copy owns every parameter (`spec/memory_management.md` Rule MM18.1.a).

**Changes from v0.3.8.** The owner's decision of 2026-12-16 ("1c: A"; the coordinator's queue, item 53c), §4.3: a nested function that is not generic calls itself by name directly, not through its closure, and so does a function nested in it that names it.

**Changes from v0.3.7.** Applies decision P8 (`docs/decisions/P8-pbt-repositioning.md`) as the owner amended it on 2026-11-25 (`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-25, evening): the test build becomes the falsifier build of `fixed falsify`, which keeps property-based testing compiler-owned (Rules CM3.2, CM5.2, CM7.2, §8); measurement moves to `fixed bench`, `fixed test` and instrumented runs (Rule CM8.6); `fixed verify` is retired (Rule CM8.2).

## 1. Scope

This document specifies:

- The baseline version and its roots (§3).
- The travel form, immediates, the rest form, accessors, and the rule that a clone changes the layout of private values only (§3.3–§3.7).
- Witnesses: value witnesses, capability tables, hidden parameters, result witnesses, the convention of calls through a table (§4).
- Specialisation: what a clone is, the budget, the score, mandatory specialisations, build modes (§5).
- Packages: visibility and the public surface, floor entries, exported versions, symbol names, satisfactions in a link unit, what is and is not an ABI change (§6).
- The interface tier, including usage summaries, and the body tier (§7).
- The application link: choice points, binding by the linker, selection, the lock file, the profile file, clones at link, and the link-time type table (§8).

It does **not** specify:

- The on-disk encoding of the interface and body tiers, the lock file and the profile file (OQ-CM2).
- Binding at load time (shared libraries, plug-ins) and symbol versioning beyond the naming rule of §6.5.
- How measurements are collected by `fixed bench`, `fixed test`, and PGO (`spec/properties.md` Rule P7.9). §5 and §8 only say how they are used.
- The surface of satisfaction names and `using` (`spec/type_system.md` Rule 8.4), and the diagnostic sinks `inspect` and `trace` (`spec/diagnostics.md`).
- Lifetime classes, regions and reference counting — `spec/memory_management.md`. Demands and ownership — `spec/quantities.md`. Cost contracts — `spec/cost.md`.

## 2. Dependencies and prior art

- `spec/type_system.md` — §4.1 (type variables), §5.9 (phantom parameters), §6.5 (representation selection; Rule 6.5.5, disambiguation), §7.3 (`of` value parameters), §7.4 (derived members), §8 (`satisfies`; Rule 8.4, satisfactions and `using`; Rule 8.4.a, the satisfaction is part of the type).
- `spec/quantities.md` — §4.1 (demands), §9.3 (versions).
- `spec/memory_management.md` — §3 (classes), §7 (destinations, value witnesses), Rule PR3.1 (cell layout), Rule PR5.6 (closure entries), §18 (`fip`), §20.2 (signature facts).
- `spec/effects.md` — §7 (evidence passing), Rule E7.8 (handlers of a function value).
- `spec/properties.md` — §7 (verification, statuses), Rule P7.4 (cache), Rule P7.8 (the two lanes), Rule P7.9 (measurement and PGO).
- `spec/cost.md` — cost contracts that travel in the interface tier; viability (Rule CT8.1).
- `spec/diagnostics.md` — Rules DG3.1–DG3.6 (diagnostic sinks; Rule DG3.6, what is printed for a value).
- `spec/reports.md` — Rule RP3.3 (counters, the demand side of measurement).

Prior art, cited from general knowledge and **not** re-checked against the sources for this draft (unlike the list in `spec/memory_management.md` §2):

- vekatze, Neut — a type is compiled to a closed function `exp(selector, v)` that discards or copies a value; polymorphic code is compiled once and receives it. The model for §4.1.
- Swift — generic code is compiled unspecialised against witness tables and value witnesses; specialisation is an optimiser pass; a resilient library hides layouts, and `@inlinable` exposes a body to importers. The model for §5 and §6–§7.
- GHC — dictionary passing as the compilation of type classes; unfoldings in interface files allow cross-module specialisation.
- van Oortmerssen, Lobster — one fallback version for large functions instead of one copy per ownership combination. Subsumed by the budget of §5.3.
- LLVM ThinLTO — per-module summaries combined at link into a whole-program decision without whole-program compilation. The model for §8.3.

## 3. The baseline

### 3.1 Baseline version (Rule CM3.1)

Every function, method body, derived member (`spec/type_system.md` §7.4) and closure body that is reachable from a root (§3.2) has exactly one **baseline version**. The baseline version:

1. is compiled once, for all instantiations of its type parameters;
2. receives a witness for each type parameter (§4) and operates on values of parameter type through it;
3. is the **shared** version in the sense of `spec/quantities.md` Rule Q9.3: it is correct for arguments the caller does not exclusively own, and reuses a `Heap` cell only after a runtime `rc == 1` test (`spec/memory_management.md` Rule PR6.3);
4. is correct for every lifetime class of its owned parameters, which it handles through the value witness (§4.1).

The baseline version is always a correct callee. Every other version of the function (§5) is an optimisation and must behave as the baseline does (Rule CM5.2).

A `fip fn` is the one exception to item 3: see Rule CM5.5. The baseline version of a private function is not emitted when every call of it uses a clone (Rule CM6.2); it is still the reference that those clones must match.

### 3.2 Roots (Rule CM3.2)

The roots of a package are:

- `main`, if the package has one;
- every declaration in the package's public surface (Rule CM6.2);
- in the falsifier build of `fixed falsify`, every `prop` body the falsifier runs (`spec/properties.md` §4.1).

Code that no root reaches is not compiled. A package with `main` and nothing marked `pub` therefore compiles exactly the code `main` reaches, as before.

### 3.3 The travel form (Rule CM3.3)

*(A value of a data type may travel in up to eight slots, or as the address of them: Rule CM3.9. This rule is about each of those slots, and about every value of one word.)*

A **slot** is 64 bits wide on every target. A value **travels** in one slot: in a register, as an argument or result, and as an argument or result of a closure call or of a call through a capability table. The slot is the value's **travel form**.

- An **immediate** (Rule CM3.5) travels in the slot itself.
- Any other value is a **reference**: the slot holds a pointer to the value, which lives where its lifetime class puts it (`spec/memory_management.md` §3).

The slot is the form of a value in three places:

1. a value of type-parameter type in a baseline version (variables, arguments, results);
2. every payload field of a data cell (`spec/memory_management.md` Rule PR3.1);
3. an argument or result of a call through a capability table (§4.2) or a closure.

How a value is stored inside a flat container or inside an immediate is its rest form (Rule CM3.6), not its travel form.

**Widening.** Moving a value from its rest form into a slot widens it; moving it back narrows it. A signed integer is sign-extended into the slot and an unsigned one zero-extended; `bool` is 0 or 1; `char` is its code point, zero-extended; `f64` is its bit pattern; `f32` is its bit pattern, zero-extended; `()` is 0; an immediate data type instance is its bits as Rule CM3.5 lays them out, zero-extended. Narrowing keeps the low `width` bytes (Rule CM3.6).

*(Changed by the build of the width witnesses, 2026-11-25.)* Code that reads a field of type `A` out of an immediate it knows only through `A`'s witness (Rule CM3.7) knows the field's width but not whether it is signed, so it widens the field by zero extension, whatever its type. The bits above `width` of a slot of a signed integer type are therefore not fixed: code that knows the type reads such a slot by narrowing it, which keeps the low `width` bytes, and never by its 64 bits. An immediate's slot keeps its high bits zero in every case, because its fields are stored narrowed (Rule CM3.5).

The width is 64 bits on 32-bit targets too. `i64`, `u64` and `f64` are then immediates everywhere and a data cell has the same layout on every target. The price on a 32-bit target is four unused bytes in every field that holds a reference. *(Changed by the owner's decision on the closure layout, round of 2026-11-25.)* A pointer in a slot (a reference, a witness, a table) is its address zero-extended to 64 bits: code and the runtime store it as a full 64-bit value, so a slot's upper half is zero on a 32-bit target, and read it back by keeping its low bytes. Emitted code reads it by a load of pointer width at the slot's address, which takes those low bytes on a little-endian target; every target the compiler supports is little-endian, and a big-endian target would need a 64-bit load followed by a truncation (accepted by the owner, 2026-11-26: the explicit form cost one more instruction for each step of a loop on the 64-bit targets). A capability table entry is a pair of `ptr`, and a witness's `dup` and `drop` are `ptr`: these records are not slots and take the target's pointer width, and emitted code reaches them by field index, never by byte offset, so the same IR builds for a 32-bit target.

**The runtime's data and the target.** The IR names the runtime's globals it reads (the first scratch stack's area `fx_frame_a`, the witnesses `fx_w_imm1` to `fx_w_imm8` and `fx_w_ref`) in the generic address space. The stack's area is thread-local, one for each lane; a build for `amdgcn`, which runs one lane, names it as an ordinary global. On `amdgcn` the device runtime defines them in device address spaces, and `llvm-link` casts the IR's references, so the same IR text serves that target too. That target (`fixed ship --target=amdgcn`) runs one work item with a device arena, buffers `Console` output for the host, and builds every program the host builds; it refuses only `--stats` and checked builds, with `B004` (`spec/memory_management.md` Rule MM16.4).

### 3.4 A clone changes the layout of private values only (Rule CM3.4)

*(Changed by the owner's decision of 2026-12-29, `docs/decisions/P2-baseline-and-clones.md`, "Decision 3 changed". The rule had said that cloning never changes a layout.)*

A value that code of another version can meet has one memory layout, the same in the baseline version and in every specialised version of a function (§5). The layout of a type changes only through **representation selection** (`spec/type_system.md` §6.5, §8 of this document), and the selected representation of a value is identified by its witness (§4).

A value is **private** to a specialised version, or to a group of them, if the compiler has proved that only code compiled for its layout ever reaches it: it is not passed to or returned from any other code, not stored in a value that other code can reach, and not handled through a witness, a table or a closure's generic entry. A specialised version may lay out a private value as it likes, or not store it at all. Where the proof fails, the value has the layout of its type. This is a permission: no program can count on it or observe it, except in its cost.

As built, one thing uses it: a `Frame` cell that only code compiled for its layout reaches has no count word (`spec/memory_management.md` Rule MM3.1).

Consequences, for a value that is not private:

- A value built by a clone can be passed to a baseline version, and the reverse, with no conversion. The decision to clone one function never forces a decision about its callers or callees.
- A clone may keep an immediate of known type in a narrower register and widen it when it stores the value in a slot. That is not a layout change.
- Whether an instance is an immediate, and its rest form, are pure functions of the type and the witnesses of its arguments (Rules CM3.5, CM3.6). A clone, where the arguments are constants, and the baseline, where it reads them from witnesses, apply the same function and therefore agree.
- `List of u8` built from the declared `data List` is a cell with the same words for its element in every version: one slot for a `u8`, and by Rule CM3.9 six for a record of six words. A dense layout for a sequence of `u8` is a different representation, a satisfier that selection picks (Rule CM3.6), with its own witness.

**Reference map.** `drop` on a cell must not depend on which instantiation built it. The descriptor of a cell therefore records which payload slots hold counted references (`spec/memory_management.md` Rule PR3.1). For a slot of parameter type the entry comes from the value witness (`kind`, §4.1) when a baseline version builds the cell, and is a constant in a clone. Cells stay self-describing: `drop` needs no type information.

### 3.5 Immediates (Rule CM3.5)

A primitive value whose type has at most 64 bits (`bool`, `char`, `()`, every integer type up to 64 bits, `f32`, `f64`) is an immediate. So is an instance of **any** data type, parameterised or not, that holds no reference and fits in 64 bits. An immediate travels inside the slot: it has no cell, no header and no count.

The rule, *provisional* (OQ-CM13):

- A data type instance is an **immediate** iff no field of any variant is a reference, and `tag + max over variants of (sum of field widths) ≤ 8` bytes, where `tag` is 1 byte when the type has more than one variant and 0 otherwise, and the width of a field is the `width` of its type (Rule CM3.6).
- **Bit layout.** The tag, if any, sits in the low byte. The fields of the variant follow in declaration order, each at its width, from the byte after the tag (from byte 0 when there is no tag), with no padding. Unused high bits are zero.
- The **width** of an immediate instance is its size, as above, rounded up to 1, 2, 4 or 8 bytes. A type with no field and one variant has size 0 and width 1.
- A field whose type is always a reference (`String`, a closure, a type that is statically a cell) makes the type **statically a cell**. Every recursive type is statically a cell: a type is **recursive** when the declared types of its fields reach it, directly or through other data types. *(Made precise 2026-11-25.)* A type that is not recursive is laid out at each level where it is nested in itself: `Maybe of Maybe of u8` is an immediate of 3 bytes (`imm4`), as the witness of `Maybe of A` at `A = Maybe of u8` gives it (Rule CM3.7); it was a cell before the width witnesses were built.

```fixed
data Order: Less | Equal | Greater              // tag only: size 1, imm1
data Rgb: Rgb(red: u8, green: u8, blue: u8)     // one variant, no tag: size 3, imm4
data Pair of (A, B): Pair(first: A, second: B)  // Pair of (u8, u16): size 3, imm4
                                                // Pair of (u64, u8): size 9, a cell
                                                // Pair of (String, u8): a cell
```

For a parameterised type, the rule is a pure function of the witnesses of its arguments: a field of parameter type is a reference when the argument's witness is `ref`, and otherwise has the argument's `width`. Code that knows the type but not its arguments computes the layout from the witnesses it already receives (Rule CM3.7). A field whose type is a choice point (Rule CM8.1) has the width of the chosen type, known at link.

Data that is not an immediate, does not contain itself and has at most eight words is covered by Rule CM3.9. That rule also takes the tag byte away from an immediate that has a pattern to spare: `Maybe of bool` is then one byte and not two.

Equality of two immediates of one type is not equality of their bits unless the type's `Eq` says so; the zero high bits only make the bits canonical.

A signed field is stored as its low bytes and read back by truncation to its type (and sign-extended when widened into a slot, Rule CM3.3); an `f32` is stored as its bits. An immediate, or a slot in a baseline version, that is the payload of an abortive operation travels as its 64 bits in the runtime's pointer-sized payload field, which the runtime never reads. The rule does not say what a type with more than 256 variants is, whose tag does not fit the low byte; the implementation makes it a cell (OQ-CM13).

**Parameterised types.** The rule applies to every instance of a parameterised type, in clones and baseline versions alike: at known arguments (`Tuple of (u32, u32)` is an immediate of width 8, `Maybe of u8` of width 2, `Maybe of u64` a cell) where the code knows them, and through the witnesses of the arguments where it does not (Rule CM3.7). The owner's interim rule of 2026-11-24, under which one reachable baseline version made every instance of such a type a cell in the whole program (`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 13), ended when the width witnesses and the accessors were built.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 6.

The rule loses two things, accepted until a program shows they hurt: narrow fields are not packed inside a value that must be a cell (the allocator's rounding absorbs most of it), and nothing wider than 64 bits is an immediate. Rule CM3.9 takes the second back.

### 3.6 Rest form and `width` (Rule CM3.6)

The **rest form** of a value is how it is stored inside a flat container or inside an immediate. It is separate from the travel form (Rule CM3.3).

- Every value witness has a **width**: 1, 2, 4 or 8 bytes. The width of a primitive type is its size (`bool`, `i8`, `u8` and `()` 1; `i16`, `u16` 2; `char`, `i32`, `u32`, `f32` 4; 64-bit types 8). The width of an immediate data type instance is given by Rule CM3.5. The width of a reference is 8 (the pointer).
- A **flat container** (for example a packed array, a satisfier of `Sequencing`) stores each element at its width. The stride comes from the element's witness in baseline code and is a constant in a clone.
- Storing an element narrows its slot to its width; loading it widens it again (Rule CM3.3).

As built, the prelude's packed array (`spec/stdlib.md` Rule S4.16.c) holds an element of any type but a resource. What one element is, is a number: its bytes in the low 8 bits, and from bit 8 on the map of the references among its words. A clone, which knows its element's type, has the loads and stores itself. Baseline code takes the number from the element's witness (`fx_w_element`) and reads and writes an element through `fx_array_get_slot` and `fx_array_put_slot`, which take the witness.

- An immediate (Rule CM3.5) is stored at its width.
- An element of several words (Rule CM3.9) takes them all, 8 bytes each, one after the other. Its narrow fields are not packed.
- A reference takes 8 bytes. An array of elements with references says so in its header (`spec/memory_management.md` Rule MM16.3), so its drop needs no type.
- A read borrows the element from the array, as a field read borrows from a cell; a write takes the value over and drops the one that was there. A copy of a shared array counts each reference in it once more.
- A **part** of an array (`tail`, `cons`, `trim`, the copy before a write) is a new array, made by `fx_array_part` from the number that says what an element is. It copies whole elements as one block, so it needs neither their type nor their fields. Where the old array is held alone, its references move and are not counted.
- A **resource** is refused, since an array runs no release: `B005` where the element's type is known, and `E085` where generic code would keep one (`spec/quantities.md` Rule Q7.6.b).

A data cell is not a flat container: its payload fields are slots (`spec/memory_management.md` Rule PR3.1).

**Density by selection.** A dense sequence is a satisfier (a packed array) that the selector picks at link when usage favours it (Rule CM8.4). The compiler never repacks the cells of another type. This keeps one layout per type for every value that is not private (Rule CM3.4), so a value needs no conversion when it passes between code that knows its type and code that does not.

### 3.7 Accessors for layouts not known at package compile (Rule CM3.7)

A package constructs and reads a data type through **accessors**, per-type entry points, when the layout of the type is not known when the package is compiled. There are two kinds:

1. **Choice-point layouts.** The layout depends on a choice point (Rule CM8.1), for example a field `red: N is Numeric`. The accessors (`Color.RGB.make`, `Color.red`) are generated by the link step once the choice is made (Rule CM8.2).
2. **Parameterised layouts.** A parameterised type that could be an immediate for some arguments (Rule CM3.5). The accessors take the argument witnesses (`Pair.make(a, b, wA, wB)`, `Pair.first(p, wA, wB)`) and compute the layout from them. For a type with more than one variant they include `T.variant(x, witnesses)`, which returns the index of `x`'s variant: from the low byte of the slot when the instance is an immediate, and from the cell's tag less the type's base (Rule CM8.8) when it is a cell. A `match` in generic code reads the variant through it (`spec/pattern_matching.md` §8.4).

A call through an accessor in baseline code costs one direct call per construction or field read; this is accepted as a cost of development builds. A clone inlines the accessor. A type whose layout is statically known (every field's type known, or the type statically a cell) has no accessors, and code uses its fields directly.

**How baseline code holds an open instance (built 2026-11-25).** *(This is the form without flat values. With them, the default, an instance of any size is held so, a slot or the address of its words, and its witness and its fields come from the runtime: Rule CM3.9, "As built".)* An **open instance** is an instance of a parameterised type whose arguments mention a type parameter of the code that holds it (`Maybe of A`, `Tuple of (u8, B)`, `Maybe of Tuple of (A, B)`), and that some arguments would make an immediate: no field is always a reference, the type is not recursive, and the tag plus the largest variant, counting a byte for each field whose width an argument decides, fits 8 bytes. Any other instance is statically an immediate or statically a cell, and code uses it as Rule CM3.5 and Rule CM3.3 say.

- **Its witness.** The instance's value witness (Rule CM4.1) is computed, not passed: on entry to a function that uses it, as soon as the witnesses it depends on are bound (the function's hidden parameters, or a closure's captures, or a table's arguments once loaded). It is Rule CM3.5 applied to the witnesses of the fields' types: each field takes `size(w)` bytes, the width of `w` if `w` is an immediate's and 9 if it is `ref` (so that any sum with a reference exceeds 8); the instance's size is its tag plus the largest variant's sum; the witness is the member of the family that fits that size, `ref` above 8 bytes. A field whose type is known contributes its width as a constant, and one whose type is itself an open instance contributes that instance's computed witness. So the witness depends only on the arguments' witnesses, and a clone, which knows the arguments, and a baseline version, which reads their witnesses, find the same layout (Rule CM3.4). Code that only passes the instance on (as an argument of type `T` to another generic function) passes this witness.
- **Its travel form** is a slot (Rule CM3.3), handled through that witness as a value of a type parameter is: `dup` and `drop` call it, a cell built with such a field takes the field's reference-map bit from its `kind` (Rule CM3.4).
- **Construction** tests the witness. If it is an immediate's, the bits are built at run time: the tag in the low byte if the type has more than one variant, then each field narrowed to its size at its offset, the offset being the tag plus the sizes of the fields before it; else the cell is built as it is at known arguments. The value is the same slot either way.
- **A field read** takes the size of each field before it from its type's witness, then reads the field at that offset out of the slot, zero-extended (Rule CM3.3), if the instance's witness is an immediate's, else the payload slot of the cell, borrowing the value as a field read of a cell does. Where the type has more than one variant, the read is inside the branch of a `match` on that variant.
- **A `match`** reads the variant from the low byte if the witness is an immediate's, else from the cell's tag (`spec/pattern_matching.md` §8.4).
- **Reuse** (`spec/memory_management.md` §11; owner's choice of 2026-11-25). A constructor pairs with a dead value as at known types, by the payload slots its variant has as a cell: an open instance pairs with another of any arguments, or with a value that is statically a cell, when the variants have as many fields. The token of a dead open instance is taken only where its own witness says it is a cell; where it says immediate there is no cell and the token is null. A cell has one payload slot per field (Rule PR3.1), so a token taken from a cell always fits a constructor with as many fields, and no proof about the new value's witness is needed (under Rule CM3.9 the word counts are compared instead): where the new value is an immediate, its constructor builds the bits and the token is released; where it is a cell and the token is null, the constructor allocates.

*(Author's choice, 2026-11-25.)* The accessors are not entry points generated per type: each is one routine of the runtime (`fx_w_size`, `fx_w_fit`, `fx_imm_put`, `fx_open_get`) that takes the sizes and offsets the caller computes from the witnesses, inlined where the runtime is linked into the program as bitcode. This needs only what the type's declaration says (its fields' types, in the interface tier, Rule CM7.1), and Rule CM3.5 is the same for every type, so the code that holds the instance can apply it. Whether a public type's accessors must still be symbols of its package, so that a package compiled against an older interface keeps working when the type's layout rule changes, is open (`docs/plans/implementation-plan.md`, Phase 4.2, item 6).

Accessors are public symbols only for a `pub data` type. The package that declares a private data type reaches its fields itself and may inline the computation of the second kind; it still needs accessors of the first kind for a field whose layout depends on a choice point bound at link (Rule CM6.2).

### 3.8 Every value has a known size (Rule CM3.8)

*(Owner's decision of 2026-12-27.)* Wherever code handles a value, it knows how many words the value has and which of them are counted references. Where the knowledge comes from depends on the type:

| Type | Its size is |
|---|---|
| Known where the code is compiled (`u64`, `Wave`) | a constant |
| A type parameter (`A`) | read from the witness that the code receives for it (Rule CM4.3) |
| Built from type parameters (`Pair of (A, B)`, `Maybe of A`) | computed from their witnesses: a product adds, a sum takes the largest and a tag (Rule CM3.9) |
| A choice point (`-> is C`, a field `N is Numeric`) | read through the symbol of the choice point's witness, a constant once the application is linked (Rule CM8.2) |
| Data that contains itself, at the place where it does | one word, a reference |
| A phantom parameter | not needed: there is no value of it |

- There is no other case. Code that would handle a value whose size none of these gives is a defect of the compiler and stops the compilation. The compiler never guesses a size and never takes a pointer in place of a missing one.
- A type parameter that is only in values which are references whatever it stands for decides nothing: `Raster of A`, two numbers and an array of `A`, has three words in all code, and its size is a constant there.
- The size of a type is a function of the sizes of its arguments and of nothing else, so code compiled once for all types and code compiled for one type find the same number (Rule CM3.4).
- To compute a size needs no code for the type: it is a count, a map of at most eight bits, a width and the spare patterns of Rule CM3.9 (a place and two numbers).

Proved for a model of the rule: `size` gives a size for every type, of one to eight words (`size_small`), and gives the same for generic and for known code (`size_subst`), both in `formal/Fixed/Layout.lean`. The compiler (`Size.scala`) and both runtimes (`fixed_rt_shared.h`) are tested to give the model's size for each type of one list.

### 3.9 Flat values (Rule CM3.9)

*(Owner's decisions of 2026-12-27. `docs/plans/flat-values.md` has the steps and what they showed.)* A value of a data type that does not contain itself and takes at most eight words is its fields, and its tag if it needs one. It has no cell, no header and no count, in any code.

**The size follows the form of the type.** A data type is a sum of products. Its cardinality is computed over that form (`spec/reports.md` Rule RP4.1), and so is its size:

| | Cardinality | Size |
|---|---|---|
| Product (the fields of a variant) | multiplies | adds |
| Sum (the variants) | adds | the largest variant, and a tag |
| `Maybe of A` | 1 + \|A\| | the size of `A`, and a tag unless `A` has a pattern to spare |

**Spare patterns.** The two meet where a type has fewer values than its bits can tell apart. A `bool` has 2 values in a byte, so 254 patterns are left. The size of a type therefore says also which patterns no value of it has: a place, the first of them and how many. A sum numbers the values of its small variants there and needs no tag.

- A primitive type leaves what its count leaves in its highest byte: `bool` 254, `char` 255, the integers and floats none.
- A **reference** leaves 256: the addresses of the **marks**, static cells of the runtime that stand for nothing else. A `dup` or `drop` of a mark does nothing, as for any static cell (`spec/memory_management.md` Rule PR3.2.a), so code that shares or drops the value needs no test for them.
- A product leaves the patterns of the field that leaves most. A sum leaves those that it did not use, so `Maybe of Maybe of bool` is one byte too.
- Every size has room for the type's cardinality beside its spare patterns (`count_fits`). A type with a parameter has the count and the spare patterns as functions of its argument's, and generic code reads the latter from the witness.

**Size of a product.** The first of these that fits:

1. An immediate, if no field has a reference or several words and their widths together are at most 8 bytes (Rule CM3.5).
2. The words of the fields, in the order of declaration, if they are at most **eight**. An immediate field takes one word.
3. One word, a reference to a cell with the fields.

**Size of a sum.** A variant is **small** if its values are the numbers from 0 on in one byte: a variant without fields has one value, one with a `bool` field two. The first of these that fits:

1. If all variants are small and have at most 256 values together, one byte that numbers them all. `Order` has 3 values.
2. If all but one are small, the size of that one, if it has as many spare patterns as the others have values.
3. A tag byte and the largest variant, if that is an immediate.
4. A tag word and the variants over one another, if that is at most eight words. Two variants are never there at once, so they use the same words. Each field goes to the first place where its references lie on words that are references in the variants before it, and its other words on others. So one map serves all variants, and a field's words stay together (`place_ok`). A word that is a reference and that the variant does not use holds a mark.
5. One word, a reference to a cell. So is a type of more than 256 variants that neither 1 nor 2 fits.

A type that contains itself is a cell, since its size would be greater than itself (`endless`). The limit of eight words is 512 bits (64 bytes) on every target: a word is the 64-bit slot of Rule CM3.3, also where a pointer has 32 bits, so a type has one layout on all of them. The number is measured: with four words the MRI kernel takes 30 % more cycles, and sixteen words make no program of the benchmarks faster (`docs/plans/flat-values.md`).

```fixed
type Image = Grid of f64                        // the prelude's Raster: two u64 and an array, 3 words, the third counted
data Wave: Wave(re: Image, im: Image)           // 6 words, the third and the sixth counted
data Pair of (A, B): Pair(first: A, second: B)  // Pair of (Wave, u64): 7 words
                                                // Pair of (Wave, Wave): 12 words, so a cell of 12 words
```

| Instance | Size | Why |
|---|---|---|
| `Maybe of Wave` | 6 words | `Nothing` is a mark in the third word |
| `Maybe of String` | 1 word | `Nothing` is a mark |
| `Maybe of u64` | 2 words | a `u64` has no spare pattern, so there is a tag |
| `Maybe of bool`, `Maybe of char` | 1 byte, 4 bytes | the count leaves room |
| `Parsed of String` | 1 word | its error has 2 values, two marks |
| `Outcome of (Wave, String)`: `Good(Wave)` or `Bad(String)` | 7 words | a tag; the string lies on the first array of the `Wave` |

**One layout everywhere.** Such a value has the same words in a variable, in another record, in a cell (a list's node, a variant with fields) and in a closure's captures. Moving it between code that knows its type and code that does not converts nothing. A cell's payload is the words of its fields, one after the other, and its reference map has a bit for each word (`spec/memory_management.md` Rule PR3.1).

**Structure alone decides the layout.** The words of a value follow from the variants of its type, in the order of declaration, and the sizes of their fields. The names of the type, of its variants and of its fields have no part in it. So two data types of one structure have one layout, and data with one variant of one field has the layout of the field, its spare patterns too (`wrapper_free`): a wrapper costs nothing. This is about the layout only. The types stay different types, each with its own satisfactions, and a value of one is no value of the other.

- **A cell's map has 32 bits.** In a cell of `n` fields, a field is in place if it has at most min(8, 32/n) words, and else it is a reference to a cell of its own. So up to four fields are always in place, and one of six words is in place among up to five. Whether a field is in place follows from its own size and from `n` (`stored_alone`), so generic code decides it for each field alone. A cell with at most 32 fields never passes its map, whatever its type arguments are (`stored_fits`), and `B005` depends on the number of fields only. The fields of a closure are its captures.
- **A field's position** is the number of words before it. It is a constant up to the first field whose size a parameter decides, and a sum after that.

**A `match`** reads the variant from the tag, or from the spare patterns: the value there is one of the marked numbers, whose place in the order says the variant and its field (`locate_number`), or it is the large variant (`read_full`). A type with one variant is not tested.

**Code that knows the type** holds each word in a variable of its own. Arguments, results and the variables of a loop are then registers.

**Code that does not** treats a value of a parameter's type as follows:

- If the witness says one word, as today: the value is in a slot.
- If it says more, the code holds the address of the value's words. The caller owns that storage and does not write to it while the call runs. A result is written to storage that the caller gives, which is never that of an argument: `x = f(x)` would otherwise overwrite what `f` still reads. No value has more than eight words, so 64 bytes are enough for any, and the size of an activation is a constant.
- To store the value in a cell or in another record copies its words, as many as the witness says.
- A loop has one storage for each variable, from the entry of the function on, and fills it again in each round. No address of it outlives the round, since storing a value copies its words. A jump writes the new values to a second storage and then to the variables, since `f(b, a)` written directly would lose one of them (`straight_wrong`, `jump_ok`).
- A call that passes on the caller's own storage is no jump to other code, as its frame has to stay until the call returns. So a loop of several functions that call each other in tail position with such values has one frame (`spec/memory_management.md` Rule PR8.2).

Calls through a closure or a capability table follow the same rule (Rules CM4.2 and CM8.8.a).

**Counts.** The value has none of its own. To share it counts each reference among its words once more, and to drop it drops each of them. So a record with several references costs more to share than one cell would. A record that is only read is borrowed and costs nothing.

**Reuse.** There is no cell to reuse for a flat value, and a program that updates a record in a loop writes no memory for it. A cell is reused for another with the same number of words. Where a parameter decides the number, the code compares the two at run time, once (`spec/memory_management.md` Rule PR6.2).

**An abort's payload** of more than one word is put in a cell for the way to its handler (author's choice, 2026-12-27; open to measurement).

**As built.** The rule is the default, in programs and in packages. `--no-flat-values` turns it off, for measurement: data of more than 64 bits is then a cell, as Rules CM3.3 to CM3.7 say without this one. Packages compiled with the flag and packages compiled without it pass a record in different ways, so the link refuses to join them.

- Between functions that call each other directly and know the type, each word of an argument is an argument, and the words of a result are returned together, in registers where the target has enough.
- A value of unknown size is in one slot: the value itself if its witness says one word, else the address of its words, in storage of the code that made it. Address 0 stands for words that are all 0, which is what an aborted call leaves. Reading such a value out of a cell copies its words.
- A function whose result has an unknown size, a closure's code and an entry of a table get, last, the address of the storage for the result. A function that only hands on what it calls passes the address it got.
- What the runtime does by the witness: it copies, shares and drops the words of a slot, and builds, reads and takes apart an instance whose arguments only a run knows (`fx_slot_*`, `fx_data_*`, `fixed_rt_shared.h`). Its witness, with the place of each field, is computed once for each set of arguments and kept until the program ends (`fx_w_data`). Instances whose fields have the same sizes have one witness, so a function that calls itself at a larger type each time (Rule CM4.2) makes a few witnesses and not one for each call. Each place in the program compares its arguments with those it had last before it looks further.
- Taking a word out of a value moves it, and joining words takes them over. What the compiler knows of who owns a value, where it goes and which lane may touch it is known for each word. What generic code puts into an instance goes wherever the instance goes.
- A call that a proof keeps after an earlier one stays after it, also where no word of the record is left that showed the order (`spec/quantities.md` Rule Q5.13.a).
- An array holds elements of one word that count no reference. An array of larger records is `B005` until the last step of `docs/plans/flat-values.md`.

**An ABI change.** The size of a `pub data` type depends on its fields, as its layout does today (Rule CM6.7).

The reason for the rule is cost. A record in a loop, or in the accumulator of a fold, was a cell that each round took apart and built again, although the compiler had proved that it has one owner and one size (`docs/decisions/P2-baseline-and-clones.md`, "Decision 2 reversed").

Proved for models of the rule: a field read finds the field (`read_field`), the map of a cell follows from the sizes alone (`cell_map`), every count stays exact when such a value is shared, dropped or stored (`share_ok`, `unshare_ok`, `build_ok`), every variant has the type's one map (`written_map`), and a dead cell of the same number of words can be refilled (`refill_ok`), in `formal/Fixed/Layout.lean` and `formal/Fixed/Memory/Runtime/Flat.lean`; code that holds addresses does what code that holds the values does (`address_ok`, `formal/Fixed/Address.lean`).

### 3.10 Codata (Rule CM3.10)

A value of `codata` (`spec/type_system.md` §7.7) is held as data with one variant, whose fields are the functions of its observations, so Rules CM3.8 and CM3.9 hold for it. With one observation the value **is** that function: one reference to a closure, with no cell around it. An observation calls the function with the evidence of its row.

The interface of a package gives a `codata` declaration as it is written, and the values of a package are closures for its importer. A function that takes or gives codata always gets the clones that its callers ask for, since fusion (Rule 7.7.d there) reads them.

## 4. Witnesses

A witness is what a baseline version needs to know about a type it cannot see. There are two kinds. Both are static data wherever the type is known, so passing one is passing a pointer.

### 4.1 Value witness (Rule CM4.1)

The **value witness** of a (type, lifetime class) pair is the class witness of `spec/memory_management.md` Rule MM7.3, a closed function after Neut:

```text
witness(op, v, dest)    op ∈ { drop, dup, reuse_test, evacuate, size, kind, width }
```

`drop`, `dup`, `reuse_test`, `evacuate` and `size` are as in Rule MM7.3. Two operations are added there for this document:

- `kind` answers whether a slot of this type holds an immediate or a reference (Rule CM3.4). A `ref` witness always meets a cell with a descriptor. A value of several words has a witness of its own, whose `kind` says whether one of the words is a reference (Rule CM3.9).
- `width` is the rest width of Rule CM3.6. Baseline code reads it to lay out an open instance (Rule CM3.7); as built it is the record's fourth field, after `kind` and the code of `dup` and `drop`.

*(Rule CM3.9 adds: a witness also has the size of the type, which is how many words it has, which of them are counted references, and its spare patterns. The records have these numbers, after a pointer to the printer of `spec/diagnostics.md` Rule DG3.6, and the runtime computes them for a type built from parameters (`fx_w_data`). Code that has the witness applies `dup` and `drop` to each counted word, not through the record's code pointers, which get the slot alone. A computed record is kept until the program ends, one for each layout that a run finds, because a closure or a table that captures it may outlive the call that computed it.)*

**The family is fixed.** An immediate needs no `dup` or `drop`, so the value witness of every instance of every type is one of:

| Witness | For | `drop` | `dup`, `evacuate` | `reuse_test` | `size`, `width` | `kind` |
|---|---|---|---|---|---|---|
| `imm1`, `imm2`, `imm4`, `imm8` | an immediate of width 1, 2, 4, 8 | no-op | return the bits | false | 1, 2, 4, 8 | immediate |
| `ref` | a reference | Rule MM7.3 | Rule MM7.3 | Rule MM7.3 | size of the value; 8 | reference |

The immediate witnesses are the same for every lifetime class. Code that duplicates or drops a slot through its witness first tests the witness's `kind` and makes no call for an immediate (owner's choice of 2026-11-25): an immediate's `dup` and `drop` do nothing, and a test on a field of constant data costs less than a call through a pointer that the optimiser can no longer remove once several immediate witnesses reach one function. The operations of `ref` depend on the class of the value, as in the table of Rule MM7.3, so `ref` stands for one static witness per lifetime class. Generic code picks a member of this family, for a parameterised instance by applying Rule CM3.5 to the argument witnesses; it never builds a value witness at run time. *(With Rule CM3.9 the family is one witness for each size, and the runtime makes the record of a type that only a run finds.)*

A value witness is passed:

1. for each non-phantom type parameter of a function, method or closure;
2. for each owned parameter whose class is not fixed by the callee's signature facts (the "class-polymorphic owned parameter" of Rule MM7.3).

It is passed per parameter, never per value: a container's witness covers its elements (Rule MM7.3). No cell stores a witness.

A lifetime class belongs to a value, not to a type, so two arguments of the same parameter type may live in different classes. The witness of case 1 describes the class in which the function's own values of that type live (those it builds, and those it receives from table calls into its destination). An owned argument of that type that lives in another class gets its own witness under case 2.

### 4.2 Capability table (Rule CM4.2)

For each satisfaction `T satisfies C` (written, derived by `spec/type_system.md` §7.4, built in by §6.6, or provided by the compiler for a primitive type) the compiler emits one **capability table**: a static record with one entry per member of `C`. A table is emitted only for a satisfaction that some code uses as a witness. A satisfaction that does not define every member without a default body is a type error where it is declared (`spec/type_system.md` §8). The entries:

- each instance method requirement;
- each `Self.fn` constructor requirement;
- each default-bodied method (`spec/type_system.md` Rule 6.1): the entry is the satisfying type's override if there is one, otherwise the capability's own default body, which is compiled once as a baseline version that takes the witness of `Self`;
- the members `C` inherits through `extends`, flattened in the order of `spec/type_system.md` §6.2.

An `impossible` mapping (`spec/type_system.md` Rule 8.2) gives an entry that panics.

A link unit may hold several satisfactions of one pair (Rule CM6.6). Each has its own table; the table's symbol names the satisfaction (Rule CM6.5).

**Two code pointers per entry.** Every entry holds a shared and an exclusive code pointer, `ptr`-wide, chosen between as the two entries of a closure are in a package (`spec/memory_management.md` Rule PR5.6). A table entry is the pair `{ ptr, ptr }`, and a call through it loads its code pointer without first loading a pointer to it. The exclusive pointer is the same as the shared one unless an exclusive version of that member was built (§5). What each pointer assumes is Rule CM4.6.

**Refinement capabilities** (`Marker` class, `spec/type_system.md` §6.4) have no members and no table.

**Parameterised types.** The satisfaction of a parameterised data type (`List satisfies Functor`) has one table, whatever the type arguments. Its entries are baseline versions that are polymorphic in the data type's own parameters, so they need the witnesses of those parameters. The witness of an **instance** (`List of u8`, or `List of A` inside code polymorphic in `A`) is therefore a **witness record**: the value witness (Rule CM4.1), the tables, and the witness records of the type arguments. A call through a table passes the receiver's witness record to the entry.

- Where every argument is known when the package is compiled, the record is static data.
- Where an argument is a choice point (Rule CM8.1), the record is static data emitted at link, when the instance becomes known.
- Where an argument is a type parameter of the code that forms the instance, a baseline version builds the record **on the stack**, in its own frame, from the witnesses it holds. The record lives as long as that frame; a callee that receives it does not keep it beyond the call.

**Results of requirements.** A requirement whose result is an anonymous bound (`compare -> is Ordering`, `get -> is Optional of Part`) follows Rule CM4.5: the result is one choice point owned by the requirement, and the entry returns only the value.

### 4.3 Hidden parameters (Rule CM4.3)

A baseline version takes its witnesses as hidden parameters before its declared parameters, in this order:

1. for each type parameter of the signature that is not phantom and is no row variable (which stands for effects, not for a type), in order of introduction (`spec/type_system.md` Rule 4.1): its value witness, then one capability table for each capability in its bound set, after `extends`-flattening has removed tables that another table already contains, in the canonical bound order of `spec/type_system.md` §6.5.8. Together these are the parameter's witness record (Rule CM4.2);
2. for each owned parameter whose class is not fixed (Rule CM4.1, case 2), in parameter order: its value witness;
3. the `of` value parameters the body reads (Rule CM4.4);
4. the evidence vector for the function's effect row (`spec/effects.md` §7);
5. the destination, if the result is built in one (`spec/memory_management.md` Rule MM7.1).

A method-level type parameter (`fold<R>`) is a type parameter of that method: its witness is passed at each call, and the tables of its bounds. One `Cleanup of T` for each of them follows, in the order of introduction, before the receiver and the declared parameters. Every body of the member takes all of them, those that the compiler makes included, so all entries of a table are called in one way; a call at a type that needs no cleanup passes a closure that does nothing, which is static. The tail of `Sequencing.cons` is an exception: every body receives it as a value of the satisfying type (`spec/stdlib.md` Rule S4.14.b), so its type is no parameter of the member there, and an entry takes no witness, table or `Cleanup` for it. So is a nested function's own type parameter (`fn inner(z: R is Show)` in a body): the nested function is a closure that takes the witness record of each of its own type parameters, in order of introduction, before its declared parameters, and each call by its name passes them at the call's types; the type parameters of the enclosing function it uses are captured like any other value. An anonymous bound in its parameters (`fn inner(z: is Show)`) is such a type parameter too (`spec/type_system.md` Rule 5.1.1). A generic nested function is called by its name, in its own body as well, or given where a generic function is expected (below); as another value (`let g = inner`) it is `error[B005]` in this slice *(coordinator's queue, item 27)*. A nested function that is not generic calls itself by name directly: the call, in its own body or in a function nested in it, is a call of a copy of its code (`code@direct`, an ordinary function) with the closure that body holds, so a tail self-call is a jump and its arguments may take frame cells (`spec/memory_management.md` Rule MM5.3). The closure is an argument like any other: the code owns the closure it receives (a call through the closure passes it), the direct copy borrows or owns it as its own uses decide (a nested `fip fn`'s direct copy owns every parameter, `spec/memory_management.md` Rule MM18.1.a), and whoever holds it last releases it, once; a closure with no captures is static and takes no count operation (`spec/memory_management.md` Rule PR3.2.a). As a value (`let f = go`, returned, passed, or used in a lambda) it is still the closure. Where no such use exists, there is no closure *(2026-12-29)*: the nested function is an ordinary function that takes its captures as parameters before its declared ones, and so do the lanes of a `par` in it. Each capture is then borrowed, tested and specialised for a known callback (Rule CM5.5) as a parameter of a top-level function is. A nested `fip fn`, and one whose closure a function nested in it captures, keep the closure and the direct copy. A generic nested function still calls itself through its closure (its hidden arguments go with the call), and its arguments are then taken to escape. Two nested functions cannot call each other: a nested function's name is in scope only after its declaration (`T001`).

**Generic functions as values.** A value whose function type owns type parameters (`spec/type_system.md` Rule 5.1.4) is a closure that takes the witness and the tables of each of them, in the order they are written, then the evidence of its row, then its declared parameters. Each call passes them at the types it picks. The row ends with one `Cleanup of T` for each of them, in the same order, and a call passes an entry for each, also where two are one type. Where a function is given for a function type that owns other type parameters than its own, a closure calls it: the lambda `(x) -> f(x)`, checked at the expected type.

**Choice points are not hidden parameters.** The witness of a choice point (Rule CM8.1) is never passed. Code that uses a value of a choice-point type refers to its witness operations and table entries as symbols that the linker binds (Rule CM8.2).

**Function values take no handlers.** Item 4 is for a function that is called by name. A function value takes only its declared parameters, and the hidden ones of its own type parameters, whatever its row, so two function types that the typer takes as equal are called in one way. It looks up the handlers of its effects when it starts, in the current handlers of its thread (`spec/effects.md` Rule E7.8). A call sets these where what it calls is a function value, or has a row variable, that performs an operation that resumes. A named function that becomes a value is a closure whose code looks the evidence up and passes it on by item 4. A row variable adds no parameter. The one kind of evidence that a function value does take as a parameter is that of `Cleanup of T`, below.


**Cleanup evidence.** `Cleanup of T` in a row (`docs/plans/resource-ownership.md`) is one entry of the evidence vector of item 4, in its place in the row: a closure taking a value of `T` that runs its cleanup. The `Cleanup of T` an analysis infers for a function and its row does not write follow the written effects, in the order of the function's type parameters, and a call passes them at its instantiation. A caller with no entry for `Cleanup of X` at a known `X` builds one: the body of `X`'s `release`, with the evidence of its satisfaction's row from the caller's scope, for a type satisfying `Resource`; a closure over the variants of a data type or tuple that cleans each field needing it, the last field first, and calls itself for a field of the same type, attempting every field even when one fails (the first failure leaves the closure, the later ones suppressed on it); the caller's own entry for a type parameter; a closure that does nothing otherwise. A baseline version and every clone clean through the same entry, so cleanup never depends on specialization. An explicit `release` on a value of a type parameter `T is Resource of E` calls the entry of `T`'s table, which takes the evidence of the satisfaction's row after the member's witnesses and before the receiver, as the `release` body does; the call passes the caller's evidence for `E`'s non-abortive operations, which the typer makes the same row, so the table call needs no specialization either. When `E` holds a row variable (`T is Resource of E`), which takes no evidence, the release instead calls the function's `Cleanup of T` entry, which the analysis infers for it (Rule Q7.6); the caller builds it with its own evidence for the satisfaction's row. A clone at a concrete `X` takes the same entry and uses it for every cleanup of an `X` whose release row's evidence it does not hold. A call of a version lowered once for every instantiation (a baseline version, a generic nested function) passes one entry per `Cleanup of T` of that version's own row, each at the call's instantiation: `Cleanup of A` and `Cleanup of B` stay two entries where a call has `A = B`, both holding the same closure. A cleanup closure is not a handler: a known one gets only the optional copies for known closures (Rule CM5.5 item 4 does not apply to it).

These release rules also apply when the bound reaches `Resource` through `extends`, with the arguments substituted along that path. When a function value requiring `Cleanup of T` meets a callback type listing the concrete effects of that cleanup, the callback accepts the evidence slots of its expected type. At invocation it builds the required cleanup closure from those handlers and passes the evidence in the underlying function's own order. A handler and a cleanup closure can occupy the same number of slots while taking different arguments.

**Suppressed resource payloads.** Preserve the payload's exact effect instance, representation witness and cleanup evidence across suppression. The receiving scope retains the obligation independently of any snapshot. A snapshot holds no second owner. End borrowed access before cleanup and ensure that an escaped snapshot cannot read released storage. Mark each obligation consumed before invoking its release. Preserve the pending outcome across each attempt and process newly suppressed obligations under Rule E3.3.a. An implementation may use a worklist to avoid growing the native stack. It may release a caught record early only after transferring all live obligations to equivalent protected storage. These requirements apply in shared code, specialized copies and across package boundaries.

A baseline version can do with a value of parameter type only what its witness provides: move it, and call the members of the capabilities in the parameter's bound set. `show`, `==` and `clone` on a value of an unbounded type parameter are type errors; the programmer writes `T is Show`, `T is Eq` or `T is Clone`. Printing such a value for diagnosis goes to a diagnostic sink (`spec/diagnostics.md`), which needs no witness (Rule CM8.8).

Evidence and witnesses share a calling convention (a hidden parameter that holds code pointers) and nothing else. Evidence is dynamically scoped: each `handle` pushes a persistent 6-slot `fx_header` cell (`effect`, `op`, `clause`, `next`, `rest`, `seq`) and may shadow an outer one (`spec/effects.md` Rule E6.5); there is no handler frame pointer in an entry and no prompt field (a capturing clause closure holds its prompt id). Snapshots are O(1) counted references to the head cell (`fx_ev_snapshot`/`fx_ev_restore`), a statically known handler is promoted to direct parameters (`DirectEvidence`), and unused evidence plumbing of a whole program is stripped (`stripUnusedEvidence`); a package keeps it, since the function values it is given or gives may look a handler up in the code of another package. Code inside a border (`spec/effects.md` Rule E7.8, item 5) gets evidence that looks the handler up when it is called. Yielding functions are split into continuation frames dispatched by a per-site monomorphic `fx.resume.<site>` in whole-program code, or link-tagged closures (`ClosureLink`) in package mode. A witness is static: it names one satisfaction, fixed where the code that passes it is compiled or linked. They are therefore separate parameters.

The layout of an evidence vector for a signature follows the canonical order of its effect row, so that two packages agree on it.

### 4.4 `of` value parameters in baseline code (Rule CM4.4)

An `of` value parameter (`spec/type_system.md` §7.3) is erased from every value's representation, as before. A baseline version that **reads** one (`b.lo`) cannot treat it as a compile-time constant, because it is compiled for all values of the parameter. It receives the value as a hidden argument with demand `read`. A clone for a known value uses the constant. A function that does not read the parameter receives nothing.

**As built.** The typer puts the literal where `b.lo` is read, so the code that follows never asks for the value, and the backend leaves it out of its types: `Bounded of (i64, 0, 10)` and `Bounded of (i64, 5, 100)` share every version. The hidden argument is not built, so a read in code that is compiled for all values is an error of the typer (`T005`, `spec/type_system.md` Rule 7.3.b). The interface of a package writes the value parameters of a `pub data` with their types and defaults, in the order of its `of` clause.

### 4.5 Who picks the representation of a result (Rule CM4.5)

The signature decides. The body cannot change the calling convention.

- **Anonymous result, `-> is C`.** The result is a choice point owned by the function (Rule CM8.1). No witness is passed or returned. The caller treats the value as opaque and uses it through the choice point's witness, which the link step binds by symbol (Rule CM8.2). Every value the body returns has the type of that one choice point: an abstract constructor call for the result is the choice point, and a body that constructs a concrete data type fixes it.
- **Named result, `-> R is C`, with `R` in no parameter type.** `R` is an ordinary type parameter. The caller passes its witness (Rule CM4.3). A body that returns a concrete data type where `R` is expected is a type error. An abstract constructor call for `R` stays abstract and is resolved by the caller: at a call site, `R` is a concrete type, a named type parameter of the caller (whose witness is passed on), or else a choice point of the caller (Rule CM8.1).
- **Requirements.** A requirement whose result is `-> is C` (`compare -> is Ordering`) owns one choice point, shared by every satisfaction's implementation of it. A call through a capability table therefore knows the type of the result without a witness. An implementation that constructs a concrete data type restricts the candidates of that choice point to that type; two implementations that restrict it to different types leave no viable candidate, which is the link error of Rule CM8.4.

```fixed
fn parse(s: String) -> is Optional of u64      // choice point of parse; no witness travels
fn empty() -> R is Empty                       // caller passes R's witness
    Empty.empty()                              // stays abstract; resolved at the caller
```

This also settles `spec/type_system.md` §8.5 against its Rule 8.1.a: an abstract constructor call for an anonymous result is a choice point, which is never "zero matches" while the link unit holds a satisfier; for a named `R` it stays abstract.

The convention is read from the signature, so it is part of the interface tier (Rule CM7.1) and changes only with the signature (Rule CM6.7). A clone, or an importer that holds the body (§7.3), that knows the concrete type of an anonymous result uses the value at that type.

The reason: a convention inferred from the body made a body change an ABI change, and made the choice depend on whether the callee happened to see a constructor. A choice point is made once for the program, at link, where the uses are known (§8).

**As built.** A bound that nothing fixes is given one data type, chosen from the bound alone. The body of a top-level `fn`, and the value of a constant (Rule CM5.9), fix theirs: the typer puts the type of the returned values in the signature before code is made (`typer/Results.scala`). A type parameter that the body returns, `fn f(x: T is Show) -> is Show = x`, fixes it as the type each call has for `T`, unless a proof of the program needs the bound. Every other place that has a bound as its type keeps the chosen type: a field, an element of a list, the result of a capability's member or of a nested `fn`, and the result of a `fn` or constant that a package exports, whose importer reads only the bound. A value of another type there is `B005`, ``a value of type u64 where the type is `is Show` is not supported by the backend slice yet: write `u64` as the type``. It never becomes code that reads the value as what it is not.

### 4.6 Calls through a table (Rule CM4.6)

A capability method **requirement** has no body, so it has no inferred demand (`spec/quantities.md` §4.1). The convention of a call through a capability table is derived from the requirement's signature, never from a body. This rule is the one statement of it; `spec/quantities.md` Rule Q4.1.e, `spec/memory_management.md` Rules PR5.5 and PR5.6 cite it.

- **Containment.** A parameter, the receiver included, is **`own`** iff a value of the parameter's type can become part of the result, and **`read`** otherwise. For this test a value of type `Self` contains values of its capability's `of` parameters (`Part` included); a type variable, an anonymous bound included, contains only itself; and a function type is contained in nothing but a function type or a data type with a field of function type. A data type contains what its fields contain.
- **Shared pointer.** `read` parameters are borrowed. `own` parameters are passed as counted references, moved at the caller's last use; the callee may keep, drop or reuse-after-test each one.
- **Exclusive pointer.** As above, and the caller guarantees that it exclusively owns, in every part, each `own` parameter whose type is `Self`. Other arguments may stay shared. The caller picks this pointer statically, as for a closure (Rule PR5.6), and only when the guarantee holds.
- **Position.** A requirement of a prelude capability whose declared row has `Overflow` or `DivideByZero` (today `Numeric`'s `fromI64`, `add`, `sub`, `mul`, `div`, `rem`, `negate`, `wrappingDiv`, `wrappingRem` and `saturatingDiv`) has one more parameter, last: the position of the calling operation (`spec/effects.md` Rule E3.6.j), a pointer to static data, never counted. Every entry of that requirement takes it: a compiler-provided entry reports it where a check fails; an entry over a `satisfies` body, whose operations have positions of their own, ignores it. The requirement's declaration decides, never the satisfier, so every table of it, built in any package, has one convention; only a prelude capability has compiler-provided entries. No other requirement has the parameter, so its calls cost what they did (owner's decision of 2026-11-25, `docs/decisions/P6-resolution-round-2026-11-20.md`).

```fixed
cap Sequencing of Part:
    fn size(self) -> u64
    fn compare(self, other: Self) -> is Ordering
    fn push(self, x: Part) -> Self
    fn get(self, i: u64) -> Part

cap Folding:
    fn fold(consume init: R, f: (R, Part) -> R) -> R
```

| Requirement | Receiver | Other parameters | Why |
|---|---|---|---|
| `size(self) -> u64` | `read` | — | `u64` contains no `Self` |
| `compare(self, other: Self) -> is Ordering` | `read` | `other`: `read` | the anonymous bound contains only itself |
| `get(self, i: u64) -> Part` | `read` | `i`: `read` | the type variable `Part` contains only itself, not `Self` |
| `push(self, x: Part) -> Self` | `own` | `x`: `own` | `Self` contains `Self`, and contains `Part`; exclusive pointer: `self` only |
| `fold(consume init: R, f: (R, Part) -> R) -> R` | `read` | `init`: `own`; `f`: `read` | `R` contains only itself; a function type is not contained in a type variable |

`push` updates `self` in place through the exclusive pointer while `x` stays shared. `get` borrows `self` and returns a `dup` of the part.

A satisfying type's method whose inferred demands differ from the convention is entered through an adapter: it `dup`s a `read` argument the method keeps, and drops an `own` argument the method only reads or ignores. The adapter is the table entry; the method's own entry stays available to callers that know the type. A clone for a known type calls the method's own entry.

A call of an effect operation through evidence keeps the convention of `spec/effects.md` Rule E7.7: the performer cannot see the clause, so it passes every argument under `own`.

Arguments and results are slots (Rule CM3.3). Method-level type parameters pass their witnesses, tables and `Cleanup` per call (Rule CM4.3).

The convention is provisional: before it is frozen, a benchmark with capability-bounded parameters measures it against passing every argument under `own` (OQ-CM18). The reason for it: under `own` everywhere a call through a table never borrowed, and the exclusive pointer needed exclusive ownership of the elements of a container as well as the container, so a polymorphic caller could not update a container in place while it shared the elements.

### 4.7 Witness operations and `fip` (Rule CM4.7)

In a baseline version, a `dup`, `drop`, `reuse_test` or `evacuate` on a value of parameter type is a witness call, and the compiler does not know whether it touches a count. For the `fip` contract (`spec/memory_management.md` §18) such a call **is** a reference-count operation. A `fip fn` must therefore be in place for every instantiation: it may move values of parameter type, and may not duplicate or discard them. A call through a capability table is `fip` only if the requirement is declared `fip` (`spec/cost.md` §4.3).

`fip` is checked once, on the function's one body (Rule CM5.5). A clone can only remove operations, so it inherits the result.

## 5. Specialisation

### 5.1 Clones (Rule CM5.1)

A **clone** of a function is a copy of its baseline version compiled for a **key**: any combination of

1. a known witness record for one or more of its type parameters (which fixes the type, its satisfactions, its capability tables and, for value witnesses, the class), or a known value for an `of` value parameter it reads (Rule CM4.4);
2. an ownership mask: which of its `exclusive` parts the caller exclusively owns (`spec/quantities.md` Rule Q9.3);
3. a known class for an owned parameter or for the destination (`spec/memory_management.md` Rule MM7.4);
4. a known handler for an effect of its row (`spec/effects.md` §7.6), which turns an evidence lookup and an indirect call into a direct one.

Inside a clone, calls through a known witness become direct calls or inline code, a known immediate type stays in registers, accessors are inlined (Rule CM3.7), an exclusively owned cell is reused without a test, and a known class removes the witness call for `drop`.

An ownership mask is requested only where a run-time `rc == 1` test cannot stand in for it: in the bodies of `fip fn` and in what they request (Rule CM5.5), and for an exclusively owned value that has no count (a class whose `reuse_test` is static in Rule MM7.3: `Frame`, stack `Dest`, `Region`). A `Heap` value uses the baseline with its run-time test. The reason is a measurement: on the benchmarks of Phase 4.1 the test ran as fast as unconditional reuse. That measurement is under suspicion of hiding a compiler fault and must be checked before this rule is relied on (OQ-CM16).

Specialisation is defined on Core, the IR of `spec/memory_management.md` §20.3: a clone is the baseline's Core with the known witnesses substituted and simplified. An implementation may produce the same code another way (for example by lowering the typed tree again with the types substituted), provided the result is what substitution would give.

The symbol name of a clone is a function of the function's name and the canonical key (Rule CM6.5).

### 5.2 A clone behaves as the baseline (Rule CM5.2)

A clone must return the same value and perform the same effects, in the same order, as the baseline version called with the same arguments and the witnesses of its key. It may differ only in cost.

For a `fip fn`, whose one body takes exclusively owned input (Rule CM5.5), the comparison is with that body.

This gives the falsifier a reference: in the falsifier build the compiler may run a property against the baseline version and against a clone and compare the results (`spec/properties.md` Rule P5.3.c).

### 5.3 The clone budget (Rule CM5.3)

Each function has one **clone budget** `B`, in Core bindings.

- Every clone of `f` is charged the size of `f`'s baseline version, counted in Core `let` bindings. The size of the clone itself is not used, so the charge is known before the clone is built.
- The charges of all clones of `f` built in one package must not exceed `B`. Clones built at link are charged by Rule CM8.7.
- A closure body is a function of its own: it has its own baseline version, size and budget, and does not count toward the size of the function that creates it.
- A function whose baseline version is larger than `B` has no clones. Its callers that hold exclusively owned values then get the baseline's behaviour: reuse of a `Heap` cell after the runtime test, and no reuse of a `Frame` cell (`spec/memory_management.md` Rule PR6.3). A `fip fn` is not affected (Rule CM5.5).

`B` is one number for all the axes of Rule CM5.1. It replaces the version cap of earlier drafts (`spec/quantities.md` OQ-Q7) and the large-function rule of `spec/memory_management.md` Rule MM7.4.

The **reference value is `B = 512`**. It is provisional: it was chosen before measurement (`spec/memory_management.md` §21). With measured data (Rule CM8.6), `B` is multiplied for functions the measurements show to be hot; the multiplier is implementation-defined.

The budget is **per function**: no function competes with another for it. A change to one function can change another's clones only through the call sites it contains, that is, through the requests it makes (Rule CM5.4), never by taking budget away. That is the same stability goal as the Lipschitz bound of `spec/type_system.md` Rule 6.5.4.

Clones requested by call sites inside the package and versions exported by Rule CM6.4 are charged to the same budget.

### 5.4 The score (Rule CM5.4)

Every call site inside the package whose arguments determine a key for the callee is a **request** for that clone. The candidates for `f` are the keys requested. Each candidate has a score:

```text
score(f, key) = removed(f, key) × weight(f, key) ÷ size(f)
```

- `removed(f, key)` — the number of sites in `f`'s baseline version that the key resolves: witness calls for `dup`, `drop`, `reuse_test`, `evacuate`; calls through a capability table; accessor calls (Rule CM3.7); reads and writes of an array's element at its witness's width (Rule CM3.6); `rc == 1` tests that the ownership mask makes unconditional; evidence lookups and indirect operation calls that a known handler makes direct; **and** call sites in `f` at which the key lets the call request a clone of its callee or take an exclusive pointer. The last item is what gives a forwarding function its exclusive version: it removes nothing itself, but without it the function it forwards to could never be asked for one. `removed` is a count over the baseline's Core.
- `weight(f, key)` — the sum, over the call sites `s` that request the key, of `W^d(s) × heat(g)`, where `g` is the function that contains `s`, and `d(s)` is the number of `fold` / `unfold` steps (and handler clauses running inside one) that enclose `s` in `g`. The **heat** of a function carries the weight of its own call sites along call edges: `heat(g)` is the sum, over the direct call sites `t` of `g` in the package, of `W^d(t) × heat(g')` for the function `g'` that contains `t`; a function with no such call site has heat 1. Functions do not recurse, so the call graph is acyclic and `heat` is well defined. This is the notion of "hot" that Warning W110 already uses without a profile (`spec/memory_management.md` Rule MM5.5), extended across calls. The **reference value is `W = 8`**, provisional.
- `size(f)` — the size of the baseline version, as in Rule CM5.3. Within one function the divisor is the same for every candidate, so it does not change their order; it makes scores of different functions comparable, in the report (Rule CM5.8) and for the hot-function multiplier of Rule CM5.3.

Candidates are built in descending score order while the budget allows. Ties are broken by the canonical key order of Rule CM6.5. A candidate with `removed = 0` is never built.

The premise that functions do not recurse no longer holds: structural recursion and recursion under `Diverge` are admitted (`spec/type_system.md` Rule 7.4.h), so the call graph may have cycles, on which `heat` as defined above has no value. How heat is carried round a cycle is not decided.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4, deliverable "Specialiser".

**Rounds.** Requests come from call sites in baseline versions and in clones already chosen. The specialiser works in rounds:

1. Round 0 collects the requests of every call site in every baseline version.
2. In each round, for each function in the order of its name, the candidates not yet built are ranked and built while the function's budget lasts.
3. The call sites of the clones built in a round add their requests to the next round. A request raises the weight of a candidate that has not been built yet; a clone that has been built is never removed or re-ranked.
4. The specialiser stops after a round that builds nothing.

Budgets only shrink and clones are never removed, so this terminates, and the result depends only on the program.

Two refinements are permitted, because an implementation needs them. Ownership facts of results (`spec/quantities.md` Rule Q4.1.b) depend on which clones exist, so the specialiser may repeat the whole pass until those facts are stable; a clone chosen in an earlier pass stays chosen. A clone that no call reaches when the pass ends is not emitted and gives its charge back; the report lists it as `unused` (Rule CM5.8).

With measured data (Rule CM8.6), `weight` is the measured number of calls that requested the key, where it exists; the static weight above is the fallback. The formula and the budget do not change. Clone weights are a decision among alternatives that are all correct, so they take anything measured (`spec/properties.md` Rule P7.8).

### 5.5 Mandatory specialisations (Rule CM5.5)

These are built whenever their conditions hold. They are not charged to the budget and are built in every build mode (§5.7):

1. **Fusion and step inlining.** `spec/type_system.md` Rules 7.4.b.1 and 7.4.b.2: an `unfold` consumed by one `fold`, and an auto-derived `fold` (including the prelude `Folding` left fold of a list), `para`, `unfold` or `unfoldN` whose callback argument is a lambda or a statically known function, when the data type is statically known at the call site. The callback is compiled with explicit captures and a direct helper or inlined body: no closure is allocated at the site and no indirect callback call is made per step. The guarantee holds for each known callback individually, including through aliases, forwarded parameters, concrete clones and non-escaping wrapper lambdas that capture a known closure (including known closures with their own captures and wrapper bodies beyond an eta reduction); copying a forwarder that feeds such a callback is mandatory too. Nested capture propagation is finite (a repeated code on the nesting path or the finite depth bound passes the nested closure opaquely and keeps its dynamic call). Recursive loops are covered while their known captures stay within that finite bound; beyond it the wrapper closure and its call remain, preserving termination of specialisation and the program's result. In a baseline version whose data type is a type parameter, the conditions do not hold and nothing is required; in a clone for a known type they hold again. A generic consumer called at known type arguments with the result of a producer's call used once (an `unfold`, a derived `map`, a builder or a transformer), and a generic builder or transformer that such a fold consumes, have their clones for those types built whatever the budget, in every mode, uncharged; fusion inlines them where the site meets Rule 7.4.b.1, and a clone whose site does not (a `map` function with an effect or a reachable language panic) is still built. Such a clone requests further clones as an ordinary candidate, except those of the builders and transformers it hands to the same site.
2. **`fip fn`.** A `fip fn` has one body: the version in which every part it reuses is exclusively owned (`spec/memory_management.md` Rule MM18.3). That version takes the place of the baseline version of Rule CM3.1, and its entry is the function's **exclusive entry**. It has no shared entry: wherever these rules say a caller "calls the baseline version" because it cannot give the callee its arguments exclusively, a call of a `fip fn` is refused (`spec/memory_management.md` Rule MM18.3).
3. **What a `fip fn` body calls.** A clone that a call site inside a `fip fn` body, or inside any function the body reaches, requests is built whatever the budget, and is not charged, on both axes, so that no call from outside what a `fip fn` reaches decides, by taking a callee's budget, which version the `fip fn` runs. Without it the body would call a baseline version, whose witness operations and count tests are reference-count operations (Rule CM4.7), and the function would fail its contract in `--no-specialise` mode or once a callee's budget is spent. This is bounded: a clone forced in this way requests further clones of its own function as an ordinary candidate, not as a forced one.

4. **Linear operations.** Use direct-style lowering for every operation verified under Rule E3.5 (Rule PR9.2), including inside known callbacks and specialized traversals. At known installations specialize the operation to its handler by a direct helper or inlining where the evidence is statically determined. Carry verified facts through aliases and clones, keeping distinct handler environments separate. An unknown handler with a declared guarantee may use an ordinary indirect call through handler evidence. Retain the general baseline for unknown control behavior. These requirements hold in every mode regardless of the optional copy budget. All ordinary restrictions on ordering and fusion still apply.

5. **The lanes of a `par`** *(2026-12-29)*. `par` is a contract too (`spec/quantities.md` Rule Q5.13.e). Two kinds of clones are built whatever the budget, and are not charged: those requested by code that a lane reaches, and those of functions that lead to a lane, by their calls or through a capability table that the call site hands them. Shared code takes a count for each value that it hands to a callback, which a lane may not, so without this rule `--no-specialise` or a spent budget made a `par` run in order with no word. The bound of item 3 on a function's own clones holds here too.

The copies of the functions a `fip fn` reaches made for its region (`spec/memory_management.md` Rule MM18.1.b, `h#b[<borrowed parameters>]`) and the borrowing copy `F#lend` of a `fip fn` (`spec/memory_management.md` Rule MM18.3) are not clones of either axis: they differ from their function only in which parameters they borrow, are built in every mode and are charged nothing.

The copies `F#kept[<parameters>]` for a value its callers keep (`spec/memory_management.md` Rule PR8.2.a) are not clones either, and are charged nothing. Every mode builds those that lanes need, so that each mode accepts the same programs; Rule CM5.7 says which modes build the others.

In a program, one with a `main`, a function may be compiled in the place of each of its calls, in every build mode, charged nothing: as built, one with two calls or more whose copies after the first add at most 48 bindings together, that never reaches itself, is not the code of a function value or of a table, and is not visible outside the link unit. Only calls that may run count: a version that nothing reaches from `main` or from a `pub fn` is left out of the program's code. A library keeps every version it has, and its functions stay where they are, as its build does not see the calls of its importers. This changes no result and no order of effects.

A small deterministic self-recursive function with non-tail self-calls — ordinary recursion and recursion produced by `unfold`/`fold` fusion alike — may be expanded by a bounded number of levels under code-growth limits and have a later self-call share the result of a dominating self-call on provably equal arguments, in every build mode, charged nothing (`backend/RecursiveInline.scala`). As built, this applies only to a direct-call, non-`fip`, scalar-returning function of at most 48 bindings and between 2 and 4 non-tail self-calls (expanded up to 2 rounds, capped at 160 bindings) whose body performs no observable effects, heap allocation, handlers, continuations, indirect calls, or `Resource`/`AffineResource` operations, and whose `Boxed` parameters (if any, such as a fused `unfoldN` bound) are passed unchanged on every self-call.

A function may also call itself only through a partner: the code of a closure, through the function that calls it, or what follows an operation of a `handle` without a saved continuation (below), through the copy that it is of. Where the partner meets the same conditions, does not call itself and is called by nothing else that runs, its body first takes the place of its calls, and the result is expanded as above, but for two points. A `Boxed` parameter may be a part of the one before, as in a walk of a list or a tree: references are counted later, so who owns or borrows each part is decided on the expanded body, by the rules for any other. And where the function starts with a `match` on such a parameter, and a case of it is a leaf, with no self-call and at most 4 bindings, each non-tail self-call left in the expanded body makes that `match` itself: the code for a leaf runs there, and only the other cases are calls. The expanded function may have a fork where the function had none. A walk that calls itself directly is not expanded, since its calls may be the sides of a fork.

Tail self-calls stay calls so constant-stack loop emission is preserved, every argument stays an ANF atom evaluated once in its original order, checked arithmetic and trap checks remain in evaluation order (modular affine equivalence excludes saturating arithmetic and `NaN` float comparisons), and functions that already qualify for parallel self-forks (`Forks`) keep a fork site. `--no-recursive-inline` turns this pass off for differential testing and measurement.

The first round of a loop may be compiled as a function of its own, in every build mode, charged nothing (`backend/FirstStep.scala`). The first round has the values its caller gives; a later one has only those that a round makes, and where their ranges show that a checked operation cannot leave its type, the later rounds have it without the check: after `(acc * 31 + 7) % 1000003`, `acc * 31 + 7` fits a `u64`. The first round keeps every check, in its order and at its place, so a loop fails where it did, before the same effects, and one of no rounds gives what it was given. As built, this applies to a small non-`fip` function (at most 48 bindings) of numbers alone that calls itself once, last; the ranges come from constants and from `+`, `-`, `*`, and `/` and `%` by a positive constant, and no prover is asked. A loop with nothing to gain stays one function. The later rounds count as the loop does, for the score of a clone (Rule CM5.4) and for whether it ends, and no lanes cut them: they are without checks for the values that the loop has, not for those that a cut starts with.

A cell that dies in one function cannot be reused in another (`spec/memory_management.md` Rule MM11.5), so a function that takes a value apart and hands its fields to a helper that builds the new value would free a cell and make one. In a whole program, the body of such a helper takes the place of its call (`backend/Rebuilds.scala`). The call must be what the function returns, inside a `match` on a boxed value that the call is not given. The helper returns a boxed value, makes on some path more cells of that size than it takes apart, does not call itself, and has at most 48 `let`s; a function gets at most 96. Nothing moves that is of a `fip fn`, yields, installs a handler, runs in a lane, or holds a resource, a witness, a table or a hole, and a call moves only between functions at the same depth, so that every request keeps its weight (Rule CM5.4). Whether a cell is reused, and with which test, is decided afterwards as for any other code, so a value that someone else holds stays as it is. A function with a helper in it gets no clone for exclusive cells, since that would copy the helper again to save a test. `--no-recursive-inline` turns this off too.

A `fold` of linear data (`spec/type_system.md` Rule 7.4.b.3) whose cells are all made in the function that calls it may be compiled as the calls of its callbacks, in every build mode, charged nothing (`backend/Spines.scala`). They run in the order of the loops, from the last cell to the first, with the same failures at the same places. No reversed copy of the list is made, and a cell that nothing else reads is not made either. The call may also be in a function that is given the list, as `sum(t)` for `fn sum(t: L) = t.fold(…)`, which is then put in the place of its call. As built, this is for the derived `fold` with a function for each variant, and what calls it, as `foldRight` of a list does, and not for a left fold; the cells are constructor calls on the way to the `fold`, in the same function; the functions put in place have at most 48 `let`s each, and all that is put in one function at most 256; and the `fold` stays a loop where a function put in place installs a handler or has a value of unknown size, in a `fip fn`, in a lane, and for a value with a cleanup. Where a callback always fails, no later callback runs. A list of which one part comes from elsewhere is folded in the loops, all of it. `--no-recursive-inline` turns this off too.

A `handle` whose clauses resume may be compiled with no yield and no saved continuation, charged nothing (`backend/LocalClauses.scala`). Each function between its operations and the `handle` gets a copy that returns the answer of the `handle`: where the function returned a value, the copy runs the return clause on it; where it failed with an effect that the `handle` catches, that clause; and at an operation, the clause of the operation. What follows the operation becomes a function of the value resumed with, and each `resume` is a call of it, at the place and in the order of the clause. The clauses run outside of the `handle`, as before: a failure or an operation of theirs goes to the handlers around it. As built, this applies in a whole program where every operation is followed by nothing but the code that Rule MM14.3 has merged with it, and where the clauses only call `resume`, directly. These keep their continuation cells: a border (`spec/effects.md` Rule E7.8, item 5); a clause that stores its continuation, resumes in another function or inside another `handle`, or performs an operation that yields; a call in the subject, other than of the operations, that may fail with an effect the `handle` catches, may look up a handler of its effects, or goes through a table; a caught `Overflow` or `DivideByZero` where the subject itself computes with checks; a failure whose clause reads its payload; a `fip fn`, a lane, and values with a cleanup; a clause of more than 48 `let`s, and copies of more than 256 together. `--no-local-clauses` turns this off alone, and `--no-recursive-inline` turns it off too.

Two flags bound and turn off the **optional** general copies for known closures (`spec/memory_management.md` §10.6), which are not charged to the budget: `--max-step-inline-size=N` and `--no-step-copies` (`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 16). They do not turn off the mandatory specialisations of Rules 7.4.b.1 and 7.4.b.2: a known callback on a derived `fold`, `para`, `unfold` or `unfoldN` of a statically known data type is still compiled without a closure allocation or an indirect callback call in every mode.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, items 37 and 39, and the Phase 4 deliverable "Fold specializer".

### 5.6 Beyond the budget (Rule CM5.6)

A call site whose key was not built calls the baseline version (a `fip fn` has one body, which the call reaches only exclusively, Rule CM5.5). Nothing is copied at the call site.

Nothing copies the demanded part of a shared value implicitly: the shared entry of a `fip fn` of earlier drafts is withdrawn (Rule CM5.5), and so is the rule that a caller copies once a version cap is reached.

### 5.7 Build modes (Rule CM5.7)

| Mode | Clones built at package compile | At application link |
|---|---|---|
| default (`fixed compile`, `fixed ship`) | mandatory (Rule CM5.5), then by score within the budget (Rules CM5.3, CM5.4), and the copies `F#kept[…]` (Rule CM5.5) | development build: symbols bound only (Rule CM8.2); release build: clones for the chosen types (Rule CM8.7) |
| `--no-specialise`, `--budget 0` | mandatory, and the copies `F#kept[…]` that lanes need | symbols bound only |
| `--no-ownership-clones` | as default, without ownership clones other than those a `fip fn` body requests, and without the copies `F#kept[…]` but those that lanes need | as default |
| with measured data (Rule CM8.6) | as default, with measured weights and the hot-function multiplier | as default, with measured weights |

`--no-specialise` builds faster and gives the reference behaviour that Rule CM5.2 compares clones against. `--no-ownership-clones` exists for measurement: it separates what the type axis buys from what the ownership axis buys (Rule CM5.1); the clone report (Rule CM5.8) gives "no ownership clones" as the reason for each request it refused. `--no-recursive-inline` turns off bounded recursive self-inlining and dominating pure-call sharing (Rule CM5.5), and the merging of continuation frames (`spec/memory_management.md` Rule MM14.3), for differential testing and measurement. Three more exist for the same purpose: `--no-local-clauses` saves the continuation of every handler whose clauses resume (Rule CM5.5); `--no-loans` lets no frame cell borrow (Rule CM8.7), as a development build does; and `--no-frame-reuse` gives no cell of a frame to a function that rebuilds it in place (`spec/memory_management.md` Rule PR6.3.b). Every mode produces a correct program.

State of the implementation: `docs/plans/implementation-plan.md`, Phase status, row 4 (Code generation), and "The CLI" (commands and flags).

### 5.8 Reporting (Rule CM5.8)

`fixed compile --explain-memory` (`spec/memory_management.md` §19) lists, per function: the size of its baseline version; every clone built, with its key, `removed`, `weight`, score and charge, and whether the weight was static or measured; and every candidate not built, with the reason (budget exhausted, function larger than `B`, `removed = 0`, `holds a helper` (Rule CM5.5), or `unused`: chosen, then reached by no call when the pass ended). `--format json` gives the same data.

### 5.9 Constants (Rule CM5.9)

A constant (`spec/type_system.md` Rule 5.13) is lowered as the function without parameters that it means. Then the compiler runs the body of each one the program uses, on Core before copies are made of loops and before versioning. The result takes the place of the body and of every use, as static data (`spec/memory_management.md` Rule PR3.2.b). This is no build mode and no clone: every mode does it.

**The result is what the program would compute.** Integers wrap at the width of their type, a float operation is rounded to its type, and NaN, infinities and the sign of zero are kept. `sin`, `cos`, `exp` and `log` are those of the compiler's library (`StrictMath`), which may differ in the last place from the target's, as two targets may from each other (`spec/stdlib.md` Rule S4.9.i). A program that has both, `cos` of a number in a constant and of the same number at run time, may see that difference.

**A constant that cannot be computed.** If its body performs `Diverge`, `Overflow`, `DivideByZero` or `OutOfBounds` (`spec/type_system.md` Rule 5.13, item 2), that is `E114` at the constant, with the reason, whether code uses it or not. Else it stays a function that each use calls. The program prints the same and is slower, so the compiler says so: `W115` at the constant, with the reason. A constant that no code uses has no warning. The reasons, as built:

- it needs a function of the runtime: text is joined or cut, a number is written or parsed;
- it calls a function whose code is not here: one of another package;
- its arithmetic overflows, it divides by zero, or it reads outside an array (`E114` only);
- it is a function that captures a value, or has a function in a field;
- its value is a float that is NaN, infinite or `-0.0` by itself; as a field of a cell each of them is fine;
- it takes more than 5,000,000 steps of evaluation, some tenths of a second. A step is a binding or a branch. `--constant-steps=<n>` sets another limit, for every constant of the compile. Steps are counted before versions are made, so no other flag changes their number; another version of the compiler may;
- its calls are nested more than 100,000 deep. A call in tail position is not nested;
- it makes an array of more than 1,048,576 bytes;
- it has more than 10,000 cells, a shared cell counted at each place that holds it: `clang` recurses along a chain of globals, and overflows an 8 MiB stack after some 35,000;
- it ends in a panic, or installs a handler.

*(Author's choices: the warning in place of an error for a constant without effects, since the meaning is the same; the limits.)*

**An array** of numbers or truth values is computed as any value is, and is static data with the layout that the runtime gives an array.

An exported constant keeps its function, `pkg::name`, which gives the static cell. An importer calls it, or has its literal (Rule CM7.1). Its value is not in the interface, so changing it is no change of the interface's hash, unless it is a literal constant, which every computed integer and truth value is.

State of the implementation: built (`backend/Constants.scala`, `driver/ConstantPhases.scala`, `backend/StaticCells.scala`).

## 6. Packages

### 6.1 Package and link unit (Rule CM6.1)

A **package** is the unit of separate compilation and of ABI: a set of source files compiled together, whose compiled form other packages link against without recompiling it. A **link unit** is the set of packages linked into one executable. Linking it is the **application link** (§8). A library is one or more packages and is not a link unit: its choice points that escape (Rule CM8.1) stay unbound until an application links it. It has no unresolved satisfaction site: every one is resolved when its package is compiled (Rule CM6.6).

Inside a package the compiler sees every body, so every call site can request clones (§5.4). Between packages a caller sees only the interface tier (§7.1), unless the callee's package ships the body (§7.3).

Packages depend on each other without cycles. Mutually recursive declarations (`spec/type_system.md` Rule 7.5, §10.1) live in one package.

### 6.2 Public surface (Rule CM6.2)

Declarations are **private** by default. `pub` makes a `fn`, a constant (`pub let`), `data`, `cap`, `effect`, type alias or `satisfies` declaration public. The **public surface** of a package is the set of declarations marked `pub`; only those may be named by other packages.

There is no opaque-type feature. `pub data` exposes its variants and fields. A package hides a representation by making the capability public and keeping the `data` private: values of the type then cross the package edge only as values of a choice point (Rule CM8.1).

**Resources.** Whoever owns a value has to clean it, so a private satisfaction of `Resource` or `AffineResource` (also one through another capability) by a `pub data` still governs every owner, in every package: the value is released where its owner ends, exactly once, and copying it is `error[E072]`. Private then means that no other package calls `release` by name (`error[T001]`). The effects of the release are performed by the importer, so they must be public (`error[E063]`, `spec/type_system.md` Rule 8.6.a).

Consequences for compilation:

- A public function has a floor entry (Rule CM6.3). A private function has none.
- The baseline version of a private function is not emitted when every call of it uses a clone (Rule CM3.1).
- The application link drops floor entries that nothing in the link unit references.
- A private data type has no accessor symbols (Rule CM3.7). Its own package still uses link-generated accessors for a field whose layout depends on a choice point bound at link.

A package with `main` and nothing marked `pub` has `main` as its only root (Rule CM3.2).

### 6.3 Floor entry (Rule CM6.3)

Every public function has a **floor entry**: one symbol, always present, with a convention that does not depend on the function's body.

- Every declared runtime parameter is passed, including one the body ignores (inferred demand `0`). Phantom type parameters and unread `of` value parameters are still not passed: they are erased by the signature, not by the body.
- Every part of every parameter is passed under demand `own`, shared.
- Every owned parameter comes with a value witness (Rule CM4.1). The callee uses it to `drop` what it does not keep and to `evacuate` what it stores beyond the call (`spec/memory_management.md` Rule MM5.5). The caller need not know the parameter's escape.
- Type parameters, effect evidence and the destination follow Rule CM4.3. Result witnesses follow Rule CM4.5.
- *(As built.)* The type parameters come in the order of their names, then those of anonymous bounds in order of introduction, so that the convention does not depend on where the interface writes a bound. Phantom ones are passed as well: an importer sees the signature, not what the code uses. An importer reaches the entry through a function of its own that has the function's signature and hidden parameters and only calls it; a call of it, or its use as a value, is then as for any baseline version. The interface lists, for each table, the entries that the function may call: those that its code calls, and those called by the functions it passes the table on to. A table that the code keeps in a closure or in another table counts as used whole. A type that lacks one of the listed entries is `error[B005]` at the call; any other entry that it lacks is null, and nothing calls it. So a function that only takes the `size` of its argument `is Sequencing of u64 + Sized of (u64, u64)` accepts an array, which has no `cons`. The table of an array has `size`, `get`, `set` and `tabulate` of its own; a function of the same package is compiled at the array type instead, with each access in its place. A public function that returns one of its arguments under an anonymous bound (`f(xs: is Updating of …) -> is Updating of …`) is `error[B005]`: its result is the compiler's choice, not the argument's type.
- *(As built.)* A package does not know what the closures and tables that others give it do. A call of one may abort (`spec/effects.md` Rule E3.3), so what follows it runs only after a test for that, also in a package whose own code never aborts.

The floor entry is the baseline version when the baseline's inferred demands are already these, and otherwise an adapter over it. A public `fip fn` exports its one body, the all-exclusive version (Rule CM6.4), so that a `fip fn` of another package can call it in place; a caller that cannot give it its arguments exclusively is refused (Rule CM5.5). A closure's shared pointer has the same convention as the floor entry, so a public function can be stored as a closure without a second adapter. A capability table entry follows the requirement's convention instead (Rule CM4.6), and is an adapter where the two differ.

Because the convention is fixed, a change to a body can never break a caller that uses the floor entry: turning a `read` parameter into `own`, storing a parameter that used to be only read, or starting to ignore one changes only what the adapter does.

### 6.4 Exported versions (Rule CM6.4)

A package may export further versions of a public function, each a clone in the sense of Rule CM5.1 or an entry with weaker demands (a `read` parameter that the caller keeps and does not hand over). The interface lists them with their keys and preconditions (Rule CM7.1).

- A package cannot see its importers' call sites. It builds, within the budget of Rule CM5.3 and in the score order of Rule CM5.4 with `weight = 1`, the versions it can name without them: entries with weaker demands, the classes `Frame` and `Heap` for owned parameters, and ownership masks where Rule CM5.1 allows them (for an owned parameter whose class has no count).
- Clones for a known type come from importers that hold the body (§7.3), from call sites inside the package, and from the application link (Rule CM8.7).
- A capability table entry offers two pointers only (Rule CM4.2), and a closure two entries (`spec/memory_management.md` Rule PR5.6). The exported versions beyond those two are reachable by direct calls.
- **An exported version never disappears.** If a later compilation of the package would no longer build it, its symbol remains as an alias of, or an adapter into, the floor entry. The adapter re-establishes the floor's convention from the version's precondition: it duplicates what the version's caller kept, and evacuates what the version's caller placed on the assumption that it would not escape.

### 6.5 Symbol names (Rule CM6.5)

The symbol of a version is a function of the package, the declaration's name and the **canonical key**: the type witnesses and `of` values in parameter order, then the ownership mask, then the classes, then the handlers in the canonical order of the effect row, each in a fixed textual form. The floor entry has the empty key. Canonical keys are totally ordered by that text; this is the tie-break order of Rule CM5.4.

The textual form of a type witness names the satisfactions it carries, not only the type: `Tree of Money[Ord = ByAmount]` (`spec/type_system.md` Rule 8.4.a). The **identity of a satisfaction** is the package that declares it and its name; an unnamed satisfaction is identified by its package and the pair it covers. A capability table's symbol is formed from the identity of its satisfaction. Two satisfactions of one pair in a link unit (Rule CM6.6) therefore give different tables and different clones, never one symbol for both.

Two packages that build the same clone of an imported function, under the same satisfactions, emit the same symbol, and the linker keeps one.

### 6.6 Satisfactions in a link unit (Rule CM6.6)

A link unit may hold several satisfactions of one pair (`data` type, capability with its `of` arguments). A package may declare a satisfaction for a type and a capability neither of which it declares. Coherence per link unit, which earlier drafts required, is withdrawn.

- **Resolution.** Which satisfaction a site uses is decided by `using`, innermost first, as `spec/type_system.md` Rule 8.4 specifies: at the call site, in a type, at file or package scope, the one satisfaction of the pair in scope (by `use`, by declaration in the site's package, or because it is always in scope). Otherwise it is an error. A derived satisfaction counts like a declared one, so a pair with a derived and a named satisfaction in scope is ambiguous until a `using` chooses. A private satisfaction counts only in its own package (`spec/type_system.md` Rule 8.6.a). Two satisfactions of one pair differ in results, not in speed, so the score, the lock file and declaration order never choose between them.
- **Resolved at package compile.** Every satisfaction site is resolved when its package is compiled. A site that sees (`spec/type_system.md` Rule 8.4) several satisfactions of the pair and that no `using` decides is `E061` there, in a library as in an application (`spec/type_system.md` Rule 8.4.b). The application link resolves no satisfaction (Rule CM8.4).
- **The satisfaction is part of the type.** For a bound declared on a type's own parameter (`data Tree of K is Ord`), the elaborated type records the satisfaction (`spec/type_system.md` Rule 8.4.a). This is what keeps a set built under one order from being searched under another, without a record of the satisfaction in the value. The witness record of the instance carries that satisfaction's tables (Rule CM4.2), and the symbols of its clones name it (Rule CM6.5).

Satisfactions the compiler derives (`spec/type_system.md` §7.4) or builds in (§6.6) are determined by the `data` declaration alone. Every package derives the same one, so they have one identity and the linker keeps one copy of the table (Rule CM6.5).

Each package's interface lists the satisfactions it declares, with their identities (Rule CM7.1), so the link step forms the pools of choice points (Rule CM8.4) without bodies.

### 6.7 What is an ABI change (Rule CM6.7)

Not an ABI change (importers need not be recompiled, and keep their meaning):

- any change to a function body that keeps its signature and declared contracts, including one that changes inferred demands, escapes, classes or the concrete type behind an anonymous result (Rules CM4.5, CM6.3);
- a change to a satisfying method's body or demands: the table convention depends on the requirement's signature only (Rule CM4.6);
- a change of the representation selected for a value whose type importers see only as a capability bound, including a choice point's choice at link (Rule CM8.4);
- any change to a private declaration, including the fields of a private data type whose values cross the edge only as a choice point (Rule CM6.2);
- which clones a package builds (Rule CM6.4);
- adding a declaration, or marking an existing one `pub`;
- for packages that only **use** a capability: adding a default-bodied method at its end;
- turning off the shipping of bodies (Rule CM7.3): importers then use floor entries and exported versions.

Adding a satisfaction is not an ABI change either if its type is new, or if its capability and all that this one extends are of the same package, but it can change what an importer means when it is next compiled or linked: a second satisfaction of a pair that a site sees without `using` makes that site an error when the importer is next compiled (Rule CM6.6); at link it takes that type out of the pool of a choice point whose creating site does not decide between the two (Rule CM8.4), which can leave the choice point without a viable candidate. A satisfaction for another type adds a candidate to selection at link; that may change a choice point's choice, which shows as a diff of the lock file (Rule CM8.5) and never halts the build.

An ABI change:

- adding any other satisfaction to a type that was public before: importers derived the members it gives, or do not release the value (Rule CM7.1.a);
- removing or renaming a public declaration, or making it private; renaming a satisfaction that importers name in `using`; changing a signature's types, effect row or `of` parameters (this includes turning `-> is C` into `-> R is C` or back, Rule CM4.5, and changing a requirement's signature, which changes its convention, Rule CM4.6);
- weakening a declared contract: removing `fip`, or loosening a cost bound (`spec/cost.md` Rule CT7.1). Tightening one is compatible;
- adding a requirement without a default body to a capability, or reordering a capability's members (the table layout of Rule CM4.2);
- for packages that **satisfy** a capability: adding any member to it, with or without a default body. The tables they compiled are one entry short;
- adding, removing or reordering a variant or field of a `pub data` type, or changing a field's type: its layout and whether it is an immediate depend on them (Rule CM3.5);
- changing a body that is in the body tier (§7.3), for importers that built clones of it into their own object code at package compile. Clones built at the application link are rebuilt from the current body (Rule CM8.7).

The interface tier is sufficient to detect each of these by comparing two versions of it.

*As built*, the compiler and the link compare one hash for each public declaration (Rule CM7.1.a). It is stricter than the list of harmless changes in one way: a changed body makes importers stale if it changes the function's ownership contract or the entries of its capability tables that it may call (Rule CM7.1).

## 7. The interface tier and the body tier

**Implementation status.** Sections 7 and 8 describe the package and application link model. The [current compiler](https://github.com/Constructive-Programming/fixed/blob/main/README.md#available-commands-and-reports) accepts single files and multi-file packages. The [provisional v1 format](https://github.com/Constructive-Programming/fixed/blob/main/README.md#compiling-packages) supports public imports, an interface tier, optional Core bodies and LLVM exports. `fixed ship` invokes the target toolchain directly. The linker supports native package linking, selection reports, profiles and application locks. Selected representations affect single-source lowering. Rebinding representation references in compiled packages remains in progress.

A compiled package carries two kinds of information for its importers and for the application link besides object code.

### 7.1 Interface tier (Rule CM7.1)

A satisfaction of `Resource` by a public type, private or not and including one inherited through another capability, supplies a callable release entry point in the defining package. Preserve it even if no local call uses it and the package ships no bodies. A client passes the required type witnesses, capability tables and handler evidence before the owned receiver. Explicit release and compiler-generated cleanup use the same contract. A consumer cannot replace an unavailable release with structural cleanup of the receiver's fields.

Always present. For every public declaration:

- its signature: types, the bounds of each type parameter (written where the signature first names it; a `data` or `cap` writes them in its `of` clause), effect row, `of` parameters; for a constant, that it is one, and the value of a literal constant that is a number or a truth value (every computed constant of an integer type or `bool` is one), which signatures may use as a capability-generator argument (`spec/type_system.md` Rules 5.13 and 6.3.3);
- the package or module of each effect, data type, capability and type alias that it names and that is not the package's own: an importer reads the name as that declaration, whether or not it has a `use` of it. To import a declaration that names one of another package, itself or through others that it names, an importer must list that package among its dependencies; else its manifest is in error;
- for each public function with type parameters, the entries of its capability tables that its code may call (Rule CM6.3);
- each parameter's written `consume` flag and each public function's ownership contract (Rule Q7.6). The contract records the borrow, transfer, dispose or duplicate mode per parameter, any affine-only restrictions, whether the result carries ownership, the type parameters requiring cleanup evidence and concrete cleanup effects. It also records `nonMultishotRowVars`, the row variables (named or unnamed `""`) for which an owned value is live across a callback call and which therefore must not be instantiated with an effect containing a `multishot` operation (`spec/quantities.md` Rule Q7.6.d, `E072`). An entry is the name of the row variable for a value of a known type with an obligation, and `{"row": …, "holds": T}` for one of the function's type parameter `T`, which refuses only a `T` with an obligation. `memberUses` has an entry `{"param": T, "member": m, "hands": [...]}` for each member `m` that the function calls on a value of its type parameter `T`, itself or through a call: `hands` names the type parameters whose values the result may hold, and `""` stands for a known type with an obligation. A caller that gives `T` such a type decides by it (`spec/quantities.md` Rule Q7.6.c, item 1, `E072`). Include inferred `Cleanup of T` entries in the exported row. Separately record the effect instances and payload types whose obligations can accompany an escaping failure, and the type parameters at which the function projects a payload without proof of a live clause. Preserve the defining identities and substitute the caller’s actual arguments before checking cleanup and projection. An instance carried only by suppression adds no catchable effect to the exported row (Rule E3.3.a). Importers validate and apply the contract even when bodies are unavailable. Capabilities carry their `singular` flag. These facts and the defining modules of imported effects participate in interface identity. Reconstruct the defining scope for cleanup rows without re-exporting its imports.
- the signature facts of `spec/memory_management.md` Rule MM20.2, for the floor entry and for each exported version: demand per part, escape, class-polymorphic or fixed, result destination and result witness (Rule CM4.5), stack demand, `fip` level, key and symbol;
- for effects, the declared uniform resumption modifier (`modifier`: `linear`, `affine`, `multishot` or null) and for each operation its effective declared resumption contract (`resumption`: `linear`, `affine`, `multishot`, or null for an abortive `-> !` operation) (`spec/effects.md` Rule E3.5). Both travel in the interface JSON and participate in the declaration's SHA-256 content hash. A change in either direction requires rechecking dependents, since callers rely on the declared contract and handlers must meet it. The compiler's inference of a locally verified direct tail resume is implementation evidence only, is local to the checked code and never replaces or strengthens the exported contract; it may be used at link only with the corresponding evidence;
- its declared cost contracts and their verification status (`spec/cost.md`);
- for capabilities: the member order of the capability table (Rule CM4.2), the convention of each requirement (Rule CM4.6), and every `prop` body (Rule CM7.2);
- for `data` types: variants, fields, the selected representation's witness symbol, whether the type is statically an immediate, statically a cell or decided from its argument witnesses (Rule CM3.5), its accessor symbols (Rule CM3.7), and the symbolic cardinality (`spec/reports.md` §4);
- for satisfactions: the identity (name, or package and pair) and the pair they cover (Rules CM6.5, CM6.6), the table symbol, whether it rounds (`rounds`, `spec/type_system.md` Rule 6.5.5.a: a member that gives a `Self` performs `Rounding`), the status of each inherited `prop` (`spec/properties.md` Rule P7.7.a), the constructor mappings, and the members the satisfaction gives a body. The object code exports each such body under a symbol named from the type, the capability and the member; an importer calls that symbol, passes the witnesses of the type's parameters, and never puts a derived body in its place. A private satisfaction is listed only where the type is public and the capability is, or reaches, `Resource` or `AffineResource`; it is listed as one of that capability alone, and marked as not visible (§6.2);
- a **content hash** per declaration, covering everything the declaration's meaning depends on, transitively. Verification caches key on it (`spec/properties.md` Rule P7.4).

And for the package as a whole:

- its **choice points** that the package's compilation did not decide (Rule CM8.1): the identity of each, its bound set, and the symbols its object code leaves undefined for it (Rule CM8.2);
- its **usage summaries** (Rule CM8.3): a usage vector per choice point, and per parameter of a public function a usage vector with the edges to other packages' functions;
- optionally, a **reference cost table**: measured costs of its satisfactions' members per size class and target (Rule CM8.6).

**Rule CM7.1.a (When an importer is stale).** *(Owner's decision of 2026-12-29.)* The compile of an importer is given a part of each interface it imports: the public declarations with their signatures, effect rows, ownership contracts, table entries, literals of constants, props and satisfactions, the modules of the effects in scope and of the other names that these use, and the names of the packages it was compiled against. It is not given what the interface has besides: the hashes of sources and bodies, the version label, demands and exported versions, choice points and usage summaries, reference costs, and the statuses of props.

The **import hash** of a declaration is the hash of what is given of it, and of which package or module each name in it comes from. A compiled package records, for each package it was compiled against, the import hashes of all its public declarations. It is stale when one of these declarations is gone or has another import hash now. The link reports that as `L001`, the compile of a package that imports both as a stale artifact, and both name the declaration.

Any other change leaves the importer valid, a comment, a body or one more declaration included. The link reads the code of every package as it is now, so the program has the new body.

A satisfaction that is added is not always one more declaration:

- Where its capability, and every capability that one extends, is of the same package, it has an import hash of its own, and adding it leaves importers valid.
- Otherwise it is part of its type. An importer compiled without it derived the member itself (`Show`), or releases nothing (`Resource`), so adding it to a type that importers know makes them stale. A satisfaction for a type of another package is part of the package as a whole.

A new type can take a name that a signature already uses, such as `List`. The signature is written as before and means another type. That is why the import hash has where each name comes from.

An importer that builds clones of a body into its own code (Rule CM7.3) also records the hash of that body, and is stale when the body has another hash now. The message names the function. *As built*, only a compile with `--fuse-imports` does so (Rule CM7.3.a). A package records nothing of bodies that it did not copy, so a change to one of those leaves it valid.

### 7.2 Props travel as typed expressions (Rule CM7.2)

`prop` bodies are part of the interface tier, not of the body tier, and are not optional. A package that declares `D satisfies C` for an imported `C` must verify `C`'s props for `D` (`spec/properties.md` Rule P7.7.a), so it needs them.

They are stored as **typed expressions**: the pure subset a prop body may use (`spec/properties.md` §4 — no effects, `forall`, `implies`, `match`, `if`, calls), with every name resolved and every node typed. The static prover reads this form directly. For the falsifier (`fixed falsify`, `spec/properties.md` §8) the importer lowers it to Core like any other code.

As built, the importer writes each expression back as source and types it again, with the names that the package exports and the prelude's in scope. A prop that names anything else does not type there and stays open (`spec/properties.md` Rule P3.1.b). The importer's `props.lock` records the result under a key that covers the prop, so a prop that changes is proved again.

### 7.3 Body tier (Rule CM7.3)

Present by default. A package ships the **Core of the baseline version** of every function it compiles, public and private. An importer may build clones of a shipped function (§5) as if the function were its own, charged to the importer's budget for that function, and the application link builds its clones from it (Rule CM8.7).

- A switch in the package's manifest turns the body tier off. Importers then use floor entries and exported versions only, and the application link builds no clones of the package's functions.
- Shipping a body makes it part of the ABI for importers that built clones of it at package compile (Rule CM6.7).
- A shipped body has a note before each operation that a proof freed from a check, where that proof reads code before it: the names of that code, and which of it may stop. An importer that lets calls run in lanes has no proofs of the package to ask, so it follows the notes (`spec/quantities.md` Rule Q5.13.a). A note is no code: it computes nothing and holds nothing.
- *As built.* Each body has the hash of its Core, and a reader refuses the tier (`L001`) if one does not match.
- *As built.* The body tier may have a part `fuse`, and is then of version 4; without it, it is of version 1. A link takes the `package.ll` of a package whose body tier is of version 1, or of version 2 or 3, which older compilers wrote. The part is the Core of the package before codata fuses (`spec/type_system.md` Rule 7.7.d), so its calls of generic functions, its witnesses and its tables are still there, and what the later passes ask of each type, by the type's name: whether it is or has codata, the size of each variant's cell, and the types of its fields and words. The link finds this for a type that no package names, as one that only a generic function uses at the types of its caller, from where the program builds it; the sizes of its cells are known only if those of every variant are. A data type of a package has the package in that name. Also there is what the fusion of lists and other data asks (`spec/type_system.md` Rule 7.4.b.1): which functions are derived members, such as a `fold` or an `unfold`, of which data type, which fields of its variants are children, and whether the step of an `unfold` may return `build(…)` alone. That fusion is over inside the package when it ships its Core, so what is left of these calls is what did not fuse there. Where the termination of an `unfold` is not established, a mark says so. Also there are the facts that lowering has of variables and functions, such as which are evidence, the `zero` of each `combine` that lanes may regroup (`spec/quantities.md` Rule Q5.13.a), and the hash of `package.ll`. A package has the part if it was compiled in the default mode, whether it has codata or not, since a link needs it of every package. It leaves out each function that a link could not compile from it: a `fip fn`, a lane, one that saves a continuation or is a border for its handlers, one that prints what an abort carries or a value for diagnosis, and one with a value that has to be released (`spec/quantities.md` Rule Q7.6). It leaves out as well a function that calls a private one that is left out. In place of a public one it has a function that only calls the compiled one by its public symbol, as an importer has it, unless a value that has to be released goes in or out. The hash of the body tier in the interface covers the part, and a reader refuses a part that it cannot read or that does not match (`L001`).
- Default-bodied capability methods do not need the body tier to be usable: a satisfying type's table points at the compiled default (Rule CM4.2). They need it only to be specialised.

Bodies ship by default because the application link can only clone what it can read; a package that withholds them gives up specialisation across its edge, not correctness.

**Rule CM7.3.a (Fusion with imported code).** *(Owner's decision of 2027-01-01.)* `fixed compile <package-dir> --fuse-imports` copies a function of an imported package into the importer where a list, or other data, fuses by it (`spec/type_system.md` Rule 7.4.b.1). The program then needs no release link for that fusion: a `--dev` link has it, and so does a program that a release link does not compile as one (Rule CM8.7). The result of the program is the same with the option and without it.

- **The default is off.** With the option, an edit of a body can make an importer stale (Rule CM7.1.a), which without it only a change of a declaration does.
- **What is copied.** The code comes from the part `fuse` of the package's body tier, with all that the function reaches in its package and, where it calls a function of a third package, the code of that one too. A call by which nothing fuses stays a call of the floor entry. Where nothing fuses, the option changes no file of the importer.
- **What is recorded.** The interface of each package has the hash of the body of every public function that an importer can copy, over all the code that would be copied. The importer records the hashes of those that it did copy, beside the import hashes of Rule CM7.1.a. The hash does not depend on the rest of the package, so an edit of another function leaves it as it was.
- **What a release link gets.** The importer ships its Core from before the copies. A release link that compiles the program as one so fuses from the packages' own bodies.
- **What is not copied.** A function that the part leaves out; one that looks up a handler at run time; one whose package ships no bodies. A `fip fn` of the importer, its lanes, the functions that these call, and calls with a value that has to be released do not fuse with imported code either. The list is then built.

### 7.4 Nothing else is serialised (Rule CM7.4)

The typed tree is not part of either tier. Within one compilation the typed tree, the typer's type table (not the link-time table of Rule CM8.8) and the resolution table stay available to every later pass, and Core carries source spans (`spec/memory_management.md` §20.3), so no pass loses information by running after lowering. The compiler's own analyses (`spec/reports.md`, `spec/cost.md`) run in process on those structures. External tools read the interface tier and the compiler's reports (`spec/reports.md` §5).

## 8. Application link

A package is compiled once, to code that works for every choice of representation. Where a choice depends on how the rest of the program uses a type, it is made when the application is linked, from summaries, and bound by the linker. Nothing is recompiled when a choice changes. In a release build the specialiser then clones hot code for the choices made.

The two core builds, the falsifier build, and what each decides:

| Build | Steps |
|---|---|
| Package compile | typer; static prover (SMT + compile-time finite enumeration); quantity inference; lowering to polymorphic Core; demand and memory inference; cost checker; selection of the choice points that do not escape (Rule CM8.1); baseline code, clones (§5), interface tier, body tier, summaries |
| Application link | selection of the remaining choice points (Rule CM8.4); binding (Rule CM8.2); accessors (Rule CM3.7); the type table (Rule CM8.8); the calls of closures (Rule CM8.8.a); clones, in a release build (Rule CM8.7) |
| Falsifier build | `fixed falsify`: property-based testing of open and `assumed` props with derived and composed generators, `suchThat` hints and shrinking (`spec/properties.md` §8); it gives no status |

The application link resolves no satisfaction site: each was resolved when its package was compiled (Rule CM6.6).

The falsifier build is a link unit of its own. It has no `main`, and it resolves no satisfaction: the sites of the package under test were resolved when it was compiled.

The runners `fixed test` and `fixed bench`, and instrumented PGO runs (`spec/properties.md` §8.6, Rule P7.9), sit outside the builds: they execute tests and benchmarks and write measurements to the profile file (Rule CM8.6), without changing compilation semantics.

### 8.1 Choice points (Rule CM8.1)

An abstract type is bound at one of three times:

1. **Per use: a named type parameter.** `x: T is C`, `-> R is C`, `data D of T`. The user of the declaration picks; the witness is a hidden parameter (Rule CM4.3).
2. **Per link unit: a choice point.** One choice for the whole program, made at the application link (Rule CM8.4).
3. **Per package: a choice point whose values never leave the package**, by the escape facts of `spec/memory_management.md` §5. It is selected when the package is compiled, by the same rule. This is an optimisation of 2 and is not visible in the language.

There is no binding per value: no cell stores a witness.

A **choice point** is one of these sites:

- an anonymous bound in a result: `fn parse(s: String) -> is Optional of u64` (Rule CM4.5);
- an anonymous bound in a field: `xs: is Sequencing of Json`;
- a type variable introduced in a variant field without an `of` parameter: `data Color: RGB(red: N is Numeric, green: N, blue: N)`;
- an abstract constructor call whose type is not a named type parameter of the caller, which includes a list literal whose type no concrete expected type or ascription fixes (`spec/type_system.md` Rules 5.10, 5.11): `[1, 2, 3]` alone is a choice point bounded by `Sequencing of i64`.

A choice point in a data type gives one choice for all values of that type. A user who wants to choose per use writes the parameter: `data Color of N is Numeric`.

The **identity** of a choice point is its package, its declaration and its position in the declaration. Its **candidates** are satisfactions of its bound set by data types (`spec/type_system.md` §8). The values of a choice point carry no witness; the code that uses them refers to the choice point's symbols (Rule CM8.2).

The reason for binding per link unit: the package that declares an abstract type cannot know how the rest of the program uses it, and compiling the whole program at once does not scale.

### 8.2 Binding by the linker (Rule CM8.2)

The object code of a package refers to the witness operations, the table entries, the value witness and the accessors (Rule CM3.7) of each undecided choice point as **undefined symbols**, named from the choice point's identity. The application link defines each as an alias of the corresponding symbol of the chosen satisfaction, or emits it (accessors, and witness records that need the choice, Rule CM4.2).

- No hidden parameter carries the choice, no call goes through a pointer to reach it, and no package is recompiled when it changes.
- A choice point selected at package compile (Rule CM8.1, case 3) is bound in the package's own object code.
- "Late" means the application link. Binding at load time (shared libraries, plug-ins) is out of scope.

A development build only binds symbols. A release build also builds clones (Rule CM8.7). The build kind is chosen by the command: `fixed ship` makes a development build and `fixed release` makes a release build, so that the standard loops read `fixed test + ship` and `fixed test + release`, with `fixed falsify` in front while props are being written. `--keep-diagnostics` and `--budget <n>` refine a release build. There is no `--release` flag. (Owner's decision, fourth round of P6; split commands confirmed by P8.)

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, items 3 and 7.
### 8.3 Usage summaries (Rule CM8.3)

The interface tier of a package (Rule CM7.1) carries summaries that the application link combines without reading any body:

- per choice point, a **usage vector**: which capability methods are called on its values, each with a weight; and the argument types of its abstract constructor calls, for the viability check of Rule CM8.4;
- per parameter of a public function, the same vector for what the function does with the argument, plus **edges** "passed on to `g`, parameter `i`" for the functions `g` of other packages that receive it.

A package adds vectors along its own internal edges before it writes its summaries, so the edges left in them cross package edges. Weights are static weights (`W^d × heat`, Rule CM5.4) or measured counts where they exist (Rule CM8.6).

At the application link, the link step adds vectors along the edges, from each choice point through every parameter its values reach, and gives the selector one usage vector per choice point. This is a whole-program decision without whole-program compilation, on the model of ThinLTO.

### 8.4 Selection at link (Rule CM8.4)

For each choice point the link step selects one candidate.

- **Candidates.** The satisfactions of the choice point's bound set in the link unit that count at the choice point (`spec/type_system.md` Rule 8.6.a), and the built-in candidates of `spec/type_system.md` §6.6, which count as declared in the standard library package (Rule 6.5.5). The selector chooses freely among satisfactions of different data types. Among several satisfactions of one pair it does not choose: the one that enters the pool is resolved at the site that created the choice point, by `spec/type_system.md` Rule 8.4 there. If it does not decide, that data type is not a candidate at this choice point (`spec/type_system.md` §6.5.2). The link resolves no satisfaction, and selection never meets two satisfactions of one pair.
- **Viability.** A candidate that fails a cost prop of the requirements of its capabilities is not viable (`spec/cost.md` Rule CT8.1, which also says what this check at link catches that the package compile did not). Nor is a candidate whose variant fields refine a requirement parameter (`spec/type_system.md` Rule 8.1.a) so that an argument of one of the choice point's abstract constructor calls is rejected; the argument types come from the summaries (Rule CM8.3). Zero viable candidates is a link error, which names the choice point and the candidate that came closest.
- **Score.** The application may supply a cost function and its configuration as explicit linker inputs, including during `fixed ship` and `fixed release`. The default is target CPU cycles. Apply `spec/cost.md` Rules CT8.2–CT8.2.b to the usage vector and profile records. A custom function governs only measured representation selection at link. Package compilation uses the default. Validate the function and its results as link inputs (class 17).
- **Disambiguation.** Apply `spec/type_system.md` Rule 6.5.5 in order, including the root-package preference. A viable pin survives a change of objective. A previous unpinned choice receives the tie preference only under the same objective identity (Rule CM8.5), using scores recomputed for the current inputs. Where the viable candidates give different results (`spec/type_system.md` Rule 6.5.5.a: one of them rounds in a capability of the bound set, as the interface of its package says, Rule CM7.1), only a viable pin decides; without one the choice point is `E064`, class 16, and the message names the candidates.

Selection never halts on a tie. The lock file gives hysteresis: a clear winner that becomes a tie neither halts the build nor flips the choice. The selection errors are zero viable candidates and candidates that give different results with no pin (`E064`). Choice points selected at package compile use the same rule without the first two steps, since a package has no lock file.

Results do not depend on which candidate is selected, except through their declared props: the selection is a decision among alternatives that are all correct, so it takes anything measured (`spec/properties.md` Rule P7.8). Candidates that give different results are the exception the manifesto names, and the program, not the score, chooses among them (`spec/type_system.md` Rule 6.5.5.a).

### 8.5 The lock file (Rule CM8.5)

The application link writes, for each choice point it selects, the identity of the choice point, the identity of the chosen satisfaction and its score, the objective identity, and whether scoring used measurements or static fallback (with the reason), to a **lock file** that is checked in with the application.

- **Objective identity.** Record the versioned default or a content digest covering the supplied function, its dependencies, measurement schema, units and configuration. Include this identity in selection cache keys. A changed identity invalidates the prior score and tie preference. Updated measurements under the same objective still use hysteresis.
- **Reproducible.** A build from an unchanged lock file and unchanged inputs makes the same choices. Continuous integration builds from the lock file and does not re-measure.
- **Pins.** The application may pin a choice in the lock file. A pin decides first (Rule CM8.4) while its candidate is viable; a pin whose candidate is not viable is reported, and selection continues with the next rule.
- **Diffs.** A choice that changes changes the lock file, so it shows in review as a diff.

The lock file records no satisfaction site: every site is resolved at package compile (Rule CM6.6), and the lock file never chooses between two satisfactions of one pair.

### 8.6 The profile file and measured costs (Rule CM8.6)

Decisions among alternatives that are all correct take measurements; decisions that are wrong if a claim is false never do (`spec/properties.md` Rule P7.8). In this document the first kind are selection at link (Rule CM8.4), clone weights (Rule CM5.4) and the hot-function multiplier of the budget (Rule CM5.3).

Measurements are collected outside the build (`spec/properties.md` Rule P7.9):

- **supply side (`fixed bench`):** `steps`, `constructs`, `releases`, cycles, cache misses, branch misses and, where available, elapsed time and energy with their units and measurement scope per `(capability method, satisfaction, size class, target)` across controlled power-of-two size sweeps, and machine facts (cache sizes, line size, page size, allocator granularity);
- **demand side (instrumented PGO runs, and optionally `fixed bench` / `fixed test`):** region and request counters (`spec/reports.md` Rule RP3.3).

Measurements go to a **profile file** per target.

- Demand side, in order of priority: a production profile, then benchmark/test usage, then the static weights of Rule CM5.4.
- Supply side: a package may ship a reference cost table in its interface tier (Rule CM7.1), measured with `fixed bench`, and the application may re-measure on its own target, which replaces it. Without either, costs come from cost bounds (Rule CM8.4).

A measured value never enters a decision of the facts lane. A clone, a selection or a budget decided from measurements is correct whatever the measurements say (Rule CM5.2).

### 8.7 Clones at link (Rule CM8.7)

In a release build, once choice points are selected, the specialiser builds clones for the chosen types from the shipped polymorphic Core (Rule CM7.3). Requests come from the call sites in that Core whose key the choices make known, and are ranked by the score of Rule CM5.4. They are charged to the budget of Rule CM5.3 of the function cloned, counted over the link unit together with the clones its own package built. Clones are cached by (body hash, clone key), so a link rebuilds only the clones whose body or key changed.

A development build builds no clones at link; it binds symbols only (Rule CM8.2). A function whose package does not ship its body is never cloned at link.

*As built (2027-01-01).* A link builds no clone for a chosen type. What `fixed link` does in a release build is narrower: it may compile the packages again as the one program that they are, from their shipped Core, and use that in place of their joined `package.ll` files. It does so if all of these hold. Where one does not, it links as before, and the result is the same.

1. Every package ships the part `fuse` of Rule CM7.3, and its `package.ll` is the one that the part has the hash of.
2. No choice point is left to the link, the output is an executable, and there is no `--target` and no option that turns an optimisation off.
3. There is one `main`, and every function it reaches is in the parts, or is a public one that its package leaves out and has a call in place of (Rule CM7.3). So `main` itself, and what it reaches by private functions alone, has to be in the part of its package.
4. No function that is called as its package compiled it reaches one that captures a continuation, or that prints a value by its witness or a function value by its tag (`spec/diagnostics.md`). Code outside would have to keep its own continuation for the first, and does not carry what the others read.

*Functions left out.* (Since 2027-01-02.) Where the program reaches a public function that a part leaves out, the link adds the `package.ll` of that package, and of those that it names, to the program as modules of their own, and the program calls the function by its public symbol (Rule CM6.3). The code there calls the functions of its package as they were compiled, so a function that both sides run is there twice. The rest of the program is then compiled as a package is, not as a whole program: it does not see what the code outside does, so a closure or a failed check there may abort, and a closure is called by the link's function (Rule CM8.8.a).

Each function gets a copy for the witnesses and the tables that a call gives it: what Rule CM5.4 makes of types, this makes of the Core. The copies are bounded; where a bound is met, or a function has something that no copy can have, it stays polymorphic and is called so. Then the program is compiled as one unit is, with the same passes and budgets, so known codata fuses across packages (`spec/type_system.md` Rule 7.7.d) and frame cells borrow across them.

Before codata, the link fuses lists and other data that one package builds and another folds (`spec/type_system.md` Rule 7.4.b.1). The conditions are those of one unit, with one more: nothing may be left to do for the elements on an abort, so the cleanup that a call passes for them does nothing, as for numbers.

Two things that one unit has, this has not. Some structures that cross packages are still built, though one unit would not build them: one with more than one child in a variant, such as a tree, where its own package has already put the step of its `unfold` into that `unfold`; and one from an `unfoldN` whose `end` is not a variant without fields. And a check that a function of a package makes is not left out for what its callers in other packages give it.

The interface, the public symbols and the layouts of a package do not change, as nothing outside the program can call it.

### 8.8 Link-unique tags and the type table (Rule CM8.8)

The tag in a cell's descriptor (`spec/memory_management.md` Rule PR3.1) is unique in the link unit. It indexes a **type table**, built at the application link, with one row for every kind of cell:

| Row kind | One row per | The row holds | `copy` and `size` read | The printer reads |
|---|---|---|---|---|
| data variant | variant of a data type | type name, variant name, field kinds, size | size and field kinds from the row | type and variant names from the row; fields by their kinds |
| closure | closure body | function name and location, number of captures, capture kinds | size and capture kinds from the row | `<fn name @ file:line>` from the row |
| string | (one row) | the kind | the byte length from the cell | the text from the cell |
| flat container | flat container type and element witness (`imm1`, `imm2`, `imm4`, `imm8`, `ref`) | type name, element width and kind | the length from the cell; as built, the width and the map of an element with references from the cell too (`spec/memory_management.md` Rule MM16.3) | type name from the row; the elements by width and kind |
| blob | packed satisfier type | type name | the byte size from the blob (Rule MM16.1); a blob is copied as plain bytes | type name from the row and the byte size |

A field kind is a reference, an immediate of a width, or a slot of parameter type whose kind the cell's reference map gives.

- A `match` on a cell subtracts the type's base, a link-time constant, from the tag to obtain the variant's index.
- The closures of a link unit have one range of tags, so a call of a closure subtracts one base in the same way and branches with a jump table.
- The witness operation `evacuate` takes the size and field kinds of a cell from its row (Rule CM4.1).
- The diagnostic sinks print a cell reached through generic code from its row (`spec/diagnostics.md` Rule DG3.6), so generic baseline code can name what it prints without a `Show` bound. An immediate carries no table index; how it prints is `spec/diagnostics.md` Rule DG3.4.

A release build strips `inspect` and `trace` unless a flag keeps them; the table is still built for `match` and `copy`. The layout of the table is provisional (OQ-CM13).

**Rule CM8.8.a (Calls of closures).** The set of closures is known when an application is linked, not when a package is compiled. So the link writes the calls:

- A package's object code builds a closure as a cell of its captures under the closure's tag, a symbol the link defines, and calls one through the dispatch function (`spec/memory_management.md` Rule PR5.6.a) for the kinds of the call, a symbol the link defines too. The symbol follows from the kinds alone, so all packages of an application share one function.
- A package's object code lists its closures: for each body, the symbols of its tag and of its two entries (`spec/memory_management.md` Rule PR5.6), the kinds of its parameters and result, and what a diagnostic prints for it.
- The link gives each closure body of the application its tag, and writes each dispatch function from these lists: a branch for each closure of the application whose kinds agree. An executable therefore has no closure that a call does not know, and needs no other way to call one.
- A package's own code cannot see which closures there will be. Its calls hand over the closure and every argument (demand `own`), and assume nothing about the escape of either, as for a floor entry (Rule CM6.4). A closure's code owns what it is given and drops what it only reads. A release build may clone callers for what the link knows (Rule CM8.7).
- Adding, removing or changing a closure body is no ABI change: the interface does not name it, and the next link writes the calls again.

*As built:* a program compiled from its source is its own link unit. The compiler gives its closures the tags 0, 1, … of a type of their own, and writes the dispatch functions, each with the closures that can reach its calls, before it infers demands (`backend/Dispatch.scala`), so the calls are not limited to `own`. The link of packages (`backend/ClosureLink.scala`) gives the closures of all packages one range of tags, not yet distinct from the tags of data. The tags go from the last package to the first, the application's, so a closure more in the application changes no tag of a library. It writes each dispatch function once, with every closure whose kinds agree, in a module of its own. The optimiser may inline a dispatch function, a closure's code and a function of another package: a release link compiles the packages in units that take such functions from each other (Rule CM8.9), and any other link compiles the packages and the runtime as one module. It refuses a package whose closures hold code pointers, as compilers before this rule made them

### 8.9 Work that a link uses again (Rule CM8.9)

**Rule CM8.9.** A link may use again what an earlier link made, if all that it was made from is the same. This changes no result: the executable has the same bytes as one linked with nothing kept. What is kept may be deleted at any time.

*As built* (`backend/ThinLink.scala`), for a release link of an executable for the machine it runs on, which is a Linux with `ld.lld`:

- **The units** are the packages, the C runtime, and the dispatch functions where Rule CM8.8.a needs them. A program that the link compiles as one (Rule CM8.7) is divided again by the package that each function is from (`backend/LinkUnits.scala`). A copy for the types of a caller belongs to the package of the function that it copies. In each unit, what the compiler named by counting is numbered by its place there, so an edit of one package changes no name in another.
- **The steps.** `clang` compiles each unit to bitcode. `ld.lld` reads a summary of all units and says which functions each takes from the others to inline them, and which names others use (LLVM calls this ThinLTO). `clang` compiles each unit to an object with that. A last link joins the objects and leaves out what nothing uses. The summary and the last link are made each time.
- **What is kept** is the bitcode and the object of each unit, in the folder `link` of the application's compiled package, beside its artifacts: nothing of a program goes to the user's cache.
- **Keys.** Bitcode is found by the hash of the LLVM IR, of the version of `clang` with its flags, the processor among them, and of the runtime's source with the headers it includes. Both are found by the name of the unit too, which is in them. An object is found by the hash of its bitcode, of what `ld.lld` said of the unit, and of the bitcode of each unit that it takes from. So a library whose body changed makes an application's object stale only if the application has code of it, or uses other names of it than before.
- **Safety.** A file ends up in the folder only after the whole link succeeded. Each has the hash of its content, and one that does not match is made again. A file is written under another name and then renamed, and a link works on copies of its own, so links at the same time can share a folder. The folder keeps the 1,024 files used last. Only files that links kept there count and are deleted, which are regular files with a hash for a name. A folder `link` that is a symbolic link is neither read nor written.
- **Otherwise** a link makes everything again, as one module: with `--dev` or `--target`, for a `.ll` output, without `ld.lld`, and where a step fails, so that the message is that of the ordinary build.

A link reads all packages and runs the compiler's own passes over the program each time; only the work of `clang` is kept.

## 9. Open questions

- ~~**OQ-CM1 — Visibility and body-tier syntax.**~~ Closed in v0.3 by P6 D13: declarations are private unless marked `pub` (Rule CM6.2), and bodies ship by default with a manifest switch to turn them off (Rule CM7.3).
- **OQ-CM2 — Encoding.** The on-disk form of the two tiers, the lock file and the profile file, their versioning, and how the content hash is canonicalised. Resolves `spec/memory_management.md` OQ-MM5 when settled.
- **OQ-CM3 — Values of `B` and `W`.** Reference values 512 and 8 are guesses. To be measured with the hypotheses of `spec/memory_management.md` §21.
- ~~**OQ-CM4 — Type variables of `data` fields.**~~ Closed in v0.3 by P6 D3: such a variable, and an anonymous bound in a field, is a choice point with one choice for all values of the type, so no cell stores its witness (Rule CM8.1).
- ~~**OQ-CM5 — Orphan satisfactions.**~~ Closed in v0.3 by P6 D12: a package may declare a satisfaction for a type and a capability it does not declare, and several satisfactions of one pair are resolved by `using` (Rule CM6.6).
- **OQ-CM6 — Clones across packages and the budget.** Two importers each charge their own budget for the same clone, and the linker merges the result (Rule CM6.5). Rule CM8.7 counts link-time clones over the link unit; whether clones built by importers at package compile should be deduplicated in the same count is open.
- ~~**OQ-CM7 — Wider immediates.**~~ Closed by the owner's decision of 2026-12-27: such a value is its words, in baseline code too, and it may hold references (Rule CM3.9). `i128` and `u128` are out of the language until they are decided again (owner's decision, fourth round of P6; `spec/stdlib.md` §4.9).
- ~~**OQ-CM8 — Borrowing and exclusivity through a table.**~~ Closed in v0.3 by P6 D9: the convention is derived from the requirement's signature, so table calls borrow `read` parameters, and the exclusive pointer covers only `own` parameters of type `Self` (Rule CM4.6).
- **OQ-CM9 — Evidence across packages.** Rule CM4.3 fixes the order of an evidence vector by the canonical order of the effect row. Row variables, and the library entry points of `spec/effects.md` Rule E5.4, need the same treatment.
- ~~**OQ-CM10 — The weight is lexical.**~~ Closed in v0.3 by P6 D15: the static weight carries the heat of a function's own call sites along call edges, and measured request counts replace it where they exist (Rule CM5.4).
- ~~**OQ-CM11 — Order of the axes.**~~ Closed in v0.3 by P6 D15: ownership clones are requested only where a run-time test cannot stand in (Rule CM5.1), so they rarely compete with type clones for the budget.
- ~~**OQ-CM12 — Tables per instance.**~~ Closed in v0.3 by P6 D15: witness records are built on the stack in baseline code and are static where the instance is known at package compile or at link (Rule CM4.2).
- **OQ-CM13 — Layout of immediates and of the type table.** The bit layout of Rule CM3.5 (tag in the low byte, packed fields in declaration order) and the layout of the type table of Rule CM8.8 are provisional, to be confirmed by the implementation.
- **OQ-CM14 — The keyword `named`.** Closed by the owner (fourth round of P6): the word is `as`, `Money satisfies Ord as ByAmount:` (`spec/type_system.md` Rule 8.4). Rule CM6.5 needs only that a satisfaction can have a name.
- **OQ-CM15 — The 8-byte header.** A cell header of 8 bytes with a 32-bit count, as in Koka and Lean, is a hypothesis to measure, not a decision (`spec/memory_management.md` Rule PR3.1).
- **OQ-CM16 — The measurement behind ownership clones.** Rule CM5.1 requests ownership clones only where a run-time test cannot stand in, because the test measured as fast as unconditional reuse. The owner suspected a compiler fault behind that measurement. Measured again (`docs/baselines/runtime-2026-11-23-debts.md` §1): no fault; the test costs exactly 4 instructions and about 2 to 3 cycles per reuse in the shipped build (up to about 4% of a benchmark's run time), and at most about 2 cycles with the runtime's fast paths inlined.
- **OQ-CM17 — Unexplained cost.** About 4% on the `list_pipeline` and `records` benchmarks against `main` was unexplained. Measured again (`docs/baselines/runtime-2026-11-23-debts.md` §2): at `d646b53` it does not reproduce (8% and 6% fewer cycles than `5a0eedd`); the cost centres are named there with numbers. `fx_drop` no longer recurses on any child (`spec/memory_management.md` Rule PR7.3). Three of the named cost centres are removed (`docs/baselines/runtime-2026-11-23-runtime.md`): `malloc` and `free` by free lists per cell size (`list_pipeline` −36% instructions, −27% cycles; `records` −46%, −43%), the calls into the runtime by linking it into the program before optimisation (a further −39% and −38%; −32% and −44%), and the counters by a build switch (`fixed ship --stats`); in all, against `l1` with counters, `list_pipeline` −62% instructions and −55% cycles, `records` −64% and −68%.
- **OQ-CM18 — Freezing the table convention.** Rule CM4.6 is provisional until a benchmark with capability-bounded parameters measures it against passing every argument under `own`.
- ~~**OQ-CM19 — The limit of Rule CM3.9.**~~ Closed 2026-12-27 by measurement: four, eight and sixteen words over all benchmarks. Four costs the MRI kernel 30 % more cycles, sixteen gains nothing (`docs/plans/flat-values.md`).

## 10. Cross-references

| Document | Relationship |
|---|---|
| [`spec/type_system.md`](type_system.md) | §6.5 selects representations and never clones; Rule 6.5.5 is the disambiguation order of Rule CM8.4; §7.4.b.1–2 are the mandatory specialisations of Rule CM5.5; Rule 8.4 resolves satisfactions by `using` (Rule CM6.6); Rule 8.4.a records the satisfaction in the type (Rules CM6.5, CM6.6); §8.5 constructor resolution, settled for results by Rule CM4.5 |
| [`spec/quantities.md`](quantities.md) | Demands are inferred on baseline Core and again on each clone; Rule Q9.3 defines the ownership axis of a key; Rule CM4.6 gives the convention where no demand can be inferred |
| [`spec/memory_management.md`](memory_management.md) | Rule MM7.3 is the value witness; Rule PR3.1 is the cell layout, whose tag Rule CM8.8 makes link-unique; Rule PR5.6 is the rule of two entries; §18 `fip`; Rule MM20.2 signature facts are the core of the interface tier; §19 carries the report of Rule CM5.8 |
| [`spec/effects.md`](effects.md) | Evidence vectors are the hidden parameters of Rule CM4.3(4); Rule E7.8 gives a function value its handlers; Rule E7.7 keeps `own` for operation arguments |
| [`spec/properties.md`](properties.md) | Rule P7.4 keys on the content hash; Rule P7.7.a needs Rule CM7.2; Rule P5.3.c uses Rule CM5.2; Rule P7.8 separates the facts lane from the measurement lane; Rule P7.9 produces the measurements of Rule CM8.6 |
| [`docs/decisions/P8-pbt-repositioning.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/decisions/P8-pbt-repositioning.md) | As the owner amended it: the test build becomes the falsifier build; the runners `fixed falsify`, `fixed test`, `fixed bench` |
| [`spec/cost.md`](cost.md) | Contracts in the interface tier; weakening one is an ABI change; Rule CT8.1 is viability at link; Rule CT8.3 is the cost fallback of Rule CM8.4 |
| [`spec/diagnostics.md`](diagnostics.md) | Rules DG3.1–DG3.6: the diagnostic sinks; Rule DG3.6 prints through the type table of Rule CM8.8 |
| [`spec/reports.md`](reports.md) | Coverage, cardinality and the tool interface built on §7; Rule RP3.3 counters are the demand side of Rule CM8.6 |
| [`docs/decisions/P1`](https://github.com/Constructive-Programming/fixed/blob/main/docs/decisions/P1-package-abi.md)–[`P6`](https://github.com/Constructive-Programming/fixed/blob/main/docs/decisions/P6-resolution-round-2026-11-20.md) | The decisions and the alternatives rejected; P6 is the source of v0.3 |
