# P6 — Resolution round: late binding at link, layout, satisfactions, visibility

**Status:** Decided 2026-11-20 (second design debate with the project owner, after Phase 4.1 was measured). To be written into the specs listed under "Affects". Where a detail was chosen by the author of this record and not debated, it is marked *(author's choice)*.
**Affects:** `spec/compilation_model.md`, `spec/type_system.md`, `spec/memory_management.md`, `spec/quantities.md`, `spec/effects.md`, `spec/properties.md`, `spec/cost.md`, `spec/reports.md`, `spec/stdlib.md`, `spec/syntax_grammar.ebnf`, new `spec/diagnostics.md`, `docs/plans/implementation-plan.md`.
**Supersedes:** in P1, "one satisfaction per (type, capability) per link unit"; in P0 §2 item 1 and `spec/compilation_model.md` Rule CM4.5, the inferred caller-chosen / callee-chosen split; Rule CM4.6's `own`-everywhere convention; `spec/type_system.md` Rule 6.5.5 (halt on a tie).

## The change of direction

P1 put every decision at the package edge. Two of the questions below showed that this cannot work for representation: the package that declares an abstract type cannot know how the rest of the program uses it. Whole-program compilation was the owner's first answer and is rejected, because it does not scale.

The resolution: **decide late, compile early.** A package is compiled once, to code that works for every choice. The choice itself is made when the application is linked, from summaries, and bound by the linker. Nothing is recompiled when a choice changes; in a release build the specialiser then clones hot code for the choices made.

## Decisions

### D1. Three binding times for an abstract type

1. **Per use: a named type parameter.** `x: T is C`, `-> R is C`, `data D of T`. The user of the declaration picks; the witness is a hidden parameter.
2. **Per link unit: a choice point.** An anonymous bound (`-> is C`, a field `xs: is Sequencing of Json`), a type variable local to a `data` field (`red: N is Numeric`), and an abstract constructor call whose type is not a named parameter of the caller. One choice for the whole program, made at application link.
3. **Per package: a choice point whose values never leave the package** (escape facts). Decided when the package is compiled. This is an optimisation of 2 and is not visible in the language.

There is no binding per value: no cell stores a witness.

### D2. Who picks the representation of a result (replaces Rule CM4.5)

The signature decides. The body cannot change the calling convention.

- `-> is C` (anonymous): the result is a choice point owned by the function. The caller treats the value as opaque and receives its witness with it.
- `-> R is C` (named, `R` in no parameter type): `R` is an ordinary type parameter. The caller passes its witness. A body that returns a concrete data type where `R` is expected is a type error; an abstract constructor call for `R` stays abstract and resolves at the caller.
- A requirement whose result is `-> is C` (`compare -> is Ordering`) follows the first case.

This also closes `spec/type_system.md` §8.5 against Rule 8.1.a: an abstract constructor for an anonymous result is a choice point (it never is "zero matches" as long as the link unit has a satisfier); for a named `R` it stays abstract.

### D3. Type variables in `data` fields

A type variable introduced in a variant field without an `of` parameter, and an anonymous bound in a field, is a choice point (D1.2): one choice for all values of the data type. A user who wants to choose writes `data Color of N is Numeric`. Closes OQ-T2 and OQ-CM4.

### D4. Binding at application link

- "Late" means application link. Load time (shared libraries, plug-ins) is out of scope.
- The object code of a package refers to the witness operations and table entries of a choice point as undefined symbols. The link step binds them to the chosen satisfaction. No hidden parameter, no indirect call, no recompilation of the package.
- **Summaries.** The interface tier of a package carries, per choice point, a usage vector (which capability methods are called on its values, with what weight), and per function parameter the same vector plus the edges "passed on to `g`, parameter `i`". The link step adds vectors along the edges and runs the selector. It reads no bodies. The model is ThinLTO's: a whole-program decision without whole-program compilation.
- **Lock file.** The link step writes the choice made at each choice point to a lock file that is checked in. Builds are reproducible from it. The application may pin a choice in it. A choice that changes shows as a diff.
- **Clones at link.** In a release build the specialiser builds clones for the chosen types from the shipped polymorphic Core, under the budget of Rule CM5.3, cached by (body hash, clone key). A development build binds symbols only.
- **Viability at link.** A candidate that does not meet the cost props of the capability's requirements is not viable. Zero viable candidates is a link error.

### D5. Selection never halts on a tie (replaces Rule 6.5.5)

Disambiguation, first rule that decides:

1. a pin written by the user in the lock file, if the candidate is viable;
2. the choice recorded in the lock file, while its score is within ε of the best;
3. the highest score;
4. the satisfaction declared in the capability's own package;
5. declaration order, then qualified name.

"Canonical satisfaction" means rule 4 and nothing more. The lock file gives hysteresis, so a clear winner that becomes a tie neither halts the build nor flips the choice. The only error is zero viable candidates.

This applies to candidates of *different* data types. Two satisfactions of the same (type, capability) are never ranked (D12).

### D6. Measurement: two lanes

Property verification is three things, placed where their inputs exist: the **static prover** (typed tree, right after the typer), the **cost checker** (Core), and **property-based testing** (a separate test build).

- **Facts lane.** A decision that is wrong if a claim is false (reuse justified by a prop, discharge of `unreachable`, a parallel fork site) takes only `proved` and `assumed` props. A `tested` prop never enters. A prop's status is the weakest status of everything it rests on (fixes `spec/properties.md` §7 against Rule P7.7.c).
- **Measurement lane.** A decision among alternatives that are all correct (candidate selection, clone weights, the budget, fork granularity) takes anything measured while code runs.

What the test driver measures, since it already runs each prop across the satisfying types (Rule P5.3.b):

- supply side: `steps`, `constructs`, `releases`, cycles, cache misses and branch misses per (capability method, satisfaction, size class, target), and machine facts (cache sizes, line size, page size, allocator granularity);
- demand side: region and request counters (`spec/reports.md` Rule RP3.3).

The selector's score is usage × cost, both measured where data exists; the bound-class table and the static weights are the fallback. Measurements go to a profile file per target. Demand-side priority: a production profile, then test-run usage, then static weights. Supply side: a package may ship a reference cost table in its interface, and the application may re-measure on its own target. Continuous integration builds from the lock file and does not re-measure.

Pipeline:

- *Package compile:* typer; static prover; quantity inference; lowering to polymorphic Core; demand and memory inference; cost checker; selection of choice points that do not escape; baseline code, interface tier, body tier, summaries.
- *Application link:* selection of the remaining choice points; accessors (D8); clones (release).
- *Test build:* property-based testing and measurement.

### D7. Layout: travel form and rest form

The owner rejected "public data types have a fixed layout of 64-bit slots". What was agreed:

- **Travel form.** A value travels (registers, parameters, results, closure arguments) in a 64-bit slot. Unchanged.
- **Rest form.** How a value is stored inside a flat container is separate. The value witness gains `width` (1, 2, 4 or 8 bytes). A flat container stores each element at that width; the stride comes from the witness in baseline code and is a constant in a clone. Widening on load and narrowing on store are Rule CM3.3's.
- **Immediates.** A data type instance that holds no reference and fits in 64 bits travels inside the slot: no cell, no header, no count. This holds for **every** data type, parameterised or not. For a parameterised type the rule is a pure function of the witnesses of its arguments, so code that knows the type but not its arguments computes the layout from the witnesses it already receives. Clones and baseline apply the same rule and therefore agree.
- **The value witness family is fixed.** An immediate needs no `dup`, `drop` or `copy`, so the value witness of any instance is one of `imm1`, `imm2`, `imm4`, `imm8`, `ref`. Generic code picks one; it never builds a value witness at run time.
- **Density by selection.** A dense sequence is a satisfier (a packed array) that the selector picks at link when usage favours it. The compiler does not repack the cells of another type.

*(Author's choice, to be confirmed when written into the spec.)* The immediate rule: a data type instance is an immediate iff no field of any variant is a reference and `tag + max over variants of (sum of field widths)` is at most 8 bytes, where the tag takes one byte when the type has more than one variant and none otherwise. The tag sits in the low byte, fields follow in declaration order, unused high bits are zero, and the width of the instance is its size rounded up to 1, 2, 4 or 8. A type with a field that is always a reference (every recursive type) is statically a cell.

Accepted as lost until a program shows it hurts: packing narrow fields inside a value that must be a cell (the allocator's rounding absorbs most of it), and immediates wider than 64 bits (OQ-CM7). An 8-byte header (32-bit count, as in Koka and Lean) is a hypothesis to measure, not a decision.

### D8. Accessors for layouts not known at package compile

A package that constructs or reads a data type whose layout depends on a choice point, or a parameterised type that could be an immediate, does so through per-type entry points (`Color.RGB.make`, `Color.red`; `Pair.first(p, wA, wB)`). The link step generates the first kind once the choice is made; the second kind is generated with the type and computes from the witnesses. A baseline call costs one direct call per construction or field read, accepted as a cost of development builds; a clone inlines it. A type whose layout is statically known (all fields known, or statically a cell) keeps direct field access.

### D9. Calls through a capability table (replaces Rule CM4.6, closes OQ-CM8)

The convention of a requirement is derived from its signature, not from any body:

- a parameter is `own` iff a value of the parameter's type can become part of the result, and `read` otherwise; for this test a value of type `Self` contains values of its capability's `of` parameters, a type variable contains only itself, and a function type is contained in nothing but a function type or a data type with a function field (corrected after the consistency review; the earlier wording, "a type variable of its type occurs in the result type", made `push`'s `x` `read`);
- the exclusive pointer of a table entry requires exclusive ownership only of the `own` parameters whose type is `Self`.

So `size(self) -> u64` and `compare(self, other) -> is Ordering` borrow; `push(self, x: Part) -> Self` owns both and updates `self` in place through the exclusive pointer while `x` stays shared; `get(self, i) -> Part` borrows `self` and `dup`s the part; `fold(init: R, f) -> R` borrows `self` and `f` and owns `init`. The rule is stated once, in `spec/compilation_model.md` Rule CM4.6. A satisfier that must keep a `read` argument `dup`s it; one that ignores an `own` argument drops it. Before the convention is frozen, a benchmark with capability-bounded parameters measures it against `own` everywhere.

### D10. `show`, `==` and `clone` need a bound

`show`, `==` and `clone` on a value of an unbounded type parameter are type errors: write `T is Show`, `T is Eq`, `T is Clone`. `Show` stays a lawful capability and is not the diagnostic mechanism. `clone` returns an equal value; the satisfier chooses whether it shares or copies, and a cost prop tells which; a type that must not be duplicated does not satisfy `Clone`.

### D11. Diagnostics are a sink

```
inspect(x)                          // any value, any type, no bound; returns x
trace("balance = {b}, acct = {a}")
```

- `inspect` and `trace` write to the diagnostic channel. The text never becomes a `String` the program holds. Interpolating a value of unbounded type is allowed only inside a diagnostic sink: `trace`, the message of a panic or `unreachable`, and the failure report of a prop.
- They are not effects and do not appear in rows. A program's result cannot depend on them, so parametricity and the independence of results from selection hold.
- Output shows the value as represented: variant names and fields, `<fn name @ file:line>` for a function, the chosen concrete type for a choice-point value.
- A release build strips `inspect` and `trace`; a flag keeps them.
- *(Author's choice.)* So that generic baseline code can name what it prints, the tag in a cell header is unique in the link unit and indexes a link-time table of (type name, variant name, field kinds, size). A `match` subtracts the type's base, a link-time constant. The same table gives the witness operation `copy` the size and field kinds it lacked (P0 §4). An immediate reached through generic code prints as a raw number.

### D12. Satisfactions: no coherence, `using`

Coherence per link unit is withdrawn. A package may declare a satisfaction for a type and a capability it does not own, and a link unit may hold several satisfactions of one (type, capability).

- **Names.** A satisfaction may be named: `Money satisfies Ord named ByAmount:` *(the keyword `named` is the author's choice)*.
- **Resolution**, innermost first: `using` at the call site (`sort(xs) using ByAmount`); `using` in a type (`Set of Money using ByAmount`); `using` at file or package scope; the one satisfaction of the pair in scope, by `use`, by declaration in the site's package, or because it is always in scope (corrected after the consistency review); `using` in the application root, as the default of the link unit; the only one in the link unit. Otherwise it is an error.
- **The error halts on purpose.** Two satisfactions of the same pair differ in results, not in speed, so the score, the lock file and declaration order never choose between them. The message states the level at which the ambiguity arose and suggests a named `using`, with the satisfactions in scope as examples.
- ~~**Deferred sites**~~ *(author's choice; withdrawn by the owner's decision "No deferred sites", fourth round, below: such a site is `E061` when the library is compiled)*. A site in a library that sees several satisfactions and has no `using` is not an error in the library: it is bound at link by the last two rules, and reported as a note. A site that sees none is a type error, as today.
- **The satisfaction is part of the type.** For a bound declared on a type's own parameter (`data Tree of K is Ord`), the elaborated type records the satisfaction: `Tree of Money[Ord = ByAmount]`. It is invisible when there is only one. Mixing two is a type error that names both and suggests `using`. This is what keeps a set built under one order from being searched under another.
- The selector's candidates are satisfactions. It chooses freely among satisfactions of different types; among satisfactions of the same pair only the resolution order above decides.

### D13. Visibility

Declarations are private by default. `pub` (already reserved) makes a `fn`, `data`, `cap`, `effect`, type alias or `satisfies` public. There is no opaque-type feature: `pub data` exposes its variants, and a representation is hidden by making the capability public and keeping the `data` private, so that its values cross the edge as a choice point. A package ships the polymorphic Core of its bodies by default; a manifest switch turns that off, and importers then use floor entries and exported versions only.

A private function needs no floor entry, and its baseline version is dropped when every call uses a clone; the application link drops unreferenced floor entries. A private data type needs no accessors (D8).

### D14. Effectful callbacks capture their evidence

*(Replaced by `docs/decisions/P12-effect-rows.md`, owner's decision of 2026-12-27, built the same day. With it M15's captured entries and item J's bit below are gone.)*

A closure captures the evidence of the effects its body performs where it is created. A pure higher-order function is compiled as today and takes no hidden evidence; it cannot intercept an effect its type does not mention. (Koka's row-polymorphic, dynamically bound alternative was considered: it keeps closures fully first-class, at the price of a hidden argument on every higher-order function and closure call, and of row variables in every such signature.)

- **Confinement.** A closure that captured evidence must not outlive that handler. Violations are compile errors, with the hint to write the row in the stored type. The check treats the handler's extent as a region (Rule MM4.1) and uses the existing escape analysis; across a package edge it needs no body, because a parameter of a pure, total function can outlive the call only through the result or through the argument of an effect operation.
- The closure captures the handler's identity (a marker), not a stack address, so a continuation resumed under a re-installed handler reaches the right one.

### D15. The specialiser

- Ownership clones are requested only where a run-time `rc == 1` test cannot stand in: the bodies of `fip fn` and what they request (mandatory, unchanged), and values that have no count. A `Heap` value uses the baseline with the run-time test. OQ-CM11 goes away. **Open:** the owner suspects that the measurement behind this ("the test ran as fast as unconditional reuse") hides a compiler fault; it must be ruled out before the rule is relied on.
- The static weight of a request carries the weight of the requesting function's own call sites along call edges (closes OQ-CM10). Measured request counts replace it where they exist.
- Witness records for a parameterised instance (Rule CM4.2) are built on the stack in baseline code and are static where the instance is known at link (closes OQ-CM12). *(Author's choice.)*

### D16. The cell header

The 6–8% cost of the reference-map header was a call, not the map: the child walk sat in a helper that `clang -O2` did not inline. Fixed in the runtime (`fx_drop` fast path, out-of-line `free_cell` that loops on the highest marked child). The header, declaration-order fields and one layout per type stay. Cells stay self-describing: `drop` needs no type information. The limit of 32 reference slots stays.

### D17. Prelude and typer repairs (not debated)

`data Order: Less | Equal | Greater` satisfies `Ordering`; the typer rejects a satisfaction that does not define every member without a default; the malformed prelude text listed in P0 §3 is corrected; the compiler faults of P0 §4 are fixed.

## Amendments after the consistency review

An independent consistency review of the specs (2026-11-20, after this record was written into them) found contradictions that these decisions left open. The coordinator's rulings, as written into the specs:

- **B1 (refines D9).** The table convention is one containment test: a parameter is `own` iff a value of its type can become part of the result (`Self` contains its capability's `of` parameters; a type variable contains only itself; a function type only a function type or a data type with a function field). It is stated once, with a table of examples, in Rule CM4.6, and stays provisional (OQ-CM18).
- **B2 (refines D6).** The viability of a refinement-capability candidate is a facts-lane decision: only `proved` and `assumed` props count (Rules P7.7.c, P7.8.a).
- **B5 (refines D6).** Cost props skip the static prover; the cost checker runs on Core and makes its own solver call (Rules P7.1, CT6.2).
- **B6 (refines D11).** A use in `inspect` or `trace` is an ordinary use (quantity counted, demand `read`) in a build that keeps diagnostics; a build that strips them removes them before quantity inference, so erasure and reuse may differ while results do not. The compile error for a diagnostic use after the last use is withdrawn (Rule DG3.5, `spec/quantities.md` §4).
- **B7 (refines D7).** An `Inline` value that is not an immediate is copied out to a cell with a descriptor where it meets code that does not know its type (Rule MM3.1).
- **B8 (refines D11; replaced by the owner on 2026-12-28 with `spec/stdlib.md` Rule S4.10.b, `s"…$x…"` and `trace"…$x…"`).** Interpolation exists only in the message of a diagnostic sink, as a name or field path; there is no general string interpolation (Rule DG3.2, grammar note at `STRING_LITERAL`).
- **B9 (refines D12).** A comma-separated `using` list is admitted bare only in the top-level `using` declaration; after a call or a type it needs parentheses (grammar v0.4.12).
- **M2 (refines D12).** Derived, built-in and prelude satisfactions are always in scope; a site *sees* a satisfaction that is in scope there (Rule 8.4).
- **M3 (refines D12).** Level 4 is "the one satisfaction of the pair in scope, by `use`, by declaration in the site's package, or because it is always in scope" (Rule 8.4, Rule CM6.6); D12 above is corrected to match.
- **M4 (refines D5, D12).** The satisfaction that enters the selector's pool for a data type is resolved at the site that created the choice point, by levels 1–4 there, and by levels 5–6 at link if that leaves several (§6.5.2, Rules CM8.4, CT8.1). (The part at link is superseded in the fourth round, "No deferred sites": a type the site does not decide is not a candidate.)
- **M5 (refines D12, D13).** A private satisfaction is visible only in its package: not for levels 5–6, not for other packages' deferred sites (both withdrawn in the fourth round), and a type that records it may not appear in a `pub` signature (Rule 8.6.a).
- **M6, M7 (refine D4).** Rule CM8.4 cites the score of Rule 6.5.4 instead of restating it. The cost-prop check at link catches version skew and implicit (derived, built-in) satisfactions, since a declared one that fails is rejected at package compile; an open prop does not make a candidate non-viable (Rule CT8.1).
- **M9, M10 (refine D6).** The static prover gives no `assumed` status (`--no-pbt` belongs to `fixed verify`). A `proved` status obtained by enumeration in the test build is a proof, recorded in the interface when `fixed verify` has run, and reaches importers only (Rule P8.5, `spec/quantities.md` §4, `spec/memory_management.md` §20.3). Whether other test-build results reach importers is left to the owner.
- **M11 (refines D9).** Effect operations keep `own` on every argument; table calls follow Rule CM4.6 (Rule E7.7).
- **M12 (refines D16).** A `Static` cell carries a count word holding the immortal sentinel, which `dup` and `drop` leave alone; a `Heap` cell never holds a counted reference to a cell of a class without a count (Rules PR3.1, PR7.3).
- **M13 (refines D11).** The type table has a row for every kind of cell (data variant, closure, string, flat container, blob), each saying what `copy`, `size` and the printer read (Rule CM8.8).
- **M14 (refines D8).** Generic code reads the variant of a value that may be an immediate through the accessor `T.variant(x, witnesses)` (Rule CM3.7, `spec/pattern_matching.md` §8.4).
- **M15 (refines D14).** Every evidence entry, passed or captured, has one layout holding the handler's marker, through which the frame is found (`spec/effects.md` §7.1, Rule E7.2).
- **M16, M17 (refine D11).** `inspect` and `trace` are declared in the prelude, and a user declaration of the same name shadows them. The sinks are `inspect`, `trace` and the optional message of `unreachable`; there is no panic construct, and the failure report of a prop is printed by the test driver with the same printer, not written as a string literal (Rules DG3.1, DG3.2, `spec/stdlib.md` §5).
- **M18.** The grammar is not extended to `let x: T = …`; examples use parameter types (Rule 8.4, §8.5).
- **M20 (refines D6, D12).** The test build of a package uses that package's `package.fixed` as its application root (`spec/compilation_model.md` §8, Rule 8.4). (Superseded in the fourth round, "No deferred sites": the application root is no longer a resolution level.)
- **M21 (refines D6, D12).** A status is per (prop, satisfaction); a satisfaction that received no run is open for that prop; the prop's reported status is the weakest over the satisfactions that ran, and the report lists the others (Rule P7.7.a).
- **M22, M23.** The link report adds props tested under another binding, decisions resting on `assumed` props and each satisfier's claims beside the contract; the lock file records deferred sites (Rules RP5.3, RP5.4; withdrawn in the fourth round, "No deferred sites"). Rule RP4.3 no longer narrows or shares tags.
- **Minors.** Built-in candidates count as declared in the standard library package, before its source declarations, and rule 4 of Rule 6.5.5 names the first capability of the bound set in canonical bound order. A test build keeps diagnostics (OQ-DG3 closed). A choice-point immediate prints with its chosen type where the choice point is known at the site, and as the raw slot through generic code (Rule DG3.4). Deferred sites are bound by level 5 only, since the link unit holds every satisfaction such a site sees (Rule 8.4.b; withdrawn in the fourth round, "No deferred sites").

Items B3, B4, M1, M8, M19 and the remaining part of M10 waited for the owner; they are decided below.

## Owner's decisions after the consistency review (third round, 2026-11-20)

The writers of the specs and the reviewer left thirteen questions for the owner. The answers:

- **A. Descriptors on every cell.** Accepted: every cell, in every class, carries its tag and reference map; only a `Heap` cell adds a count. This gives up the headerless stack cells of the first memory design. Omitting the descriptor from a cell that provably never reaches code that does not know its type stays open as an optimisation (`spec/memory_management.md` OQ-MM7).
- **B. `assumed` is written, never inferred.** A prop has the status `assumed` only when the programmer writes `assume prop` (the word is provisional). A prop that nobody checked is *open* and steers no compiler decision: `--no-pbt` and an undecided asymptotic cost bound leave a prop open. The order of statuses is open < `tested` < `assumed` < `proved`; the facts lane takes the last two. This settles B3 (a fork site takes `proved` or `assumed` props), M8 (an undecided asymptotic bound is open) and M10 (no test-build result other than a proof by enumeration reaches a facts lane, and that one reaches importers only).
- **C. Package scope.** `using` at package scope is written in the file `package.fixed` at the root of the package; the application root is that file in the package that declares `main`.
- **D. The table-call rule** as restated in Rule CM4.6 (amendment B1).
- **E. One `ref` witness per lifetime class.** The family of value witnesses stays fixed.
- **F. No witness travels with an anonymous result.** The choice point is bound by symbol at link. *(Author's consequence, not debated:)* the anonymous result of a requirement is therefore one choice point owned by the requirement and shared by every implementation; two implementations that construct different concrete types leave it without a viable candidate, which is a link error. This settles M1.
- **G. A link unit is an application.** A library is not a link unit; its escaping choice points stay unbound until an application links it. (Its deferred sites did too, until the fourth round withdrew them: "No deferred sites".)
- **H. `Clone` is derived only on request**, by a satisfaction declared without a body.
- **I. Naming.** camelCase for every value-level name, PascalCase for every type-level name (`spec/stdlib.md` Rule S1.1). The specs are renamed; the prelude, the examples, the benchmarks and the compiler's built-in member names are not yet.
- **J. Captured evidence and parallel lanes.** A closure carries one bit that is set when it holds captured evidence; a fork site that would call a function-typed parameter tests it and stays sequential when it is set. This settles B4.
- **K. `use` accepts lower-case names**, so a `pub fn` can be imported (M19).
- **L. The sixth resolution level is removed.** It could never decide.
- **M. Derived and named satisfactions.** No preference: a pair with a derived or unnamed satisfaction and a named one in scope is ambiguous until a `using` chooses (`E061`). *(Author's consequence:)* a `using` must then be able to name an unnamed or derived satisfaction, so `SatisfactionRef` also takes the pair form, `using Money satisfies Ord`.

The error for an unbounded `show`, `==` or `clone` is `T022`: the compiler's catalogue numbers typer errors `T0xx`, and the spec's first choice, `E064`, was withdrawn. Still not decided: the exit code of `fixed verify`; how a release build is requested; minors 7, 8 and 14 of the review.

## Owner's decisions (fourth round, 2026-11-21)

Three questions left open by the earlier rounds and by `docs/decisions/P0-spec-review-2026-11-20.md` §4. The owner's words are quoted; the rest is how they were written into the specs.

1. **Exit codes.** "Exit code: 0 no failure, then let's give each error class a number, we have space for 64 error numbers." One table for every command (`spec/reports.md` Rule RP5.5): `0` for no failure, `1` for an internal compiler error, `2` for a usage error, and one number per error class from `3` on (twenty classes so far), numbered in the order of the pipeline, at most 64 classes, clear of the codes the shell reserves (`126` and above). A run with errors of several classes exits with the smallest class number, which is the class of the first phase that failed. `a + b` stops at the first stage that fails and returns its code. Rule P7.7.b refers to the table. This settles the exit code of `fixed verify`, left open in the third round. *(Author's choices, owner to confirm: the class list and its numbers; `1` for an internal error, since the JVM already returns it for an uncaught exception; `2` kept for usage errors, as the shell and the compiler use it today; the smallest-number rule.)*
2. **List literals.** "A choice point the compiler picks unless the user overrides it e.g. `[1, 2, 3] is List of u8`." A list literal `[e1, …, en]` is an abstract constructor call through `Sequencing.cons` and `Sequencing.empty`. Unless a concrete expected type or an ascription fixes its type, it is a choice point (D1.2) whose bound set is what its context requires together with `Sequencing of E`, the least capability that has both `empty` and `cons`; selection binds it at application link (D4, D5). Elements take the element type (Rule 5.7). The user fixes the type with the ascription `e is T`, new in grammar v0.4.14, which is one rule for every expression (list, integer, float and string literals, abstract constructor calls, any expression): it fixes the type, the type must satisfy the context's bound, and it is not a conversion (`spec/type_system.md` Rules 5.10, 5.11; `spec/compilation_model.md` Rule CM8.1). Not built: the typer gives every list literal the type `List`, and examples 02 and 11 keep their stopgap until the choice point is built. *(Author's choices: the ascription binds tighter than `*` and looser than prefix `-`; it names a type, never a bound (`T024`); requirements are gathered within the enclosing function, and a member call adds none; literals whose types unify are one choice point; `[]` with nothing fixing its element type takes `()`; an ascription on an opaque result of another function's choice point is `T002`, since only the link step chooses it (D2, F); the only use-derived bound set is a literal's own (`spec/type_system.md` §6.5.1).)* The examples of Rule 7.3.c and `spec/quantities.md` §10.3, which wrote `let x: T = …` against M18, now use an ascription.
3. **Derived `fold` of linear data.** "Yes, of course use the loop form." The derived `fold`, `unfold` and `map` of linear data (a variant without fields, a variant with a field of type `Self`, each variant's field of type `Self` its last field, no other field mentioning the type: `List`, `Nat`) run in bounded native stack; trees, rose trees and snoc lists do not yet (`spec/type_system.md` Rule 7.4.b.3, `spec/memory_management.md` OQ-PR5). The loop form of `fold` reverses the spine (in place only where it is exclusively owned, since `fold` borrows `self`) and folds from the end; it measured +8.1% instructions and −23% best cycles on `nat_loop` (P0 §4). The code is being written separately. *(Author's choice: the definition of linear data is the compiler's present one.)*

## Corrections to statements made in this debate

- "The reference map costs 6–8%" was wrong about the cause (D16).
- "A parameterised cell such as `Pair of (u8, u8)` must keep 64-bit slots, or the layout needs run-time records per instance" was wrong: the layout is a function of the argument witnesses (D7).
- "With universal `show` and `==` the parametric count becomes meaningless" was overstated: every type variable would behave as `is Show + Eq`; `T -> T` keeps one implementation.
- "Under implicit evidence parameters a callee can intercept an effect its type does not mention" is not true of a faithful row-polymorphic design; Koka prevents it with row variables and `mask`.
- "A private data type gets a packed layout" was loose: it gets direct field access; narrow-field packing inside cells is among the accepted losses.

## Open after this round

- The exact bit layout of immediates and the tag table (D7, D11).
- Whether `named` is the keyword (D12). Decided (fourth round, below): the keyword is `as`, and `named` is withdrawn.
- The 8-byte header (D7).
- The suspected fault behind the ownership-clone measurement (D15). Answered: there is none (`docs/baselines/runtime-2026-11-23-debts.md` §1, OQ-CM16).
- About 4% on `list_pipeline` and `records` against `main` is unexplained; `fx_drop` still recurses on children other than the last. Answered: the 4% does not reproduce (`docs/baselines/runtime-2026-11-23-debts.md` §2, OQ-CM17); `fx_drop` runs in bounded native stack for every shape since `b746e8d`.
- OQ-CM1 is closed by D13; OQ-CM5 by D12; OQ-CM8 by D9; OQ-CM4 and OQ-T2 by D3.

### Derived `Functor` (fourth round, 2026-11-21)

Owner: "A now, B planned." A derived `map` rebuilds a value only where it can reach every occurrence of the rightmost parameter: the parameter itself, or the last argument of a data type that itself derives `Functor`, and only when the parameter is unbounded (`spec/type_system.md` Rule 7.4.c). Other types derive no `Functor` and the diagnostic names the blocking field. Planned: derivation through a function result (`u64 -> A`) by composition. Not planned: a map over any parameter position.

### Integer overflow and division (fourth round, 2026-11-21)

Owner: "C with prover or refinement removes Effect. Division with Effect. We ship standard effects that turn into maybe, either, raises integer size."

- Arithmetic on a bounded integer type that can leave the type's range performs the effect `Overflow`. Division and remainder perform an effect when the divisor can be zero. `MIN / -1` and `MIN % -1` are overflow.
- The effect is absent from an operation's type where the prover or a refinement shows the result in range (or the divisor non-zero). This is a facts-lane decision (`spec/properties.md` Rule P7.8.a): only `proved` and `assumed` remove it.
- The standard library ships handlers that turn the effect into a `Maybe`, into an `Either`, and one that raises the integer size.
- Nothing wraps silently and nothing is undefined behaviour.

Author's choices, confirmed by the owner on 2026-11-21:

1. Two effects: `Overflow` (`+`, `-`, `*`, negation, `MIN / -1`, `MIN % -1`, narrowing conversions) and `DivideByZero` (`/`, `%`).
2. Floating-point arithmetic performs neither; it follows IEEE 754.
3. An operation on literals, or one whose range is proved, has no effect in its type, so `i + 1` inside a `fold` over a bounded range stays pure.
4. Explicit members with no effect stay available on `Numeric`: `wrappingAdd`, `saturatingAdd` and their kin. A hash function says what it means.
5. An unhandled `Overflow` or `DivideByZero` at `main` aborts with the position of the operation.
6. "Raises integer size" cannot be an ordinary handler: it changes the type of the result. It is a form that computes the block at the next wider integer type and narrows at the end, performing `Overflow` once if the final value does not fit. Beyond 64 bits it needs the wider immediates of OQ-CM7.

Not built. Today `+`, `-` and `*` wrap, and `MIN / -1` and `MIN % -1` are undefined behaviour in the emitted code. (This record first said the same of division by zero. That was wrong: the emitted code checks the divisor and exits with status `101` and `fixed: panic: integer division by zero`.)

Written into the specs as `spec/effects.md` §3.6 (Rules E3.6–E3.6.j), `spec/stdlib.md` §4.9 and §4.13, `spec/type_system.md` §5.7 (`T025`), `spec/properties.md` Rules P4.2 and P7.8.a, and `spec/reports.md` Rule RP5.5. The further choices made there, each marked *(author's choice)* in the spec:

- Both operations are abortive: a handler that supplies a value would make `a + b` depend on the handler in force, and would make every operation a possible continuation capture; the handlers asked for do not resume, and the explicit members give a chosen value.
- An operation on a value of a type parameter has the row of `Numeric`'s requirement, whatever type is supplied: generic numeric code declares `Overflow` even when called at `f64`. A literal at a type parameter performs `Overflow` through `fromI64`.
- Constant arithmetic is evaluated at compile time; a result that does not fit is `T025`.
- A `tested` or open premise removes nothing; rows are fixed at the package compile. The arithmetic effects of a body are checked after the static prover has decided its range goals, under a deterministic resource limit, so a row never depends on the machine.
- Every refinement on a bounded integer type is established only by `proved` or `assumed`, since a caller cannot see whether a body removed an effect by it; otherwise `E107` *(owner to confirm; a run-time check was rejected because it would put prop bodies into the binary)*.
- Every `fn`, private ones included, declares the effects (Rule E5.2 unchanged); the alias `Arithmetic` names both.
- Derived members perform no arithmetic effect of their own; a callback's effect joins the row of the function that passes it. In a prop body an arithmetic effect is allowed and is a counterexample when it happens.
- Handlers `arithmeticOrNone` (to `is Optional`) and `arithmeticOrError` (to `is Result of (ArithmeticError, A)`; the prelude names its result capability `Result`, not `Either`). `widen(body)` is a prelude function the compiler types, so the grammar does not change; at `i64` and `u64` it is `T026` until OQ-CM7.
- The members without effects are on `Numeric`: `wrapping…`, `saturating…` (no default bodies) and `checked…` (default bodies through `arithmeticOrNone`).
- At `main` the runtime prints `fixed: panic: arithmetic overflow at <file>:<line>:<column>` and the program exits with status `101`. The position is a hidden argument that program handlers do not see. A run-time abort is not a compiler exit code.

**Open direction, not a decision.** The owner added: "we might need to introduce dependent types as a better solution to 'raise integer size'. It might even start simplifying other parts of our system." Recorded as `spec/type_system.md` OQ-T3, which names where the specs already meet the idea (refinement capabilities with value parameters, `boundedPositive(lo, hi)`, the prover removing `Overflow` by range) and designs nothing.

### No deferred sites (fourth round, 2026-11-21)

Owner: "B. Error at library".

The option as it was put: an ambiguity is an error where it occurs, `E061` at package compile. The library's author writes a `using`, or takes the satisfaction as an explicit bound (`fn sortAll(xs: List of (T is Ord))`), so that the caller chooses and the choice travels as an ordinary witness, the per-use binding of D1. There is no deferral mechanism at all, and the link stage resolves no satisfaction site. It follows answer M of the third round: an ambiguity between satisfactions is an error on purpose.

The deferred sites of D12 (an author's choice) are withdrawn, and with them their mentions in M5, M22/M23, the minors and answer G above. Written into `spec/type_system.md` Rule 8.4.b (rewritten as the error rule, with both ways out in the diagnostic) and Rule 8.6.a, `spec/compilation_model.md` Rules CM6.6, CM6.7, CM7.1, CM8.5 and §8, `spec/memory_management.md` §20, `spec/reports.md` Rules RP5.3, RP5.4 and RP5.5 (class `7`), `spec/cost.md` Rule CT8.1, `spec/syntax_grammar.ebnf` (`UsingDecl`) and `docs/plans/implementation-plan.md` (the CLI, Phase 4.2 item 4, the pipeline). *(Author's consequences, owner to confirm:)*

- The fifth resolution level, `using` in the application root, is removed, as the sixth was (answer L): it decided only sites left open for the link. In the application package the application root is the package scope, level 3. A test build's application root is no longer a resolution level (refines M20).
- The satisfaction of a data type that enters a choice point's pool is resolved at the site that created the choice point (M4); if the resolution there does not decide between several satisfactions of the pair, that type is not a candidate at the choice point. Selection therefore never meets two satisfactions of one pair, and its only error stays zero viable candidates (D5).

### Recursion inside a capability (fourth round, 2026-11-21)

Owner: "make recursion strictly forbidden inside capability".

A default body of a capability that reaches itself through calls to members of the capability on `self` (or on another value of type `Self`), directly or through other default bodies of the capability or of the capabilities it extends, is an error in every case: neither a structural argument nor `Diverge` admits it. The check of Rule 7.4.h did not see such a cycle, because the call goes through the table: `cap Sz: fn sz() -> u64 = self.sz()` was accepted and loops forever. Written into `spec/type_system.md` Rule 7.4.j and `spec/reports.md` Rule RP5.5, and built in `typer/Totality.scala`. *(Author's choices, owner to confirm:)*

- A new code, `T028`, rather than `T027`: Rule 7.4.h requires `T027` to show `with Diverge` and structural recursion as ways out, and here neither is one. Its ways out are to leave the member without a default body, to write the default with members that do not call back, or to use `fold` or `para` of the data the capability exposes. Class `6`, type error.
- The bodies of a `satisfies` block stay ordinary functions under Rule 7.4.h: structural recursion on the data is how a user writes a fold. A call of the same member on `self` unchanged in such a body was already `T027`, for data, generic data and scalar types, because the receiver's type is known.
- The check reads the capability's declarations alone: a cycle among its default bodies is an error even if a satisfaction gives a body that would break it.
- A call on `Self` in an extended capability reaches the default bodies by which extending capabilities restate the member, and restatements by two capabilities that extend one base are read together. Calls covered: member calls, comparison operators on `Self`, a static member by the capability's own name, and calls from nested functions and lambdas. Not seen: a cycle through a `satisfies` body back into a default body, and one through a function that takes the value at a bound.

No program of the prelude, the examples or the test programs had such a cycle.

### Data that holds a function of itself (fourth round, 2026-11-21)

Owner: "Allow for now. Let's see if this becomes a problem later, not now". A data type that holds a function of itself (`data Rec: R(f: Rec -> u64)`) admits non-termination that no cycle of named functions shows. It is accepted, as a known gap (`spec/type_system.md` Rule 7.4.h, OQ-T5).


### Shadowing of prelude names (fourth round, 2026-11-21)

Owner: "B Allow and give prelude a path. S1: same rule. S2: yes, error is fine."

The option as it was put: a program may declare a top-level name that the prelude also declares (data type, capability, effect, function); in the program the name then means the program's entity; the compiler warns at the declaration; the prelude's entity stays reachable by a qualified path the program can write, and diagnostics print that path; literals, operators, built-in `show` and the derivation rules always mean the prelude's entities (no rebindable syntax); a program's own capability named like a prelude capability is not derived. S1: the same rule for a name a `use` brings in. S2: a type parameter, or another local binder, that would hide a prelude type is an error, as re-binding an enclosing variable already is.

Written into `spec/type_system.md` §4.3 (Rules 4.3–4.3.h), grammar v0.4.15 (`UseRename`), `spec/stdlib.md` §1, §3.5, §5 and `spec/diagnostics.md` Rule DG3.1. The scope order is local binders, then the package's declarations and its files' `use`s, then the prelude. Author's choices, each marked in the spec:

- The warning is kept (`warning[W060]`); confirmed by the owner.
- The prelude is the package `std.prelude`; a hidden entity is reached with `use std.prelude.List as PreludeList`. `use` gains renaming (`as` was already reserved); types are never written with a path in a signature or an expression.
- Diagnostics print the name that means the entity at the site, otherwise its path (`std.prelude.List`, `geometry.List`), never `prelude.<name>`, and suggest the `use … as` that makes it nameable.
- The specs said nothing about collisions inside a package: a declaration and a `use`d name, or two `use`s of different entities, with one name, are `T003`; the same entity twice is allowed.
- S2 is `T004`, the code the compiler already gives a type variable that re-binds a bound name; new Rule 4.1.b states it for every binder position: named type variables, `of` parameters and row variables; value-level binders keep hiding a function in their scope, prelude or package, without a warning.
- The prelude's satisfactions stay always in scope when their names are hidden: hiding changes what a name means, not which satisfactions exist. A program's `List` takes list literals only by satisfying `std.prelude.Sequencing`, and `[1, 2] is List of u8` names the program's `List`. `==` always needs `std.prelude.Eq`. A `pub data List` hides nothing in an importer until the importer `use`s it.

Built: the prelude's own scope, syntax and derivation naming the prelude, no derivation of a program's capability (P0 §4), and `T004` for `IDENT is Bound` (`Namer.introduce`). Not built: `W060`, the path and `use … as`, paths in diagnostics, `T003` for `use`d names, `T004` for a bare `of` parameter and a row variable (`docs/plans/implementation-plan.md`, Phase 4.2, item 23).

### Confirmations and further decisions (fourth round, 2026-11-21)

- Arithmetic effects: "T is Numeric function always declares Overflow, even when called at f64. Simplest sound rule. Yes." "Refinements on bounded integers must be proved or assumed. Yes." (`E107`.)
- Hiding of prelude names: "Keep Shadowing warning (unless a named using is present of course)", clarified as "I just meant using of named satisfaction": `W060` is always given for a hidden name; selecting a named satisfaction with `using` gives no warning.
- A satisfaction where one already exists: "A, with file-scope and package-scope using allowed". A package's satisfaction of a pair that has a built-in or prelude satisfaction must be `named`; it is selected by `using` at any scope; where selected, operators and tables follow it (`spec/type_system.md` Rule 8.4.c, `E066`).
- Totality: "A. Enforce spec, and suggest in the error how to rephrase using para". Recursion between named functions is an error whose diagnostic shows the rewrite with `fold`, `para` or `unfold` (`spec/type_system.md` Rule 7.4.h, `T027`). The totality of a derived `unfold` is open (OQ-T4).
- Exit codes: the owner confirmed the class list with one change, "not supported yet = 99". Number `13` is free.
- Totality, amended the same day after the first enforcement run showed what the strict rule makes inexpressible (traversal of non-regular types, polymorphic recursion, deliberate non-termination). Owner: "we need to allow structured recursion so users can define their own folds … recursive call is legal only on a strict sub-value of a matched parameter. Still total." and "let's now allow general recursion as effect. fn f(…) with Diverge". Rule 7.4.h now accepts structural recursion (total, no effect) and any recursion under the effect `Diverge`; everything else is `T027`.
- Owner: "confirm all 5". `Diverge` has no operations and no handler; a function with it is not total (no proof by enumeration over it, never a fork site, cost bound per step); a mutual cycle is structural only if every call on it passes a strict sub-value; structural recursion takes one native frame per level; an `unfold` whose termination is not `proved` or `assumed` has `Diverge` in its row (Rules 7.4.h and 7.4.i).
- Release build: the owner first chose a flag, then replaced it ("No, sorry, let's do B"): a separate command. `fixed ship` builds the development executable, `fixed release` the release executable; there is no `--release` flag.
- `assume`: spelling `assume prop name: …` confirmed. "The keyword simply states the program wishes to treat the property as if it were proven." The compiler relies on `proved` and `assumed`, not on `tested` or open; evidence is reported separately and may be anything. `fixed verify` still tests an assumed prop: a proof gives a warning that `assume` is unnecessary (`W108`); a counterexample gives a warning, not an error (`W109`), and the prop stays relied on.
- Owner, on the consequences of "No deferred sites" and of Rule 7.4.j: the removal of the resolution level "`using` in the application root" is accepted; `satisfies` bodies stay ordinary functions under Rule 7.4.h; default bodies of two capabilities that extend one base are checked together. Still to be settled: whether a cycle among default bodies is an error when a satisfaction would break it (decided below: "Reading 1", Rule 7.4.j, and OQ-T6).
- Anonymous result in a requirement: owner chose "A". A requirement `fn keys -> is Sequencing of Key` in a `cap` is one choice point, shared by every satisfaction of the capability and bound once at application link; each satisfaction builds the result through the bound's constructors. A capability whose satisfactions need different result types names the type as a member (as `Part` and `Key` are).
- Cycle among default bodies: owner chose "Reading 1, with the possibility of reading 2 in the future". The check reads the capability alone (Rule 7.4.j); a per-satisfaction check is open question OQ-T6.
- Naming an unnamed satisfaction: owner replaced the pair form. "Instead of a pair form we can introduce an automatic name 'Derived'.DataRef.CapRef, e.g. 'DerivedMoneyOrd'." `spec/type_system.md` Rule 8.4.d; `SatisfactionRef` is a name only.
- Layout of immediates and of the link-time type table (OQ-CM13): owner leaves both open until they are built and measured. "Layouts are measurement-lane matters; deciding before any code exists gains nothing." The drafts in `spec/compilation_model.md` stay provisional.
- Strings: owner chose code-point order ("B") and added "we should standardize strings to utf-8". A `String` is valid UTF-8; `Ord` is code-point order, `Eq` compares code points without normalisation (`spec/stdlib.md` Rule S3.7).
- Input that is not valid UTF-8: owner chose the effect, "A. + readBytes -> Bytes + String.fromUtf8(bytes)". `readLine` and `String.fromUtf8` perform the abortive effect `Decode`; `readBytes` returns raw `Bytes` (`spec/stdlib.md` Rule S3.7.a).
- `length` and `Overflow`: owner chose to declare it. "A. Declare it. This then points us the prover being able to eliminate Effects as well." `Sequencing.length -> u64 with Overflow`; the prover removes the effect at a call where it shows the operation cannot overflow (`spec/effects.md` Rule E3.6.e.1); the general case is OQ-E11.
- Removing effects (OQ-E11): owner rejected the framing as a fixed list. "We will get better at removing more effects as the system improves; including eventually removing Console from user specification when the body doesn't actually use it. This means, for now we can start with A, just arithmetic." On what a callee exports: "Let's start with Z, and a limited form of X where we can also warn the user the effect is not actually observable in the code and the compiler will remove it anyway." Recorded as `spec/effects.md` Rules E3.6.e.1 (arithmetic only, for now), E3.6.e.2 (a second function with a refined parameter and no effect) and E3.6.e.3 (`W086`: a declared effect the body cannot perform is removed). A `pub` function keeps the declared effect in its exported row: confirmed, "keep for pub, this is actually useful for semantic versioning later on".
- Automatic names, details (Rule 8.4.d): capitalised primitive names agreed. Two prefixes: "DefaultMoneyOrd. When only a derived instance is present it gets both names, when only the hand written version is present DerivedMoneyOrd is not present, when both exist they are separate." Capability arguments: "when the Part is specified, then the name expands, e.g. DerivedListSequencingOfU8". Author's choices left: spelling of several and nested arguments, built-in satisfactions count as derived, scope and collision of automatic names.
- Written and derived satisfaction of one pair: confirmed, "better worded as Default shadows Derived, users should generally use Default".
- List literal, details (Rule 5.10): a member called on the literal's value adds the member's capability to the bound set ("B"); an empty `[]` whose element type nothing fixes is an error, `T029` ("Do we have variance in Fixed yet? B. Error … for now if we do not"; the language has none); literals whose types unify are one choice point ("A").
- Confirmed by the owner: several capability arguments in an automatic name follow in written order with no separator; a built-in satisfaction counts as derived and has both names, a prelude satisfaction with a written body has `Default…` only (Rule 8.4.d). "1A, 2A, 3A" on `spec/stdlib.md` Rule S3.7.a and §3.7: the effect is `Decode` with the operation `invalidUtf8`; `Bytes` is a named prelude type; `String` equality compares code points with no normalisation.
- Cardinality and effects (`spec/reports.md` Rule RP4.1): owner chose "A, extended to abortive effects: |A -> B with R| = (|B| + outcomes(R))^|A|, where Diverge gives 1, Overflow 1, DivideByZero 1, Fail of E gives |E|, Decode gives count of u64 offset (or 1 if position is not value of program). Resumable effects (Console) stay outside count." The offset of `Decode` reaches its handler, so it counts `|u64|`. General form: an abortive effect counts the arguments of its operations.
- Keyword for the name of a satisfaction: owner chose `as` ("B"), accepting that `as` renames in a `use` and declares here. `Money satisfies Ord as ByAmount:`. `named` is withdrawn (closes `spec/compilation_model.md` OQ-CM14). Author's choice: the tail `use a.b.T satisfies C named N` is removed and not respelled, since `as` there would read as a rename; a named satisfaction is imported by its name (`use shop.money.ByAmount`).
- Derived `Functor`: owner chose "A". No declaration is needed (Rule 7.4.c as written); that the compiler asks for `T satisfies Functor` is a fault (P0 §4).
- Refinements: owner chose "Gap 1: A", any known type may stand before `is` (`u8 is between(0, 150)`, `Bytes is validUtf8()`; grammar `RefinedType`), and "Gap 2: A. Let's start with constants, but this is another feature pushing us to bring in dependent types." Arguments of a refinement are constants (Rule 6.3.3); the `validateWith` example with `constraint(lo, hi)` is removed; the planned relaxation to any total expression moves under OQ-T3. Author's choices: an `is` after `of` refines the argument, parentheses refine the whole type; a name before `is` that is a type in scope, with only refinement calls after it, is a refinement and not a binder.
- Confirmed by the owner: an `is` after `of` refines the argument; a known type name before `is` with only refinement calls is a refinement, not a binder (Rule 6.3.0).
- One-line bodies and `data` without a body: owner chose "Part 1: A", the grammar stands, one member may follow the `:` on the same line and several need a block (Rule 7.1.b), and "Part 2: C", `data Metres` is an empty type, for phantom tags (Rule 7.1.a). Both are faults of the parser until built (P0 §4).
- Tuples of three or more elements: owner chose "C for now. Let's make Tuple a proper HList instead of B later on." A tuple has two elements; more is `T031` (Rule 5.12); the heterogeneous list is open direction OQ-T7.
- `i128` and `u128`: owner chose "A". Removed from the language for now; the widest integer has 64 bits and `T026` stands. The two names are reserved (`T032`). They return with OQ-CM7, or not at all if types that carry ranges (OQ-T3) answer the need.
- Termination of `unfold` (OQ-T4): owner chose "D plus unfoldN in prelude". The prover recognises two shapes of step, a counter and a structure, and the program states no measure for now (Rule 7.4.i); the derived `unfoldN` is bounded and never has `Diverge` (Rule 7.4.i.1). An explicit measure stays open. Author's choices to confirm: `unfoldN` takes a value `end` that replaces the seeds left at the limit, and the limit bounds depth.
- Confirmed by the owner: `unfoldN` takes the value `end`, and `limit` bounds depth (Rule 7.4.i.1). On imports of a named satisfaction: "We use its name and can rename it with as like other imports." The tail `use … satisfies C named N` is gone.
- Tail calls (OQ-PR5): owner chose "D. A, plus a warning". A self tail call is a jump in every version and build; a tail call round a cycle that takes a frame gets `W087` (`spec/memory_management.md` Rule PR7.3.a).
- One effect at two `of` arguments (OQ-E10): owner chose "B, we should also be able to give an alias name to help the program disambiguate. That would be its own open question." The type on a clause parameter picks the instance (`spec/effects.md` Rule E6.1.a, `E096`); the alias name is OQ-E12. Correction to the option as presented: patterns had no typed binder, so the grammar gains `HandlerParam` for clause parameters only.
- A name for an instance of an effect (OQ-E12): owner chose "A". A handler clause may name an alias that expands to exactly one effect (`spec/effects.md` Rule E4.5.c.1, `E097` otherwise). The alias is a name only; no new kind of effect declaration.
- Refined `String` in an alias (OQ-S3): owner chose "A and B, two spellings here is fine". `String is minLength(3) + maxLength(32)` and `String + minLength(3) + maxLength(32)` mean the same refined type (Rule 6.3.0). No `Stringlike`. OQ-S1 closed as already answered.
- Static prover (OQ-P1): owner chose "D. We use an existing Scala library", against the three options offered (own prover, external SMT process, both). Candidate named by the author and probed: Princess. It resolves and runs from the compiler's Scala version and answered the three obligations of the probe correctly (`spec/properties.md` OQ-P1). The choice of library is for the owner to confirm.
- Prover budget: owner, "We check Princess, if it supports a step limit then B otherwise C. We record result in both cases." Checked: the library's check-point hook (`Timeout.withChecker`) counts steps deterministically when the prover runs on the calling thread (91 551 steps in every run, two processes; a limit of 1 000 stops it). So the budget counts steps (`spec/properties.md` Rule P7.1.a), and statuses are recorded in a file under version control (Rule P7.1.b). The convenience interface (`SimpleAPI`) proves on another thread and is not usable for the count.
- Corrections after the site pass of 2026-11-22: the warning for a declared effect the body cannot perform is the existing `E081` ("unused declared effect"), not a new `W086`; Rule E3.6.e.3 adds only the removal. The example `DerivedListSequencingOfU8` is kept as the owner's illustration of the form; the spec's worked example is a written satisfaction (`DefaultPacketSequencingOfU8`), since the prelude's `List satisfies Sequencing` has a body. `TypeAliasRhs` gains the `is` form; the lambda examples of Rules 7.4.i and 7.4.i.1 use the grammar's parentheses.
- Confirmed by the owner (2026-11-22): the prover's default budget of 100 000 steps, the file name `props.lock`, one file per package (`spec/properties.md` Rules P7.1.a, P7.1.b).
- Cardinality of a function with a resumable effect: the author had misreported the rule in force (it said `ω`, not "outside the count"). Owner: "We can use ε₀ since we will be using a 4 polynomial to handle cardinality tracking", with reference to `Constructive-Programming/scala-cardinality` issue 39. `spec/reports.md` Rule RP4.1 takes that carrier, `a·ε₀ + b·ωⁿ + c·ω + d`, with its order, its table of tiers and its power rules, and a function with a resumable effect counts `ε₀`. Author's reading to confirm: the coefficient is one `ε₀` for such a function whatever its argument and result; recursive types follow the issue's rules, which are still being derived there.
- Count of a function with a resumable effect, refined by the owner: "ε₀ times pure count, so bool -> bool with Console is 4ε₀. Coefficients then still distinguish such functions." Recursive types follow the rules of the analyzer's issue, still being derived there (confirmed).
- Performing one of two instances of an effect: owner chose "C". The argument types decide where they can, the expected result type for an operation without such a parameter, and an alias of the instance is always allowed and required where types do not decide (`spec/effects.md` Rule E6.1.b; `E096`).
- Type alias with value parameters: owner, "Legal when alias is used with constants". The alias expands at its use and the constants-only rule is checked on the expansion (Rule 6.3.3). The README section is renamed "Refinements: functions that generate capabilities" and says that dependent types are an open direction.
- What `clone` means: owner, "Let's take it to mean copy the value to heap and have it immediately qualify for reference counting. It should be viewed and documented as an escape hatch for values the program knows will be long lived. When used immediately after value initialization it is equivalent to having asked for the value to be heap allocated. Having custom clones also means allowing the program to optimize memory management." `spec/stdlib.md` §4.11 is rewritten and `spec/memory_management.md` gains Rule MM5.5.a. Author's reading to confirm: parts already on the heap are shared by the derived `clone`, not copied.
- Derived `clone` shares what is already on the heap: "confirmed, but will change when goose-like frames come into use". Until frame allocation is built the derived `clone` is a plain share.
- Confirmed by the owner (2026-11-22): a top-level declaration ends its line; two declarations on one line are `P001` (grammar `CompilationUnit`).
- `suchThat` and `implies` (2026-11-22): owner chose "A and A2". `suchThat` guards the body in the prover and in testing; `implies` short-circuits like `||` (`spec/properties.md` Rules P5.4.b, P6.2).
- Count of a function with a resumable effect whose pure count is infinite: "let's drop the coefficient for now"; it counts one `ε₀` (`spec/reports.md` Rule RP4.1).
- `props.lock`: "failed props should be recorded." They are, as `failed`, and are never reused from the record.
- Code of the warning for an unused declared effect: `E081`, the spec's; the compiler's `T017` is to be renamed.
- Fusion (Rule 7.4.b.1, condition 3), 2026-11-23: owner, "Folding.fold count as auto-derived for fusion? Yes". The measurement that fusion is built nowhere is in `docs/baselines/runtime-2026-11-23-debts.md`.

### Frame allocation: design points (2026-11-23)

The first increment of frame allocation (`docs/baselines/runtime-2026-11-23-frames.md`) left eight design points open. The owner's answers, one at a time:

- **F1, how a result reaches the caller's frame:** "B. Hidden destination parameter, as spec." A function that may return a fresh cell takes the destination as a hidden parameter, through any call depth, closures and recursion included (`spec/memory_management.md` Rule MM7.1). The clones `g#frame` of the first increment were a stage on the way. Built for direct calls (2026-12-22, "results and temporaries on two stacks"); a call through a closure builds on the heap.
- **F2, a frame cell that holds a heap reference:** "A. Borrowed case is common one … and keeps reset trivial." A frame cell may hold a reference to a heap value whose owner provably outlives the frame (Rule MM4.2, case 1); no drop list is built for now (case 2), and a cell that would own a heap reference stays on the heap. Built (2027-01-01) for a program that is compiled whole, where the owner is used again on every path or every caller keeps it; a package lends nothing (Rule MM4.2, "Cells that borrow").
- **F3, reuse and frames:** "B. Frame cells may be reused in place." A cell proven local that is rebuilt (an accumulator carried through a loop) lives on the frame and is overwritten at each rebuild, with no count and no test, since a frame cell is known to be exclusive (`spec/memory_management.md` Rules MM3.2, PR6.3.a(2), MM11.4). The author had recommended waiting for the measurement of fusion; the owner decided now. Built in part (2027-01-01): an argument that the callee only takes apart and rebuilds, such as a list that is folded once (Rule PR6.3.b; `docs/plans/compiler-performance.md`, "Frame cells reused in place"). Not built: a rebuilt value that the callee returns.
- **F4, evacuation:** "D now, C later. Bounded copy cannot produce cliff; profile-guided form waits for Phase 6 where it belongs." The compiler may place a value on a frame although one path lets it leave, and copy it to the heap on that path (`spec/memory_management.md` Rule MM5.5), only where the value is a flat cell (no child cell to copy), so the cost of the copy is bounded by the cell's size. Evacuation of deeper values waits for profile data (Phase 6). Each site is reported (§19). Not built. **Potentially replaced by flat values (owner, 2027-01-01), and kept in case anything else changes.** Data of up to eight words has had no cell since 2026-12-27 (`spec/compilation_model.md` Rule CM3.9), and a census found no cell in `bench` or `examples` that the copy would save (`docs/plans/compiler-performance.md`, "A census for the bounded copy").
- **F5, a tail call and the caller's frame:** "C. A where callee is known, B through closures and tables." A call in tail position to a function known at the call site closes the caller's scope before the callee runs, as Rule MM5.1 says: the frame is reset first, and a value reachable from the call's arguments is not placed in the closing scope. A tail call through a closure or a capability table keeps the caller's scope open until it returns. **Replaced (owner, 2026-12-23): one rule for all calls, for now.** A call in tail position closes the caller's scope before the callee runs, unless an argument of the call lives in that scope; then the scope stays open until the call returns. No value of a scope is given to a closure or a table, so a tail call through one always closes it, and code that calls itself through a closure runs in constant stack. Keeping the scope open gained nothing: it would let a closure take a value of the caller's scope only if its type also said that it does not keep that argument, which function types cannot say. If they can one day, the same rule covers that case. Built (Rule MM5.1): a scope closes as soon as nothing that follows uses it.
- **F6, the order in which derived `map` and `unfold` build a list:** "B". They build in order, in one pass and in bounded native stack, by allocating each cell with its tail left open and filling it at the next step (a hole, as in tail-modulo-cons and constructor contexts). The write into the cell is internal to Core and invisible to the program. This replaces building the list reversed and reversing it, which is what the compiler does today, and makes `spec/type_system.md` Rule 7.4.b.3 true as written. Not built; to be measured after fusion shows which lists remain.

### Fusion: three points (2026-11-23)

- Effects in the step of an `unfold` or in a `map` function: "Yes, it's fine to add the condition now." Rule 7.4.b.1 gains condition 4: those functions have an empty effect row.
- A step that panics or does not end: "introduce arithmetic effect now instead." The arithmetic effects `Overflow` and `DivideByZero` (`spec/effects.md` §3.6) are built now, so that a step that can overflow or divide by zero has an effect and falls under condition 4, in place of a separate rule about panics.
- The builder in another function: "introduce appropriate wording." Condition 1 names the builder: a function of the same package that does not reach itself and whose body is `let`s without effects followed by an `unfold`.
- Fusion against the arithmetic effects (2026-11-23, after the effects were built): owner chose "A. Rule as written: any effect in step or map function blocks fusion. Prover must be able to remove Overflow effect by proving it impossible OR user must provide handler that removes Overflow providing map again with a total function." Condition 4 of Rule 7.4.b.1 stands unchanged. A step or `map` function that performs `Overflow` or `DivideByZero` is fused only when its row is empty, which comes about in two ways: the prover removes the effect (`spec/effects.md` Rule E3.6.e), or the program handles the effect inside the function (a handler such as `arithmeticOrNone`, or a `wrapping…` or `saturating…` member), so that the function is total again. The alternatives (letting the abortive arithmetic effects through when the fold is pure) were rejected.
- Applied (2026-11-24) within that decision, nothing new decided: the prover takes the range of a list's elements as a premise where the list's builder is in view (`spec/effects.md` Rule E3.6.d, item 4, an author's choice for the owner to confirm). Fusion is still blocked by any effect left in a step or `map` function; a fold's own step may keep its checked accumulator and still fuses, as condition 4 says. `docs/baselines/runtime-2026-11-24-ranges.md`.


## Round of 2026-11-24: eighteen questions from the arithmetic, range, layout and traffic work

The owner answered these one at a time. Each entry states the decision and whether the compiler
has it. The spec text follows in the work that builds each one, unless the entry says "as built".

**Arithmetic effects**

1. **When range goals are decided.** Typing and proving repeat: a pass types the bodies and
   collects the range goals, the prover decides them, and the bodies are typed again with the
   results (see 7 for how often). This replaces both the text of `spec/effects.md` Rule E3.6.e
   ("right after the typer") and the compiler's deciding of goals while a body is typed. Built
   (`docs/plans/implementation-plan.md`, item 30).
2. **Budget and record.** One step budget serves props and range goals. Range goals are recorded
   in `props.lock`, in a section of their own; a failed goal is recorded and never reused. The
   budget belongs to the package: the package manifest may state `prover-steps`, `props.lock`
   records the budget used, and `--prover-steps=N` overrides it and rewrites the lock. Order of
   precedence: the flag, the manifest, the value in the lock, the default of 100 000. The same
   source with the same manifest and lock has the same rows on every machine. Where a goal is not
   proved within the budget and the lock records a larger one, the diagnostic says so. Built, but
   the manifest, which does not exist yet (`docs/plans/implementation-plan.md`, item 30).
3. **Exceptions of Rule E3.6.e.3.** `main` keeps its declared row and gets the warning `E081`, as a
   `pub` function does. No effect is removed in a unit that has errors other than undeclared
   effects. As built.
4. **`List.length`.** The generated `length` performs nothing, as a stand-in until Rule E3.6.e.1
   is built; the spec says so. As built.
5. **Code for an undeclared effect.** The compiler's `T015` becomes `E080`, the code of the spec.
   Built.

**Element ranges**

6. **Element premise** (Rule E3.6.d, item 4). Confirmed as written. It does not read the body of
   a function of another package; across packages the facts come from the exported table of 9.
7. **Declaration order.** The passes of 1 repeat until no row changes. Each round only removes
   effects, so the rounds are bounded by the number of checked operations. Diagnostics are those
   of the last round. A row no longer depends on the order of declarations. Built (item 30 of
   the plan).
8. **Stating a bound on input.** A guard (`if n > u64.max / 3: Overflow.overflow() else: …`) is
   the accepted way for now. The prelude gets the constants `max` and `min` of each integer type,
   and an operation performed by name gets its source position in the panic. Refined parameters
   with `E107` are on the work list. Built (the constants, as `cap Limits`, and the position; refined
   parameters of a top-level `fn` with `E107` at each call, 2026-11-25: `u64 is between(0, 9)`, a premise
   inside, an obligation at the call; a refinement written anywhere else is `E107` where written, so far).
9. **Effect summary table** (the owner's proposal; it answers `spec/effects.md` OQ-E11). The
   compiler derives for each function a table: for each site that performs an effect, the
   condition over the parameters under which the site cannot be reached or cannot fail (for an
   arithmetic operation its range goal; for another site the negation of the conditions that lead
   to it), and the facts of the result (for a builder: a bound of every element). At a call the
   prover checks the entries against what the caller knows; where every entry of an effect is
   proved, the effect is absent from the row of that call. An entry the compiler cannot state over
   the parameters is "never removable". Typing reads the table only; whether the backend makes a
   clone without the proved checks is an optimisation. Rule E3.6.e.1 and the element premise
   become instances of it. For a `pub` function the table is inferred, recorded in the package's
   interface, and checked by semantic versioning (a weaker table is a breaking change). The
   compiler prints a function's table on request. The alternative of one row per clone was
   rejected: it would not stay maintainable as the proofs grow. Built 2026-11-25 for the arithmetic
   effects inside one unit (`typer/EffectTables.scala`, `spec/effects.md` Rule E3.6.e.4, `fixed compile
   <file> --explain-effects`); the record in a package interface is specified, not built.

**Faults found in the bug round**

10. **Duplicate handler clause.** A second clause of the same operation and effect instance, and a
    second `return(…)` clause, are unreachable: warning `E092`, as for a `match` arm. The first
    clause wins in both cases (the compiler today lets the last `return` win). Clauses that differ
    by a typed parameter (Rule E6.1.a) stay legal. Built.
11. **One-element tuple.** `(e,)` and `(p,)` are `T031`, "a tuple has exactly two elements"; the
    grammar keeps the form so that the message can be given. Built.
12. **Parsing numbers.** Decimal digits only, the whole string; leading zeros are accepted; a
    sign, white space and the empty string are errors. Parsing leaves the prelude: the standard
    library gets `cap Parseable` with a satisfaction for every numeric type, and `builtin.parseU64`
    goes. A signed type accepts one leading `-`. `String` gets `trim`. The grammar for `f32` and
    `f64` is a question for when it is built. Built for the integers, in the prelude.

**Layout**

13. **Parameterised immediates.** They wait for the width witnesses and accessors of
    `spec/compilation_model.md` Rules CM4.1 and CM3.7, so that baseline code handles the unboxed
    layout. Until then the rule as built stays: one reachable baseline version makes every
    parameterised instance a cell. Built 2026-11-25 (`backend/Accessors.scala`, Rules CM3.5, CM3.7,
    CM4.1): the witness carries the width, baseline code holds an open instance through it, and
    the all-or-nothing rule is gone.
14. **The compiler's stack.** `Main` runs the compiler on a thread with a large stack, the tests
    use the same entry, and the test-only `-Xss4m` goes. Built.
15. **Order of allocation in a tree builder.** The node is allocated before its children, by the
    hole mechanism of design point F6, one mechanism for lists and trees. Measure with `perf` and
    `cachegrind`. Not built.

**Traffic**

16. **Step copies.** Two flags: `--max-step-inline-size=N` (a loop is copied for a known step
    where its size is at most N; such copies are not charged to the clone budget; above N the step
    is called through its closure) and `--no-step-copies`. The default N is set by measurement.
    `--no-specialise` keeps the copies. Built (N = 32).
17. **Keys of the memory report.** The key of a step copy names its step, so keys are unique.
    Built.

**Fusion**

18. **Rule 7.4.b.1, condition 1.** The wording proposed in
    `docs/baselines/runtime-2026-11-23-fusion.md` is adopted, generic consumers and transformers
    included. The compiler fuses only monomorphic ones today; the generic case is owed.

## Round of 2026-11-24 and 25: debt sweep, audit for over-engineering, quantities

**Code health.** Every source file has a CodeScene score of 10, the C runtime and the C versions
of the benchmarks included. The owner's rule: a finding is removed by real structure (a value
that names a group of parameters, a typed operand, a test fixture), never left with a reason.
Exempt: a file that cannot be scored because it holds no function. Where removing a helper would
lower a score, the helper stays.

**Audit for over-engineering: what the owner chose.**

- Done: the three throwaway benches deleted; `Token` as one case class; `BitSet` for the token
  sets; one comma-list helper; shared test helpers; one `Core.mapLets`; the parser wrapper and
  small shrinks; the superseded baseline snapshots, the diagram copies and the old change notes
  of the spec deleted; the site's benchmark page a summary; `docs/plans/implementation-plan.md`
  the one record of what is built; `bench/runtime/run.sh` writes to `target/bench-runtime/`
  unless `REPORT_DIR` is set; the pre-commit hook runs `sbt check` and CI runs the tests.
- Declined, so these stay: the `cats-eo` dependency (the owner wants more idioms written with
  it; scope to be set); the plans of finished phases; ownership clones outside `fip`; bare frame
  cells; the trivia table; fork admissibility; `LifetimeClass.Region`; the exclusive half of
  capability tables; the flags `--no-frames`, `--no-fusion`, `--no-ownership-clones`; the
  parameter-object types.
- scalafix `RemoveUnused` stays: scalafix turns `-Werror` off while it runs, so without the rule
  `sbt check` would not fail on an unused private member or local.

**Quantities: 1 against ω has no reader, and gets one.** The quantity phase infers 0, 1 or ω for
every binder, but the compiler reads only "zero or not" (`T021`) and the count of `resume` calls
(`E072`, handler kinds). Rules Q5.9 and Q5.10 are tested through the `resume` count. For binders,
the owner chose a real consumer in the backend, with no new pass ("B1"):

- The quantity phase is the one source of "runs at most once" for a parameter of function type,
  and the fact is part of the signature, so it holds across a capability member or a package
  border, where the backend cannot count calls.
- `Demands` reads it: the captures of a closure that runs at most once are moved, not shared, and
  an exclusively owned capture stays exclusive (`spec/quantities.md` §7).
- `Steps` reads it: the copy of a callee for a known closure is made where the closure is called
  at all, not only in a loop, within `--max-step-inline-size`; where the closure does not escape
  the copy it is not built.
- The counts of uses that `Fusion` and `Steps` make on Core stay as they are.
- Order of work: first a benchmark with hot closures that are called once (folds of `Maybe` and
  `Result`), measured; then the change; after the round of four agents. Not built.

**`props.lock` is trusted input (2026-11-25; revised 2026-12-22, at the end of this file).** The compiler takes a `proved` line from the lock
without calling the prover, so a line edited by hand from `refuted` to `proved` removes the check
it guards: a `u8` sum of 100 and 200 then prints 44 and exits 0 (probe of the coordinator on
`af6f267`). The owner accepts this for now: the lock is under version control, and a changed line
shows in review (Rule P7.1.b). Considered and not built: a release build or CI job that proves
every goal again without the lock; never reusing a recorded result; a check line over the file.
The question returns when packages from other authors are compiled with their locks.

**Open points of the round of four agents, settled one by one (2026-11-25).**

- Range goals in `props.lock` have three states, as built: `proved` and `refuted` are taken from
  the record (a reused `refuted` can only keep a check, and a refuted range goal is no error to
  repeat); `open` (not decided within the budget) is tried again when the budget is larger than
  the recorded one. Confirmed by the owner.
- The range goals of the prelude's own bodies always have the default budget (100 000 steps),
  whatever the package's budget, so that the prelude's rows are the same for every program.
  Confirmed by the owner.
- The `props.lock` files of `examples/` and `bench/runtime/` are committed, as Rule P7.1.b says
  for a package (owner's decision). `examples/props.lock` has lines only for examples 01 to 06:
  examples 07 to 11 do not pass the typer yet, and a unit with errors records nothing.
- The pilot of `cats-eo` idioms is merged whole (owner's choice "B"): the `cats-eo-generics`
  dependency, `TypeChildrenSuite`, and the derived lenses of the unifier's fields. Idioms go on
  with version 1.3.0 where the library fits (lenses, the capability syntax); `Plated` waits for
  the library (issues 169 to 172 of the `eo` repository, filed 2026-11-25: holder records, nested
  containers, the cyclic reference of a lens in its own companion, the copied list).
- `clone` is honoured as written (owner's choice "B"): a `clone` of a value always yields a heap
  cell, also where the result is only read and scalar replacement or frame allocation could do
  without the cell. "The program could have chosen to write `let q = p` if he wanted the other
  case." The compiler may issue a notice at a `clone` that it finds unneeded. This replaces what
  scalar replacement did at first (no cell for a cloned record that is only read). Being built.
- `cap Parseable`, `cap Limits` and `cap Text` stay in the prelude until packages and imports
  exist (owner's choice "A"); they move to the standard library then. A debt, not a design.
- `E092` has one severity, a warning, for an unreachable `match` case and for an unreachable
  handler clause (owner's choice "A"): dead code is not an unsound program. Rule M7.1 is amended
  and exit class 9 loses the code. The check of `match` cases itself is not built yet.
- `trim` removes Unicode white space (the code points with the property `White_Space`), and a
  second member, `trimAscii`, removes ASCII white space by a byte scan (owner's choice "C").
- The grammar of a parsed float is `-?digits[.digits][(e|E)-?digits]` (accepted by the owner):
  no leading `+`, no `.5`, no `5.`, no `inf` or `nan`, no `_`, no white space around; a value
  out of range fails, and one that underflows is zero (superseded below: nearest subnormal). Both are built (`spec/stdlib.md` Rules S3.7.b, S4.9.c).
- `fixed ship` and `fixed compile -o` print the warnings of a build that succeeds (owner's choice
  "A"); they printed diagnostics only on failure. Built.
- The prelude ships one concrete data type for the result of `parse`, taken where the context
  gives no other type that satisfies `Result` (owner's choice "A"). Built as `Parsed of A` with
  `Ok(value: A)` and `Err(error: String)` (`spec/stdlib.md` Rule S4.9.d); a result type of the
  program's takes precedence. The name and the `String` error await the owner's word.
- A parsed float that underflows rounds to the nearest subnormal, and to zero only below half the
  smallest one (owner's choice, replacing "underflow gives zero"): one rule, round to nearest,
  and `parse` reads back what `show` prints.
- An in-place `map` of an exclusively owned list or tree skips the write of the hole marker
  where the step is proved unable to abort (owner's choice "A"). Built (`Aborts.total`,
  `spec/memory_management.md` §7.1): the marker is left out in every function proved unable to
  abort, for fresh cells too.
- An arithmetic operation inside a lambda, typed before the type of its literal is solved to
  `f32` or `f64`, no longer keeps a false `Overflow` in the lambda's row (owner's choice "A": fix
  the order, in the rounds of typing and proving). Built: `spec/effects.md` Rule E3.6.b, for
  every operation whose type is solved late, inside a lambda or not, and for `DivideByZero` too.
  (The coordinator first put this point and the one on the position of a table entry to the
  owner in wrong words; an entry on globals written here from that was withdrawn, and the point
  on the position is asked again.)
- The position of an arithmetic operation reaches a capability-table entry as a hidden extra
  argument of every entry that can perform an arithmetic effect, not through a global that the
  caller sets (owner's choice "B", asked again in the right words). The table convention (Rule
  CM4.6) changes with it. Built: the entries of a prelude requirement whose row has an arithmetic
  effect take it last; the runtime's global and `fx_arith_at` are gone.
- The five helpers with one caller that the sweep kept for the score (`heap_chunk_new`,
  `release_children_but_last`, `is_line_end`, `shortest_e`, `Memory.selfCalls`) stay (owner's
  choice "A").
- The result of `parse` keeps the name `Parsed`; its error becomes a type of its own,
  `ParseError`, so that a program tells "out of range" from "not a number" without comparing
  strings (owner's choice "A"). Built: `data ParseError: Invalid, OutOfRange` with `Eq` and
  `Show` ("not a number", "out of range"); `Parseable.parse` returns `is Result of (ParseError,
  Self)`. The empty string is `Invalid` *(author's choice, no `Empty` variant)*; a `-` on an
  unsigned type is `Invalid`; `Invalid` wins where both apply.
- In `trim`, a byte that is not valid UTF-8 is not white space, and trimming stops there on that
  side (confirmed by the owner, as built).
- Width witnesses (2026-11-25). A dup or a drop through a witness first tests the witness's kind
  and makes no call for an immediate (owner's choice "A"); the counter of witness calls then
  counts reference witnesses only. Being built. The accessors stay runtime routines driven by
  the type's declaration, not exported symbols per type as D8 names them, for now (accepted by
  the owner; it matters once packages exist). The loss of in-place reuse of an open instance in
  a baseline version was studied with the owner (a token cannot be taken from a slot that may hold
  an immediate's bits; `swap` under `--no-specialise` went from one reuse to none, `fold_positions`
  lost 23, `rose_functor` 16; in default mode only `poly_recursion` allocates more, by scalar
  replacement skipping open instances). Decided: scalar replacement takes open instances, the
  reuse is guarded by the witness (a token only where the witness says cell), a field read of a
  borrowed open instance stays borrowed, and the `fip` message names no internal cell. Built:
  `swap`, `fold_positions`, `rose_functor` and `poly_recursion` are back at their counters of
  before the width work; `stack_of_stacks` keeps one more allocation (a closure that now captures
  a witness, not a reuse); the exclusive form of the guarded reuse is reached by no test.
- Rule 6.5.5 is amended (owner's choice "A"): a data type declared by the program itself wins a
  tie over one of a library or the prelude, for every capability, not only `Result`; the
  canonical type is the default for a program that declares none. It is a new rule 4, after the
  score *(author's choice of the place)*; the canonical satisfaction becomes rule 5. The compiler
  gives the program's type precedence only for `Parsed` so far: a program's own `Optional`,
  `Ordering` or `Pair` type is still `B005`, a debt, because the prelude's code builds `Maybe`,
  `Order` and `Tuple` itself.
- Generic fusion (item 18) is built: generic consumers and transformers and chains of
  transformers fuse in every mode, and the memory report lists a fold that stays unfused with
  its reason.
- All warnings get codes of the form `W…` (owner's choice "C" on the code of the `clone` notice):
  `E081`, `E092` and `T021` are renamed beside `W111`. Built: `W081`, `W092`, `W021`; a code is `W…`
  exactly when it is only ever a warning; `T005` keeps its code, as it is also reported as an error.
- Every diagnostic of every command goes to the standard error; the standard output keeps what
  was asked for (the line of the props, the reports of `--explain-memory` and
  `--explain-effects`) (owner's choice "A"). Built; the summary line of `fixed <file>…` stays on the
  standard output, as the result that check is run for *(author's choice)*.
- The `eo` repository stays the owner's alone: no agent works there; the fixes for issues 169 to
  172 are being prepared by the owner's side. `Plated` and the capability syntax wait here for a
  release of the library that has them.
- Effect summary table, precision (2026-11-25): a `let` bound to an exact integer term gives its
  equality as a premise of later entries, and a callee whose body is one integer expression gives
  its result as a term to its callers. Built (`spec/effects.md` Rule E3.6.e.4).

## Round of 2026-11-25, evening: the work of other sessions

Other sessions added work to the repository while this branch ran: a `wasm32-wasip1` target, an
`amdgcn` GPU target, the removal of compiler-owned property-based testing with a wider prover,
editor support, a split of the spec pages on the site, and Lean proofs. Four reviewers read them
against this branch; the owner decides the integration one point at a time.

- **History** (owner's choice "A"). `origin/main` held this branch as one squashed commit whose
  tree was that of the branch on 2026-11-23, plus two commits of editor support. The 183 later
  commits of the branch were rebased onto `origin/main`; the tree is the former one plus editor
  support, and the hashes that documents cite were replaced by the new ones. The former heads
  are kept under the tags `backup/pre-rebase-13bce9d` and `backup/local-main-26ff732`.
- **`wasm32-wasip1`** is a supported target (owner's choice "A"): the commit of the other
  session is integrated, every file keeps its score of 10, the benchmarks are measured again for
  the cost of the new closure layout (code pointers leave the payload for a static pair, one more
  load on a call of an unknown closure), wasm becomes a second lane of the benchmark runner for
  the counters, and its tests may skip only where the SDK is absent; CI has it. Built: emitted
  code reads the records that hold pointers by field index; the witness record is `{ i64, ptr,
  ptr, ptr, i64 }`; `WasmSuite` compares native and wasm32 runs; `bench/runtime/run.sh` checks
  the counters on wasm32. Measured cost of the closure layout, native: eight benchmarks run 1.0 to
  2.2% more instructions (`docs/baselines/runtime-2026-11-25-wasm-closures.md`). Open: whether
  the code pointers go back into the payload slots; the depth of non-tail recursion on wasm is
  the runner's (node fails between 10 000 and 30 000 frames); the CI step is not verified.
- **`amdgcn` GPU target** (owner's choice "B"): the commit of the other session is integrated as
  it is, with its own device runtime, after the wasm target; the runtime functions that this
  branch emits and the device runtime lacks (about 18: the arithmetic panics with a position,
  `fx_clone`, holes, guarded reuse, the witnesses by width, float parsing, `trim`) are ported to
  it, and every file keeps its score of 10. The cost is known and accepted: a change of the
  runtime is made twice. Queued behind the wasm integration.
- **Closure layout** (owner's choice "A"): the two code pointers of a closure go back into its
  payload slots 0 and 1 on every target, since a slot is 64 bits everywhere, so that a call of an
  unknown closure needs no extra load (the static pair cost 1.0 to 2.2% of the instructions of
  eight benchmarks); a pointer is stored into a slot as a full 64-bit value, so that a slot's
  bits are defined on a 32-bit target. Built (`docs/baselines/runtime-2026-11-26-closure-slots.md`):
  the instruction counts are those of before the wasm target, and three benchmarks run 1% fewer;
  a pointer is read from a slot by a load of pointer width, right on little-endian targets, which
  are all the compiler supports. Both runtimes carry the change.
- **Property-based testing stays compiler-owned** (the owner, 2026-11-25, on the document
  `P8-pbt-repositioning.md` of another session, which this branch does not have yet): "The
  compiler-owned PBT is meant to STAY, it will simply have different responsibilities." The
  coordinator's summary of that document as "removal of compiler-owned PBT" was wrong. What the
  new responsibilities are, and what follows for `suchThat`, the derived generators and the status
  `tested`, is asked of the owner point by point before the other session's commit is integrated.
  1. *Generators* (owner's choice "A"): the compiler keeps deriving generators and shrinkers for
     data types, and the falsifier uses them; "programs have access to create their own
     generators by composing and reusing generators themselves also." Only what the document
     says about removing the derivation is not adopted.
  2. *`suchThat`* (owner's choice "C"): the keyword stays. The prover reads `forall (x) suchThat
     c -> body` as `c implies body`, and the falsifier also takes `c` as a hint for generation.
     The document's removal of `suchThat` from the grammar is not adopted.
  3. *The status `tested`* is retired (owner's choice "A"), as the document says: the statuses
     are `proved`, `assumed` and `open`. The falsifier reports "no counterexample in N tries"
     with its seed, the prop stays `open`, and nothing of a random run enters `props.lock`.
  4. *Finite enumeration* (owner's choice "A") counts against the one step budget, one step for
     each case evaluated; over the budget the goal is `open`. The cutoff of 1 024 cases stays as
     the largest domain tried. It holds for props and range goals alike, so a row stays a
     function of the source, the lock and the budget.
  5. *Commands* (owner's choice "A"): as the document says. The builds are `fixed compile`,
     `fixed link`, `fixed ship`, `fixed release`; the runners are `fixed falsify` (the
     compiler-owned property-based testing: derived and composed generators, `suchThat` hints,
     shrinking), `fixed test` and `fixed bench`; `fixed verify` is retired; `a + b` chains them.
  6. *Rule numbers* (taken as the owner's "A", given in one answer with point 5; to be
     confirmed): a retired number is never reused, a new rule gets a fresh number, and a moved
     rule keeps its old number as an alias, so that citations stay true.
  7. *`implies`* (owner's choice "A") stays vocabulary of props: accepted only in prop positions,
     binding looser than `||`, `P001` elsewhere (Rule P4.3). The other session's `implies` in
     every expression is not adopted.
  8. *Arithmetic in a prop body* (owner's choice "A"): a prop body has quantity 0 and never runs
     in the compiled program, so it gives no range goals, no lines of the lock's range section and
     no effects; for the prover its integers are mathematical, and a prop about overflow states
     its bounds. This replaces the sketch of Rule E3.6.g (a prop proved only together with the
     range of each of its operations). Open, noted by the coordinator: what the falsifier does
     when its machine evaluation of a prop body overflows.
  9. *Positivity* (owner's choice "A"): the check of the other session stays unwired, with its
     code and tests, until OQ-T5 is decided.
- **Editor support** (owner's choices, 2026-11-25): the generated tree-sitter parser stays in
  the repository, marked as generated in `.gitattributes`, and the missing licence notices are
  added; the repository as a whole carries the Apache-2.0 licence, with a `LICENSE` at its root
  (the MIT licence since 2026-12-29, by the owner's decision);
  the highlighters are repaired against the language as it is (the Pygments rule for names, the
  three forms the tree-sitter grammar fails, the tuple forms it wrongly accepts), with the test
  programs as a corpus, and `editors/` joins the paths that the documentation hook watches.
  Built: `editors/check.sh` lexes and parses the 127 programs of the examples, the benchmarks, the
  standard library and the test programs without an error; a change of `spec/syntax_grammar.ebnf`
  without one under `editors/` needs the line `Editors: none` in the commit message. The Zed
  extension pins commit `0a66f41`, which resolves once the branch is pushed with that hash.
- **Spec pages on the site** (owner's choices, 2026-11-25, on the other session's commit that
  splits the specs): the spec sources keep their status and change history at the top, in plain
  markdown, and the site folds that preamble when it is built (not the move of the preamble to
  the end of each source in Laika markup); the split into one page for each `##` section is
  adopted as that commit has it; the site pages do not restate what is built, they point to the
  README and the implementation plan, and the stale lines are corrected (the code `E080`, the
  arithmetic effects, the wording on the prover). Built (2026-11-26): the spec sources differ only in the tags of their code fences; the site
  folds the block between a spec's title and its first section; the site build fails when a spec
  or a page is missing from the site's lists. Open: 46 code blocks of the specs do not parse as
  Fixed with the tree-sitter grammar (about 25 are fragments with `…`, the rest notation, or
  syntax that the grammar or the spec has wrong); the cookbook still marks samples "specified,
  not built".
- **Lean proofs** (owner's choices, 2026-11-25, on the other session's `formal/` project): they
  join the project, with a CI job that builds them, a statement in `formal/Memory.md` of what the
  models do not cover (holes, reuse, immediates, scalar replacement, witnesses), a plan entry and
  a site page. The Scala export of quantities and its suite wait for the quantity work "B1",
  whose signature-level quantity the export will read; no test-only accessor returns. The next
  modelling target is holes with `Aborts.total`, as a task of its own once the integrations have
  settled. Built: the project is in `formal/` (it builds here, with no admitted proof), a CI job
  builds it (written, not yet run), `formal/Memory.md` states what the models do not cover, and
  `formal/README.md` holds the plan for the next target. That target is built (2026-12-22):
  `formal/Fixed/Memory/Runtime/`, a model of the runtime's heap with holes, reuse and
  `Aborts.total`, replayed against `fixed_rt.c` (`docs/plans/implementation-plan.md`, "Lean proofs").
- The GPU integration is not merged until its tests have run on a device (owner's choice "B",
  2026-11-26): the device was busy with other work of the owner's when the port was ready. The
  branch `s-gpu` holds the port; the change of the closure layout goes first and the GPU branch
  follows it.
- GPU, continued (2026-11-26). While the port was written, an agent ran a test harness on the
  device whose code had a loop that did not end; the host process was killed, but a kernel on the
  device does not yield, and the device stayed at full use with no owning process, at a time when
  other work of the owner's was using it. The owner then decided: device testing is dropped for
  now and the part that needs no device is merged. Rules from this: the tests that start
  anything on the device run only when a variable asks for them, with a time limit; and a
  program is run on the device only after its host build has ended on the same input.
- GPU, merged without a run on the device (2026-11-26, as the owner decided): the other
  session's target with the device runtime ported to everything the host runtime exports. The
  eight tests that start something on the device are off unless `FIXED_GPU_TESTS=1`; a plain
  `sbt test` was checked to call no GPU tool. Native and wasm output are unchanged (the IR of the
  19 benchmarks in both modes is identical, the host runtime file is untouched). Not yet known:
  whether any program runs correctly on a device. Open for the owner: the whole language on
  `amdgcn` *(the agent's choice; the other session refused `f64` show and run-time tables)*; a
  device stack of 64 KiB whose overflow is not detected (detected since 2026-12-23: status 102); arena memory that is never returned;
  the float code is a port of Go's `strconv` (BSD 3-clause, notice in
  `compiler/src/main/resources/runtime/LICENSE.go-strconv`), and nothing ships that notice with
  a program built for the GPU.
- The property work of the other session is integrated under the nine points above (2026-11-26):
  its three commits with what the owner did not adopt left out, prop bodies typed with quantity 0,
  enumeration inside the step budget, the summary line with the failed count, prover version
  "+3" with both `props.lock` files regenerated. Positivity and cardinality are in, unwired.

## 2026-11-26: a second commit of another session on `main`

After the property work was integrated here under the owner's nine points, another session put
one commit on local `main` (`38dec3d`, kept under the tag `backup/local-main-38dec3d`): a newer
state of the same property work, with the document P8 as first written (it removes `suchThat`)
and with more of P7 (`assume prop`, `--require-proved` with `E106` and exit class 20, `W108`,
`W109`, the verdict line of four statuses, the weakening of statuses, data variants and `match`
in the prover, premises, `assumed` in `props.lock`). `main` and this branch so diverged.

The owner decided ("A"): this branch is the base. The new parts of that commit are integrated
onto it under the nine points of 2026-11-25 (so `suchThat`, the generators, `implies` only in
props, enumeration inside the step budget, no reused rule number, prop bodies of quantity 0,
positivity unwired all stand), and local `main` then moves to the result. The other session
rebases onto that and no longer commits to `main` directly.

**Integrated (2026-11-26, commits `3120545` to `91b7ee6`).** Taken from `38dec3d`: `assume prop`,
`E100` for a prop outside its home (Rule P4.3.a), the statuses with `W108`, `W109`, and `E106`
under `--require-proved` (class 20), the verdict line `props: P proved, A assumed, O open, F
failed`, data values and `match` in the prover (Rule P7.2.a), premises (Rule P7.2), `assumed` and
`rests on` lines in `props.lock`, the cardinality and positivity refinements (unwired). Prover
version "+4". Not taken, by the nine points: the removal of `suchThat`, `implies` outside props,
range goals in prop bodies, enumeration outside the budget, the retirement of class 19 and of the
generators, the renumbering of rules.

Unsound proofs of `38dec3d`, each reproduced as a false prop recorded `proved`, and corrected
here (owner, 2026-11-26: "Correct any faults, soundness or otherwise, you encounter along the
way"): two data binders of different types took each other's sort; another data type's invariant
was read as one of the goal's type; a `bool` binder of a premise took the goal's constants (one
case crashed the compiler); a constructor applied to an integer out of the field's range was
read as a value of its type; props proved each other in a cycle, since the weakening of statuses
began at `proved` (it is now a least fixed point: a prop is tried alone, then in rounds with only
the premises already `proved` or `assumed`); two props of one name in one declaration shared a
status (now `T003`). Quantified premises are replaced by instances at the goal's values (at most
64): one probe ran out of memory before its budget. The coordinator's own probes (premise ranges,
cycles, nested fields, recursive and uninhabited data, guards) found no false proof. The IR and
the effect tables of the examples and of the 19 benchmark programs are unchanged. 812 tests pass;
the 8 device tests and the 6 wasm tests did not run (the WASI SDK under `/tmp` is gone since the
machine restarted).

Author's choices that stand until the owner says otherwise: `==` and `<` on data values are
uninterpreted predicates (so `d == d` stays open); a proof's status is the weakest of the
premises it was given, not of those it used; an `assume prop` the prover refuted (`W109`) is
still a premise and still in the facts lane; `assumed` and `rests on` lines are proved again on
every compile; a prop in a nested `fn -> cap` is `E100`; a duplicate prop name is `T003`.

## 2026-11-26, afternoon: the owner on the author's choices of the integration

These replace the paragraph "Author's choices that stand" above, and the earlier record of
`assume` in this file where it says that a counterexample to an assumption is a warning (`W109`).
Built in commits `006a5d5` to `f2babcd`; prover version "+5".

1. A counterexample to an `assume prop` is an error, whoever finds it ("Both are error"): `E102`,
   status `failed`, never a premise, never in the facts lane. `W109` is retired and its number is
   never reused. `assume` covers only what no verifier decided.
2. A proof's status and its `rests on` list come from the premises the proof used ("C"): `proved`
   premises are tried first, then a proof is minimised one premise at a time, inside the prop's
   one budget.
3. Every line of `props.lock` but a `failed` one is read back ("B"). *(Author's choices: a key
   hashes every prop of the file; the lines of a file are read only when all are there and none
   is `failed`, so a file with a failed prop is proved again in full.)*
4. A prop in a nested `fn -> cap` stays `E100` ("A"); a duplicate prop name stays `T003` ("A").
5. In a prop, a call's result has the range of its declared integer return type ("Should be A").
   Three unsound proofs from finding the callee by name were found in review and corrected.

Faults corrected on the way: a field read was the type's field only where compared directly;
arithmetic over call results was outside the fragment; a prop could rest on a prop that rests on
it (the lists were wrong, the statuses sound); the unreachable alias-argument substitution of the
cardinality count is removed. The coordinator's probes found no false proof; 817 tests pass, 14
skip (8 device, 6 wasm: no SDK).

Equality (session begun, nothing built). Decided: every `Eq` is reflexive, symmetric and
transitive, stated as props of the capability; a derived `Eq` is structural equality for the
prover; a declared `Eq` is an unknown predicate with those laws; `a == b` allows substitution
under calls for both; `f32` and `f64` do not satisfy `Eq`, a refinement gives `Eq` on a subset;
antisymmetry of `<=` against `==` is a law; the compiler may rely on the laws. Open: the ladder
`Eq`, `PartialOrd`, `Ord`; signed zero in the float subset; over which functions substitution
holds; `==` on a type parameter; patterns against a declared `Eq`.

Open for the owner, found in this work: an integer literal in a prop must fit its operand's type
(`g(d) + g(d) <= 510` with `g -> u8` is `T023`) though prop integers are mathematical; a member
name that two capabilities of a receiver declare resolves to the first without an error; a prop
that is false whatever a call returns (`g(d) % 0 == 0`) is never refuted; a counterexample of
the falsifier to an `assume prop` leaves no trace in the lock; the cardinality count has no rule
for mutually recursive types and no cap for an infinite base with a huge finite exponent.

## 2026-11-26, evening: prop arithmetic and the sum of capabilities (decided, nothing built)

The owner went through the open points one at a time. Nothing below is built; the specs change
with the code.

**Prop arithmetic (revises point 8 of 2026-11-25).** An integer literal in a prop must fit its
operand's type: `T023` stays ("B": "We don't deal in 'mathematical' that way"). Arithmetic in a
prop has its operand type's meaning, as in code ("A"): a prop body stays at quantity 0, but its
integers are no longer mathematical. An operation whose range the prover cannot establish
(`spec/effects.md` Rule E3.6.d) is a compile error in a prop *(author's choice: an error with a
new number, not a status)*. So `g(d) + g(d) <= 255` with `g -> u8` is an error, and
`g(d) / 2 + g(d) / 2 <= 254` is proved.

**The sum of capabilities.** `A + B` on capabilities follows traits (Schärli, Ducasse,
Nierstrasz, Black, ECOOP 2003): a symmetric sum, commutative, associative and idempotent. A
member reached by two `extends` paths is one member. The owner's principle: a program is never
forced to choose between equivalent members; the compiler chooses for each data type.

1. *A member in a block.* A summand may be a block, the capability's name first:
   `is Stack + {TaskQueue pop -> popFront, push -> pushFront, -head, -tail}`. Items are separated
   by commas. `m -> n` is an alias, `-m` an exclusion, `m == Other.m` a merge. For a capability
   with one member the name may be left out: `{Foo -> bar}` is `{Foo foo -> bar}`.
2. *Exclusion and alias change names only.* The type must still satisfy the whole capability; an
   excluded member has no name through that bound, and the value still passes where the whole
   capability is wanted. An alias replaces the name: `pop` is no longer `TaskQueue.pop` there.
   Props follow the member, not its local name.
3. *A name that several members answer to.* (1) The members whose parameter types accept the
   arguments; if one, it is chosen. Only argument types count, and a type parameter is resolved
   once, where the function is defined. (2) If several have the same signature and the type
   carries a proof that they are equivalent, the compiler picks by cost. (3) Otherwise an error
   that names alias, qualification and merge as the ways out. A name that is not used
   ambiguously needs no proof.
4. *The function states the merge.* `fn total(x: is Sized + {Buffer size == Sized.size})`. An
   unqualified ambiguous use without the item is an error; an item the body does not use is a
   warning. A type without the proof is rejected at the call, and is not a viable candidate at
   a choice point.
5. *The type states the equivalence* in its satisfaction, in either form: `prop size ==
   Sized.size` (or `assume prop`, which states that the program is trusted), or the prop written
   out, `forall (r: Ring) -> Buffer.size(r) == Sized.size(r)`. A body that delegates,
   `fn size = Sized.size(self)`, is proved by reading it. *(Author's choice: `Sized.size` there is
   the satisfaction Rule 8.4 resolves at that site.)* The equivalence needs equality on the
   result type and on the effects performed, which the equality session decides.
6. *A child that declares a name of its parent.* With the same signature it is one member where
   one body reaches the type; where two bodies do, the proof of equivalence is required. With
   another signature there is no special rule: item 3 applies. *(Author's choice: the compiler
   reports at the declaration two signatures that no argument can tell apart.)*
7. *One capability at two instantiations* (`Folding of u8 + Folding of String`) is two summands;
   item 3 applies.
8. *Props never conflict.* A sum means every prop of every summand; a prop is identified by its
   capability and its name. `E104` is retired and its number is not reused.

To check before the build: that a qualified call of an instance member (`Stack.push(x, v)`)
parses; that one type may satisfy one capability at two instantiations (Rule 8.4); that a lock
line's key carries the capability. Noted and not decided: effect rows are sets
(`Console + Console` is `Console`), where Koka's rows keep duplicates.

## 2026-11-27: division in props, the lock, and equality (decided, nothing built)

**Division in a prop.** The rule of the evening before extends to `/` and `%` ("A"): every
arithmetic operation of a prop must be proved free of `Overflow` and of `DivideByZero`, or the
prop is a compile error. `g(d) % 0 == 0` is an error and never reaches the prover. The author's
choice "a prop that divides by zero is false" (`spec/properties.md` §4.3) is retired with it.

**The lock.** A counterexample that the falsifier finds to an `assume prop` writes a `failed`
line with the counterexample, as a refutation by the prover does ("A").

**Equality.** This closes the session begun on 2026-11-26; it revises the answer "true for both"
on substitution.

1. *The ladder* ("A"). `Eq`; `PartialOrd extends Eq` with reflexivity, transitivity and
   antisymmetry against `==`; `Ord extends PartialOrd` with totality. A partial order and an
   equality do not make a total order: totality is a law of its own.
2. *Floats* ("B"). The subset of `f32` and `f64` that has `Eq` excludes NaN and negative zero.
   On it the IEEE comparisons are exact and total, and substitution holds. Infinities stay in.
   The subset is not closed under arithmetic: a result is a plain float and enters the subset
   again through a check.
3. *Substitution.* It is automatic for a derived `Eq` and not for a declared one. For a
   declared `Eq` a prop states it for one function:
   `forall (a: Ratio, b: Ratio) -> a == b implies numerator(a) == numerator(b)`, proved or
   assumed, and used as a premise (Rule P7.2).
4. *`Substitutive`* (the owner's proposal). `cap Substitutive extends Eq`, without members, with
   the meaning: equal values give equal results and perform the same effects under every
   function. It is derived where `Eq` is derived and every field type is `Substitutive`. A type
   with a declared `Eq` may satisfy it, in its own package only. Then everything the package
   makes public about the type that reads its structure (a function, a member of a
   satisfaction, a field, a variant) has an empty row and carries the prop of item 3, or reads
   the structure only through a view: a function into a type with a derived `Eq` that carries
   the prop once. A function that reads no structure and calls only such functions needs
   nothing. The capability checks; it does not normalise. `Substitutive` belongs to one `Eq`:
   a site that selects another `Eq` by `using` has none. The compiler's reliance on equal
   values, and a merge item of the sum of capabilities, require the result type to be
   `Substitutive`; a member with a row that is not empty merges by delegation only.
5. *A type parameter or a choice point* ("A"). The prover uses the laws of the bound as
   premises, and `Substitutive` where the bound has it. A prop is proved once, for every type;
   each satisfaction discharges the laws once.
6. *Patterns.* A pattern is structural and never calls `eq`. A constructor pattern with literal
   fields against a type with a declared `Eq` is a warning ("B"). A float literal pattern is
   allowed on the `Eq` subset only ("A").
7. *`Numeric`* ("A"). It holds arithmetic only and extends nothing. The integer types satisfy
   `Numeric` and `Ord`; `f32` and `f64` satisfy `Numeric` only.
8. *A plain float is compared by name* ("A"). `==` and `<` on a plain float are type errors.
   The IEEE comparisons are members without laws (`ieeeEq`, `ieeeLt`, `ieeeLe`, `isNaN`), and a
   checked conversion (`ordered`) enters the subset *(the names are the author's)*.

Affected and to list in full before the build: `Numeric` and the rule that every primitive
satisfies it (`spec/stdlib.md` §4.9); `Json`, whose `Number(value: f64)` has a derived `Eq`, and
`"-0"`, which parses to negative zero (Rule S4.9.c); the seven example files that use floats. To
verify: that a field and a variant of a `pub` type can be private. Left open: the order in which
`fold` visits an unordered collection shows the selector's choice.

### Built (2026-11-27, commits `1b8eb15` to `2386877`): prop arithmetic

Every `+`, `-`, `*`, `/`, `%` and unary `-` of a prop body goes through the range goals of code
(`spec/effects.md` Rule E3.6.d). An operation not shown free of `Overflow` and `DivideByZero` is
`error[E103]`, exit class 10; the prop gets no verdict and the unit writes no lock. Premises that
count: the left side of `implies`, a `suchThat`, the left operand of `&&`, the negated left
operand of `||`, an `if` condition, a `match` arm and its guard. Constant arithmetic that does
not fit is `T025`, as in code. Arithmetic on a type parameter is always `E103`; the `wrapping…`
and `saturating…` members are the way to state such a prop. *(Author's choice: a call written
twice in a prop with the same named arguments and result type is one value.)* The prover
version is `+6`. The coordinator's probes (17 rejected cases, 15 accepted) found no false proof;
841 tests, 827 pass, 14 skip.

**Correction to "The lock" above.** The question put to the owner rested on a wrong premise of
the coordinator: at `9f9cb10` a refuted `assume prop` already wrote a `failed` line. The decision
was therefore met before it was taken. The line carries no counterexample: the `E102` diagnostic
does, `failed` lines are never read back, and the text could differ between runs. `fixed
falsify` is not built; the spec says its counterexample to an `assume prop` writes the same
line.

Open for the owner, found in this work: a call in a prop whose row has `Overflow` or
`DivideByZero` (`x.add(y)`, `10.div(n)`) is not checked, only the operators are; an integer
literal at a type parameter in a prop (`fromI64`) is not `E103`; the `checked…` members that
`spec/stdlib.md` describes are not in the prelude; an earlier `match` case's guard is no premise
of a later case, in a prop as in code.

### Built (2026-11-27, commits `e578fe6` to `238d463`): the sum of capabilities, first half

Items 1, 2, 3 (steps 1 and 3), 6 without the proof, 7 and 8 (`spec/type_system.md` Rules 6.2 to
6.2.f, `spec/properties.md` Rule P10.2). A member is its capability and its name; no result
depends on the order of a sum. A name that several members answer to and that the arguments do
not decide is `error[E067]` (class 5); Rule 5.10 uses it too, so `E061` keeps one meaning. A
qualified call `Stack.push(x, v)` works in code and in props. A block summand with alias,
exclusion and the one-member short form works in a bound, in `extends` and in a `type` alias. A
child's member with its parent's parameters and another result is `warning[W069]`; one type with
two bodies for one member is `error[E068]` until the proof of equivalence is built. `E104` and
`T013` are retired. The coordinator's probes passed (both orders of a clash, resolution by
argument, alias, exclusion, pass-through of an excluded value, two props of one name; a built
program printed the expected members); 887 tests, 873 pass, 14 skip.

Two faults present before this work were corrected: the prover named a member call by its
written name, so `x.k(a) == x.k(b)` was proved with `A.k` and `B.k` two members (now open); a
type that satisfies one capability at two instantiations ran the wrong body (now `B005`).

Not built: the merge item, the proof of equivalence and the choice among equivalent members;
in the backend, a type at two instantiations and a table per member.

Open for the owner (the agent's choices, marked in the spec): a program's capability with the
name of a prelude capability no longer comes first, so `x.show()` with both in play is `E067`
(Rule 4.3 says a declaration hides a prelude name in its package); whether a child's prop must
still imply its parent's (`E105`, Rule P10.3) now that both hold; a qualified call ignores the
bound's block; an alias onto a name that another member has is allowed and resolved at the use;
the one-member short form counts methods and statics together.

## 2026-11-30: the agents' open choices on the sum and on prop arithmetic (decided)

The owner on the choices the two agents left open. Item 1 is being built with the merge item;
the others are not built.

1. *A program's capability with the name of a prelude capability* ("B") hides the prelude's in
   its package, as Rule 4.3 says for names: the prelude capability's members do not compete in
   member lookup there, and `x.show()` is the program's `Show.show`. Two capabilities of
   different names that declare one member name stay two members (`E067`).
2. *A child's prop with the name of a parent's* ("A") is a prop of its own. The check that it
   implies the parent's is removed: `E105` is retired and its number is not reused. The parent's
   prop holds for every satisfaction anyway.
3. *A qualified call* ("C") reaches a member by the capability's own name, whatever a block of
   the receiver's bound says; where that bound excludes the member, the call is a warning.
   *(Author's reading: a member the bound renames is called by its own qualified name without a
   warning.)*
4. *An alias onto a name that another member of the sum has* ("A") is allowed; a use is resolved
   by the rule of item 3 of the sum, and is `E067` where nothing decides.
5. *The one-member short form* `{Foo -> bar}` ("B") counts instance methods only, the
   capability's own and those it inherits; static members are not counted.
6. *A call in a prop* ("A") must have an empty row after the prover removes the effects it
   proves absent (`spec/effects.md` Rule E3.6.e); otherwise it is `E103` at the call, as for an
   operator. Nothing in a prop may abort.
7. *An integer literal at a type parameter in a prop* ("B") is a condition of the prop: the prop
   speaks of the types in which its literals fit. The literal is checked where the type is
   known, at each satisfaction and instantiation (`T023`).
8. *An earlier `match` case's guard* ("B") is a premise of the later cases, in code and in
   props: a later case holds that the earlier pattern did not match or its guard was false.

A fault to correct, no decision needed: the `checked…` members of `Numeric` are in
`spec/stdlib.md` and not in the prelude.

### Built (2026-11-30, commit `ddd5046`): the sum of capabilities, second half

Items 3 (step 2), 4, 5 and 6 (`spec/type_system.md` Rules 6.2.b, 6.2.c, 6.2.g, 6.2.h). The merge
item `{Buffer size == Sized.size}`; the equivalence a satisfaction states, as `prop size ==
Sized.size`, written out in that exact shape, or by a body that delegates; only a proved or
assumed prop counts. A type without the proof is `error[E108]` where it is passed, also through
a type parameter, an unmerged bound or a choice point. A merge item that cannot hold is
`error[E069]`: different signatures, a result whose equality is not structural, a member with a
row that is not empty (which merges by delegation only). An item no use takes is
`warning[W061]`. A restated member with two bodies compiles with the proof and is `E068`
without. The pick among merged members is the first declared, whatever the order of the sum;
the choice by cost is not built. `Merges.structural` stands in for `Substitutive` until the
equality work replaces it. The coordinator's probes found no unsound merge (differing bodies, a
guarded prop, an indirect path, a stale lock after a body changed, a float result); 905 tests,
891 pass, 14 skip.

**Item 1 of 2026-11-30 is revised: no hiding ("C").** A first build of "B" showed what it
costs: with the whole prelude capability hidden, `examples/02_collections.fixed` and the test
program `shadowed_caps.fixed` no longer compile (`not found: member foldRight of List of u64`).
The owner compared hiding per receiver with no hiding and chose no hiding: it is uniform, and a
program that gives its capability and its members names of their own has no clash. So a
program's capability and the prelude's that declare a member of one name are two members, as
the first half built it: `x.show()` on a receiver that has both is `E067` where the arguments
do not choose, and `Show.show(x)` names the program's. Nothing is built for item 1; the two
tried versions are not in the repository.

Found and not corrected: the warning `W060` (a declaration hides a prelude name), which Rule
4.3.a says is always given, is never emitted; a type alias of a concrete type is close to
unusable (`type N = u64`: `x + 1` is `T002`, members are `T001`; `type B = Box` is `T005`).

## 2026-12-01: `Json` numbers and the capability `Decimal` (decided, nothing built)

With the equality decisions `f64` has no `Eq`, so `Json`'s `Number(value: f64)` cannot stay under
a derived `Json satisfies Eq`. The owner chose a number of JSON's own ("D"): ECMA-404 gives a
notation and no limits, so the value is a decimal of any precision.

1. *Equal by value* ("A"). A number is stored normalised: a sign, a coefficient without trailing
   zeros and an exponent; zero has one form and no sign. `1`, `1.0`, `10e-1` and `0.1e1` are one
   value with one representation. `Eq` is derived and structural, so the number and `Json` are
   `Substitutive`; `Ord` is by value. The notation is not kept: `1.0` prints as `1`.
2. *Named `Decimal`, minimal for now* ("C"). No arithmetic: `parse` (the ECMA-404 grammar),
   `show` (the canonical text), `Eq`, `Ord` and checked conversions. A later version with exact
   arithmetic replaces its inside without changing `Json`'s surface.
3. *A capability, and a choice point in `Json`* ("A"). `cap Decimal`, and
   `Number(value: is Decimal + Show + Eq)`, as `Json`'s arrays and objects already are; `Ord` and
   `Substitutive` join the bound with the equality work. The prelude supplies one candidate with
   two variants, normalised so that a small value always takes the small one (an `i64`
   coefficient; else a sequence of digits). Noted with it: candidates must agree on results, so
   a representation with a bound on the coefficient is a candidate only for a bound that states
   it by a refinement; the choice is per choice point, not per value, which is why the
   candidate has the two variants.
4. *The exponent is an `i32`, checked* ("C, for now"). A text whose normalised exponent leaves
   it is `ParseError.OutOfRange`. The limit is part of the capability, so every candidate agrees.
   *(Author's choice: `parse` never expands an exponent into zeros, and `show` prints the
   exponent form where the plain form would be much longer than the coefficient.)*
5. *Conversions* ("A" for both points). `fromI64` and `fromU64` are exact and total.
   `fromF64` gives the shortest decimal that reads back to the same float, the digits `show`
   prints of it; `none` for NaN and the infinities, zero for negative zero. `toI64` and `toU64`
   are `some` only for an integer in range. `toF64` is the nearest float, ties to even, `none`
   above the largest finite value, zero below the least subnormal: the rules of `f64.parse`
   (`spec/stdlib.md` Rule S4.9.c), so `d.toF64` is `f64.parse(d.show())`. `isInteger`. No member
   performs an effect.

Affected by the equality work, surveyed: in the prelude, `Eq`, `Ord extends Eq` and `Numeric
extends Eq + Ord`, where `f32` and `f64` reach `Eq` and `Ord` through `Numeric` alone; three
comparisons of floats in the examples (`06_functor_monad.fixed:106`, `09_interpreter.fixed:100`
and `:133`); no test program or benchmark compares floats with an operator.

### `Decimal`: names and the prelude's candidate (owner, 2026-12-01)

The capability is `Decimal` and the prelude's data type is `BigDecimal` ("A"). The owner set its
three variants, which replace the two of item 3 above, and the exponent of `Large` ("B"), which
replaces item 4:

    data BigDecimal:
        SimpleInt(value: i64)
        Split(coefficient: i64, exponent: i32)
        Large(negative: bool, digits: is Sequencing of u8, exponent: i64)

*(Author's reading, put to the owner.)* A value has the first variant that can hold it:
`SimpleInt` for every integer in `i64`, zero among them; `Split` for a value whose coefficient
without trailing zeros fits `i64` and whose exponent fits `i32`, and that is not such an integer
(`coefficient != 0`, `coefficient % 10 != 0`); `Large` for everything else, a coefficient beyond
`i64` or an exponent beyond `i32`, its first and last digit not zero. So one value has one
representation, and the derived `Eq` is equality of values. The limit of the type is the `i64`
exponent of `Large`, for every value: `1e3000000000` is `Large(false, [1], 3000000000)`, and a
text beyond the limit is `ParseError.OutOfRange`. The invariants are props of the data type;
the digits are `u8 + between(0, 9)`.

### Built (2026-12-01, commits `a0f6ba0` to `7619efb`): the choices of 2026-11-30

Items 2 and 5 to 8 of the list of 2026-11-30, and the warning `W060`. Verified by the
coordinator: `sbt check test` 914 tests, 900 pass, 0 fail, 14 skipped (8 GPU, 6 wasm); CodeScene
10 on every touched source; own probes, among them guards under shadowing (a later binder that
takes a name the earlier guard reads, an inner `match` that rebinds the scrutinee's name).

- *Item 6, a call in a prop* (`a0f6ba0`). A call whose row keeps `Overflow` or `DivideByZero`
  after the prover's removals is `E103` at the call. `Numeric`'s `add`, `sub`, `mul`, `div`,
  `rem` and `negate` in a prop take the range goals of their operators; `wrappingDiv`,
  `wrappingRem` and `saturatingDiv` those of `DivideByZero`. Another effect stays `E100`, one
  diagnostic per site *(author's choice)*. `E103` no longer ends the typing rounds, so a callee
  declared later has its final table.
- *Item 7, a literal at a type parameter* (`9a2b2c3`). `T023` at each written instantiation that
  gives the parameter an integer type the literal does not fit: a capability or data type
  applied to arguments, through an alias, a satisfaction's capability, a refinement. Not built:
  instantiations made by inference, and a literal at a capability's `Self` (`T010` today).
- *Item 8, an earlier guard* (`11157d9`). `!guard` is a premise of a later case where the earlier
  pattern covers it: a wildcard, a binder, or a variant of binders and wildcards against the
  same variant or a type of one variant; a literal case's guard joins the literal it excludes.
  Nested, tuple, or- and struct patterns give no premise. A fault corrected with it: a premise
  of the scrutinee's `let` or refinement was dropped where a binder took the scrutinee's name.
- *Item 2, `E105`* (`3f72785`). It was never emitted; Rule P10.3 is retired in the spec.
- *Item 3, the warning* (`52290ef`). `W062` for a qualified call of a member that every summand
  of the receiver's bound that reaches it excludes; a renamed member gives none.
- *Item 5, the short form* (`0592a07`). `{Foo -> bar}` counts instance methods, own and inherited.
- *`W060`* (`7619efb`) is given at each top-level declaration that takes a prelude name, without
  the help line, which names `use std.prelude.X as Y` and waits for it.

Not built, and why. The `checked…` members of `Numeric`: the typer accepts them with default
bodies, but the capability tables need every member on each primitive type and the backend
compiles no default bodies of capabilities; they go to the equality work, which adds members to
the primitives anyway.

Faults found, open. A qualified call of a member that a summand's `extends` block renames or
excludes is `T001`, against Rule 6.2.e. The short form counts member names, not members: the
same name from two parents counts once. Prop literals are not checked at instantiations made
by inference.

### Built (2026-12-01, commits `94658ce` to `6268312`): `Decimal`, `BigDecimal`, `Json.Number`

Verified by the coordinator: `sbt check test` 917 tests, 903 pass, 0 fail, 14 skipped (8 GPU,
6 wasm); CodeScene 10 on every touched source; own probes under valgrind (a run of 200 000
digits, exponents of 5000 digits, malformed texts, variants a program builds against the
invariants), all clean.

- `cap Decimal` (`parse`, `fromI64`, `fromU64`, `fromF64`, `toI64`, `toU64`, `toF64`,
  `isInteger`) and `data BigDecimal` with the owner's three variants are in the prelude.
  `Json`'s field is `Number(value: is Decimal + Show + Eq)`, a choice point that the backend
  represents by `BigDecimal`, as the survey found it could with what was built.
- *The members are provided by the compiler and the runtime* (`fx_dec_*` in `fixed_rt.c`,
  `backend/Decimals.scala`), not written in Fixed: the prelude cannot read the bytes of a
  `String` (`Bytes`, Rule S3.7.a, is not built), and the backend compiles no static bodies of a
  satisfaction. The spec says so (§4.15); the surface is the contract, and a version in Fixed
  replaces the inside later.
- *The digits* are `is Sequencing of u8 + Eq`: a refinement cannot be a type argument yet
  (`E107`), so `between(0, 9)` is not in the type.
- *Invariants.* `Split`'s is the prop `splitCanonical`; `Large`'s are kept by the constructors
  the runtime provides, since the prover does not reach the elements of a sequence. No prop of
  a data type is checked where a program builds a value (plan item 22), and none is used as a
  premise (probed).
- *Author's choices, in the spec.* `show` takes the plain form where ECMAScript's
  `Number::toString` does (`1e20` prints its 21 digits, `1e21` and `1e-7` the exponent form),
  without `+` in the exponent. Zero is zero at any exponent. The limit is the `i64` exponent of
  the last significant digit.
- *A rule made general* (`spec/stdlib.md` §5, "Bare bounds"): a prelude data type with variants
  is never a candidate for a choice point through `Show`, `Eq` or `Ord`, however it satisfies
  them; a satisfaction of another capability counts. It replaces an exemption for derived
  satisfactions only.

Open, and for the owner. A program can build a variant against the invariants, since nothing
is private and construction sites are unchecked: `BigDecimal.Split(150, -2)` shows `1.5` and
is `=` to `1.5` by `compare`, and is not `==` to it. Until construction sites check the props
of a data type, `Ord` and `Eq` disagree on such values, and `Substitutive` does not hold for
them. Not built: `Ord` and `Substitutive` in the bound of `Number` (with the equality work); a
JSON reader (the prelude has none); the device port of the runtime has compiled and never run.

## 2026-12-01: the invariants of a data type are checked where a value is built (decided, not built)

The owner on the open fault of `BigDecimal` ("A"): build the check that `spec/properties.md`
Rule P3.2 already states. The props of a data type are verified at every constructor call
site; `BigDecimal.Split(150, -2)` is then a compile error, and `Ord`, `Eq` and `Substitutive`
agree on every value that a program can build. The choices not taken: an order on the
structure for values against the invariant, and the fault left as the spec states it.

As found before the build: a prop of a data type that names `self` is `open` today ("`self` is
outside the fragment") and is no premise of any goal, so no proof rests on an unchecked
invariant.

*A constructor call whose invariant the prover neither proves nor refutes* ("A") is a compile
error at the call, as a refuted one is. The program proves the invariant by a branch
(`if n > 0: Optional.some(Pos.Pos(n)) else: Optional.none`), by a refinement of a parameter,
or states its trust with `assume prop` on the data type: then no site is an error unless it is
refuted, and the lock says `assumed`. So the invariant is a fact for every value of the type in
every package, without knowledge of the whole program. The choices not taken: the site leaves
the prop `open` (one unproved site in any package would void the invariant for all), and a
runtime check with an effect in the row (props have quantity 0 and may quantify, so many
cannot run).

### Built (2026-12-01, commits `8e29b71` to `fbd2e1d`): equality, order, `Substitutive`, floats

The eight items of "Equality" (2026-11-27), `BigDecimal` in the ladder, and the `checked…`
members of `Numeric`. Verified by the coordinator: `sbt check test` 941 tests, 927 pass, 0
fail, 14 skipped (8 GPU, 6 wasm); CodeScene 10 on every touched source; own probes of the
premises (a false claim of substitution for a declared `Eq`, for a type with such a field, for
a type parameter bounded by `Eq` or by `Ord` alone, and a false converse for a type of two
variants: all stay open), of the float rules, and of the `checked…` members at run time.

- *The ladder.* `PartialOrd extends Eq` has `lt` and `le` (the operators; `>` and `>=` swap the
  operands) and the props `reflexive`, `transitive`, `antisymmetric`; `Ord extends PartialOrd`
  has `compare` and the prop `total`. The laws are premises at a type parameter or bound, at
  `Self`, and at a data type whose order is derived and rests on no declared order.
- *`Numeric`* extends nothing. The integer types satisfy `Ord`; `f32` and `f64` satisfy
  `Numeric` and `cap Float` (`ieeeEq`, `ieeeLt`, `ieeeLe`, `isNaN`, `ordered`). `==` or `<` on a
  plain float is `T010` with a hint that names the members.
- *The subset of floats* is the prelude's `data Ordered of (F is Float)`, built by `ordered()`
  alone (`T033` otherwise): `none` for NaN and negative zero. A float literal pattern on a
  plain float is `E098`. *(The names `Float` and `Ordered` are the author's.)*
- *`Substitutive`* is derived with `Eq` where every field has it, replaces `Merges.structural`,
  and is a premise that reads `a == b` as identity. A declared one is checked after the prover:
  `E109` names each reader of the structure without a prop of its substitution. The body of a
  written `eq` is a premise, so the prop of one function's substitution can be proved.
- *Patterns.* `W063` for a constructor pattern with a literal against a declared `Eq`.
- *`checked…`* members: each primitive has a prelude satisfaction of `Numeric` with bodies on
  `arithmeticOrNone`; a primitive's table entry falls back to the prelude's body.
- *`BigDecimal`* satisfies `PartialOrd`, `Ord` and `Substitutive`; `Json.Number`'s bound is
  `is Decimal + Show + Eq + Ord + Substitutive`. No law is a premise at `BigDecimal` until the
  constructor sites are checked.

Not built: `using` (no grammar), so no site loses `Substitutive` by another `Eq`; `pub`, so
every reader of a declared-`Substitutive` type counts as public; float literal patterns in the
backend (`B005`); the bodies of `lt`, `le` and `compare` as premises.

Choices the agent made that are the owner's, open: (1) a declared order whose laws the prover
leaves open is recorded `assumed` without an `assume` in the program, and today every declared
law is left open; (2) `Substitutive` at a bound is withheld where the unit declares one; (3) a
declared `Substitutive` on a type with an order is refused; (4) `Eq` has no laws; (5) no law
relates `<` to `<=`; (6) the laws at `BigDecimal` after the constructor checks. Found by the
coordinator: a type that declares its `Eq` still derives its order from its structure
(`Mod.Ord.total` is in the lock of a program that wrote no order).

## 2026-12-01, evening: the open choices of the equality work

1. *A declared order whose laws the prover does not decide* ("A") is a compile error at the
   satisfaction until the law is proved or the program writes `assume` for it, as for the
   invariant of a data type: trust is stated by the program, never recorded for it. The owner
   on the example (`fn compare(other: Rev) = Order.Less`): such an order must be decided by
   the prover, not assumed. So the bodies of `lt`, `le` and `compare` are given to the prover
   as the body of `eq` is, a law they prove is `proved`, and a law they refute is `E102`, with
   a counterexample of data values. `assume` is for what the prover cannot reach. Built (below).
2. *A type that declares its `Eq` derives no order* ("A"). `<` on it is a type error until the
   program writes its `PartialOrd` or `Ord`, whose laws fall under item 1. An order is always
   the one written for the `==` it stands beside: today `Ratio(1, 2) == Ratio(2, 4)` and
   `Ratio(1, 2) < Ratio(2, 4)` both hold, and the lock carries `Ratio.Ord.total` for an order
   nobody wrote. With it the `E109` "it has an order" no longer meets every declared
   `Substitutive`. Built (below).
3. *`Eq` carries the laws of an equivalence* ("A"): reflexive, symmetric, transitive, as props
   of the capability, under the regime of item 1: proved from the body of a declared `eq`,
   `E102` where refuted, a compile error where undecided until the program writes `assume`.
   A derived `Eq` holds them by construction. They are premises at a bound of `Eq`. The
   choices not taken: no laws, and reflexive and symmetric only. Built (below).
4. *A law between `<` and `<=`* ("A"): the prop `strict` of `PartialOrd`,
   `a < b == (a <= b && !(a == b))`, under the regime of item 1. A satisfaction whose `lt` and
   `le` disagree is refuted. The choices not taken: `le` as the one member with `lt` derived
   from it, and no law. Replaced by item 9 before it was merged.
5. *`Substitutive` on a type that declares its `Eq` and writes an order* ("A") needs no prop
   of its own for the order: it follows from the laws. `PartialOrd` gets the prop `compatible`,
   `a == b implies a <= b`, the direction that antisymmetry does not give; with it and
   transitivity, `a == b implies (a <= c) == (b <= c)` is a theorem. The `E109` "it has an
   order" is removed. The choices not taken: a prop written per member of the order, and the
   refusal as built. Replaced by item 9 before it was merged.
6. *`Substitutive` of a bound, where the program declares a `Substitutive` type* ("A"): the
   check of the readers is extended, and then the premise is always offered. Today the premise
   `a == b implies f(a) == f(b)` at a bound `N is Substitutive` is withheld in every unit in
   which some type declares its `Eq` and satisfies `Substitutive`, because the check (`E109`)
   covers the functions the program writes and not the members the compiler derives. With the
   choice, on such a type every derived reader of the structure (a field accessor, `fold`,
   `map`, `show`, a pattern match) needs the substitution prop or goes through a view, as a
   written reader does, and the guard is removed: the bound is an honest premise at every
   type, as item 5 of the decision of 2026-11-27 intends. The choices not taken: the guard as
   built, and a check of public members only once `pub` exists. Built (below, third build).

   Two builds came before the one merged. The first checked a function by the types of its
   parameters and let two false proofs through (a read on a call's result in generic code, a
   read inside a lambda). The second (commit `15d9d04` on a side branch) finds a read where
   it stands: a read is allowed in the type's `eq` and order members, or in a reader that
   reads one parameter of its own, has an empty row and a substitution prop proved without
   the `Substitutive` premise or assumed; every other read is `E109`. Eighteen programs of
   the coordinator found no false proof in it; a review then found two, both confirmed by a
   program that compiles: two members of one name in two capabilities share a key, so an
   honest `assume` about one covers a read in the other; and a reader may return a type
   whose declared `==` is not substitutive, so that its prop holds while another function
   takes the result apart. The rule is tightened accordingly in the third build: a prop covers
   the member its call resolves to and no other, and the result type of a reader is itself
   `Substitutive`. Known limit, not a fault of soundness: the prover has the bodies of `eq`,
   `lt` and `le` only, so the prop of a reader that is a plain function is proved only where
   `eq` is written through that reader, and otherwise needs `assume prop`; a false one is
   then `open`, not refuted. Open: whether the body of a function with an empty row that
   does not recur becomes a definition of the prover.
7. *The laws of the order of `BigDecimal`* ("A") are premises once a test stands behind them.
   `Premises.provided` withholds them today, for a reason that the check of invariants at
   construction has removed: no program builds a value that is not canonical. The values that
   remain are the runtime's (`parse`, `fromI64`, `fromU64`, `fromF64`), trusted and not
   proved. So first a test over hostile texts (`1`, `1.0`, `10e-1`, `0.1e1`, the limits of
   `i64`, `1e19`, an exponent past `i32`, long digit strings): for every pair, `a == b`
   exactly where `compare` gives `Equal`, and `compare` antisymmetric and transitive. Then
   the guard is removed and the lock says `assumed` for these laws, with the runtime as the
   reason. The choices not taken: the guard as built, and its removal without a test. Built
   (below).
8. *A law between `compare` and `<=`* ("A", 2026-12-02): the prop `consistent` of `Ord`:
   `compare(a, b)` is `Less` exactly where `a < b`, `Equal` exactly where `a == b`, and
   `Greater` exactly where `b < a`, under the regime of item 1. Found by the coordinator's
   probe: a correct `le` beside `compare = Order.Less` proved every law, so that `max` by `>`
   and a sort by `compare` disagree. A type that writes only `compare` holds the law by
   construction, since its `lt` and `le` are read from `compare`. The law is on `Ord` alone:
   no law of `PartialOrd` forces totality. It is a premise at a bound of `Ord`. The choices
   not taken: one source (a type writes `compare` or `lt` and `le`, never both, the other
   side derived), and no law. Built (below).
9. *The ladder of order has three tiers* (2026-12-02; the owner's text, after the question
   whether every partial order was being made total, and after the cost of an `le` that only
   the compiler derives was measured). It replaces the shape of items 4 and 5; item 8 stands.

       cap StrictPartialOrd:                       // no Eq
           fn lt(other: Self) -> bool
           prop irreflexive: forall (a: Self) -> !(a < a)
           prop transitive:  forall (a: Self, b: Self, c: Self) -> a < b && b < c implies a < c

       cap PartialOrd extends StrictPartialOrd + Eq:
           fn le(other: Self) -> bool
           prop nonStrict:  (a <= b) == (a < b || a == b)
           prop congruent:  a == b && b < c implies a < c      // and its mirror

       cap Ord extends PartialOrd:
           fn compare(other: Self) -> is Ordering
           prop total, consistent

   - `StrictPartialOrd` does not extend `Eq`: a type without a lawful `==` can have a lawful
     `<`. `<` and `>` ask for it; `<=` and `>=` ask for `PartialOrd`.
   - `nonStrict` takes the place of `strict` (item 4), `congruent` that of `compatible`
     (item 5). Reflexivity, antisymmetry and transitivity of `<=` are no longer stated: they
     follow from the laws above and those of `Eq`, and a test shows that the prover derives
     each at a bound of `PartialOrd`. The substitution of an order (item 5) follows from
     `congruent` and `nonStrict`.
   - `le` stays a member a program may write, so that an order over a large value can answer
     `<=` in one pass; `nonStrict` is the price. Measured with `clang -O2` on the C analogue:
     LLVM folds `lt || eq` into one comparison for one scalar field, nearly for two fields
     compared in sequence, not for a componentwise order (6 comparisons for 2) and not for a
     list (two loops). Where a type writes `lt` and no `le`, `le` is derived as `lt || eq`
     and `nonStrict` holds by construction, so the law is an obligation only for a type that
     writes its `le` ("A", 2026-12-02; the choice not taken: `le` always written). Where a
     type writes only `compare`, `lt` and `le` are read from it as today.
   - No law of `StrictPartialOrd` or `PartialOrd` forces totality; `total` and `consistent`
     are on `Ord` alone.
   - *`f32` and `f64` satisfy `StrictPartialOrd`* ("A", 2026-12-02): IEEE `<` is irreflexive
     and transitive, NaN and negative zero included, so `a < b` and `a > b` are legal on a
     plain float and mean what `ieeeLt` means. This amends item 3 of the equality decision of
     2026-11-27 for `<` and `>` only: `==`, `!=`, `<=` and `>=` on a plain float stay type
     errors with the hints they have (`ieeeEq`, `ieeeLe`, `ordered`), a float has no `Eq`,
     `PartialOrd` or `Ord`, and so no generic equality and no sort. The risk taken:
     `!(b < a)` written for `a <= b`, which is wrong at NaN. The choice not taken: floats in
     no tier.
   The choices not taken: two tiers with both members and the laws `strict` and `consistent`
   (as decided before), and one written member for each order with every other derived (no
   law between `lt` and `le`, at the cost of a second pass for `<=`). Built (below); the
   commit `03db47a` on an agent's branch, which built `strict` and `compatible`, was dropped.

10. *A program's own satisfaction of `Eq`, `PartialOrd`, `Ord` or `Substitutive` on a
    primitive type* ("B, with a warning", 2026-12-03) is allowed, its laws are obligations as
    on a data type, and the satisfaction is a warning. Found by an agent and confirmed by the
    coordinator's probe: `f64 satisfies Eq` with `eq` through `ieeeEq` compiled with no law
    obligation, the float then passed every bound of `Eq`, and `forall (a: N) -> a == a` was
    `proved` at the bound although it is false at NaN. Only the floats are reached today: the
    other primitives satisfy these capabilities already, so a second satisfaction is `E066`.
    With the choice, each law of such a satisfaction is under the regime of item 1: proved,
    `E102` where refuted, `E112` where the prover does not decide (it does not model floats,
    so every law of a float is `E112`) until the program writes `assume prop`, and then
    `assumed` in the lock. The warning stands at the satisfaction, whatever the state of its
    laws (the coordinator's reading of "emit a warning", agreed by the owner): it says that the primitive gets
    the capability in the whole program, that for a float the laws fail at NaN, and names
    `ordered()` and a wrapper `data` type. The choices not taken: a type error for such a
    satisfaction (the coordinator's recommendation), and the state as built. Built (below).

11. *The operators on a float to which the program gave `Eq` or an order* ("A", 2026-12-03)
    are legal: an operator is the short form of the capability's member. Once a program's
    satisfaction gives `f64` (or `f32`) an `Eq`, with the warning and the owed laws of item
    10, `==` and `!=` on values of that type are legal and run the program's `eq`; once it
    gives `PartialOrd`, `<=` and `>=` are legal and run its `le`. Without such a
    satisfaction they stay `T010` with the hints they have, literals included. Found by an
    agent: as built, `a == b` on `f64` variables stayed `T010`, the literal `1.0 == 2.0`
    compiled, and a call through a bound `N is Eq` worked. The choices not taken: `==` on a
    float a type error always, so that only generic code reaches the program's `eq`; and
    the state as built. Built (below).

12. *A program's capability that replaces a built-in member of a primitive or prelude type*
    ("B", 2026-12-03) is allowed, and the program's member wins everywhere, with a warning.
    Found by an agent's review once the backend compiled default bodies:
    `cap Loud extends Show: fn show() -> String = "loud"` with `u8 satisfies Loud` (or a
    `show` written in the block) compiles, `1.show()` gives `"loud"`, and the derived `show`
    of a data type with a `u8` field still prints the built-in form: two `show` for `u8` in
    one program. Decided: the program's member is the type's member on every path (a direct
    call, a bound, tables, the derived members of a data type over a field, both modes), and
    the satisfaction gets a warning of the kind of `W112`, one for each block, that says the
    type gets the member in the whole program in place of the prelude's. The laws of the
    capability are obligations of the block as for any declared satisfaction. *Coordinator's
    reading, agreed by the owner:* this does not reach the members the
    prover and the compiler read by their built-in meaning on a non-float primitive (`eq`
    and the orders, the arithmetic of the numeric capabilities): the prover models integer
    `==`, `<` and `+` as what they are, so a replacement there would make its proofs false;
    those stay `E066`. The choices not taken: `E066` for every prelude capability a type
    already satisfies (the coordinator's recommendation), and the state as built. Built
    (below).

13. *The arithmetic of `Numeric` on a float restated by a program's capability* ("A is good
    enough for now", 2026-12-03) is `E066`, as on an integer: `+`, `-`, `*`, `/` and the
    literals of a float mean the compiler's IEEE arithmetic, and a program that wants another
    wraps the float in a `data` type and satisfies `Numeric` there. Not needed for soundness
    (no proof rests on float arithmetic; every comparison of floats in a prop is open): a
    choice of reach and cost, and one that can be widened later without breaking a program.
    The choice not taken: allowed with `W113`, every `+` on that float calling the program's
    `add`. For now, in the owner's words; it may be opened again. Built in `5fd78eb` (the
    builder's choice there, now the decision).

14. *A data type's type argument that nothing fixes* ("M", 2026-12-04) is `()` only where
    its parameter has no bound at all (a phantom parameter, Rule 5.9, or a plain one of
    which no value is built: `count(Mb.Nothing)` with `fn count(x: Mb of A)`); no program
    can observe the choice. Where the parameter has a bound, of any kind, and nothing fixes
    the argument, it is `T029` with the hint to ascribe a type: the line Haskell draws
    (an unconstrained variable is harmless, a constrained one is ambiguous), and the same
    error as the empty list of Rule 5.10. The choices not taken: `()` also under a bound
    with instance members only, with the calls no run reaches compiled as traps (built in
    `b1d7a1d` without the traps, so that case did not build); and `T029` for every unfixed
    argument that is not phantom, which refuses `examples/06`. Neither case built before
    `b1d7a1d`, so nothing that ran is lost; widening later breaks no program.
    Built in `9ffe9de`; the trap work is cancelled.

15. *Recursion between functions: descent around the cycle, and calls through a bound*
    ("A and B together", 2026-12-04). Two changes to Rule 7.4.h, built in this order so
    that no program that runs is refused at either step.
    - *First, how descent is measured.* Each call of a cycle is read as smaller (it passes
      a strict sub-value of a parameter), equal (it passes a parameter whole) or unknown
      (anything else). A cycle is structural when every way round it has at least one
      smaller call and no unknown one, along one line of parameters (size-change
      termination), in place of "every call passes a strict sub-value". It accepts
      `Tr satisfies Sized: fn left = via(self)` with `via`'s arm calling `l.left()`, which
      is `T027` today though it ends; it refuses nothing that is accepted today.
    - *Then, who is called.* A call of a capability's member through a bound
      (`x.sz()` with `x: T is Sz`) is an edge of the call graph, to the bodies of the
      types the callers pass at that position, carried through generic callers; Rule
      7.4.h said that a call through a capability table is not an edge. It refuses
      `W satisfies Sz: fn sz = size(self)` with `fn size(x: T is Sz) -> u64 = x.sz()`,
      which compiles and never returns today.
    - Programs that must keep running, each to be pinned as a test: `V.sz = size(self.w)`
      with `w` a `W`; a recursive type through a generic helper
      (`Tr.Node(l, r) => size(l)`); a helper called on a value that is no part of `self`
      and of another type (`fn show = bracket(self.title.length())`).
    - The choices not taken: either change alone (the edges alone refuse the recursive
      type through a helper; the measure alone, with edges to every satisfier, refuses
      the helper on an unrelated value), and leaving the loop as a known gap. Both
      are built (`d699b93`; `524fc3f` to `bb34983`).
16. *The `fip` contract at concrete types* ("E17. A", 2026-12-08). `FipCheck` counts a
    `dup` or a `drop` only where it goes through a witness; Rule MM18.1(2) allows none at
    any type, and `fip fn twin(xs: L) -> Q = Q.Q(xs, xs)`, a `head` that drops the list and
    a `forget` that drops its argument pass today. Decided: the rule is enforced as
    written, in two steps, so that no legitimate `fip fn` is refused on the way.
    - *First, the compiler.* Where a `match` takes apart a cell that is then reused or
      freed, its fields are moved, not duplicated and released again with the cell; a
      static value (a nullary variant, a static closure) takes no count operation. This
      is for every function, not only a `fip fn`.
    - *Then, the check.* Every `dup` or `drop` of a counted value that remains in a
      `fip fn` and in what it reaches is `E110`, at any type. Rule MM18.1 states what the
      tests fix today: the free of the one cell a `match` took apart is allowed (bounded
      work); the drop of a value that was not taken apart is not.
    - To keep passing, each pinned: `bump` (reuse in place), the tree fold under plain
      `fip`, the `fip` chain `outer` to `pass` to `bump`. To be refused: `twin`, `head`,
      `forget`.
    - The choices not taken: to weaken the rule to what the check does (the label would
      allow sharing and unbounded frees at concrete types); a warning only.
17. *A struct pattern that names a field twice* ("E18. A", 2026-12-08) is a typer error,
    in `match`, `let`, a handler clause and a bind alike. Today the backend reads the
    first occurrence only: `One { a: 3, a: 1, t: _ }` matches a value whose `a` is 3, and
    `One { a: x, a: _, t: _ }` runs; a name bound by a later occurrence is `B005`. The
    decision refuses four forms that run today, two of which give a wrong answer. The
    choices not taken: to refuse only a later occurrence that binds or tests; to read the
    occurrences as a conjunction (a change of the language).
18. *`f64` square root, absolute value and pi* (the owner, 2026-12-08: "add f64 sqrt,
    abs, pi to standard library spec and build them; examples then run further"). The
    examples `09_interpreter` and `10_geometry` call `builtin.sqrt`, `builtin.abs` and
    `builtin.pi`, which no specification defines (the typer lets `builtin.` through at a
    fresh type and the backend gives `B005`). Decided: the standard library specifies
    them for `f64` and the compiler builds them; the examples use the specified forms.
    The surface follows the library's conventions (the coordinator's ruling, no choice of
    semantics): members of the value, `x.sqrt()` and `x.abs()`, and a static of the type,
    `f64.pi`, as `i8.parse` and `x.show()` are. `sqrt` of a negative number is NaN, as
    IEEE 754 gives it, with no effect. The choice not taken: to remove the calls from the
    examples.
19. *Where `sqrt`, `abs` and `pi` live* ("E19:A", 2026-12-14). They are required members
    of the prelude's `cap Float`, so `f32` has them as `f64` does, and a program's own type
    that satisfies `Float` writes the three (`Float` has no arithmetic and no way to build
    a `Self`, so no default body is possible); until it does, it has the usual
    missing-member error. This refuses a form that compiled before (`Fx satisfies Float`
    with the five comparison members only); no program in the repository has it. The
    choices not taken: a separate capability that `f32` and `f64` satisfy and `Float`
    does not extend (refuses nothing, one more name, generic code needs both bounds); to
    reserve `Float` for `f32` and `f64`. Stated with it, and accepted as a consequence of
    item 18 itself under every choice: a program's own capability with a member named
    `abs`, `sqrt` or `pi`, satisfied on a float, makes `x.abs()` on that float `E067` (two
    candidates); the hint gives the ways out (qualify the call, rename, merge in a block),
    and a call through a bound on the program's capability is not affected. To make member
    lookup prefer the program's capability over the prelude's is a change of the language
    and was not proposed.

### Built (2026-12-02, commits `0480431` to `e2dca7f`): declared orders decided, `Eq` laws

Items 1 to 3 of the list above. Verified by the coordinator: `sbt check test` 966 tests, 952
pass, 0 fail, 14 skipped (8 GPU, 6 wasm); CodeScene 10 on every touched Scala source; own
probes (fifteen programs), no false proof among them.

- *No derived order beside a declared `Eq`.* `<` on such a type, or on a type with such a
  field, is `T010` with a hint that names `satisfies PartialOrd` and `satisfies Ord`.
- *The bodies are the prover's definitions.* `T.eq#body`, `T.lt#body`, `T.le#body`; the last
  two from a written `lt`/`le`, or from `compare` read as `Less` and as not `Greater`. A law is
  `proved`, or `E102` with a counterexample of data values (`a = Rev(0), b = Rev(1)`), found
  by a search over candidate values (`prover/Witness.scala`) that runs before the solver. A
  law the prover does not decide is `E112` (class 11). The compiler records `assumed` for no
  law by itself. Prover version `+9`.
- *`assume` in a satisfaction block* *(the author's syntax)*: `assume prop transitive`, or
  `assume prop Eq.transitive` where two capabilities share the name. An `assume` of a law the
  prover refutes is `E102`; of a law it proves, `W108`.
- *Premises at the type.* A declared order's laws are offered under their own names with
  their status: a proof that rests on an assumed law is `assumed`. A satisfaction's prop named
  as a law of its capability is `T003` (found in review: the two shared a lock name).
- *`Eq`* has `reflexive`, `symmetric`, `transitive`, same regime; a derived `Eq` holds them by
  construction.
- *A partial order stays partial.* The componentwise order of a pair under `PartialOrd` alone
  proves its three laws, has no `total` line, `compare` on it is `T010`, and
  `x <= y || y <= x` is refuted at `x = P(0, 1), y = P(1, 0)`.

Faults and limits found, sent back to the agent or kept for the owner:

- `lt`, `le` and `compare` written together in one `satisfies Ord` block: accepted by the
  typer, every order law `E112`, since a definition is read only from the block of the
  capability that declares the member. Sound, but a correct order is refused. Sent back.
- `modes/bounded_bodies` assumes a law that is false of its type. Sent back.
- A declared `eq` or order that reads a field whose type is a type parameter, a `String` or a
  function is `E112` on every law until assumed. Reading the bound's `==` with the bound's
  laws as premises is a later item.
- Nothing ties `compare` to `<=` where both are written (`compare = Order.Less` beside a
  correct `le` proves every law). With the owner as a choice.
- Witness first (the agent's question): kept as built.

### Built (2026-12-03, commits `e80219b`, `02e402e`): a program's `Eq` or order on a float

Item 10 of the list above. Verified by the coordinator: `sbt check test` 1015 tests, 1001
pass, 0 fail, 14 skipped (8 GPU, 6 wasm); CodeScene 10 on every touched Scala source; six
probes.

- *The laws are owed.* `f64 satisfies Eq` without `assume` is three `E112`
  (`f64.Eq.reflexive`, `symmetric`, `transitive`: "binder a of a type outside the fragment");
  `f64 satisfies PartialOrd` is eight. With every law assumed the program compiles and the
  lock says `assumed`. `f32` is the same, and so is a block of a program's capability that
  extends `Eq`. No law of a primitive holds by construction: an unwritten `lt` or `le` of a
  float is the IEEE one, so `nonStrict` and `consistent` are owed too.
- *The warning* `W112`, one for each such block, whatever the state of its laws: "f64
  satisfies Eq in the whole program, not only where this block is seen; IEEE comparison
  breaks these laws at NaN, where an assumed one is false", with the hint that names
  `x.ordered()` and a wrapper `data` type.
- *What runs is what the laws describe* (found in review): `==`, `<` and `<=` on such a float
  ran the IEEE comparison after specialisation, through tables and in the derived members of
  a data type, and ignored the program's body. The program's `eq`, `lt` and `le` run on each
  of these paths now (`modes/primitive_order`, with and without `--no-specialise`).
- *`Substitutive` on a float is `E109`* (the builder's choice, kept by the coordinator):
  `-0.0` and `0.0` are IEEE-equal while `1.0 / -0.0` and `1.0 / 0.0` differ, so the premise
  would be false.
- *A hole closed on the way:* a program's capability that writes `eq`, `lt`, `le` or
  `compare` on an integer, `char`, `String` or `bool` slipped past `E066`; it is `E066` now.
  It matches by the member's identity since `f66e636` (below).
- *A data type with a float field* derives its `Eq` from the program's members. No assumed
  law of the float is a premise for it (`forall (a: W) -> a == a` stays `open`), today
  because the prover does not model floats; the spec says so.
- Decided since (item 11 above): once the program gives `f64` an `Eq`, the operator `==` on
  float values is legal; as built here it is still `T010`, while the literal `1.0 == 2.0`
  compiles and a call through a bound `N is Eq` works.

### Built (2026-12-03, commits `f66e636`, `4e082ef`): the ordered members by identity

Follow-ups of item 10, found by the builder's reviews. Verified by the coordinator:
`sbt check test` 1020 tests, 1006 pass, 0 fail, 14 skipped; CodeScene 10 on every touched
Scala source; seven probes.

- `E066` for a restated `eq`, `lt`, `le` or `compare` on an integer, `char`, `String` or
  `bool` matches by the member's identity (Rule 6.2.a): a program capability's own unrelated
  `compare` on `u8` compiles. `String` was missing from the check and is in it now.
- A float's block that reaches `Substitutive` is `E109` alone, without `W112`.
- One list, `MemberTables.orderedBodies`, says which of `Eq.eq`, `lt`, `le`, `compare` a
  satisfaction gives a body, by identity, a program capability's default included; the
  declared orders, the `E066` check and the declared `Eq` all read it. A capability's own
  `compare` or `eq` on a data type declares nothing: the type keeps its derived `==`, order
  and `Substitutive`.
- A default body of a program's capability that restates one of the four: `E066` at the
  satisfaction on an integer, `char`, `String`, `bool` ("the default of `MyEq.eq` would
  restate its `eq`"); on a float it counts as written (laws owed, `W112`); on a data type it
  is the type's declared `Eq` or order.
- Found on the way, older than this work, not fixed here: the backend compiles no default
  body of a capability (`cap Tagged: fn tag() -> u8 = 7`, called on a data type, is `B005`),
  although Rule 6.1 has them. Until it does, a satisfaction whose comparison comes from such
  a default is `B005` at build time rather than a silent IEEE or derived comparison. Fixed
  since (below).
- Known limit, unchanged: the laws of a written `Ord.compare` in a block of a program's
  capability that extends `Ord` are `E112`, where the same `compare` in a block of `Ord`
  itself proves all seven; the prover reads the unwritten `lt` and `le` only in blocks of
  the prelude's capabilities. Fixed since (below).

### Built (2026-12-03, commit `5a06f39`): the operators on a float given an `Eq` or order

Item 11 of the list above. Verified by the coordinator: `sbt check test` 1023 tests, 1009
pass, 0 fail, 14 skipped; CodeScene 10 on every touched Scala source; four probes.

- The typer has no special case for floats at an operator: it asks for the bound as for any
  type. A program's `f64 satisfies Eq` makes `==` and `!=` legal and they run its `eq`; its
  `PartialOrd` makes `<=` and `>=` legal and they run its `le`. On variables, literals,
  results of calls and fields, in a function above the block too. A block for `f64` gives
  `f32` nothing.
- Without such a satisfaction the four operators are `T010` with the hint to compare a float
  by name, literals included (the literal that compiled was not found again; in `main` it
  lacked the hint, and has it now).
- *A fault of the prover, found by the builder's review and fixed here:* a call's float
  result was read as an integer term. With an IEEE `f64 satisfies PartialOrd` the prover
  proved `nan() == nan()`; with no satisfaction at all it proved the negative transitivity
  of `<` on results of calls, false at NaN (since the floats came into `StrictPartialOrd`).
  Every comparison of floats in a prop is outside the prover's fragment now and comes out
  `open`. Prover version `+15`.
- Unchanged: a float literal pattern stays `E098`; a `match` guard is type-checked only, the
  backend refuses guards (`B005`).

### Built (2026-12-03, commit `a461a68` on the builder's branch): default bodies in the backend

A fault against Rule 6.1, found during item 10's follow-ups. Verified by the coordinator:
`sbt check test` 1026 tests, 1012 pass, 0 fail, 14 skipped; CodeScene 10 on the touched Scala
sources; five builds through `compile ... -o`, one in both modes.

- The backend compiles a capability's default bodies (`Satisfied.defaultBodies`): a member a
  satisfaction does not write runs the default with `Self` the satisfying type, on a data
  type and on a primitive, directly and through a bound (specialised and through tables), a
  default that calls a written member or another default, a default reached through
  `extends`, a default of a generic capability. A body written for the member in any block
  of the type replaces the default.
- The `B005` for a comparison that comes from a default is gone: a default `eq`, `lt`, `le`
  or `compare` runs on the operators, through bounds and inside a derived `==` over a field
  (`modes/default_orders`, `modes/default_float_order`).
- Left as `B005` there, fixed since (below): a default body that uses `Part` (the typer
  left its variable unsolved).
- It brought item 12 above to light (a program's default that replaces a built-in member of
  a primitive).

### Built (2026-12-03, commit `cbf985d`): the prover reads the ordered bodies by identity

Verified by the coordinator: `sbt check test` 1027 tests, 1013 pass, 0 fail, 14 skipped;
CodeScene 10 on every touched Scala source; four probes.

- The prover finds the body of `eq`, `lt`, `le` and `compare` by the member's identity, in a
  block of any capability: the written body first, else a program capability's default. An
  unwritten `le` is read from `lt`, and `lt` and `le` from `compare`, only where no block
  gives that member a body. The rule by name (blocks of the prelude's capabilities) is gone.
  A `compare` written in a block of `cap MyOrd extends Ord` proves its laws as in a block of
  `Ord`; a default `le = true` of a program's capability is read and refutes `nonStrict`
  (`E102`, `a = T(1), b = T(0)`). Prover version `+16`.
- *Two faults found by the builder's review and fixed here:* a `compare` renamed in an
  `extends` block was read by its written name as a `bool` body, so `irreflexive` was proved
  while the program ran `M(2) < M(2)` as true; and with two defaults of one member in one
  chain the prover read one and the backend ran the other (two distinct defaults give no
  definition now, the prop stays open).
- Open, from the review: a default that uses a capability's type parameter reads it as an
  opaque sort shared by name; and a `compare` that reaches `<` on its own type while `lt`
  is unwritten is said to loop at run time in some form (the plain form is `T027`, checked
  by the coordinator: "`T.compare` calls itself"); the builder is asked for the program.
- `match` guards (asked on the way): specified (Rule M5.6), typed and proved; the backend
  alone refuses them (`B005`, `backend/Cases.scala`). On the open list as a backend gap.

### Built (2026-12-03, commit `33ea50d`): `Part` in a default body

Verified by the coordinator: `sbt check test` 1029 tests, 1015 pass, 0 fail, 14 skipped;
CodeScene 10 on the touched Scala sources; a build in both modes.

- A default of a capability without an `of` clause is typed with `Part` one rigid type, in
  its signature and in its members' calls on `self`, and compiled with `Part` the satisfying
  type's last argument: on the prelude's `List` and on a program's generic data types,
  directly and through a bound (`modes/default_part`).
- *A fault found on the way, older, not fixed here:* in a capability with an `of` clause
  three places read `Part` three ways: Rule 5.3 says the first non-phantom parameter of the
  clause, a call takes the capability's last argument, a `satisfies` body takes the
  satisfying type's last argument. `cap Coll of A: fn same(d: Part) -> Part = d` with
  `Two satisfies Coll of u8` and `Two.Two("a", "b").same(5)` stops the compiler
  (`requirement failed: ... same's parameter 0 is Boxed, given IntC(5,...)`; checked by the
  coordinator). The rule is plain, so this is a fault of the compiler, not a choice: queued.
- Also queued, from the same review: a satisfier without an element (`u8 satisfies Pick`)
  of a capability that uses `Part` passes the typer and is `B005`; and
  `Box satisfies Holds of A` with `fn held -> E` is typed `A`, not `u8`, at a call.

### Built (2026-12-03, commit `5fd78eb`): a program's member replaces a built-in one

Item 12 of the list above. Verified by the coordinator: `sbt check test` 1031 tests, 1017
pass, 0 fail, 14 skipped; CodeScene 10 on every touched Scala source; one program built and
run in both modes, four more compiled.

- The program's member runs on every path. With `cap Loud extends Show: fn show() -> String
  = "loud"` and `u8 satisfies Loud`, a `u8` prints `loud` by a direct call, through a bound
  `N is Show`, inside the derived `show` of a data type (`P(loud)`, `Box(loud)`) and of a
  list (`Cons(loud, Nil)`), specialised and with `--no-specialise`; an `i64` still prints
  itself. `String`'s program bodies run too (they never did). Order of bodies: a written
  body of the program, then a program capability's default, then the prelude's.
- The warning `W113`, one for each block: "u8 gets `Show.show` of this block in the whole
  program, in place of the prelude's", with the hint to wrap the type in a `data` type.
- The `E066` side, as agreed: `eq` and the orders on integers, `char`, `bool`, `String`;
  new, `Numeric` and `Limits` on every primitive ("`Numeric.add` is read by its built-in
  meaning"; `u8 + u8` ran the built-in while `.add` ran the program's) and the members of
  `Float` (a replaced `ieeeEq` let the prover prove a law of `Ordered` that ran false).
  Replaced: `Show`, `Clone`, `Text` and `Concat` (`String`), the instance members of
  `Boolean`; on a prelude data type every member, `eq` and the orders too, their laws then
  owed as on a program's data type.
- Two written bodies for one member in two blocks are `E068` (checked by the coordinator).
- Faults left there, fixed since (below): a block whose default loses against another
  block's written body still got a `W113` that claimed the member; a replaced static member
  (`u8.parse`, `Boolean.yes`) was `B005`.
- Decided since (item 13 above): the arithmetic of `Numeric` on a float restated by a
  program's capability is `E066`, as built here.
- `inspect` and `trace` print a value's form, not its `show` (`spec/diagnostics.md` §4): a
  replaced `show` does not change them, and the spec says so.

### Built (2026-12-03, commit `17b92b3`): a cycle through a derived member is a cycle

A fault found by the review of the prover item. Verified by the coordinator:
`sbt check test` 1033 tests, 1019 pass, 0 fail, 14 skipped; CodeScene 10 on the touched Scala
sources; three probes.

- `T satisfies Ord` with `compare` written as `W.W(self) < W.W(other)` (`data W: W(t: T)`)
  compiled, proved two props from the circular pair of definitions and overflowed the stack
  at run time. The check of recursion now follows a derived member (`show`, `==`, `!=`, the
  order) through the field types, and a tuple's through its elements, to the bodies those
  types give: `T027` ("`T.compare` calls itself"; the same for `eq` and `show`), `T028` in
  a default body. A type that writes the member stops the walk. Nothing reaches the prover.
- Accepted as before (checked): a tuple of fields of other types, and the direct recursion
  on a tail (`t == t2`).
- Rejected by this commit although it terminates and compiled before: a recursion on strict
  sub-values through a wrapper or a tuple (`W.W(t) == W.W(t2)`). The builder marked it as its
  choice; the coordinator decided the other way (a program that compiled must not break):
  built since (below).
- No false proof from the prover's sort for a capability's type parameter shared by name
  (asked after the same review): a premise is instantiated only at ground terms of its sort
  and a default's values of the parameter have none. Closed without a change; the related
  incompleteness (`Box satisfies K of u8` reads `self.k()` at `A`, laws `E112`) goes with
  the `Part` item.
- Found, older, fixed since (`363d1ac`): `Satisfaction.derived` took exponential time on a
  data type with two fields of one type nested deep (38 s to type `a == a`).

### Built (2026-12-03, commit `2762418`): `Part` in a capability with an `of` clause

A fault against Rule 5.3. Verified by the coordinator: `sbt check test` 1039 tests, 1025
pass, 0 fail, 14 skipped; CodeScene 10 on every touched Scala source; four probes, one built
and run in both modes. Merged with two faults of its own noted, both fixed since (`a313d6d`,
below).

- One reading of `Part` in a capability with an `of` clause: the first type parameter a
  member's signature or an `extends` clause uses, at the argument the satisfaction or the
  bound gives, in signatures, default bodies, `satisfies` bodies, calls and the backend. A
  `satisfies` body is checked against the clause's arguments (`fn get = "x"` for
  `Coll of u8` is `T002`; it passed before). A value parameter no longer takes a type
  argument's place. A capability without a usable parameter: `T034` at each use of `Part`.
- `u8 satisfies Pick` (a satisfier without an element, `Pick` using `Part`) is `T010` at the
  satisfaction, not `B005`; `Box satisfies Holds of A` is typed at the receiver's argument at
  a call (`Box.Box(4).held().show()` prints `4`; it was `T022` on a value of type `A`).
- The prover reads a default's capability parameters at the satisfaction's arguments:
  `T satisfies K of u8` with a default over `self.k()` proves its laws.
- *Fault 1, coordinator's probe:* `cap Coll of A: fn same(d: Part) -> Part = d` alone is
  `T034` ("no type parameter its members use"): Rules 5.3 and 5.9 are circular there, and
  the builder took the fixpoint that refuses the plainest program. Coordinator's ruling: a
  use of `Part` is a use of the parameter it resolves to; with one type parameter in the
  clause `Part` is that parameter; with two or more and none named, `T034` with a hint.
- *Fault 2, coordinator's probe:* a generic bound, `fn via(c: C is Coll of A, d: A) -> A =
  c.same(d)` at `via(Two.Two("a", "b"), five())`, stops the specialised build
  (`requirement failed: via[String,Two of (String, String)]'s parameter 0 is Boxed`): the
  specialiser takes `A` from the type's last argument, not from the satisfaction. With
  `--no-specialise` the program runs and prints `5`.
- The builder's question, kept as built by the coordinator: `cap K of A extends Pick` with
  `T satisfies K of u8` is `T010`; the form that works is `extends Pick of A`, and the hint
  is to say so.
- Not built, in the spec and the plan: a `satisfies` clause that names an alias of several
  capabilities reads their parameters fresh in its bodies.

### Built (2026-12-03, commit `24e6c6c`): a recursion through a wrapper descends

Verified by the coordinator: `sbt check test` 1040 tests, 1026 pass, 0 fail, 14 skipped;
CodeScene 10 on the touched Scala sources; one program built and run, one refused.

- A derived call (`show`, `==`, the order) on a constructor or a tuple is a descending call
  where every argument that reaches the body being defined is a strict sub-value of one
  parameter; nested wrappers count. An `eq` of a list written with `W.W(t) == W.W(t2)` and
  `(t, h) == (t2, h2)` compiles and runs (`true`, `false`). A mix stays `T027`
  (`(t, self) == (t, other)`, `W.W(L.Cons(h, t))`, sub-values of two parameters in one
  tuple); an argument with unsolved type variables counts as reaching.
- Found by the review, older, fixed since (`b36dc32`, below): a receiver that holds a struct
  literal got no edge in the check of recursion.

### Built (2026-12-03, commit `8116165`): a program's static member runs

Verified by the coordinator: `sbt check test` 1042 tests, 1028 pass, 0 fail, 14 skipped;
CodeScene 10 on every touched Scala source; one program built and run in both modes.

- A written `Self.fn` body, in a `satisfies` block or as a default of a program's capability,
  is compiled and runs on a direct call on a primitive or on a data type without parameters
  (every written `Self.fn` body was `B005` before, on any type). A replaced static member of
  a primitive is `W113`: with `Self.fn yes -> Self = false` as a default and
  `bool satisfies Yes`, `bool.yes()` prints `false` in both modes. The prover does not read
  `bool.yes()` by a built-in meaning: props on it stay open (checked).
- `W113` is reported only for the block whose body runs.
- The `E066` of `Numeric` on a float cites item 13 in the spec.
- Found by the review and fixed: a static and an instance member of one name stopped the
  backend (one function name for both).
- Not built there, built since (`aaef4db`, below): a static member through a bound
  (`T.parse`), on a generic data type, with an anonymous result
  (`-> is Result of (E, Self)`), and a static default that calls another static of its
  capability (`Self.fromN(9)`).

### Built (2026-12-03, commit `363d1ac`): a derived capability decided once per type

Verified by the coordinator: `sbt check test` 1043 tests, 1029 pass, 0 fail, 14 skipped;
CodeScene 10 on the touched Scala sources; two timed programs.

- `Satisfaction.derived` remembers each answer within one top-level check (the settled type,
  the capability, the assumed set); a type with an unsolved variable is decided every time.
  A chain of 26 data types with two fields of the previous type types `a == a` in seconds
  with the compiler's start included (38 s before); the skip-level form
  (`A_i(a: A_{i-1}, b: A_{i-2})`), which the builder had not covered, is as fast (checked).
  No answer changes; the first version changed one (two variants with the same variable
  ids), caught by review and held by a regression test.

### Built (2026-12-03, commit `a313d6d`): a generic bound's arguments, and `Part` alone

The two faults of `2762418`. Verified by the coordinator: `sbt check test` 1045 tests, 1031
pass, 0 fail, 14 skipped; CodeScene 10 on every touched Scala source; one program of seven
lines built and run, the same output in both modes.

- The specialiser and the lowering read the arguments of a bound `C is Coll of A` from the
  satisfaction (`Satisfaction.provided`, shared with the typer), through `extends` too, and
  fall back to the type's last arguments only where no satisfaction writes them. The
  program that stopped the specialised build runs; so do a generic caller of a generic
  caller, a satisfaction at the first or the middle parameter of the data type
  (`Two satisfies First of X`, `Three satisfies First of Y`) and two bounds on one type.
- `Part` alone is a use (the coordinator's ruling): `cap Coll of A: fn same(d: Part) -> Part
  = d` types and runs. With two or more type parameters and none named, `T034` with the
  hint to write one of them; with only value parameters, `T034` with the hint to give the
  clause a type parameter. The `T010` for `cap K of A extends Pick` hints
  `extends Pick of A`.
- The `require` in `EmitLLVM.direct` stays; no program found reaches it.

### Built (2026-12-03, commit `b36dc32`): a cycle through a struct literal is seen

Verified by the coordinator: `sbt check test` 1046 tests, 1032 pass, 0 fail, 14 skipped;
CodeScene 10 on the touched Scala sources; three probes.

- A struct literal is only `warning[T005]` in the typer (not typed yet), so the check stage
  accepted `W { a: self }.show()` inside `L.show`, a cycle (a build stopped later at
  `B005`). The check of recursion reads a struct literal as its constructor, its fields as
  the parts; a value it cannot read (one that holds a struct literal, or left untyped or
  `Never`) counts as reaching the body, and a call on it has edges to every body of the
  member. `W { a: self }.show()` and `W { a: other } == W { a: self }` are `T027`;
  `W { a: t }.show()` passes the check.
- Four more holes of the kind found by the builder's review and closed: a `let` bound to a
  literal, a call inside a literal's field, a part typed `Never` in a tuple, a member that
  is not derived called on a literal.
- Over-approximation, the builder's choice, kept: `let w = W { a: t }` then `w.show()` is
  `T027`; no such program can be built today (`B005`).

### Built (2026-12-03, commit `aaef4db`): static members through a bound, generic, anonymous

Verified by the coordinator: `sbt check test` 1049 tests, 1035 pass, 0 fail, 14 skipped;
CodeScene 10 on every touched Scala source; one program built and run, the same in both
modes.

- A static member runs through a bound (`T.zero()`, `T.parse(s)`, `T.max`, for a program's
  capabilities and the prelude's, a replaced `u8.parse` too), on a generic data type, with
  an anonymous result (a variant pattern binds at the bound's arguments), and `Self.m(…)`
  in a default or a `satisfies` body; a cycle of `Self.fn` defaults is `T028`. The typer
  records the type a static call's qualifier names; the backend dispatches on it.
- Found on the way, queued as faults: a cycle from a `satisfies` body through a `Self`
  default is accepted and loops at run time; `Self.m(…)` in a primitive's `satisfies` block
  is `T001` (§5.4 says `Self` is the satisfying type); a decimal's static member through a
  bound is `B005`; `Patterns.atBounds` binds through the first declared satisfaction only
  (to be probed); `Typer.scala` and `TyperSuite.scala` are over the 800-line limit.
- From the coordinator's probe, queued: a constructor of a data type with a phantom type
  parameter that nothing solves, passed to a generic function, is
  `error[B005]: values of type ?11 are not supported yet` at 1:1.
- On the open list already: a cycle through a bound function (plan row 24).

### Built (2026-12-03, commit `8168ade`): a cycle through a default a type runs

Verified by the coordinator: `sbt check test` 1051 tests, 1037 pass, 0 fail, 14 skipped;
CodeScene 10 on the touched Scala sources; a cyclic and an acyclic program.

- For each member a `satisfies` block does not write, the check of recursion walks the
  capability's default again as the type's own body. `K satisfies C` with
  `Self.fn a -> Self = Self.b()` and the default `Self.fn b -> Self = Self.a()` is `T027`
  ("`K.a` and `K.b` call each other"), the instance form too (`K.x` and `K.y`); two types
  that use each other's members through defaults without a cycle compile.
- Gap left, in plan row 24, queued: a cycle through a function nested in a default the type
  runs is not seen (the nested function is one node shared by every type).

### Built (2026-12-03, commit `99c7187`): `Self.m(…)` in a primitive's `satisfies` block

A fault against §5.4 (`Self` in a `satisfies` block is the satisfying type). Verified by the
coordinator: `sbt check test` 1052 tests, 1038 pass, 0 fail, 14 skipped; CodeScene 10 on the
touched Scala sources; one program built and run, the same in both modes.

- `Self.m(…)` and `Self.max` in a block of a primitive are typed as the primitive's member
  and dispatched to the body the primitive runs: the program's where it writes one, a
  default of the capability, the compiler's otherwise; directly and through a bound
  (`viaBound(1)` on an `i64` whose `again` is `Self.max` prints `9223372036854775807`).
- Found on the way, queued: a `match` with a variant pattern on a parameter typed
  `is Result of (ParseError, i8)` is `T002` ("got Parsed of ?1"); on a call's result it
  works.

### Built (2026-12-03, commit `9a8a6ea`): a decimal's static member through a bound

Verified by the coordinator: `sbt check test` 1053 tests, 1039 pass, 0 fail, 14 skipped;
CodeScene 10 on the touched Scala source; one program built and run, the same in both modes.

- `D.parse(s)`, `D.fromI64(n)`, `D.fromU64(n)`, `D.fromF64(v)` with `D is Decimal + Show`
  run in both modes, through a generic caller of a generic caller too (it was `B005`): the
  backend reads the type the typer recorded for the qualifier, not only its name.
- Not tested: a program's own type with a written `Decimal` satisfaction through the same
  bound (traced as safe by the builder's review).

### Built (2026-12-03, commit `1562e41`): two satisfactions that type a pattern apart

Verified by the coordinator: `sbt check test` 1053 tests, 1039 pass, 0 fail, 14 skipped;
CodeScene 10 on the touched Scala sources; an ambiguous and an unambiguous program.

- The builder's probe showed the fault: a data type that satisfies `Result` twice with its
  arguments swapped (`Res satisfies Result of (Q, P)` and `of (P, Q)`) gave a variant
  pattern on `is Result of (String, K)` a field of type `K` or of type `String` by the
  order of the two declarations. Both fit the bound, so nothing chooses: `T011` at the
  pattern ("ambiguous satisfaction for is Result of (String, T): the pattern's type may be
  Res of (T, String) or Res of (String, T)", hint "declare `Res satisfies Result` once");
  the builder's choice, kept. With one satisfaction, or with only one that fits, no error.
- Limit from the review: where the bound's own arguments are still unsolved the two ways
  can come out as one type and the ambiguity is missed (the first declared is taken, as
  before); it never adds a wrong error.

### Built (2026-12-04, commit `b1d7a1d`): a data type's argument that nothing fixes

A fault from the coordinator's probe (an unsolved type variable reached the backend as
`B005: values of type ?11` at 1:1). Verified by the coordinator: `sbt check test` 1055
tests, 1041 pass, 0 fail, 14 skipped; CodeScene 10 on the touched Scala sources; two probes.
The rule it adds went to the owner as a choice and is narrowed by item 14 of the list above
(a bounded parameter is `T029`); merged as built meanwhile.

- New Rule 5.9.a (the builder's choice, against the coordinator's fallback, which refused
  programs that are accepted and tested today, `examples/06` among them): at the end of
  inference a type variable left unsolved as a data type's argument is `()`: a phantom
  parameter (Rule 5.9) and a field's parameter of which no value is built
  (`count(Mb.Nothing)` with `fn count(x: Mb of A)`). No program can observe the choice.
  The exception is a variable whose bound has a static member, which code can call without
  a value: `T029` ("cannot infer the type argument of `Mb` here, which must satisfy Zero;
  ascribe a type", with a hint; checked).
- *Fault left, from the coordinator's probe, sent back:* a bound with an instance member
  only (`data Mb of (A is Named)`, `need(Mb.Nothing)` whose other arm calls `a.name()`) is
  accepted by the typer and is `error[B005]: member .name on () is not supported by the
  backend slice yet` in both modes: the arm that can never run is still compiled at `()`.
- Remainder noted by the builder: an unsolved variable outside a data type's argument (a
  bare variable, a capability's argument) is not touched and can still reach `B005`.

### Built (2026-12-04, commit `572203d`): `Typer.scala` and `TyperSuite.scala` split

No change of behaviour. Verified by the coordinator: `sbt check test` 1055 tests, 1041 pass,
0 fail, 14 skipped; CodeScene 10 on the seven touched Scala sources.

- `typer/Typer.scala` 986 lines to 765: the typer's state to `TyperState.scala`, the checks
  of literals to `LiteralChecks.scala`. `TyperSuite.scala` 856 to 605: the tests of what a
  satisfaction must define to `SatisfiesSuite.scala`. The code lines and the test bodies
  are moved as they were (the builder's review compared them line by line).
- Noted, not queued: five files are still over 800 lines and all score 10 (`EmitSuite`
  992, `PropsSuite` 958, `typer/Ranges` 941, `EmitLLVM` 909, `Generated` 819).

### Built (2026-12-04, commit `9ffe9de`): a bounded argument that nothing fixes is `T029`

Item 14 of the list of 2026-12-01, evening. Verified by the coordinator: `sbt check test`
1055 tests, 1041 pass, 0 fail, 14 skipped; CodeScene 10 on the touched Scala sources; one
program built and run, the same in both modes, and three that are refused or not.

- An unsolved argument of a data type with no bound is `()`, as before (a phantom
  parameter and `count(Pl.Empty)` run). With a bound of any kind (a capability with
  instance members only, a prelude capability, a primitive, a refinement) it is `T029` at
  the smallest expression whose type holds the variable: `need(Mb.Nothing)` with
  `data Mb of (A is Named)` reports at `Mb.Nothing`, and through a `let` at the `let`'s
  value; `need(none())` with `fn none() -> Mb of String` runs. The exception for static
  members is gone, one rule. A `T010` on the same expression suppresses it; no other error
  does. `examples/06` is unchanged and clean.
- *Fault found, queued:* the ascription `e is T` of Rule 5.11 (grammar §13) does not
  parse (`len([] is List of u8)` is `P012: unexpected KwIs in list`), and the hint of the
  empty list's `T029` recommends that form. Until it is built the new hint names a typed
  parameter or result.

### Built (2026-12-04, commit `7e0da6f`): a cycle through a function nested in a type's body

Verified by the coordinator: `sbt check test` 1056 tests, 1042 pass, 0 fail, 14 skipped;
CodeScene 10 on the touched Scala sources; a refused program and one built and run.

- A function nested in a body a type runs (a written body, or a copy of a default) is the
  type's and is walked once per type: `fn b = fn g() -> u8 = self.a(); g()` as a default
  with `D satisfies L: fn a = self.b()` is ``T027: `D.a`, `D.b` and `g` call each other``;
  with `fn a = self.n` it runs. From the builder's review: the same for a nested function
  of a written body; a call the typer left unresolved no longer takes a nested function
  for a member.
- *Held back, with the owner as a choice:* the cycle through a bound function
  (`fn size(x: T is Sz) -> u64 = x.sz()` with `W satisfies Sz: fn sz = size(self)`, which
  compiles and never returns). Edges from `size` to every `Sz` body would refuse
  `V satisfies Sz: fn sz = size(self.w)` with `w` a `W`, which ends and prints `3`.
- *Limit met by the coordinator's probe, not new:* a cycle is refused unless every call of
  it passes a part of a parameter, so `fn via(t: Tr) -> u64` whose arm calls `l.left()`,
  with `Tr satisfies Sized: fn left = via(self)`, is `T027` though it ends; the same for
  `via` nested in `left`. Part of the same choice.

### Built (2026-12-04, commit `b9bf26b`): a variant pattern on a value typed by bounds

Verified by the coordinator: `sbt check test` 1058 tests, 1044 pass, 0 fail, 14 skipped;
CodeScene 10 on the touched Scala sources; one program built and run, the same in both
modes, and four that are refused.

- A `match` with `Parsed.Ok(v)` on a parameter typed `is Result of (ParseError, i8)`, or by
  a named bound, binds at the bound's arguments (it was `T002`); the same on a `let`, a
  field (`match b.r`), a call's result and a capability member's parameter. Where the
  bounds do not fix the pattern type's arguments it stays `T002` (`R is Eq` with
  `Maybe.Just(x)`).
- *Soundness fault found by the builder, fixed by the coordinator's ruling (Rule M6.1,
  no choice for the owner):* a `match` on a value typed by bounds counted as covered
  whatever its arms, so `match i8.parse(s): Parsed.Ok(v) => v` compiled and `f("x")`
  printed `0`, the `Err` cell read as an `Ok`. Coverage is now checked against the data
  type the patterns name: `T020: missing case Parsed.Err(_)`, for a literal sub-pattern
  too (`Parsed.Ok(0)` and `Parsed.Err(e)` is `missing case Parsed.Ok(_)`).
- Two faults of the kept edits, found by the builder's review and fixed in the commit: a
  field typed at a fresh variable (`f(Maybe.Just("s"))` read a `String` as a `u8`), and
  the literal case above.
- *Left, queued:* a variant pattern in a nested position typed by bounds (a tuple's
  component, `(Parsed.Ok(v), n)`; a constructor's field, `Box.Box(Parsed.Ok(v))`) is not
  checked for coverage and is `B005: pattern DataVariantPat is not supported by the
  backend slice yet` in both modes (checked: no wrong value, the backend refuses it);
  the same for patterns that name two data types in one match and for or-patterns of
  variants.

### Built (2026-12-04, commit `fea03db`): the type ascription `e is T`

Rule 5.11 and the grammar's `AscribedExpr`, specified and not built until now (plan row 19;
its other half, list literals as choice points, stays open). Verified by the coordinator:
`sbt check test` 1065 tests, 1051 pass, 0 fail, 14 skipped; CodeScene 10 on the ten touched
Scala sources; two programs built and run, the same in both modes, and one refused.

- Parser: postfix, one per operand, between `*` and prefix `-` (`-128 is i8` ascribes the
  negated literal). A `(` is a lambda only before `)` or a name followed by `,` `:` `=` or
  `)`, so `suchThat (x is u8) -> P` parses as the grammar's note says.
- Typer: `e` is checked against `T`. Run: `need(Mb.Nothing is Mb of String)`,
  `[] is List of u8`, `[1, 2, 3] is List of u8`, `255 is u8`, `-128 is i8`, `1.5 is f32`,
  `Optional.some(1) is Maybe of u64`, an ascription as a scrutinee and as an argument.
  Refused: `256 is u8` and `-129 is i8` (`T023`), `"s" is u8` and a `u8` at `u16`
  (`T002`), a bound, a capability or an alias of capabilities, nested in `T` too (`T024`).
  A name that is no type in scope is `T001` (the builder's choice, in the spec).
- The hint of the bounded argument's `T029` now gives the form
  (``for example `Mb.Nothing is Mb of T` ``).
- *Left, sound and imprecise, queued:* the recursion check, the origin of a scrutinee, the
  quantity phase's callee and the prover's reading of a prop body do not see through an
  ascription (`f(x.left is T)` can be a false `T027`; an ascription in a prop body is
  outside the prover's fragment); `(g is A -> B)(x)` with a top-level `g` is `B005`.

### Built (2026-12-07, commit `d699b93`): the measure of descent around a cycle

The first change of item 15 of the list of 2026-12-01, evening. The builder ended on a usage
limit after the commit and before its report, so the gates are the coordinator's alone:
`sbt check test` 1068 tests, 1054 pass, 0 fail, 14 skipped; CodeScene 10 on the touched Scala
sources; one program built and run, the same in both modes, and six loops refused.

- Each call of a cycle is smaller, equal or unknown; a cycle is structural when, along one
  line of positions, no call is unknown and the equal calls alone close no cycle (Rule
  7.4.h restated). Run: `Tr satisfies Sized: fn left = via(self)` with `via`'s arm calling
  `l.left()`, with `via` top-level and nested; `ping(t) = pong(t)` with `pong`'s arm
  calling `ping(l)`. The one test that flips to accepted is that shape and it ends.
- Refused as before (`T027`), checked by the coordinator: a cycle of equal calls alone; a
  rebuilt value on the way round (`p2(Tr.Node(l, r))`); a branch that descends beside one
  that does not; a loop reached from a descending call; two parameters that reset each
  other in turn.
- A fault fixed in the commit: `T.n(a)(b)` and `b |> T.n(a)` were read as `T.n(b, a)`,
  which misread the descent and let a loop through.
- Sound and still refused: sizes that move between positions (`swap(y, l)` on
  `fn swap(x: Tr, y: Tr)`, which ends, is `T027`): the measure follows one line of
  positions.

### Built (2026-12-08, commits `cdf0c5f`, `f83272e`, `4f61469`): nested variant patterns, or-patterns, ascriptions read through

Verified by the coordinator on the three together: `sbt check test` 1076 tests, 1062 pass,
0 fail, 14 skipped; CodeScene 10 on the touched Scala sources (the new `LetPatternSuite` is
too small for a score); four programs built and run, the same in both modes, and two refused.

- *Nested variant patterns* (`cdf0c5f`). A variant pattern below the top of a `match` is
  checked for coverage and built: in a tuple's component and in a field, on a value typed
  by bounds (`(Parsed.Ok(v), n)`, `Box.Box(Parsed.Ok(v))`) and on plain data
  (`Tr.Node(Tr.Node(Tr.Leaf, _), Tr.Leaf)`, with arms that overlap: the first that fits
  is taken). A missing case is `T020` naming it (`missing case Box.Box(Parsed.Err(_))`).
  It was `B005`, with no coverage check.
- *Or-patterns of variants* are built, one case per alternative; alternatives that bind
  different names are the new `E095`; variant patterns of two data types at one place of
  a value typed by bounds are the new `E097`, in the typer and no longer in the backend.
  A refutable variant pattern in a `let` stays `B005` (it bound its fields without a
  test before).
- *A crash found by the coordinator's probe, fixed in `4f61469`:* a nested variant pattern
  on a type whose variants differ in their number of fields
  (`(A.W(_, t), A.X(u)) => …` with `A.X(t: u8)`, `A.W(s: String, t: u8)`) threw
  `IndexOutOfBoundsException` in `ScalarReplace`. The new lowering read the nested
  fields under a flag, outside a switch on the nested value; with variants of one field
  each the same read took another variant's slot in a branch never taken. The fields are
  now bound inside the switch's branch for their variant. Cost noted by the builder: a
  caller's cell that reaches such a branch is kept and not replaced (correct, it
  allocates).
- *Ascriptions read through* (`f83272e`). One helper, `Trees.bare`, strips `e is T` for
  every reader of an expression's shape: the recursion check (`last(t is L, h)`,
  `match xs is L:` and an ascribed callee descend; `loop(xs is L)` stays `T027`), the
  guards' scrutinee, the quantity phase, the prover's prop body, the backend's callee
  (`(g is A -> B)(x)` and the pipe build and run).
- Not tested (the builder's list): guards with nested variants (a match with a guard is
  `B005` as a whole); the quantity of an ascribed argument; an ascribed `compare` body in
  the prover; an ascribed local closure as callee. Left: a `Parsed` pattern on a value
  that the program's own `Result` type represents is `B005`.

### Built (2026-12-08, commits `524fc3f`, `852a2cc`, `bb34983`): calls through a bound are edges

The second change of item 15 of the list of 2026-12-01, evening. Verified by the coordinator
on the three together: `sbt check test` 1083 tests, 1069 pass, 0 fail, 14 skipped; CodeScene
10 on `Totality.scala` and `TotalitySuite.scala`; three programs built and run, the same in
both modes, and two files of loops refused.

- A call of a capability's member on a value of a type parameter or of an `is C`
  (`x.sz()`, `a < b`, a static `T.mk()`) is an edge of Rule 7.4.h to the bodies of the
  types the callers pass. `W satisfies Sz: fn sz = size(self)` with
  `fn size(x: T is Sz) -> u64 = x.sz()` is ``T027: `W.sz` and `size` call each other``;
  the same through `outer`, a pipe and a `let`-bound function. Two acceptances of the
  suite flip to `T027`, both loops (`T.show = shown(self)`; the default
  `plus(x) = x.plus(x)`).
- *The coordinator's ruling within the decision (choice A of the builder's three):* a type
  parameter of a function is followed; a type parameter of a data type or of a capability
  stays no edge, because reading it as every body refuses running programs
  (`Box of A` with `fn eq = self.a == other.a`). The gap is named in Rule 7.4.h and pinned
  as accepted: `W satisfies Sz: fn sz = Box.Box(self).sz()` with `Box.sz` calling
  `a.sz()` on its field, and `size(Box.Box(self))` with `Box.sz` calling `size(a)`,
  compile and never return. Closing it is a later item for the owner (it needs the
  measure over composed graphs).
- *Rejected once by the coordinator and rebuilt (`bb34983`):* the first build kept one set
  of types per parameter for the whole program and refused ordinary programs that run:
  `Section.show = ….concat(bracket(self.body))` with `Doc.show` calling
  `bracket(self.first)` was ``T027: `bracket` and `Section.show` call each other``. Now a
  top-level generic function is a node per instantiation (`bracket` at `Section`, at
  `Para`), with the shared node as the fallback past 4 levels or 32 instantiations or for
  a type that is not closed; and a field read on a parameter or on a strict sub-value of
  it (a field of a single-variant data type, the only form the typer has) is a strict
  sub-value, as a pattern's binder is. Run: the document program (`d[s[p]]`), a chain of
  three wrappers, three levels of fresh values, a recursive type through two helpers on a
  field. Refused, the coordinator's: a field of a call's result (`size(big().k)`), a
  rebuilt value, a cycle over two types with one rebuilt, equal arguments swapped.
- *Operators* (`852a2cc`). `+ - * / %` and prefix `-` are calls of the `Numeric` member
  they stand for, so a loop through `a + a` on an `is Numeric` value that a program's
  type reaches is `T027` (it passed the check before; the backend refused it, so nothing
  hung). A prefix `-` on a literal is the literal.
- *Faults found, queued:* a nested generic function that calls a top-level generic
  function crashes the typer (`IndexOutOfBoundsException` in `Members.boundsOf`); a named
  bound `T is Numeric` refuses a program's type (`T002`) where `is Numeric` takes it, and
  operators on such a type are `B005`; `Totality.scala` is 994 lines.

### Built (2026-12-08, commit `3e96419`): nested generic functions type, build and run

A crash found by the builder of the edges through a bound, present before those commits.
Verified by the coordinator: `sbt check test` 1087 tests, 1073 pass, 0 fail, 14 skipped;
CodeScene 10 on the eight touched Scala sources; two programs built and run, the same in
both modes.

- *The crash.* A nested generic function that calls a generic function
  (`fn spin(x: T is Show) -> String = help(x)` inside `outer`) threw
  `IndexOutOfBoundsException` in the typer: the unifier read bounds through the symbol
  table it was created with, and a type parameter entered later (a nested function's own,
  a lambda annotation's) was out of its range. The bounds are now built from the current
  table at each entry into unification.
- *The backend.* A generic nested function's witnesses were taken for captures of the
  outer function (`B004` from clang). They are hidden parameters of the closure now, each
  call by name passes them at the call's types, and the function's name is bound to its
  own environment in its body, so it recurses, at another type too. *A wrong result
  closed:* a recursive call in a nested function went to a top-level function of the same
  name. A generic nested function used as a value is `B005`. A nested function's
  anonymous bounds are type parameters, as Rule 5.1.1 says (the namer had an exception).
- Run by the coordinator, the builder's two untested shapes among them: a nested generic
  function at two types calling a top-level generic one (`<7><s>`); a recursive nested
  `count` beside a top-level `count` (`12`, and `top`); one inside a `satisfies` member's
  body (`#t`); a pipe into one (`v |> inner`).
- Cost, stated in CM4.3: the arguments of a recursive nested function's calls are
  unbounded for the memory analysis, and a `fip fn` that holds one is refused by the fip
  check.
- *Fault found, queued with the program's `Numeric`:* a program's type that satisfies
  `Numeric` must write the six `checked…` members or is `T010`, because the backend
  compiles no default body for them (stdlib §4.9 says so).

### Built (2026-12-08, commit `12cc880`): `Totality.scala` split

No change of behaviour. Verified by the coordinator: `sbt check test` 1087 tests, 1073 pass,
0 fail, 14 skipped; CodeScene 10 on both files.

- `typer/Totality.scala` 994 lines to 761 (the graph: nodes, edges, the walk); the report,
  the descent measure and the hint of `T027` to `TotalityReport.scala` (265 lines), moved
  as they were (the builder's diff of the moved ranges is empty). `Node`, `Code` and
  `Edge` go from `private` to `private[typer]`, because the report reads them.

### Built (2026-12-08, commit `edb3bbe`): a program's data type that satisfies `Numeric`

Two faults found with the operator edges: the named bound refused such a type and the
backend built no operator on it. stdlib §4.9 allows it (item 13 of the list of 2026-12-01
names it as the lawful way round a float's arithmetic); a primitive that restates `Numeric`
stays `E066`. Verified by the coordinator: `sbt check test` 1090 tests, 1076 pass, 0 fail,
14 skipped; CodeScene 10 on the eight touched Scala sources; one program built and run, the
same in both modes.

- A named bound `T is Numeric` takes the type, as `is Numeric` did (it was `T002`). The
  operators run the bodies its block writes, on the type, through a clone and through a
  table (they were `B005`). A literal at the type goes through its `fromI64`, `5 is M`
  too. The coordinator's program gives `add` and `fromI64` bodies that differ from
  integer arithmetic, so the output shows whose body ran: `x + y` is `M1007`, `inc(x)`
  with `a + 1` at `T` is `M1104` and `4` at `i64`, `5 is M` is `M105`, the least `i64`
  literal at `M` is right.
- The recursion check: an integer literal at such a type is an edge to its `fromI64`
  (`fromI64 = lit(M.M(n))` is `T027`); the operator edges take the node per instantiation.
- The builder's choices, in stdlib §4.9: an operator on the type performs the
  requirement's row (`x + x` performs `Overflow` though `M.add` declares none; `x.add(x)`
  has `M`'s row); an integer literal pattern on the type is `T002` (the recursion check
  walks no pattern); a float literal at it is `B005` until `fromF64` exists.
- Not tested: such a type stored as an immediate; a generic data type that satisfies
  `Numeric`. *Fault left, queued:* the block must write the six `checked…` members or is
  `T010`.
- Noted: `backend/Lower.scala` (889 lines) and `ParserSuite.scala` (838) crossed 800 lines
  in this round; split in `61b27c0`.

### Built (2026-12-08, commit `0421d74`): default bodies of `Numeric`'s `checked…` members

Verified by the coordinator: `sbt check test` 1090 tests, 1076 pass, 0 fail, 14 skipped;
CodeScene 10 on the touched Scala sources; two programs built and run, the same in both
modes.

- stdlib §4.9 gave the six `checked…` members defaults and said that a program's block
  must write them all the same, "because the backend compiles no default body". That
  reason fell with `0b5722b`, so the builder built the defaults (its call, asked for):
  the prelude's `Numeric` holds `arithmeticOrNone(() -> self.add(other))` and the like,
  the typer types a prelude capability's default bodies (for capabilities with no props),
  the backend compiles them at the program's type, and a body the program writes ranks
  first. A program capability that restates one with its own default replaces the
  prelude's (it would have been `E068`).
- Run by the coordinator on a type whose `add` differs from integer addition:
  `checkedAdd` is the program's sum directly, through a named bound and (for `i64`) at
  the primitive; division by zero and an overflow are `none`; a `checkedSub` the block
  writes wins beside five defaults; and the builder's untested shape, a type that reaches
  `Numeric` through `cap Bar extends Numeric` with `M satisfies Bar`, runs the defaults.

### Built (2026-12-08, commit `61b27c0`): `Lower.scala` and `ParserSuite.scala` split

No change of behaviour. Verified by the coordinator: `sbt check test` 1090 tests, 1076 pass,
0 fail, 14 skipped; CodeScene 10 on `Lower`, `Operators` and `ParserSuite`
(`ParserTriageSuite` holds no function to score).

- `backend/Lower.scala` 889 lines to 784: the operators and the integer literal to the
  trait `Operators` (118 lines), mixed in as `Arith` is; three entry points go from
  `private` to `private[backend]`. `ParserSuite.scala` 838 to 690: the six triage tests to
  `ParserTriageSuite` (155). The moved lines match the originals.

### Open after the round of 2026-12-08 (the builder's list, checked against the records above)

Queued: a `match` with a guard is `B005` as a whole (Rule M5.6 is specified, typed and
proved); a refutable variant pattern in a `let` is `B005`; a `Parsed` pattern on a value
that the program's own `Result` type represents is `B005`; the quantity phase counts the
binders of an or-pattern's left alternative only (safe while `E095` holds); a call through
an anonymous bound reaches every body of the member (a false `T027` for a program's `add`
that calls a `sum(a: is Numeric)` only primitives reach).

Not queued: the gap of the recursion check through a data type's own type parameter
(pinned as accepted; a later item for the owner); a generic nested function used as a
value is `B005`; a float literal at a program's `Numeric` type is `B005` until `fromF64`
exists; `Ranges.scala` (949 lines), `EmitSuite`, `PropsSuite`, `EmitLLVM` and `Generated`
are over 800 lines. Never run: nested variant patterns in the GPU modes; a program's
`Numeric` type stored as an immediate, and a generic one; the quantity of an ascribed
argument; an ascribed `compare` body in the prover.

### Built (2026-12-08, commit `be0aecd`): `match` cases with guards run

A `match` with a guard was `B005` as a whole; it now builds and runs in both modes
(Rule M5.6.b and M5.6.c as written). Verified by the coordinator: own probes in both modes
(a guard that passes the tail of a list to a function, with the body and the later cases
using the tail again; a guard on a `String` binder the body then consumes; struct patterns;
nested variants of a recursive type; literal alternatives; a `Parsed` pattern on the result
of `i8.parse`; a value of a type parameter under `Ord`; a guard in a nested function that
reads a local of the outer one), the refusals (`T020` for a guarded case with no fallback,
`T002` for a guard that is not `bool`, `E080` for arithmetic in a guard without `Overflow`),
`sbt check test` 1092 tests, 1078 pass, 0 fail, 14 skipped, CodeScene 10 on `Cases` and
`TyperSuite`.

- **A ruling on the specification (coordinator; the owner may reverse it).** The text held
  two readings of a guard on an or-pattern. §5.7 said the guard "is evaluated once for
  whichever alternative matched"; Rule M5.5.a said the case "runs as one case per
  alternative", which would run the guard once per alternative. They differ on
  `(a, _) | (_, a) if a > 0 => a` at `(0, 5)`. The explicit sentence of §5.7 is kept: the
  first alternative that matches binds, the guard runs at most once per case, and when it
  is false the match goes on with the next case; on `(0, 5)` the case does not fire. Rule
  M5.5.a's sentence is now limited to a case without a guard. No program that ran before
  changes, since every guard was `B005`. The other reading (the later alternatives are
  tried when the guard is false, as in Rust) remains open to the owner.
- In `Cases.matchExpr` a guarded case stays one case: the guard is evaluated under the
  binders of the first alternative that matches, and the body tests and binds again. The
  cases after it are lowered once. A case without a guard gives the same Core as before.
- A guard that keeps one of its binders, with a body that then updates that binder in
  place (the reviewer's reading of `Demands.forward`): settled as sound in `8961f64`,
  below. Not run: a guard in a `fip` function; the GPU and wasm modes.
  A guard that is not `bool` is `T002`, where the specification names `E094`.

### Built (2026-12-08, commit `2e52c6d`): `E090`, a refutable pattern in a `let`

Rule M4.3 named `E090` and the compiler never gave it: a refutable pattern in a `let`
passed the typer and ended as `B005`. A fault against the specification, fixed without a
choice; no program that runs is refused. Verified by the coordinator: six refutable shapes
are `E090` with a right witness (a variant of several, a literal in a tuple, a refutable
field of a one-variant type, `Parsed.Ok(v)` on the result of `i8.parse`, a string literal, a
variant two levels down in a tuple); irrefutable ones run in both modes (a struct pattern
over one-variant types and a tuple, `let () = ()`, `let _`, a pattern at type parameters,
the result of a nested function); `sbt check test` 1095 tests, 1081 pass, 0 fail,
14 skipped; CodeScene 10 on `Patterns`, `Typer`, `Reporter`, `EmitSuite`,
`LetPatternSuite`.

- `Patterns.irrefutable` runs the pattern matrix of Rule M6.1 on the one pattern; on a
  value typed by bounds it takes the data type the variant patterns name. The message
  names a value the pattern does not match. Rule M4.2 now says a variant or struct pattern
  with a refutable field pattern is refutable (the text called every struct pattern
  irrefutable).
- **Ruled by the coordinator (a fault against Rule M9.1 and §10, not a choice):** a
  refutable pattern in a handler clause (`Eff.op(p)`, `return(p)`) and in a bind
  (`p <- m`) passes the typer and ends as `B005`; it is to be `E090` too. Queued as
  item 39, with `E097` for a `let` that names two data types at one place.

### Built (2026-12-08, commit `73d358d`): a `Parsed` pattern on the program's own `Result` type

Where a program declares its own data type that satisfies `Result`, that type represents
every value typed `is Result of (E, A)`, and a `Parsed.Ok(v)` pattern on such a value was
`B005` (Rule S4.9.d called it a limit of the slice). It now runs: the pattern is read as
the variant of the representing type that implements the same constructor requirement
(`Ok as ok`, `Good as ok`). Nothing that ran is refused. Verified by the coordinator: own
probes in both modes with a type whose variants are in the other order and have other
names (top of a `match` with a guard and a nested `ParseError` variant, two fields typed
by the bound in one pattern with an or-pattern, a parameter typed by the anonymous bound
and by a named one, values built by `i8.parse` and by the program's constructors, the
program's own patterns, `fold`); the refusals (`E097` for patterns of both types on one
value, `T020` for a missing case, `E090` in a `let`); `sbt check test` 1097 tests, 1083
pass, 0 fail, 14 skipped; CodeScene 10 on `Cases`, `Lower`, `Symbols`, `TextSuite`.

- `SymbolTable.counterparts` pairs the variants of the two types. It holds only where one
  capability pairs every variant of each type with one of the other at equal field
  counts, and every capability that pairs them pairs them alike; otherwise the match
  stays `B005` (pinned for a type with a variant that implements no requirement).
- Open: a struct pattern is not read across types; the prover's view of a `Parsed`
  pattern on such a value has no test.

### Built (2026-12-08, commit `61e165c`): an or-pattern's quantities, per alternative

The quantity phase read a case's guard and body under the binders of the left alternative
only. No program that compiles changes: `E095` makes every alternative bind the same
names, and then the first alternative stands for the rest as before. The walk is now
right on its own terms (Rule M5.5.b, stated in the specification): where the name sets
differ, each alternative is walked, the uses of enclosing binders are joined as for
branches, and a diagnostic is reported once. Verified by the coordinator: a probe in both
modes (one `W021` for an unused binder of two alternatives, one for an inner `let`, none
for a used one); `sbt check test` 1099 tests, 1085 pass, 0 fail, 14 skipped; CodeScene 10
on `QuantityPhase` and `QuantityPhaseSuite`.

### Built (2026-12-08, commit `e242f54`): an anonymous bound's node is per instantiation (pinned)

No compiler change. The open list named a false `T027` for a program type's `add` that
calls a `sum(a: is Numeric)` only primitives reach; it was out of date: the namer makes an
anonymous bound of a top-level function a type parameter (Rule 5.1.1), so its calls take
the node per instantiation since `bb34983`. A test pins it with an argument that is no
part of `self` (`sum(7 is u8)`), and Rule 7.4.h, plan row 24 and the recursion-schemes page
say so. Verified by the coordinator: a program whose `M.add` calls `sq(7 is u8)` runs in
both modes and prints the right sums; with `sq(self)` it is `T027`; `sbt check test
docs/tlSite` 1100 tests, 1086 pass, 0 fail, 14 skipped; CodeScene 10 on `TotalitySuite`.

- Open: a nested function with a bound is not a node per instantiation (a likely false
  `T027`; queued as item 40); a bound inside a function-typed parameter reaches every body
  (sound, coarse; not queued).

### Settled (2026-12-08, commit `8961f64`): a keep inside a branch ends with the branch

The reviewer of the guards read `Demands.forward` as dropping a keep made inside one branch
of an `If` (a guard, or `let ok = if c: holds(xs) else: false`), so that the code after it
might update the kept value in place. No fault: a keep reaches past a branch only through
the branch's result, and a counted result marks every name the branches use as kept. A
cell a branch builds that is not its result dies in the branch; an abort does not return;
a `Fill` is only in a branch whose result is boxed; a cell reused in a branch is not
reused again after it. The comment in `forward` says so. No compiler change. Also ruled:
a guard that is not `bool` stays `T002`, as every other condition that is not `bool`; the
specification is to drop the unused `E094` (item 38).

- `BranchKeepSuite` runs the shapes in both modes and with every cell built, under the
  runtime's check that a cell reused without a test has a count of 1, and the leak check;
  with the rule removed it stops with code 103.
- Verified by the coordinator with own probes in both modes, each printing the kept value
  after the update: an `if` result that is a tuple, a closure, a part of the value, a
  nested `if`, a guarded `match` result, a guard that runs a closure over its binder, a
  guard with an `if` of its own on a list the caller still holds. `sbt check test` 1101
  tests, 1087 pass, 0 fail, 14 skipped; CodeScene 10 on `Demands` (`BranchKeepSuite` holds
  no function to score).

### Built (2026-12-08, commit `fa86672`): `E090` in a handler clause, a `return` clause and a bind

Rule M9.1 and §10 require these patterns to be irrefutable; a refutable one passed the
typer and ended as `B005`. A fault against the specification, fixed without a choice; no
program that runs is refused. Verified by the coordinator: four refusals (`E090` "in a
handler clause" for a variant of several and for a literal, "in a `return` clause" for a
variant and for a tuple that holds one), a positive probe in both modes (a one-variant
type with a nested tuple in an operation clause, a tuple that holds a struct pattern in a
`return` clause, a binder); `sbt check test` 1103 tests, 1089 pass, 0 fail, 14 skipped;
CodeScene 10 on `Patterns`, `Typer`, `LetPatternSuite`.

- `Patterns.bindIrrefutable` binds a pattern and runs the one-row matrix; `let`, an
  operation clause, a `return` clause and a bind call it. New Rule M10.1 gives the three
  messages. A bind gets the check and no run: `do` is `B005` in the backend as a whole.
- **Ruled by the coordinator (faults, no choice):** a struct pattern that names a field
  twice passes the typer and is `B005` (`y` as a value) in the backend; it is to be a
  typer error (item 42; a form that runs today comes back as a choice). `E097` names two
  things: mixed variant patterns (built, kept) and an alias of several effects in
  `spec/effects.md` (not built; to move to a free code, item 43).
- Open: the grammar names `LOWER_IDENT` in `DoBindStmt` where the parser takes a pattern.

### Pinned (2026-12-08, commit `2da42b5`): a guard in a `fip fn` at a type parameter; an open fault of the `fip` check

A test only. A `fip fn` that rebuilds a value of a generic type is `E110` ("duplicates or
drops a value of type `A`") with or without a guard: the compiler never borrows, so a
field read duplicates through the witness. Rule CM4.7 and §18.5 let a `fip fn` move values
of parameter type, so this is a shortfall of the compiler, not of the rule; the test says
so. A guard adds one reason more (the scrutinee is duplicated before the guard and dropped
in it). `sbt check test` 1104 tests, 1090 pass, 0 fail, 14 skipped; CodeScene 10 on
`FipSuite`.

- **A fault of the check, open with the owner.** `FipCheck` reports a `dup` or a `drop`
  only where it goes through a witness (a value of parameter type). Rule MM18.1(2) allows
  none at any type. The coordinator's probe: `fip fn twin(xs: L) -> Q = Q.Q(xs, xs)`,
  `fip fn head(xs: L) -> u64` (reads the head, drops the list) and
  `fip fn forget(xs: L, n: u64) -> u64 = n` all pass, and the program's counters show the
  dups and drops. To count them refuses programs that compile today, so it is the owner's
  choice. No `.fixed` file of the repository declares a `fip fn`; only test programs do.

### Ruled (2026-12-08, commit `067f163`): a guard that is not `bool` is `T002`; `E094` is retired

Rule M5.6.a named `E094`, which the compiler never gave: every condition that is not
`bool` (an `if`, a guard, an operand of `&&`) is `T002` from the one check. Ruled by the
coordinator (a diagnostic code, no semantics): `T002` stays, one code for one mistake.
The specification names `T002` at the guard, `spec/reports.md` retires `E094` as it did
`T013`, and a test pins the diagnostic. No compiler change. `sbt check test docs/tlSite`
1105 tests, 1091 pass, 0 fail, 14 skipped; CodeScene 10 on `TyperSuite`.

### Built (2026-12-08, commits `37fe7d0` and `73fa626`): a nested function per instantiation; a looping default refused; `E086`

- **A false `T027`, fixed.** A nested function with a bound, declared in a type's body, was
  one node for every instantiation: `M.add` declaring `fn h(a: is Numeric)` and calling
  `h(7 is u8)` was "`M.add` and `h` call each other". A nested function is now a node per
  instantiation as a top-level one is (Rule 7.4.h); `h(self)` and `h` used as a value stay
  `T027`. The existing test of top-level functions is made precise (`twice(7 is u8)`).
- **A loop that was accepted, fixed (soundness).** A capability's default body that
  declares `fn h(a: is C) = a.foo()` and calls `h(M.M(0))`, with `M satisfies C` taking the
  default, passed the check and never ended at run time. The cycle is made of the type's
  copy of the default and an instance of the nested function; it is now `T027`, reported
  once. It refuses only a program that never ends.
- Verified by the coordinator: `M.add` with a nested `h` at an anonymous and at a named
  bound runs in both modes; both with `h(self)` are `T027`; a default with a nested
  function that calls another member runs for two satisfying types, one of which gives
  its own body; a nested generic function that recurses on a list, one that calls its
  enclosing function on a smaller list, and one called at two types of a bound run in
  both modes; the looping default is `T027`. `sbt check test docs/tlSite` 1106 tests, 1092
  pass, 0 fail, 14 skipped; CodeScene 10 on `Totality` and `TotalitySuite`.
- **`E086`.** `E097` named two things. It stays the code of variant patterns of two data
  types at one place (built); a clause that names an alias of several effects (Rule
  E4.5.c.1, not built) is `E086`. Specification and plan only.
- **Item 41, closed without a change.** A struct pattern of one type on a value another
  type represents cannot reach the backend: on a parameter typed by a bound a struct
  pattern is `T002`; a field or result typed by a bound other than `Result` is `B005` as a
  value; the types that represent `Result` have two variants, where a struct pattern
  needs one.
- **Open with the owner.** The `fip` check (E17): a survey shows that to count every
  `dup` and `drop` would refuse the canonical examples, because a field read is
  duplicated and then released when its cell is reused; the choice put to the owner is to
  move such fields first and to enforce after. A struct pattern that names a field twice
  (E18): `One { a: 3, a: 1, t: _ }` matches a value whose `a` is 3, and three more forms
  run today; to refuse them is the owner's choice.

### Built (2026-12-08, commits `bdcac57`, `65032e4`, `f0caad2`): the shapes never run; two faults fixed

The shapes the open list named as never run were written as programs. Two showed faults,
each fixed in its own commit; the rest are pinned in both modes. Verified by the
coordinator: own probes (below), `sbt check test docs/tlSite` 1112 tests, 1098 pass,
0 fail, 14 skipped; CodeScene 10 on every touched Scala source (`BranchKeepSuite` holds no
function to score).

- **A false `DivideByZero` (`bdcac57`).** `let r = u8.parse(s)` matched with
  `Parsed.Ok(v) if v == 0 => 0` and then `Parsed.Ok(w) => 10 / w` was refused: `Guards`
  looked the variant up in the scrutinee's type, a bound, and made no premise. The
  pattern is now read as the data type it names; the later pattern must name the same
  variant of the same type. Coordinator's probes: the proof is taken; five that must not
  be are refused (the guard tests another value; the guard is a conjunction with another
  condition; the later case is another variant; the division is on another scrutinee;
  the guard is at another place of a tuple). A guard that is a disjunction is not proved,
  which is safe.
- **A false `T027` (`65032e4`).** A type parameter that only the result names
  (`fn lift(n: i64) -> T is Numeric = T.fromI64(n)`) was never followed, so `T.fromI64`
  reached every type's body. The type the call's context expects now instantiates it.
  Coordinator's probes: `M.fromI64 = M.M(lift(n))` runs; five loops stay `T027`
  (`lift(n)`, `lift(n) is M`, through a generic caller, as an argument of a function
  that takes `M`, as an argument of a generic function whose result is `M`).
- **Pinned (`f0caad2`):** a program's `Numeric` type stored as an immediate; a generic one;
  an ascribed argument used once and twice (same output, same counters); an ascribed
  `compare` body in the prover; guards that use the operators of a program's type.
- `Totality.scala` is 819 lines (over 800, score 10).
- Open, reported by the builder: a `match` inside the parentheses of a call, followed by
  another statement of the same body, is `P001` (grammar A.3 says the `)` ends the block);
  queued. The examples `09_interpreter` and `10_geometry`: every typer error is a fault of
  the example (a free `map`, a constructor written without its type, `f64` results from
  a `Numeric` bound, missing `with Overflow`); what remains after that is not built
  (`do` in the backend, a struct literal, a lambda parameter typed late) or not specified
  (`builtin.pi`, `builtin.sqrt`, `builtin.abs`).

### Built (2026-12-08, commits `78c9c8f` and `3505546`): the examples `09_interpreter` and `10_geometry` type-check

Every typer error of the two examples was a fault of the example against the
specification; no compiler change. `09`: a free `map(argFns, f)` is the method
`argFns.map(f)`; an unused `env`. `10`: `area`, `perimeter` and `distance` took a
`Numeric` bound and returned `f64` (there is no conversion), and now take `f64`; a
constructor written without its type; a missing `with Overflow`; two unused `let`s; the
header comments said things the language does not do. Verified by the coordinator: both
files give only `T005` warnings (`09`: a lambda parameter typed late; `10`: a struct
literal); `sbt check test` 1113 tests, 1099 pass, 0 fail, 14 skipped; CodeScene 10 on
`CompilerSuite` and `QuantityPhaseSuite`. `examples/props.lock` holds their goals.

- What still stops them is not built or not specified: `do` in the backend (`09`), a
  struct literal (`10`), and `builtin.pi`, `builtin.sqrt`, `builtin.abs`, which no
  specification defines (the typer lets `builtin.` through at a fresh type). **Open with
  the owner:** whether the standard library gets `f64` `sqrt`, `abs` and `pi`, or the
  examples drop them.

### Built (2026-12-08, commit `1598780`): `E099`, a struct pattern that names a field twice

Item 17 of the list above (E18, option A). The check is where struct patterns are bound,
so `match`, `let`, a handler clause and a bind share it; new Rule M3.6.c; class 9. One
error per field name, at the second occurrence. It refuses four forms that ran, two of
which gave a wrong answer, as decided. Verified by the coordinator: one `E099` each for a
duplicate inside a variant pattern, in a `let` in shorthand (`One { a, a, t }`) and in a
handler clause; patterns that name each field once, with `..` and in a tuple, run in both
modes; `sbt check test` 1114 tests, 1100 pass, 0 fail, 14 skipped; CodeScene 10 on
`Patterns`, `Reporter`, `LetPatternSuite`.

- Ruled by the coordinator on item 18 (the `f64` members): the prelude has `cap Float`,
  which `f32` satisfies too; `sqrt`, `abs` and `pi` go there, so `f32` has them as well. A
  capability for `f64` alone would be an abstraction for one type. Told to the owner.

### Built (2026-12-14, commit `cc886c0`): a block inside a call's parentheses ends at the call's `,` or `)`

A fault against the grammar (`spec/syntax_grammar.ebnf` A.3), fixed without a choice. A `match`, `if` or `handle` block that ended at the `)` of a call, followed by another statement of the same body, was `P001`: the scanner gave the block its DEDENT only at the next shallower line, where it ended the enclosing body. Two blocks in one call whose case lists sit in one column failed for the same reason: the first block's level was still open at the second.

The scanner now closes the indent levels opened inside the innermost bracket at that bracket's matching closing token and at each of its `,`, one zero-width DEDENT for each level before the token. Every `,` a body may hold sits in a bracket of its own, which is innermost and closes nothing, with one exception: the names of a `TypeParamsHint` (`fn id<A, B>` declared in a body), since `<` is not a bracket to the scanner. The scanner recognises that `,` by the `fn name<` before it (across line ends too) and closes nothing there. The parser's owed-DEDENT path stays for error recovery only (`E005`, the skip in `expectLineEnd`), and A.3 says so. The tree-sitter scanner has no such fault: it emits its DEDENT at `,` or a closing bracket only where its grammar expects one.

Tests: `ParserSuite` has 19 cases, each a clean parse with the expected tree: a last case body that is an ascription `x is Pair of (A, B)`, a tuple, a two-argument call, a struct literal and a struct pattern of two fields, a lambda `(a, b) ->`, a handler clause `Eff.op(a, b)`, an `if`/`else` block, nested calls, two blocks in one call, the reported case, a `,` or `)` alone on a line, and the hint on one line and across two. The coordinator's own program (the reported case, two blocks in one call, an `if`/`else` block, a nested call, a nested `fn both<A, B>` in a lambda inside parentheses) prints the same six lines in both modes. Suite: 1116 tests, 1102 pass, 0 fail, 14 skipped. Grammar v0.4.21.

### Built (2026-12-14, commit `ea68527`): `sqrt`, `abs` and `pi` of a float, in `Float`

Items 18 and 19 of the list above (`spec/stdlib.md` Rule S4.9.h). `x.sqrt()`, `x.abs()` and `f64.pi` (and `f32`'s) are required members of the prelude's `cap Float`, provided by the compiler on `f32` and `f64`, with no effect. They compile to `llvm.sqrt`, `llvm.fabs` and a constant, directly, as a static, and as table entries, so a call through a bound `F is Float` gives the same in both modes. The two refusals of item 19 are stated in the rule and pinned (`FloatsSuite`): a `satisfies Float` with the five older members only is `T010` (missing `pi`, `abs`, `sqrt`); a program's own member of one of these names on a float makes the call `E067`, and a qualified call works. A program type that writes all eight runs in both modes (`modes/float_own`). The prover does not model floats; no fact was added.

A fault fixed on the way, without a choice: `f64.pi` inside a program's `Self.fn pi` (and `u64.parse` inside a `Self.fn parse`) was a false `T027`, because a call on a primitive type's name reached every body of the member's name. It now reaches the primitive's own member only (`spec/type_system.md` Rule 7.4.h note). The coordinator's own programs confirm that the real loops are still refused: `Self.fn pi -> Fx = Fx.pi`, `sqrt` and `abs` that call each other, and `pi` that calls a generic function which calls `F.pi`.

Examples 09 and 10 use the members in place of `builtin.sqrt`, `builtin.abs` and `builtin.pi`; `builtin.` remains only in example 08 (`stderrWrite`, `exit`, `stdoutWrite`, `stdinReadLine`). Verified by the coordinator: own program (direct, through a bound, in a lambda over a list, `f64.pi.sqrt()`) prints the same eight lines in both modes; `sbt check test docs/tlSite` 1121 tests, 1107 pass, 0 fail, 14 skipped; CodeScene 10 on the seven touched Scala sources.

Found and left open (a fault against `spec/type_system.md` Rule 5.7, older than this change): a member call on a value bound to a bare literal does not apply the default type, so `let z = 2.0` followed by `z.sqrt()` or `z.isNaN()` is `T001` ("member … of a numeric literal"); `let z = 2.0 is f64` works. Queued as item 51.

### Built (2026-12-15, commit `acce33f`): a member call on a literal whose type is still open

A fault against `spec/type_system.md` Rule 5.7, fixed on the coordinator's ruling (no program that compiled is refused). `let z = 2.0` leaves `z` an open numeric variable with the default `f64`, which a later use may still fix (`takesF32(z)` makes it `f32`). Member lookup on that variable offered `Numeric`'s members only, so `z.sqrt()`, `z.isNaN()` and `2.0.sqrt()` were `T001` ("member … of a numeric literal").

Ruled: the member call *bounds* the literal and does not fix it. The member is looked up in the capabilities of the default type (`f64` or `i64`); the capability that declares it becomes a bound of the variable and the call is typed through it. A later use still fixes the type, in either order of the statements, and with nothing to fix it the default applies and satisfies the bound. Rule 5.7 said as much already (a float literal is "constrainable to a floating-point sub-cap"); it now names `Float` and has the member call as its item 3. The choice not taken: to apply the default at the member call, which would make `z.sqrt()` before `takesF32(z)` an error and the same two lines in the other order valid.

One mechanism serves floats and integers (`Typer.literalMember`, `Members.declaring`), so a program's own capability on `i64` is reached too (`let n = 4; n.twice()`). A later use that gives the literal a type without the capability is `T010` at the member call ("u16 does not satisfy Twice"). `T001` now names the default type ("member sqrt of i64"). The qualified form `Float.sqrt(z)` works the same way. Limit, marked in the code and stated in the spec: a capability with type arguments is not looked up this way; its member stays `T001`.

Verified by the coordinator: own program (a program's `Twice` on `i64` and `u8` with different bodies, the literal later made `u8` runs `u8`'s body; `sqrt` before and after `takesF32`; a lambda over a list literal; a literal through a generic `id`) prints the same twelve lines in both modes; the four refusals (`T010`, `T001` at `u16` and at `i64`, `T002` for a float literal at `u8`) are reported; `sbt check test docs/tlSite` 1123 tests, 1109 pass, 0 fail, 14 skipped; CodeScene 10 on the six touched Scala sources.

### Built (2026-12-15, commit `96fd73a`): fields move out of a cell a `match` takes apart (item 16, first step)

The compiler's half of item 16 of the list above, for every function (`spec/memory_management.md` Rules PR3.2.a and PR6.1.a, v0.5.10). `FipCheck` is not changed; the check is the second step.

- *Moves.* A field read whose `dup` is followed by the end of its cell (the cell's `drop`, or the reuse token taken from it) before any use of the field and before any branch loses that `dup`; the end names the moved slots in a mask: `fx_drop_moved`, `fx_reuse_moved`, `fx_reuse_excl_moved` (`Rc.moved`). The runtime tells unique from shared by the cell's count: at 1 the moved children pass to the fields, the others are released and the cell is freed (a free, not a count operation); at any other count (a shared cell, a static, a frame cell) each moved child is duplicated and the cell released, the operations of before. The GPU runtime source has the same three functions so that its builds link; nothing was run on a GPU.
- *Statics.* A variable bound to a nullary variant or to a closure without captures gets no `dup` and no `drop`. The runtime's counters no longer count a `dup` or `drop` that reaches a static or frame cell, whose count it does not change; part of each fall in `drops` below is this change of what is counted, not of what runs.
- *Counters* (`dups`/`drops`, the same in both modes; `allocs`, `frees` and output unchanged): `bump` 1/4 to 0/1, the tree fold under `fip` 0/4 to 0/1, the chain `outer` to `pass` to `bump` 1/4 to 0/1, `once` 0/1 to 0/1, `total` 2/6 to 0/1; the one `drop` left is the printed string. In the benchmarks' pinned traffic: `bintrees` 2097150/4194313 to 0/5, `rbset` 17473116/20571104 to 4603985/7301970, `borrow_deep` 1500003/5498513 to 4/1499012. No program's output moved; the pins that moved are the traffic map of `EmitSuite` and one IR text (`fx_reuse_moved` where `map` moves the tail).

Verified by the coordinator: own program (a list, a list of strings and a tree of strings, each held twice and taken apart by both holders; a field used twice; a closure that captures a list and is called twice) prints the same twelve lines in both modes, with `allocs == frees` (63), the failing branch of the conditional reuse taken 8 times, and the runtime's checks (`FX_CHECK_EXCL`, `FX_CHECK_FRAME`, `FX_CHECK_FREE`) silent; `sbt check test docs/tlSite` 1125 tests, 1111 pass, 0 fail, 14 skipped; CodeScene 10 on `Rc.scala` and `EmitSuite.scala` (`MoveSuite.scala` has no function to score).

For the second step, noted here: `fx_drop_moved` and the two reuse forms still release the children the mask does not name, so a `head` that takes the first field and lets the cell go still drops the tail inside the runtime call. The check has to read the mask against the cell's counted fields, not only the name of the call.

### Built (2026-12-15, commits `c7eb821`, `00cbcc4`): every count operation left in a `fip fn` is `E110` (item 16, second step)

The check's half of item 16 of the list above (`spec/memory_management.md` Rule MM18.1(2), v0.5.11; Rules PR3.2.a, PR5.4.a, PR8.2).

- *The check* (`FipCheck.counts`, on the reference-counted code of each `fip fn` and of what it reaches). A `dup` of a reference: "duplicates `xs` …: it is used more than once". A `drop` of a reference, or a counted parameter the function never uses: "drops `xs` …: it is not used". The end of a cell a `match` took apart (`fx_drop_moved` and the reuse forms) is read against the counted fields of the variant taken: each field its mask does not name is "drops the field `t` of `xs` …, which it took apart without using it"; a full mask, or a variant without counted fields, is the allowed free. A static value raises nothing; a slot's operations stay with the witness half. In a reached function the message names the path ("`outer` reaches `pass`, which …"). A `fip fn` is judged as owning its arguments, whatever a caller lends.
- *A shared argument* (the sentence added to Rule MM18.1): the contract is about the function's own operations given uniquely held arguments; where an argument is shared at run time the end of a cell duplicates the fields it moves and releases the cell, and that work is the caller's sharing.
- *Refused, each pinned:* `twin`, `head`, `forget`, a case that ignores a counted field with `_`, a drop through a callee, a guard whose call consumes a field. *Passing, each pinned:* `bump`, the tree fold, the chain `outer` to `pass` to `bump`, `once`, a recursive map, a length that frees the cell, an append, a tree swap with a `String` field. The repository's `examples/` and `bench/` have no `fip fn`.
- *Two faults the coordinator's probes found in `c7eb821`, fixed in `00cbcc4` before the merge,* so that no legitimate `fip fn` is refused. (1) The verdict depended on the build: `once` passed by default and was refused under `--no-frames`. The check now judges the code as the default placement gives it, whatever the build's `frames` flag. (2) A guarded `match` in a `fip fn`, which compiled before, was refused for the compiler's own operations (the scrutinee duplicated before the guard, its fields dropped where the guard failed). The lowering now lends a variable that is live after a branch to that branch, with the fields the branch reads from it (`Rc.Walk`, `Consume.liveAfter`; about 60 lines), for every function. `bumpBig` (a guard on the head, each case reusing the cell) passes and prints the same as before.
- *Also from the first commit:* the code of a closure without captures no longer drops its environment, which is always static (an artefact the first step missed; it refused the tree fold).
- *Counters moved again with the lending* (`dups`/`drops`): `modes/match_guards` 4/44 to 0/40; `bench/runtime/rbset` 4603985/7301970 to 0/2697985. Output unchanged everywhere.

Verified by the coordinator: the refusal set and the pass set in three builds (default, `--no-specialise`, `--no-frames`), the same verdicts in each; a program aimed at the lending (a variable stored in a constructor, consumed by a reusing function, yielded, and captured by a closure inside a branch, each live after it; guards that borrow a counted field; a guard that fails before a case that reuses the cell, on a unique and on a shared list; a nested pattern) prints the same eighteen lines as on the head before in the three builds, with `allocs == frees` (227) and the runtime's checks silent; `sbt check test docs/tlSite` 1129 tests, 1115 pass, 0 fail, 14 skipped; CodeScene 10 on the seven touched Scala sources (`MoveSuite.scala` has no function to score). Observed and not yet explained: in that program `dups` fell from 119 to 113 while the `drops` counter rose from 286 to 331, with allocations, frees and reuses unchanged.

Left open, both older than this step and both in the heap half of the check: `fip fn rev(xs, acc) = match xs: L.C(h, t) => rev(t, L.C(h, acc)) …` is refused as a heap allocation, because the memory analysis classes the reused cell passed to the tail call as Heap; and two build flags (`--no-step-copies`, `--max-step-inline-size=1`) refuse the tree fold ("calls a closure the compiler cannot see"). Residual in the messages: a program's variable named `t`, `s`, `f`, `r` or `y` is not named; a reached function is reported once for each of its clones; the field check is skipped for a cell whose type is not recorded (derived helpers).

### Built (2026-12-15, commit `4fcdb9f`): the heap half of the `fip` check; one verdict under every build flag

The two points left open by the record above, and the number it could not explain (`spec/memory_management.md` §18.1, v0.5.12). Faults against the rule, fixed without a choice.

- *A reuse is not an allocation.* `fip fn rev(xs, acc) = match xs: L.C(h, t) => rev(t, L.C(h, acc)) …` was refused under Rule MM18.1(1), because the memory analysis classes the reused cell passed to the tail call as Heap and the check reported every Heap site. An *unconditional* reuse (`fx_reuse_excl`) always fills the old cell and is no longer a violation; a `fip fn` body is built with the full exclusive mask, so its reuse is unconditional in every mode, and a caller that holds a shared value calls the shared entry, which copies first (Rule MM18.3). A *tested* reuse stays reported where it is Heap: it allocates when its cell is shared, and the test is itself forbidden by item 2 (a reviewer showed one with no `dup` behind it). `rev` and a tree `insert` pass and run; a `rev` that builds two cells for each step is still refused under MM18.1(1); `fip(strict)` is unchanged.
- *The verdict does not depend on a build flag, for both halves.* `--no-step-copies` and `--max-step-inline-size=1` refused the tree fold. Where a program has a `fip fn` and the build's mode differs from the default in a way that changes the analysis, the program is analysed a second time in the default mode and both halves judge that; the build emits from its own analysis. The default build analyses once. A table of ten probe programs under ten settings (no flag, `--no-specialise`, `--budget 1000`, `--no-ownership-clones`, `--no-frames`, `--no-fusion`, `--no-scalar`, `--no-step-copies`, `--max-step-inline-size=1`, `--stats`) gives the same verdicts in every column.
- *The `drops` counter that rose was a regression of the lending in `00cbcc4`, found by the coordinator's question and fixed here.* "An argument whose owner is live after the call is kept" made `cat` borrow its parameter for the whole program because one caller passed a field and then the whole list; every other caller then paid a `dup` of each head and a plain release of the list, where the first step had moved the fields and freed the cell. Now a field argument makes the callee borrow only where the reference-counting pass lends that field (a borrowed parameter's part, or, inside a branch, what lives after the branch and the fields read there). The coordinator's program: `dups`/`drops` 119/286 before the lending, 113/331 with the regression, 74/241 now; `cat` keeps `fx_drop_moved` and has no `fx_dup` (`MoveSuite`).

Verified by the coordinator: own program (`rev` on a unique and on a shared list, a guarded tree `insert`, the tree fold) prints the same four lines under five builds (default, `--no-specialise`, `--no-frames`, `--no-step-copies`, `--max-step-inline-size=1`) with 0 `dups` in the default build, `allocs == frees`, and the runtime's checks silent (the shared list is intact after `rev`); the two-cell `rev` is refused; the four refusals of the record above stand; the lending program prints the same eighteen lines as before with the counters above; `sbt check test docs/tlSite` 1132 tests, 1118 pass, 0 fail, 14 skipped; CodeScene 10 on the four touched Scala sources that have functions.

### Built (2026-12-15, commit `5caa42b`): round 7 of the runtime baseline, and two regressions it found

The owner asked for a new baseline before the branch is pushed, and, when the first run showed regressions, for their cause first. The run at `63357d7` against round 6 (`603377a`, 239 commits before) had `inversions` at +113% instructions, `generic_sum` at +26% (+46% with `--no-specialise`) and `pairs` at +15%. A bisection for `inversions` and one for `generic_sum` gave two commits; neither fault changed a result or a counter, so no test had seen it.

- `96fd73a` (item 16, first step: fields moved out of a cell taken apart). The runtime's path for a cell that turns out shared read the reference map, looped and ended in the general `fx_drop`. Corrected in the runtime alone: the moved slots are duplicated by the mask, the count is decremented without a test for zero, and the unique path of `fx_drop_moved` is out of line. Rule PR6.1.a already said a shared cell costs "the same two operations as before"; the spec does not change.
- `fbd2e1d` (the checked members of `Numeric`). The `handle` inside the prelude's `arithmeticOrNone`, lowered for the table of `Numeric`, put the whole program under the checked-abort regime of `Aborts`, also where no reached code installs a handler. The regime now needs a `Catch` in code that `main` reaches (`Backend.handles`); `ArithmeticRunSuite` pins it, and the assertion fails at `63357d7`.

Checked before the commit: a reviewer (Opus 5.5) read the diff for the three questions that matter (can the mask name a slot `fx_dup` must not see; is the shared release the same as `fx_drop` for every count; can code run under a handler that `handles` does not see) and found each sound, and four comments and plan row 22 stale, which the commit corrects. My own probe of a handled and an unhandled overflow gives the same output and exit status in both modes; nine benchmark programs give the same counters under the checked runtime before and after; `sbt check test docs/tlSite`: 1132 tests, 1118 pass, 0 fail, 14 skipped; CodeScene 10 on the four Scala files touched.

The baseline is `docs/baselines/runtime-2026-12-15-round7.md`, taken at `5caa42b`. Against round 6, instructions in default mode: `rbset` −36%, `scratch_tree` −26%, `points` −25%, `shared_map`, `bintrees` and `tree_twice` −24%, `pairs` −20%, `strings` −2%, ten programs unchanged, and `inversions` +9% (`generic_sum` +10% with `--no-specialise`): a walk of a shared list pays a test of the cell's count at each step, the test that frees a uniquely held cell without a count operation. Not built: that test inline in the generated code, or a proof that a borrowed list stays shared for the whole walk. `bench/runtime/props.lock`, stale since the prover's last version change, is regenerated by the run and committed with the baseline.

### Built (2026-12-16, commits `1bc301c`, `367cc74`): two cuts of the review round (point 7); `Invariants.Reading` stays

- *One evaluator of prover terms and formulas* (item 58, `1bc301c`). `Obligation.evalTerm` and `evalFormula` run `Witness.Eval` without definitions or data shapes; there a call, a data value and a variant test stay undefined, so `refutedBy` answers as before. The agent compared the connectives, `Ite`, `Cmp`, `BoolVar`, division and modulo by zero and fuel one by one; a test pins the undefined cases. Both `props.lock` files are unchanged byte for byte. Net 23 lines less.
- *The decimal code of the two runtimes, once* (item 59, `367cc74`). `runtime/fixed_rt_decimal.h` holds what `fixed_rt.c` and `fixed_rt_gpu.cpp` each had, with six hooks for what differs (allocation, the device's lack of libc); a build writes it beside the runtime, so the ship directory still rebuilds the runtime by hand. Net 121 lines less. My probes: `decimal_parse`, `decimal_laws` and `records` print the same before and after, with 12,668,159 / 12,668,135, 2,581,551,739 / 2,581,376,359 and 18,119,399 / 18,119,401 instructions; the checked runtime rebuilt by hand with the four defines and `-Wall` runs `decimal_laws` with allocations equal to frees. **Not run by anyone:** the device runtime on a device (the GPU was not used: `GpuSuite` with the stand-in tools, 4 tests run and 8 skipped as before, and the same 60 exported definitions with the same signatures) and the wasm32 build (no WASI SDK here; the header compiles for `wasm32-wasip1` in a stub).
- *`Invariants.Reading`* (item 60, a reading with no change; the owner agreed). It is not a third copy of `PropBody`: it reads the invariant of the value being built (`spec/properties.md` Rule P3.2.a, each field the call's argument), untyped, while bodies are typed and before the data props are; `PropBody` reads any prop over typed trees after typing. Its fragment decides which sites are `E111`. Replacing it needs a change of the typer's order and a substitution with a simplifier, for no net lines, and would change lock keys. Kept; the one helper both share (`choice`) is item 61.

Checked before each merge: my own gate, `sbt check test docs/tlSite`, 1135 tests, 1121 pass, 0 fail, 14 skipped, after each of the two; CodeScene 10 on `Obligation`, `Witness`, `ProverSuite`, `Backend`, `Gpu`, `GpuSuite`.

### Built (2026-12-16, commits `4f72c09`, `db84224`): every `fip fn` is checked, reached or not, and nested ones; a nested function calls itself directly (point 1 of the review round)

- *Unreached and nested `fip fn`s* (item 53, `4f72c09`; Rule MM18.1.a). An unreached `fip fn` that is not generic is lowered as an extra root of the analysis that judges the contract, and of that one only: the program built is unchanged (the agent compared the IR of 151 programs byte for byte; mine: an unreached correct `revOnto` gives the IR of the program without it). A wrong one is `E110` with the messages of a reached one. `W114` ("is `fip` and was not checked: ...") where the check cannot be made: a generic one with no instance; an unreached one that lowering refuses for a reason that is not the contract ("1a: A": the float literal pattern of `B005`, which is still `B005` once the function is called); a nested one in a function nothing calls or lowered only at its type parameters. A nested `fip fn`, whose `fip` was dropped before, is checked under its source name ("1b: A"); a capture reads as one, and a closure released with what it captures is a count operation. `fip` on a member of a `satisfies` block or a capability cannot be written (`P016`, `P014`); §18.5 now says not built.
- *A nested function's call to itself* (item 53c, `db84224`; "1c: A"). Checked as a closure call, the owner's `reverse` with a nested `fip fn go` was refused for a heap allocation "passed to a closure the compiler cannot see", where the same `go` at top level passes. Now a call of a nested function by its own name is a direct call of a copy of its code, for every nested function that is not generic; a tail self-call is a jump. Of 170 repository programs only `modes/nested_recursive` changes its IR: same output, fewer `dup`s and `drop`s. The agent's reviewer found that the old compiler printed nothing for a nested recursion a million deep; the new one answers.
- My probes: the unreached `twin` and `forget` refused with one list of messages under default, `--no-specialise` and `--no-frames`; `go` accepted and printing `321` in three builds, and refused when it builds a second cell a step; nested recursion that captures a list, in and out of tail position, used as a value and by name, a loop of 3,000,000 steps: the same seven lines in four builds, allocations equal to frees, the checked runtime silent. Gates: mine on each commit in a worktree (1139 and 1142 tests) and on the branch with both merged, `sbt check test docs/tlSite`: 1143 tests, 1129 pass, 0 fail, 14 skipped. CodeScene 10 on every Scala file touched; `Lower.scala` is 704 lines (the lowering of nested functions moved to `Nested.scala`).
- **Left as they were, reported by the agent, to ask the owner:** a `fip fn` that calls a nested recursive function that is not itself `fip` is refused for a heap allocation, with a message that names `lambda.N@direct`; a `fip fn` that reaches a nested function which calls it back is refused for a closure built on every call.

### Found on the way (2026-12-16): the `fip` verdict depends on code the function does not reach; two misses of the check

- *Point 6 cannot be built as decided, and why* (item 53b, stopped by its condition). Whether a function borrows a parameter is decided by every caller in the program, so a `fip fn`'s verdict changes with callers it never mentions: with `fip fn g(xs) = sz(xs)`, a reached `fn h(l) = sz(l) + sz(l)` makes `g` `E110`, and since item 53 so does an unreached `h` declared `fip`. An agent then probed four more ways: a caller that uses the `fip fn` itself twice on one value; three calls of a generic function at another type (the clone the `fip` path needs falls out of the budget); a `handle` of `Overflow` anywhere; any abortive effect thrown and caught anywhere. **Decided by the owner ("compositional fip: A"):** the verdict is to be a property of the function and what it reaches, and the program is to run the code that was judged (item 62; its design report is in, its questions are with the owner). Items 53 and 53c are merged with the behaviour of before.
- *A product capability's cell* (found by a reviewer of item 57): `fip fn firstOf(a: L, b: L) -> L = Two.two(a, b).a()` is accepted and releases `b`; the field check did not read that cell as one with fields. Ruled by me under "E17. A" and point 5: `E110`, as for its `data` twin (item 57b).
- *A destination cell whose frame placement is refused* (found by the agent of item 62): `fip fn g(x) = sumP(swap(mk(x)))` is accepted and allocates `mk`'s cell on the heap at every call (counters: 2 allocations, 0 frame cells); the heap half read the classes of before frame placement. Ruled by me under Rule MM18.1(1): the heap half judges the placed code (item 63). If a program the specs or the site present as `fip` becomes `E110` by it, it comes to the owner first.

### Built (2026-12-16, commits `4d9c25b`, `bb26e62`): the `fip` field check fails closed and reads a product capability's cell (point 5)

- *A cell with no recorded type* (item 57, `4d9c25b`; "point 5: A"). `countedFields` answers either the cell's counted fields or why it cannot: "no type recorded" and "no variant known" stop the build as an internal error that names the function and the variable, not as `E110`; a string, an immediate and a scalar have no fields. The closure a nested `fip fn`'s code receives is read by its counted captures. No program reaches the error today; a hand-built function pins it.
- *A product capability's cell* (item 57b, `bb26e62`; my ruling under "E17. A"). `fip fn firstOf(a: L, b: L) -> L = Two.two(a, b).a()` was accepted and released `b`; it is `E110` "`firstOf` drops the field `b` of the constructor `Two.two`, which it took apart without using it", as its `data` twin was. A field typed by a capability a data type satisfies is read through its representation (found by the agent's reviewer). The field check answers by kind: a data cell, a product capability's value, a sum capability's value (its data type), a closure; anything else stops the build.
- My probes: `firstOf` refused with one message under default, `--no-specialise` and `--no-frames`; `fip fn sw(p: Two) -> Two = Two.two(p.b(), p.a())` accepted and running in two modes. No `fip fn` of the repository changes verdict (the agent compared 170 programs). Gate on the branch with both merged: 1145 tests, 1131 pass, 0 fail, 14 skipped; CodeScene 10 on `Backend`, `FipCheck`, `Immediates`, `FipSuite`.
- **Still open from it, given to item 63:** the allocation in `firstOf` is not reported by the heap half. Its cell is classed as written into the caller's destination because a field read out of it is returned; it is a fresh cell freed in the same call.

### Built (2026-12-16, commit `d0b2e13`): `isDefined`, `orElse` and `not` in the prelude; `!` through `not` (point 2)

- The prelude's `Optional` has `isDefined` and `orElse`, and `Boolean` has `not`, with the spec's default bodies ("point 2: B"). The backend builds a default body only for a program's own satisfaction, so the prelude's own types write the same bodies (as the checked members of `Numeric` do); `bool`'s `not` is the machine negation. `Self.no` in a default body builds the variant the capability's constructor maps to (it was `B005`).
- `!a`: on `bool`, the machine operation, with the IR of before (pinned); on a value whose type satisfies `Boolean`, `a.not`, of `a`'s type, through the type's own body or the default; in generic code over `B is Boolean`, through the table. Before, `!Sw.Off` was `T002`. `spec/type_system.md` Rule 4.3.g already said so.
- Accepted with the decision: a program's own capability member named `isDefined`, `orElse` or `not` on a type that also satisfies `Optional` or `Boolean` clashes at the call (`E067`); `!` names `Boolean.not` and does not. **Ruled by me under Rule 6.2.c, which already says it between two program capabilities (probed):** a capability that extends `Boolean` or `Optional` and gives one of the three its own default is `E068` at a satisfaction that writes none; the remedy is the rule's (write the body, or prove or assume the two equivalent). The spec sentence for it follows in the agent's next commit.
- My probe, the same eleven lines in both modes with allocations equal to frees: `find(...).isDefined()` found and not, `orElse` falling through, `true.not()`, `!false`, a program's `Sw` by the default (by name and by `!`), a program's `Lamp` with its own `not`, and `fn flip(b: B is Boolean) -> B = !b` at `Sw` and at `bool`. `generic_sum` and `fail_chain` run 47,848,361 and 23,804,226 instructions, as in round 7. Gate on the branch: 1150 tests, 1136 pass, 0 fail, 14 skipped; CodeScene 10 on the six Scala files touched (`Typer.scala` at 804 lines, one less than before: the negation is in `typer/Negation.scala`).
- `examples/golden/01_basics.memory.json` changes in numbering only (in the commit: the new members renumber the prelude's symbols). The keys of `bench/runtime/props.lock` have changed since round 7, with the same verdicts and step counts line for line; it is regenerated in the commit of this record by building every program it lists. (I wrote here that `examples/props.lock` does not change. That was wrong: my command did not compile the examples. See the record of the keyword list below.)

### Built (2026-12-16, commits `ab47677`, `a66a089`, `89224c8`): `E091` and `E093` with the cases to paste; one keyword list (points 3 and 4)

- *The specs' numbers for two errors* (item 55, `ab47677`; "point 3: A"). A `match` that is not exhaustive is `E091` (it was `T020`) and a handler that misses an operation is `E093` (it was `T018`); the `T` codes are retired and the sentence of `spec/reports.md` about differing numbers is gone, no such pair being left. Classes, and so exit statuses, are unchanged. Both carry the hint Rule M6.4.c requires: for `E091` one case for each constructor no case names, fields as `_`, or the one counterexample where the gap is below the top of the pattern; for `E093` one clause head for each missing operation, with the parameters named as declared. `CoverageSuite` pastes each hint back and compiles. My probes: both messages with their hints, exit 9 and 8.
  **Open with the owner:** the body of a suggested case. The agent wrote `unreachable`, because I had asked that a pasted hint parse; the spec had `...`. `unreachable` is a claim that the case cannot happen, which for a missing case is usually false; pasted, it type-checks, and `fixed ship` stops today at `B005` (the backend does not build `unreachable` yet). I recommend the spec's `...`. **Decided ("55-1: A") and built by me:** the body is `...`. `...` is scanned as one token that no production accepts, so each pasted line is one `error[P007]: expected an expression: write the body in place of `...``; scanned as three dots it gave eight errors for one line, the last dot being read as a line continuation. `CoverageSuite` pastes each hint with a body written and compiles, and pastes one as given and expects that error. Gate: 1174 tests, 1160 pass, 0 fail, 14 skipped; CodeScene 10 on the six Scala files.
- *One keyword list* (item 56, `a66a089`; "point 4: A"). The grammar's `KEYWORDS` (v0.4.22) lists `Part` and `self`, which the scanner always reserved, with the productions that were missing for them; the scanner reserves `using`. As a name it is refused like any reserved word; in each of its three places (a top-level declaration, after a call, after a type) it is `P099`, "`using` ... is not yet implemented". `P099` is the parser's code for what is not built (`mod`, `pub`), class 4; I had asked for a code of class 99 and accepted this one for the parser's consistency. `KeywordSuite` compares the scanner's set with the list parsed out of the grammar file. The editors' grammars and the site's follow.
- *A sub-capability's default* (`89224c8`): the sentence of `spec/stdlib.md` §4.1 and §4.5 for the ruling under Rule 6.2.c, and a test of the message.
- Gates on the branch after each: 1154 and 1157 tests, 0 fail, 14 skipped; CodeScene 10 on the Scala files touched (`project/FixedSyntax.scala` has no function and no score).
- **Two statements of mine corrected.** I reported that all eleven examples pass the checker and that `examples/props.lock` does not change; the command I had used printed its usage text and compiled nothing. Run properly: examples 07, 08 and 11 still have type errors (12, 12 and 29), as the open list says; and the tracked `examples/props.lock` was stale, 89 of its 108 lines carrying the prover version `+5` where the prover is at `+16`. It is regenerated in the commit of this record by checking every example: verdicts and step counts are the same line for line; keys and the version column change.

### Fixed (2026-12-16): a compiler fault that item 57 let through

Item 57 made a cell without a recorded type stop the build (point 5). I had measured that this never happens, over the six suites that hold a `fip fn`; none of them has a `fip fn` with a nested function that is not itself `fip`. For such a program (`fip fn g(xs) = go(xs)` with a nested recursive `fn go`), the compiler stopped with a stack trace, "internal: fip check: no type recorded for the cell `ys.6` that `lambda.7` ends", from the moment item 57 was merged and pushed. Found by a probe of the agent of item 62. The types of a nested function's parameters were recorded only for a nested `fip fn`; they are recorded for every nested function now, in the table only the check reads (four lines of `Nested.scala`, and a test). The program builds, prints its result, and frees what it allocates. Gate: 1159 tests, 1145 pass, 0 fail, 14 skipped; CodeScene 10 on both files.

**What the fix exposes, and does not fix:** that program is accepted by the default build and `E110` under `--no-specialise` ("reuses only after a count test"). The analysis that judges under a flag types the nested parameters in another table, which gives the nested function a reuse with a test that the default build's code does not have. So "one verdict under every flag" does not hold for a `fip fn` with a nested helper that is not `fip`. Given to item 62, whose third step is to judge the code that is emitted.

### Built (2026-12-16, commit `1d16a8b`): no count operation in a `match`'s impossible arms (a false `E110`)

- Found by a reviewer, reduced by the agent: `fip fn inside(b: Bx) -> L = match b: Bx.Bx(Parsed.Ok(_), l) => l; Bx.Bx(Parsed.Err(_), l) => l` was `E110` "drops the field `l` of `b`", and passed with the inner `match` written out. The lowering tests a nested pattern and then switches on the inner tag again to bind; the arm of that second switch which the test has excluded, and the fall-through after the last case of an exhaustive `match`, each held a release of `b`, and the check counted them. Ruled by me: a false refusal is a plain fault.
- Built (item 64): those arms are marked as never reached (no new Core form: a `Switch` without cases already meant that), `Rc` places nothing in them, and the emitter writes a call of the runtime's new `fx_unreachable` and LLVM `unreachable`; a checked build stops there with an internal error if one is ever entered. Only arms the lowering itself proved dead qualify; a guarded case's fall-through is live.
- Proofs. The agent's: of 170 programs the IR of six test programs changes, with the same output and counters and equal or slightly fewer instructions; the examples and every benchmark are byte for byte unchanged; its reviewer wrote 22 programs against a checked runtime and reached no marked arm. Mine: nested patterns with a guard print the same six lines in default, `--no-specialise` and `--no-scalar`, with allocations equal to frees and the checked runtime silent over 21 marked sites; `rbset` and `bintrees` run 553,794,702 and 153,340,109 instructions, as in round 7. Gate on the branch: 1161 tests, 1147 pass, 0 fail, 14 skipped; CodeScene 10 on the six Scala files (`EmitLLVM.scala` is 916 lines, 2 more; it was over the soft limit already).
- **Still refused, and wrongly** (my probe; item 66, being built): `match b: Bx.Bx(Inner.A(x), l) => L.C(x, l); Bx.Bx(Inner.B(y), l) => L.C(y, l)` over a counted inner cell. The source uses every value once; the lowering duplicates the inner cell to test it. The remedy is to compile nested patterns to a decision tree that binds while it tests; the agent's design is approved with conditions on the forms covered, the order of guards, code size, and the arms marked dead.

### Built (2026-12-16, commit `3dcc6e8`): a nested pattern binds while it tests (a false `E110`; item 66)

- The fault, from my probe of item 64: `match b: Bx.Bx(Inner.A(x), l) => L.C(x, l); Bx.Bx(Inner.B(y), l) => L.C(y, l)` over a counted `Inner` cell uses every value once and was `E110` three times; the lowering duplicated the inner cell to test its variant and switched on it again to bind. Ruled by me, as for the guard lowering of item 16: the lowering is corrected, the check is not weakened.
- Built: a `match` is compiled to a decision tree (a clause matrix, after Maranget). Each cell is taken apart once on a path, each nested variant decided by one switch, a field bound where its test succeeds; a guard reads under borrowing, so a guard that fails leaves every cell whole; the alternatives of a guarded or-pattern run the guard at most once. Fields move at every level (Rule PR6.1.a).
- Two choices of implementation, mine. *Size:* without sharing a tree can emit a body once for each path; the agent's reviewer built a `match` over 18 `bool`s that gave 114 MB of IR and took 131 s and 13.7 GB. A `match` whose tree would have more than 64 leaves (counted from the patterns before anything is built; the largest in the repository has 14) is lowered row by row, by the lowering of before, kept in `RowByRow.scala`; that program then compiles in 1.76 s to the IR of before. Lifting a shared body into a function was rejected: a self call in tail position would stop being a jump, and a body that uses `resume` cannot be lifted. A `fip fn` with a `match` past the budget is counted as lowered row by row; the spec says so. *Names:* the variables keep their names (naming them after the fields changed the order of drops in 106 programs and cost `rbset` 0.38%), and the message takes the field's name from the variable's description.
- Proofs. The agent's: of 170 programs the IR of eight test programs changes, with the same output and counters in both modes and less IR (`nested_variants` 2133 lines to 912, its 49 arms marked unreachable to none); examples and benchmarks are byte for byte unchanged; a test runs five programs through both lowerings under the checked runtime; its reviewers found, and the agent fixed, a nested pattern of a foreign type that crashed at run time (it is `B005` again), the size, and a leaf count that missed variants no pattern names. Mine: the program above passes in default, `--no-specialise` and `--no-frames` with allocations equal to frees and no `dup`; two guards that print and an or-pattern run in case order with one output in two modes; a real violation is still `E110`; all 19 benchmark programs run within 0.11% of round 7's instructions (`rbset` 553,793,953). Gate on the branch: 1165 tests, 1151 pass, 0 fail, 14 skipped; CodeScene 10 on the six Scala files.
- **Known and sent back:** the new message for a field left unused inside a nested pattern is reported at `1:1`; the variables the tree loads have a description and no position. A follow-up commit gives them one.
- Not bounded: inside the budget one body can still be emitted up to 64 times; no program measured comes near.

### Built (2026-12-16, commits `d808774` to `58df43e`): three steps of the compositional `fip` verdict, and two holes of the heap half closed

- *A `fip fn` owns its parameters in the code built* (`d808774`; "62-2: A"). Before, the check judged a `fip fn` as owning and the build could let it borrow, so a caller that used it twice on one value made it `E110`. Now `Consume` gives a `fip fn` no borrowed parameter, the check reads the code that is built, and a caller that keeps the value duplicates it. **Its cost I told the owner wrong and corrected:** not one `dup` for each argument lent, but one for each cell the owning walk then meets while the value is shared (measured: 1004 for a list of 1000 in `g(l) + g(l)`). The owner is asked again, with a third option the agent checked as sound: a borrowing copy of a `fip fn` that only reads a parameter, for the callers that keep the argument. Answered: the caller's `dup` becomes a refusal (item 70, under the compositional section).
- *The clones a `fip fn`'s reach requests are mandatory* (`d3b558e`). Three calls of a generic function at another type in `main` no longer push the clone the `fip` path needs out of the budget.
- *Nothing is counted on the way out of an abort* (`fcc3bee`; "62-3: A"). A `handle` of `Overflow`, or an abortive effect thrown and caught, anywhere in the program no longer makes a correct `fip fn` `E110`; the misleading "it is not used" there is gone. Rule MM18.1 reads "on every path that returns".
- *The heap half judges the placed code* (`819b2da`; item 63, my ruling under Rule MM18.1(1)). Refused now: a destination cell whose call does not go to the frame version (`g(x) = sumP(swap(mk(x)))`: 2 allocations a call before), through one or two levels of calls; and a cell classed as the caller's destination only because a field read out of it is returned. A `fip fn` whose result is a cell it builds still passes: the cell is its caller's destination, and a `fip fn` that calls it stays `fip` only if it keeps the result on its own frame.
- *What the runtime builds and drops counts* (`58df43e`; item 68, my ruling). `fip fn g(x: u64) -> bool = x.show() == "3"` was accepted with an allocation and a drop inside the runtime. A table classifies every runtime function (builds a heap value, drops its operands, both, neither); one not listed counts as both; a test compares the table with the runtime's exports. **Consequence for strings, narrower than I had told the owner:** a `fip fn` may pass a counted string on, store it or move it into a cell; it may not compare it, print it, parse it or concatenate it, because the runtime's string functions release their operands. On a literal all of these pass. Runtime string functions that borrow would lift this; not queued.
- Proofs. The agent's: the IR of all 166 compiling programs of the repository byte for byte unchanged after each step; 31 probes under 9 build flags with one verdict in each row; no program that the specs, the site or `fip_moves` present as `fip` refused; reviewers found no wrong verdict in these commits (and found item 68's fault, a later false refusal on static strings, and the two faults recorded below). Mine: 22 of its probes in three build modes, one verdict in each row and allocations equal to frees on every pass; the IR of all 19 benchmark programs identical to before. Gate on the branch: 1172 tests, 1158 pass, 0 fail, 14 skipped, on the second run: the first had one failure in `TextSuite` (the captured output of a child process came back empty with exit 0), which passed three times alone; I read it as a flaky capture under load, and it is the first in about 25 gates of this round. CodeScene 10 on the ten Scala files.
- A fault of my own merge, caught by the agent: my copy of an earlier version of these commits carried a generated file, `compiler/src/test/fixed/modes/props.lock`. It was never pushed; the commits taken are the agent's clean series.
- **Still open in item 62:** `union`, `nest`, `reached` and `flip2` are refused until the region copies are built; a `fip fn` with a nested helper that is not `fip` is refused in every build but for two different reasons by flag, with messages that name `lambda.N` (the analysis that judges under a flag is not the default build's; and a nested function that is not `fip` is lowered with untyped parameters, so it never rebuilds in the cell it takes apart, `fip` or not); a `fip fn` that contains a `handle` is refused for a drop of a value that is null after an abort (item 67).

### Built (2026-12-16, commit `dc18e92`): no drop of an aborted `handle` subject (a false `E110`; item 67)

- Found by a reviewer of the abort-path step: a `fip fn` that contains a `handle` was `E110` "drops `subject`: it is not used". In the branches that run after an abort, the code dropped the result of the handled call, which is null there. Ruled by me: a false refusal is a plain fault.
- Built in the reference-count pass, not in the check: after a `Catch`, no drop of the subject is placed in the branch of a clause that caught the abort, in the way out of an abort no clause caught, or in the dead `else` around the dispatch. The clone weights still count as before, so that no clone choice moves. The subject and the payload take the names of the clause's binders in messages.
- The agent's reviewer found two real faults in its first version, both from giving those variables a type the analysis reads: a constructor could reuse the null cell of an aborted subject (a program without `fip` crashed), and a `fip(strict)` clause that allocates was accepted. Fixed before the commit; the second is pinned by a test.
- Proofs. The agent's: of 166 programs 34 change, all with a `handle`; 19 only lose drops, 15 only take source names; output and every counter identical for all 34. Mine: `handle pick(xs): Fail.fail(p) => p; return(v) => v` in a `fip fn` passes in default, `--no-specialise` and `--no-frames` with the right output and allocations equal to frees; a clause that discards its payload is `E110` naming `p`; of the 19 benchmark programs 16 keep their IR and the three with a `handle` run 23,804,235 (as before), 60,206,801 (5 fewer) and 47,848,356 (3 more) instructions. Gate on the branch: 1173 tests, 1159 pass, 0 fail, 14 skipped; CodeScene 10 on the four Scala files.
- **The machine, my fault.** That gate's first run failed with two timeouts and took 28 minutes: to prove a fix for flaky tests (item 69) I had asked an agent for a run "under load" without a bound, and it started one busy loop for each of the 32 cores; the load average reached 42 on a machine other work shares. I stopped it. The rule now: at most four loops at the lowest priority, ended with the gate that uses them.
- Flaky tests of this round, the reason for item 69: `TextSuite` once (a child's captured output empty), `EmitSuite` once in an agent's gate (`clang` crashing while it read the test directory's copy of the runtime source, at a different line each time). Suspected: parallel tests rewrite one runtime file in a shared directory; two `fixed ship` runs into one directory have the same hazard.

### Built (2026-12-16, commit `5e50fd2`): no torn runtime file, no lost test output (the two flaky gates; item 69)

- Two gates of this round failed once each and passed on rerun: `EmitSuite` with a `clang` crash while reading `target/emit-tests/fixed_rt.c`, and `TextSuite` with exit 0 and an empty output.
- First cause, reproduced by the agent: `Backend.writeRuntime` truncated and rewrote the runtime source on every build, and a `clang` that reads a file while it shrinks dies with a bus error. Inside one test JVM this happens when the test framework gives up on a test after its time limit and starts the next while the first still builds; in the product, when two `fixed ship` runs write into one directory. Now a file whose bytes are already right is left alone, and another is written beside it and renamed into place in one step.
- Second cause, reasoned from an earlier log and not reproduced: the tests ran programs through `scala.sys.process` pipes, whose copying threads can be interrupted under load before they connect, and the stream is then lost without an error. The tests now run commands through `java.lang.ProcessBuilder` with the three streams in files beside the executable (`Native.exec`). `WasmSuite` and `GpuSuite` use it too and are compiled, not run, here. `MatchTreeSuite`'s test of five programs is one test for each program, so each stays inside the time limit.
- Proofs. The agent's: with a rewrite loop beside `clang`, the old write crashed it and the new one did not in 40 runs; three full gates under heavy load, all clean. Mine: four `fixed ship` runs at once into one directory leave the runtime file the same file (same inode) with mode 644 and no temporary beside it, and all four binaries run; a runtime file changed by hand is replaced by a new one and the binary runs. Gate on the branch: 1178 tests, 1164 pass, 0 fail, 14 skipped; CodeScene 10 on the four Scala files I checked.
- **The load again:** the agent's three proof gates ran with 32 busy loops, from about 10:05 to 11:30. My limit of four had been sent before that and reached the agent only when its turn ended. No agent runs a load generator from here on without my word in its brief.

### Built (2026-12-16, commit `10bda49`): no caller duplicates a value for a `fip fn` (the owner's revision of 62-2; item 70, first part)

- Built without the region copies, as `FipCalls.scala`: over the reference-counted code of the whole program, a `dup` belongs to the next use that consumes the value, and where that use is an argument a `fip fn` owns, the program is `E110` at the call. A field read, a `match` and a borrowed argument do not consume; a branch that returns a duplicated value makes the variable it is bound to a duplicated one. The closure of a nested `fip fn` is left to the check of that function, which refuses it already.
- Newly refused in the repository: nothing. The agent compared the IR of all 166 compiling programs: byte for byte unchanged. Three tests of `FipSuite` now expect the refusal (`g(l) + g(l)`; a caller that reads a field and passes the cell; a `main` that keeps the argument of a nested `fip fn`).
- The agent's reviewer found two shapes that still passed with a `dup` (a borrowed read between the `dup` and the call; a `dup` inside a branch whose value leaves at the join); both are refused now. It found no false refusal.
- My probes, each in the default build, `--no-specialise` and `--no-frames`, one verdict in each row: `g(l) + g(l)` on a heap list is refused at the call; `g(l)` once passes with no `dup` in the counters; `fn h(l) = g(l)` with `h(l) + h(l)` is refused at `h`'s call of `g`; a `fip fn` that calls `g` twice on its parameter gets both messages. Gate on the branch: 1178 tests, 1164 pass, 0 fail, 14 skipped; CodeScene 10 on the five Scala files.
- **Two faults of the message, sent back:** in `h` above it reads "`h` still holds `l` after it gives it to `g`", and `h` uses `l` once: the cause is the caller of `h` that keeps the value, which makes `h` borrow it, and the message must say so; and in `main` the variable's name is missing ("`main` still holds a value of type `L`, after it gives it"). **Fixed (`36a4f20`):** where the argument is a parameter the caller borrows, or read out of one, the message reads "`h` only borrows `l`, a value of type `L` (a caller of `h` keeps it), so it cannot give it to `g`, which owns it"; no caller is named, since naming the one that keeps the value needs the liveness at each call. The name was lost because `let l = inc(...)` binds `l` to the variable of the call's result, whose own name is compiler-made; lowering now records the first source name given to such a variable, read by this message only. Gate: 1178 tests, 1164 pass, 0 fail, 14 skipped; the IR of three benchmark programs identical (mine) and of all 166 programs (the agent's); CodeScene 10 on the four Scala files.
- **What the refusal does not see** (the limit put to the owner, now with cases). Sharing made before the call and not at it: `let p = P.P(l, 1); let r = g(l)` with `p` used afterwards passes, the `dup` being the constructor's, and `g` then walks a shared list; one list stored twice in a cell and both fields moved in; a value a closure captured; a field of a cell that was already shared. Seen, through the inference of today: a function that passes its parameter on to a `fip fn` while its own caller keeps the value. A rule for the first case exists and is not built (the agent's, in three lines): a `dup` consumed by a constructor, a closure or a call whose parameter escapes into its result, with that result still live at a later call that gives the value to a `fip fn`, refuses the call; it would refuse falsely where a function returns something unrelated and its parameter merely escapes.
- **Still refused until the region copies:** `let a = sz(l); a + g(l)` in `main` makes `sz` borrow everywhere, so `g`, whose body is `sz(xs)`, drops `xs` and is `E110` for it. This is the first of the five ways of the compositional section (`union`), not a fault of this step.
- **Found and put to the owner (question 70-1):** a `fip fn` that reuses its argument, called on a value the caller keeps, goes to its shared entry, which copies the value (Rule MM18.3 as decided earlier): n allocations and n releases for a list of n cells, with no warning (`W110` is not built). One program of the repository uses it (`modes/fip_moves`, three calls from `main`) and two tests. A program cannot write that copy itself: `.clone()` returns its argument and the call still goes to the shared entry; only a second function that is not `fip` would do. Refusing such calls would remove about 75 lines. **Decided ("70-1: B refuse"; item 71, built as `729ef7c`, below):** a call that would go to the shared entry of a `fip fn` is `E110` at the call, for every caller, and the shared entry is removed; one rule then covers every call of a `fip fn`: the caller gives the value up. A caller that needs both values copies with a function of its own that is not `fip`; `modes/fip_moves` is changed to do so.

### Built (2026-12-16, commit `432b0de`): each `fip fn`'s region is compiled for it alone (item 62, the region copies; "62-1: A")

- Built as `Regions.scala` (101 lines). For each `fip fn`, a nested one's code included, every function it reaches by direct calls is copied (up to another `fip fn`, a closure's code or a table entry), and the region's calls go to the copies. The borrowing inference then runs unchanged on the program with the copies: no function outside a region calls its copies, so what the inference decides for them is the region's alone. Copies that come out as their original, or as another region's copy, are folded (same function, same borrowed parameters, callees folded alike, refined until stable); the others stay in the binary as `h#b[<borrowed parameters>]`. Spec: Rule MM18.1.b.
- With it the first of the five ways (a use elsewhere changes a helper's convention) is closed: the probes `union` (two `fip fn`s that need one helper owning and borrowing), `nest`, `reached` and `flip1` pass, and so does `let a = sz(l); a + g(l)` in `main`, which was refused for `g` this morning. `flip2` is refused for its own body, rightly.
- Proofs. The agent's: the IR of all 166 compiling programs byte for byte unchanged (in `fip_moves` every copy folds back); one verdict in each row under nine build flags; its reviewer found that a nested `fip fn`'s code was not a root, so its verdict still moved with a use outside (fixed, pinned), and checked the folding as sound. Mine: 19 probes in the default build, `--no-specialise` and `--no-frames`, one verdict in each row, allocations equal to frees on every pass, no `dup` on a pass in the default build; the IR of all 19 benchmark programs identical to round 7's builds. Gate on the branch: 1179 tests, 1165 pass, 0 fail, 14 skipped; CodeScene 10 on the five Scala files.
- As decided under "62-4: A", a flag can still make a passing program count: `twice` (a list `main` keeps on its frame) has no `dup` in the default build and one under `--no-frames`.
- Open in item 62: the borrowing copy of a read-only `fip fn` for callers that keep the argument; one analysis for the verdict (the nested helper that is not `fip`, refused for different reasons by flag); the memory report, which still reads the inference without the copies; the spec pass.

### Built (2026-12-16, commit `729ef7c`): a `fip fn` has no shared entry; a call that would have copied is refused (owner's "70-1: B"; item 71)

- A call of a `fip fn` always goes to its one body. Where the caller cannot give an argument that the `fip fn` reuses exclusively, the program is `E110` at the call, in three wordings: "`twice` still holds `xs` ... after it gives it to `bump`, which reuses it in place"; "`h` only borrows `l` ... (a caller of `h` keeps it)"; "`f` gives `t` ... to `bump`, which reuses it in place, but does not hold it alone"; each ends "a `fip fn` takes no copy: give it a value nothing else holds". Removed: the adapter and its versioning cases, the generated copy function, the evacuation case of the check, the copies listing of the memory report (its key stays, empty, for the borrowing copies of "62-5: B"). The witness operation `copy` stays (Rule Q9.3). Specs: memory management, compilation model, quantities, stdlib, cost.
- `modes/fip_moves` now copies for itself: a function `cp` that is not `fip`, and `first(bump(cp(ys)))`. Same output; allocations 33 to 35, `dup`s 11 to 12. No other program of the repository is refused; the IR of the other 165 is byte for byte unchanged (the agent's sweep).
- My probes, each in the default build, `--no-specialise`, `--no-frames` and `--no-ownership-clones`, one verdict in each row: a heap list and a list on `main`'s frame, each kept after `bump(l)`, are refused; `bump(l)` on a last use passes with no `dup`; `bump(cp(l))` with `l` kept passes; `bump(bump(xs))` in a function that is not `fip` passes. `fip_moves` built under five flag settings and linked with the checked runtime (exclusivity, frames, frees) prints its expected output with nothing on the error stream. The IR of all 19 benchmark programs is identical. Gate on the branch: 1179 tests, 1165 pass, 0 fail, 14 skipped; CodeScene 10 on the seven Scala files.
- **False refusals the copy used to hide** (found by the agent's reviewer; in each the value is held alone at run time, and before this step the program copied it for nothing):
  1. a function that is not `fip` and gives a field of its own parameter to a `fip fn` (`fn tl(xs) = match xs: L.C(_, t) => bump(t)`, called on a fresh list): the version of `tl` that owns the part is asked for and never built. Confirmed by my probe in four build modes. Queued as item 72, a plain fault: the message tells the developer to give a value nothing else holds, and nothing else holds it.
  2. `let b = f(a); f(b)` where `f` rebuilds a part through a `fip fn`: the summary of `f`'s result does not list the rebuilt part. With item 72, to be looked at first.
  3. a closure that gives its parameter to a `fip fn` (`app((x) -> bump(x), fresh)`): a closure's code cannot know that its argument is held alone. **This one is a consequence of the ruling, not a fault, and is put to the owner as such:** inside a closure, a `fip fn` that reuses its argument can only be called on a value the closure builds or copies itself.
- Sent back, cosmetic: a value built by a literal on `main`'s frame is described as "`l`, the constructor `L.C`" where the others say "a value of type `L`"; a refusal inside a closure can be reported twice, at `lambda.N` and at `lambda.N@direct`.

### Built (2026-12-16, commit `7c81c24`): the borrowing copy of a `fip fn` that only reads a parameter (item 70, second part)

- The second half of the owner's revision of 62-2, "impossible for the compiler" taken at its word: a `fip fn` that only reads a parameter gets a copy `F#lend` that borrows it. A call that keeps its argument goes to the copy and passes with no `dup`; a call on the last use goes to the owning body. The copy is judged as a `fip fn` on its own region and kept only where some call uses it and it is free of every violation; where it is not (it returns a part of the parameter, say), the call is refused as before. Built as `Lending.scala` (43 lines) on the region copies: build, find the calls that would duplicate for a lending `fip fn`, route them, build again, drop the copies that are unused or not free, until nothing is dropped. A nested `fip fn` gets no borrowing copy; its callers that keep the argument stay refused.
- The name is `F#lend`, not the `F#b` of the design: it is the one borrowing copy of its `fip fn`. Accepted by me.
- Proofs. The agent's: `g(l) + g(l)` on a heap list of 1000 cells runs with no `dup` (1004 with the owning convention of this morning); the IR of all 166 compiling programs byte for byte unchanged (no program of the repository uses a borrowing copy, and unused ones are dropped); its reviewer found one fault (a merged copy's callers were named by version, so a check could miss) and no wrong code or verdict in probes of the same variable to two parameters, a loop, a fold, a branch, and six flag builds. Mine: 15 probes in the default build, `--no-specialise` and `--no-frames`, one verdict in each row and allocations equal to frees: `g(l) + g(l)`, `fn h(l) = g(l)` with `h(l) + h(l)`, and a `fip fn` that calls `g` twice on its parameter now pass with no `dup`; the list of 1000 runs with 1002 allocations and no `dup`; a list kept after a `fip fn` that reuses it is still refused. The IR of all 19 benchmark programs is identical. Gate on the branch: 1180 tests, 1166 pass, 0 fail, 14 skipped; CodeScene 10 on the five Scala files.
- Cost in the compiler: a program with a lending `fip fn` is analysed two or more times. `modes/fip_moves` compiles in 2.1 s here; the 19 benchmark programs in 39 s together. My gate took 862 s against about 750 for the three before it, with other work on the machine; not attributed.
- Still as recorded: `let p = P.P(l, 1); let r = g(l)` with `p` used afterwards passes with one `dup`, the constructor's.

### Built and found (2026-12-16, commit `865c5d0`): the call refusal reads by type, once; the first fix of a false refusal was unsafe (item 72, first part)

- Built: a refused value reads "`l`, a value of type `L`" also where it is a literal on `main`'s frame; a refusal inside a closure is reported once (it was reported for the closure's code and for its direct copy); Rule MM18.3 says that a closure which gives its parameter to a `fip fn` that reuses it is refused, and builds or copies the value itself. A new `FipRunSuite` holds the run tests of the `fip` calls (`EmitSuite` had passed 1000 lines). Gate on the branch: 1182 tests, 1168 pass, 0 fail, 14 skipped; my probe of the wording; the IR of five benchmark programs identical; CodeScene 10 on the four Scala sources.
- **Not fixed: the false refusal of item 71** (a function that is not `fip` gives a field of its own parameter to a `fip fn`, on a value held alone). The fix first described, to read any requested part of a parameter as owned with its cell, was built by the agent and withdrawn, on three findings. Its reviewer got memory corruption from it: a closure's exclusive entry then took the closure itself as owned, and a capture of a closure held twice was reused in place (the checked runtime: "reused a cell that is not exclusively owned"; a normal build printed garbage). That program is pinned as a test now. With that hole closed, seven programs changed: same output, but more IR (`04_json` +804 lines) for clones that gain nothing, a `para` over a list that stopped being a loop (a non-tail recursion on long data), and a clone built that removes nothing.
- Next (item 72b, mine): the narrow form. The version of the enclosing function that owns the part is requested only by a call that would otherwise be refused, so no program that compiles today asks for it, and the proof is the IR of all 166 programs unchanged. If that form cannot be built, the wider one comes to the owner with its growth.
- **A limit, accepted by me and reported to the owner:** `let b = f(a); f(b)`, where `f` rebuilds a part of its argument through a `fip fn`, is refused at the second call: what a function says about its result is computed once for a version, not for a call, so the part `f` rebuilt is not known to be held alone. Lifting it means summaries that depend on the call, across the whole of the versioning.

### Built (2026-12-16, commit `d334ca2`): a field of a value held alone may go to a `fip fn` (the false refusal of item 71; item 72b)

- The narrow form worked. In the versioning only (about 20 lines): a version records the parameters it was given parts of without their cell, never the closure a closure's code receives; a field read out of such a parameter, given to a `fip fn`, carries the callee's request cut to the parts the parameter was given. Nowhere else is the field read as owned, so no clone is added and no loop lost.
- The agent's reviewer found one fault in its first version, fixed and pinned: the callee's whole request was passed on, so a function given only the tails of a list handed a `fip fn` the heads too, and a cell the caller still held was reused in place (the checked runtime caught it; a normal build printed 0 for 5).
- Proofs. The agent's: the IR of all 166 compiling programs byte for byte unchanged. Mine, each in the default build, `--no-specialise`, `--no-frames` and `--no-ownership-clones`, linked with the checked runtime: `tl(fresh)` runs, prints 7, allocations equal to frees, checker silent; the same call on a list its caller keeps is refused; on a list whose tail a second list also holds it is refused; `tl(cp(l))` with `l` kept runs. The IR of all 19 benchmark programs is identical. Gate on the branch: 1183 tests, 1169 pass, 0 fail, 14 skipped; CodeScene 10 on the two Scala sources.
- **Still falsely refused, found by my probe and sent back:** one level further out. `fn tl2(xs) = tl(xs)` called on a fresh list is refused inside `tl` ("`tl` gives `t` ... but does not hold it alone"): `tl2` passes its parameter whole to a function that is not `fip`, and the parts it was given do not go with it. Also refused, and reported by the agent as intended for now: a recursive wrapper that gives each head to a `fip fn` and recurses on the tail.

### Built (2026-12-16, commit `89bcebe`): the default build judges the code it builds (item 62, one analysis; "62-4: A")

- The check lowered nested functions in its own way (a nested `fip fn` is `fip` to the versioning, nested parameters are typed) and the build in another, so a `fip fn` with a nested helper that is not `fip` was refused for two different reasons by flag, with messages that named `lambda.N`. Now a program that declares a `fip fn` is lowered that one way for the build too, and a program without one is compiled exactly as before. The second analysis remains only for a `fip fn` that `main` does not reach and for a build under a flag.
- A choice of the agent, accepted by me: the switch is the program, not the region. Lowering every program that way kept the IR of all 166 programs but made a nested helper outside them, in a program without `fip`, own its parameter and cost one `dup` more; so programs without a `fip fn` are left alone. The price: declaring a `fip fn` changes how the nested functions of the whole program are lowered (their code, never a verdict).
- `nrec` (a `fip fn` with a nested recursive helper that is not `fip`) is refused for one reason under all nine flags, named by its source name: "`go` calls `go`, which reuses only after a count test".
- **A fault this step would have opened, found by the agent's reviewer and closed:** the build now runs a nested `fip fn`'s one body, which reuses without a test; passed as a value to a function that keeps the argument, it reused a cell that was held twice (the checked runtime caught it; a normal build printed 2 for 3). **Refused now, by the reasoning of the closure case:** a nested `fip fn` that reuses an argument and is used as a value (passed, stored, returned, called through its closure) is `E110`: "`outer` uses `bm` as a value, and a call through it cannot give it its arguments alone; call it by its name". One that reuses nothing (`[1, 2].map(inc)`) passes as a value as before.
- Proofs. The agent's: IR of all 166 programs byte for byte unchanged; the nested test programs with a `fip fn` added keep output and counters, checked runtime silent. Mine: 15 probes in the default build, `--no-specialise` and `--no-frames`, one verdict in each row, allocations equal to frees on every pass; the IR of all 19 benchmark programs identical. Gate on the branch: 1184 tests, 1170 pass, 0 fail, 14 skipped; CodeScene 10 on the five Scala sources.
- The cost of the borrowing copies in compile time, measured by the agent (median of five, start of the JVM included): `modes/fip_moves` 1.63 s with them and 1.52 s without; nothing measurable on two other programs with a `fip fn`.

### Built (2026-12-16, commit `b3a3a5f`): a part given alone passes on through a function that reaches a `fip fn` (item 72c)

- The false refusal my probe found after item 72b (`fn tl2(xs) = tl(xs)` on a fresh list, refused inside `tl`). A few lines in the versioning: a parameter that was given parts without its cell, passed whole to a function that is not `fip` but reaches one, carries that callee's request cut to the parts it was given; never the cell. Without the restriction to callees that reach a `fip fn`, six programs without `fip` changed; with it, none.
- Proofs. The agent's: the IR of all 166 compiling programs byte for byte unchanged; a chain of three levels passes in four build modes with the checked runtime silent; its reviewer found no wrong outcome (aliases inside the middle function are refused; recursion that passes the parameter whole is right). Mine, in the default build, `--no-specialise`, `--no-frames` and `--no-ownership-clones`, with the checked runtime: `tl2(fresh)` runs, prints 7, allocations equal to frees, checker silent; refused in every mode: the list its caller keeps, the list whose tail a second list holds, and a branch that passes on either a kept list or a copy. The IR of all 19 benchmark programs is identical. Gate on the branch: 1185 tests, 1171 pass, 0 fail, 14 skipped; CodeScene 10 on `Versions.scala`.
- **A loose end the agent's reviewer left, which I do not merge to `main` unexplained:** a variant with an inner cell held by something else and read afterwards compiled and printed the right value with the checker silent, where the rule as written refuses. The agent is asked whether the fact that makes it pass is true or luck. Answered under the memory report, below: true.

### Built (2026-12-16, commit `417bedb`): the memory report lists the copies made for `fip` ("62-5: B")

- The report reads the code the build emits (regions, borrowing copies, the build's placement), not the borrowing inference alone. Under each function, `copies` lists the versions made of it for `fip` code: the version's name (`h#b[...]` or `F#lend`), the parameters it borrows, and the `fip fn`s whose regions run it. No budget, no candidates, as decided. A copy folded back into its original is not listed. Spec: §19.
- My probe: for `g(l) + g(l)` the JSON report lists `g#lend` under `g` and `sz#b[0]` under `sz`, each borrowing parameter 0, used by the region of `g#lend`. The IR of six benchmark programs is identical. Gate on the branch: 1186 tests, 1172 pass, 0 fail, 14 skipped; CodeScene 10 on the two Scala sources.
- An older fault the new listing makes visible, sent back: in the text form of the report, a list item that is a number or a string is printed on its own line without indentation.
- **The loose end of item 72c, explained and checked:** the cell that "something else held" does not exist. `data B: Bx(v: u64)` is an immediate (one variant, one `u64` field), stored as 64 bits in the list's cell; what `main` kept was a copy of the bits, and the `fip fn` on it is an addition. With a `B` that needs a cell the same program is refused at the call, in two build modes (my runs of the agent's two programs). No hole.

### Built (2026-12-16, commits `1ec323a`, `3e46475`): the report's text form, and the spec pass that ends item 62

- `1ec323a`: in the text form of the memory report a list item that is a number, a string or yes/no is printed as `- 0` at its list's indentation (it was `-` and then the value at column 0). The JSON form and its golden file are unchanged; the text report of example 01 goes from 1538 to 1486 lines.
- `3e46475`, no new design: Rule MM18.3 says a nested `fip fn` has no borrowing copy and loses a sentence it said twice; Rule CM5.5 names `F#lend` beside the region copies; the site's page that presents `fip` says that a `fip fn` takes a value its caller gives up, shows the refusal, the way out (a copy made by a function that is not `fip`) and the one exception (the borrowing copy of a top-level `fip fn` that only reads); the plan row no longer contradicts itself on the report's copies and holds the open limits as a list; two code comments that spoke of a shared entry are corrected.
- The state merged to `main`. Gate on the branch: 1186 tests, 1172 pass, 0 fail, 14 skipped (the 14 need the WASI SDK). My last probes: thirteen programs of this day's rounds with the verdicts recorded above; the IR of all 19 benchmark programs identical to the builds of round 7's baseline, so the runtime numbers of `docs/baselines/runtime-2026-12-15-round7.md` stand. CodeScene 10 on the three Scala sources.

### Open when the branch was merged (2026-12-16)

Limits of the `fip` call rules, each a program that is refused or counts although a reader may expect otherwise; none was put to the owner as a question that blocks:

- `let b = f(a); f(b)`, where `f` rebuilds a part through a `fip fn`: refused at the second call (what a function says of its result is computed for a version, not for a call).
- A recursive wrapper that gives each head to a `fip fn` and recurses on the tail: refused.
- A closure that gives its parameter to a `fip fn` that reuses it, and a nested `fip fn` that reuses an argument and is used as a value: refused; these follow from "70-1: B".
- A nested `fip fn` has no borrowing copy: a caller that keeps its argument is refused.
- Sharing made before a call and not at it (`let p = P.P(l, 1); let r = g(l)`; one list held twice in a cell; a capture; a field of a shared cell): not refused, and the `fip fn` counts on the runtime's shared path. A rule of three lines for the first shape exists and is not built.
- Under a build flag that shapes the analysis, the copies and clones judged may differ from those emitted ("62-4: A").

Smaller: the weight of a baseline still counts the drops of aborted `handle` subjects that are no longer placed (clone scores only); the historical steps of the phase 4.1 plan still describe the shared entry, with a note at its top; declaring a `fip fn` changes how the nested functions of the whole program are lowered.

From before this day and still open: examples 07, 08 and 11 have type errors; `do` blocks and struct literals in the backend; `fip(n)` and `fip` on members; runtime string functions that borrow; the GPU device port and wasm32 were never run here; CI has not been watched after a push.

### Built (2026-12-03, commits `d603766` to `318f7ee`): the ladder of order in three tiers

Items 8 and 9 of the list above, and the removal that item 5 decided. Verified by the
coordinator: `sbt check test` 1005 tests, 991 pass, 0 fail, 14 skipped (8 GPU, 6 wasm);
CodeScene 10 on every touched Scala source; own probes (thirty-two programs), no false proof
among them. Prover version `+14`.

- *The capabilities* (`d603766`). `StrictPartialOrd` (`lt`; `irreflexive`, `transitive`; no
  `Eq`), `PartialOrd extends StrictPartialOrd + Eq` (`le`; `nonStrict`, `congruent` and its
  mirror `congruentRight`, a second prop by the builder's choice), `Ord extends PartialOrd`
  (`compare`; `total`, `consistent`). `<` and `>` ask for `StrictPartialOrd`, `<=` and `>=` for
  `PartialOrd`. The laws `reflexive`, `antisymmetric` and `transitive` of `<=` are gone.
  Integers, `char`, `String`, `BigDecimal` and `Ordered` keep all three tiers. A type that
  declares a lower tier derives no higher one from its fields (the builder's choice, after a
  type with a written `lt` and a derived `Eq` got a derived `compare` that disagreed with it).
  Found on the way: the search for a counterexample dropped a function with two definitions,
  and `nonStrict` has the shape of a definition of `<=`, so the refutation of a componentwise
  order came back `open`; the search now evaluates the bodies of the program only.
- *The theorems* (`550b850`). At a bound `N is PartialOrd` the prover derives `a <= a`,
  antisymmetry and transitivity of `<=`, and the substitution of `<` and `<=` on either side,
  each from the laws of `Eq`, `StrictPartialOrd` and `PartialOrd` alone. Totality stays
  `open` there, and at a bound of `StrictPartialOrd` asymmetry is proved while "not less
  either way" is not transitive: no law below `Ord` forces a total or a weak order.
- *`consistent`* (`67ea5fb`):
  `a.compare(b).fold(() -> a < b, () -> a == b, () -> b < a)`. A reversed `compare` beside a
  correct `lt` and `le` is `E102` (`a = R(0), b = R(1)`). A type that writes only `compare`
  has no obligation: the law follows from `nonStrict`, `total`, `congruentRight`,
  `irreflexive` and the laws of `Eq`, which it discharges (checked by the coordinator). It is
  a premise at a bound of `Ord`.
- *Derived `le`* (`9b00a28`). A type that writes `lt` and no `le` gets `a == b || a < b`,
  the equality first, and no obligation for `nonStrict`; a written `le` has the obligation.
  Where a type writes `lt` beside `compare`, `<` runs the written `lt` and `<=` the `le`
  derived from it (the builder's choice), and `consistent` ties `compare` to both.
- *Floats* (`c76eb32`). `f32` and `f64` satisfy `StrictPartialOrd` alone: `<` and `>` are
  legal on a plain float, directly and at a bound, and mean `ieeeLt`; `<=`, `==`, `!=` stay
  `T010` with their hints. Run-time tests at NaN, `-0.0` and the infinities.
- *A `Substitutive` type may write its order* (`c8ef166`). The `E109` "it has an order" is
  removed (item 5): the written `lt`, `le` and `compare` of a type that satisfies
  `PartialOrd` read its structure as `eq` does, and their substitution rests on `congruent`,
  `congruentRight`, `nonStrict` and `consistent`. With `StrictPartialOrd` alone there is no
  `congruent`, so `lt` stays a reader (the builder's choice). `assume` of a law that holds by
  construction is `W108`. Found in review and fixed: where a capability of the program
  restated `le` with a default body, the prover read the derived `le` and proved `nonStrict`
  while the program ran the default; an unwritten member is now read only in blocks of the
  prelude's capabilities.
- *A partial order that is not total* (`318f7ee`): the componentwise order on a pair, as a
  test and as the example of `spec/stdlib.md` §4.8 and the site: every law `proved`, no
  `Ord`, and `a <= b || b <= a` refuted at `a = P(0, 1), b = P(1, 0)`.
- *The sweep and the last check* (`0309013`, `7d40125`; 1006 tests, 992 pass, 0 fail, 14
  skipped). Spec, plans and examples speak of three tiers and of the float rule; examples 09
  and 10 use `<` on floats and the bound `Numeric + StrictPartialOrd`. A law on which the
  free read of `eq`, `lt`, `le` or `compare` rests (the three of `Eq` always; with
  `PartialOrd` also `irreflexive`, `transitive`, `nonStrict`, `congruent`, `congruentRight`
  and `consistent`) is `E109` where its proof goes through `Substitutive`, the rule a
  reader's prop follows; no premise makes that circle today, so the test is on the function.
- Not built: `examples/props.lock` and `bench/runtime/props.lock` are not regenerated for the
  prover version, as since `+5`. Found by the sweep and older than it: `examples/09_interpreter`
  and `examples/10_geometry` do not type-check (`T001 not found: map`; `T002 expected f64, got
  N`), with the same diagnostics before and after.
- Decided since (item 10 above): a program's own satisfaction of `Eq` or an order on a
  primitive type discharges the laws and is a warning. A wrapper `data` type over a float was
  handled rightly already (`E112` on each law until `assume prop`).
- The first agent of this work ended with a restart of the session in the middle of the
  floats; a second agent took over its tree.

### Built (2026-12-02, commits `09ecca4` to `b538afb`): `Substitutive` at a bound is always a premise

Item 6 of the list above. Verified by the coordinator: `sbt check test` 989 tests, 975 pass, 0
fail, 14 skipped (8 GPU, 6 wasm); CodeScene 10 on every touched Scala source; own probes
(thirty-three programs over the three builds) and one independent review, no false proof left
among them.

- *The rule* (`spec/stdlib.md` Rule S4.7.b). On a type that declares its `Eq` and satisfies
  `Substitutive`, a read of the structure (a field read, a `match`, a pattern, a destructuring
  `let`, a derived `fold`) is found where it stands (`typer/ReadSites.scala`). It is allowed in
  the type's `eq` and order members, and in a reader: a function or a member of the type with
  an empty row that reads one parameter of its own outside any lambda, nested function and
  default, and has the prop `forall (a: T, b: T) -> a == b implies f(a) == f(b)` (or
  `a.f() == b.f()`), proved without the `Substitutive` premise or written `assume prop`. Every
  other read is `E109` at the read.
- *What a prop covers.* The member its call resolves to and no other (readers and props are
  keyed by the member's identity, `spec/type_system.md` Rule 6.2.a, a derived accessor by its
  field). A prop of another shape (a second argument, swapped binders, a weaker conclusion, a
  stronger hypothesis, the reader inside another call) covers nothing.
- *The compared type.* The type the prop's `==` compares is itself `Substitutive`; otherwise
  `E109`: "the prop of f's substitution compares values of U, which is not Substitutive". A
  tuple or a data type that holds such a type is refused the same way.
- *Where the premise stays withheld* (`Substitution.unchecked`): a unit in which a declared
  `Substitutive` type has type arguments or serves a derived `fold` or `map`.
- *Conservative, by choice of the builder:* a read through an alias (`let q = p`, then `q.n`)
  and a read of a parameter whose name a binder of the body reuses are `E109`.
- *Residual, not reachable today:* the key leaves out the instantiation of the capability
  (Rule 6.2.d); the prop is `E067` there and the backend refuses such a type (`B005`).
- The agent `s-laws` built the first two builds and stopped three times between a green test
  run and its commit; the coordinator committed its tree and the agent `s-ladder` built the
  third.

### Built (2026-12-02, commit `4155255`): an invariant written with `self` is a premise of props

Found by the coordinator's probe: `prop pos: self.k > 0` on a data type was `proved` at the
constructor sites and a premise of range goals, but not of a program's props; only the form
`forall (d: Self) -> …` was. The cause: `self` was free in the premise, its translation failed
and the premise was dropped without a word. Now `self` is quantified at the type's sort, and
both forms are one premise. Prover version `+12`. Verified by the coordinator: 990 tests, 976
pass, 0 fail, 14 skipped; CodeScene 10; four probes (a prop that needs the invariant is
`proved`, or `assumed` under `assume prop`; a stronger prop stays `open`; an invariant of one
variant gives nothing for the other, nor for another type with the same field name; a value
that breaks it is `E111` at the constructor). Not built: the invariant of a generic data type
is offered at `Box of A` and so is not used by a prop over `Box of u8` (sound; both forms).

### Built (2026-12-02, commits `80ef27a` to `65bd600`): four items that do not wait for the ladder

Verified by the coordinator: `sbt check test` 971 tests, 957 pass, 0 fail, 14 skipped (8 GPU,
6 wasm); CodeScene 10 on every touched source; own probes.

- `lt` and `le` written in an `Ord` block are read by the prover, as the backend runs them
  (the fault of the section before).
- `modes/bounded_bodies` assumes only true laws: `Pair` declares the `eq` its order stands
  beside.
- A test that an invariant written `forall (d: Pos) -> d.k > 0` is a premise of the program's
  props, `proved` or `assumed` as the invariant is. Found by probe, not built: the form
  `self.k > 0` is a premise of range goals only. Sent back.
- Item 7: `modes/decimal_laws` checks, over 56 hostile texts, every pair (`==` against
  `compare`, the opposite of `compare`, `<` and `<=` against `compare`) and every triple
  (transitivity); the guard in `Premises.provided` is gone, and the lock says `assumed` with
  the reason "trusted: the runtime's compare and == (fixed_rt.c), checked".

Not merged: the laws `strict` and `compatible` (replaced by item 9 before the merge), and the
first build of item 6, in which the coordinator's probes found two false proofs (a read of a
field of a value that a capability member returns, in a generic function; a read inside a
lambda): the check looked at parameter types, and is rebuilt on read sites.

### Built (2026-12-01, commits `057108b` to `0d2375a`): invariants checked where a value is built

Verified by the coordinator: `sbt check test` 957 tests, 943 pass, 0 fail, 14 skipped (8 GPU,
6 wasm); CodeScene 10 on every touched source; own probes of the sites (a literal, an unknown
argument, a rebuild from a matched value, a lambda, a constructor passed as a function, a
constructor in a prop body) and of the fact (another variant, another type with the field's
name, a shadowing binder, a field without an invariant, two instantiations: no false premise).

- *The check.* A prop of a data type that speaks of a value of the type is an invariant. At
  every constructor call, in code and in props, and at every `Variant as ctor` mapping, the
  prover gets it with the fields read as the arguments, under the premises of range goals.
  Not proved is `E111` (class 11): with the counterexample where there is one, and a hint that
  names a branch, a refinement, or `assume prop`. *(The number is the author's: `E10x` is full.)*
- *`assume prop`* on the data type: a site is `E111` only where the invariant can hold for no
  value of the site's variables under its premises (`Pos.Pos(0)`, or `Pos.Pos(n)` under
  `if n == 0`): "no value built here can satisfy it". Every other site rests on `assumed`.
  First built otherwise (an unknown argument was refused); corrected before the merge.
- *The fact.* Where a range goal reads a field of a value of the type (a field read, a `match`
  binder, a `let` of a result), each invariant is a premise for the variant the path names:
  `fn f(d: Pos) -> u8 = 10 / d.k` performs nothing. The lock says `proved` (at its sites) or
  `assumed`. Prover version `+7`.
- *Values the compiler builds.* A program's data type with an invariant not written `assume`
  is `E111` at its satisfaction of a prelude capability where a constructor requirement is
  mapped to something other than a variant: the backend would build an unchecked value there.
  The runtime's builders of prelude types are trusted, and the spec says so.
- *`BigDecimal`.* A program's `Split` must prove `splitCanonical`; `Large`'s invariant is the
  prop `largeCanonical(negative, digits, exponent)`, a function without body that the prover
  takes as uninterpreted, so a program's `Large(...)` is always `E111`. The fault recorded
  with `Decimal` is closed: no program builds a value against the invariants.
- Also: a call's span ends at its last token; plan row 48, dropped by accident in the equality
  work, is restored.

Not built: a premise from a field read of a call (`mk().k`); a premise from an invariant with
a further binder; an invariant of a program's type as a premise of the program's own props
(`forall (d: Pos) -> d.k > 0` stays open; range goals have it); a prelude type's invariant as a
premise of a program's props. `Premises.provided`, which withholds the laws of `Ord` at
`BigDecimal`, stays for the owner: its reason is gone for values a program builds, and the
runtime's values are trusted, not proved.

## 2026-12-16: three reviews of the branch before its pull request (decided; built in part)

The owner asked for three independent readings of `origin/main..d3bd353` (203 commits) by Opus 5.5 agents: a code review (the compound-engineering personas: correctness, adversarial, testing, maintainability, performance, project standards), a review for over-engineering only, and a check of the specs against the compiler by probe. I verified each finding against the code, fixed what was plain, and took the rest to the owner one point at a time.

**What the reviews say of the branch.** The code review tried seven count sequences against the work of items 16 (moved fields, branch lending, the `fip` count check) and the correction `5caa42b`, and found no use after free, double free or leak, by reading. The spec check found the `fip` verdict the same under six build flags and Rules 5.7, S4.9.h, E3.6.d, E3.6.e.4, E3.6.j and the grammar's A.3 as written. Neither read the whole diff: the code review read the diffs since `80aef48` in full and skimmed the rest of `compiler/src/main`; the spec check did not reach the plan's "Done" rows, `editors/`, `properties.md`, `cost.md` or `quantities.md`.

**Fixed without a question (`27740e2`, `a8c66ac`; `sbt check test docs/tlSite`: 1134 tests, 1120 pass, 0 fail, 14 skipped; CodeScene 10 on the 19 Scala files touched).** The `E110` message for a field a case binds and does not use now reads as Rule MM18.4 says; `FipCheck` no longer tells a reuse token by a fragment of its name; two tests the code review missed (a handler reached only through a closure or a table entry; a field used before its cell ends keeps its `dup`); `E084` and `widen` with `T026` say they are not built in the specs, as the plan did for `widen`; `type_system.md` cites the grammar's current version. Eight cuts of duplicated code (a copy of `Obligation.operation`, two runtime helpers that are the masked ones with an empty mask, five spellings of a prelude-member lookup, four of the ladder of order, and four single-use or dead helpers); the runtime's instruction counts on five benchmark programs did not move.

**Not taken, and why.** A helper for a line repeated in five test suites (churn for little); one reduce in place of three in `Satisfied` (order of ties); `Replacements.reaches` through the members table (needs a parameter it does not have); three inlinings of named helpers (taste); three cuts the reviewer was unsure of (trailing zeros in the runtime, two walks over types, a scanner regex). `MoveSuite`'s pins of masks stay: such pins found the two regressions of round 7.

**The owner's decisions, in the order asked.**

1. *A `fip fn` that `main` does not reach* ("A"). Rule MM18.1 names no exception, and the compiler checked only what `main` reaches: a wrong `fip fn` nobody calls compiled. Decided: every `fip fn` that is not generic is checked, reached or not, lowered as an extra root for the check only; a generic one with no instance gets a warning that it was not checked. Two follow-ups when the agent met them: an unreached `fip fn` that lowering refuses for a reason that is not the contract (a float literal pattern, `B005`) does not refuse the program and gets the same kind of warning with the reason ("1a: A"); a nested `fip fn`, whose `fip` was dropped even when reached, is checked like a top-level one ("1b: A").
2. *`Optional.isDefined`, `Optional.orElse`, `Boolean.not`* ("B"). The spec and the site's cookbook declare them; the prelude lacked them. Decided: the prelude gets the three with the spec's default bodies, and `!` on a program's own `Boolean` type calls its `not`. Accepted consequence, as for `Float` (item 19): a program's own member of one of those names on such a type clashes (`E067`).
3. *The numbers of two errors* ("A"). The compiler reports `T018` (a handler that misses an operation) and `T020` (a `match` that is not exhaustive) where the specs say `E093` and `E091`. Decided: the compiler takes the specs' numbers, the `T` codes are retired, and both errors get the suggestion to paste that Rule M6.4.c requires.
4. *The keyword lists* ("A"). The grammar's list gains `Part` and `self`, which the scanner has always reserved; the scanner reserves `using` now, before named satisfactions are built, so that no program comes to use it as a name.
5. *The `fip` field check where a cell's type is not recorded* ("A"). It read a miss as "no field left behind". No program reaches that path today (measured over the six suites that hold a `fip fn`). Decided: a miss is the compiler's fault and stops the build as an internal error, not as `E110`.
6. *The second analysis of a build with flags and a `fip fn`* ("B"). It keeps the verdict the source's (item 16, third step) at the price of analysing the program twice. Decided: restrict it to what the `fip fn`s reach, on the condition I set that the verdicts stay exactly those of the whole-program analysis, with the saving measured.
7. *Three larger cuts the over-engineering review proposed.* Decided: the two evaluators of prover formulas become one, keeping "undefined" where it is undefined today; the decimal code of the host and the device runtime is written once (the device side cannot be run here: `GpuSuite` and the list of exported symbols are its proof); for `Invariants.Reading`, a third lowering of prop bodies, an agent reads and reports before anything is changed.

**Queue.** Agent `s-rev`: items 53 (point 1), 53b (point 6), 57 (point 5), 54 (point 2), 55 (point 3), 56 (point 4). Agent `s-cut`: items 58 and 59 (point 7), and the report on `Invariants.Reading` (item 60). Each is recorded under "Built" when merged.

## 2026-12-16, later: the `fip` verdict becomes compositional (decided; being built as item 62)

Found while building point 6 of the review round, and probed by the agent of item 62: the verdict of a correct `fip fn` changes with code it does not reach, in five ways. A caller elsewhere uses a helper twice on one value, so the helper borrows everywhere (`fn h(l) = sz(l) + sz(l)` beside `fip fn g(xs) = sz(xs)`); a caller uses the `fip fn` itself twice on one value (`g(l) + g(l)`); three calls of a generic function at another type push the clone the `fip` path needs out of the budget; a `handle` of `Overflow` anywhere; any abortive effect thrown and caught anywhere. Result placement, fusion, scalar replacement and demands are local (read, and one probe for placement); closures, table entries, witnesses and runtime functions have a fixed convention.

The owner decided ("compositional fip: A") that the verdict is a property of the function and what it reaches, and that the program runs the code that was judged; then, on the design report's questions:

1. *The unit* ("62-1: A"). A region: the `fip fn` and the functions that are not `fip` which it reaches, stopping at other `fip fn`s. A call to another `fip fn` is a boundary: the callee owns its arguments and runs its own judged code. Two probed programs rule out the wider units: two correct `fip fn`s that need one helper owning and borrowing (the union of all reach sets refuses one), and a `fip fn` that reads through a helper and then calls a `fip fn` that needs it owning (the whole reach set refuses it).
2. *A `fip fn`'s own convention* ("62-2: A"). It always owns its parameters, in the emitted code too; a caller that still needs the value duplicates it before the call. One body, one verdict; the cost is one `dup` for each argument lent, at the callers that share. **Revised by the owner the same day, on the caller's side** (item 70, below): the cost was not that, and a `fip fn` may not cause a `dup` at all.
3. *Abort paths* ("62-3: A"). The contract covers the paths that return. What a path that aborts to a handler releases on the way out is not counted, as for a failed check without a handler.
4. *Builds under flags* ("62-4: A"). The verdict is the default build's, and the default build runs, for each `fip fn`, exactly the code judged; a build under a flag that removes clones or frames may count or allocate where the default build does not. The borrowing copies are made under every flag.
5. *The memory report* ("62-5: B", against the agent's advice, on mine). The borrowing copies appear in it, minimally: each under its original function as a version, with the parameters it borrows and the regions that use it; no budget, no candidates. The cost of the design is extra functions (in a constructed worst case, min(k, 2^p) versions of a helper for k `fip fn`s and p forwarded parameters; ordinarily none to two small ones for a `fip fn`), and the report is where a reader accounts for the functions of the binary.

The design chosen: each region's functions are copied before borrowing is inferred, inference runs unchanged (the copies have no caller outside the region, so what it finds for them is local by construction), and copies that come out equal to their original, or to each other, are folded. Its proof gate: the IR of every program without a `fip fn` byte for byte unchanged. Point 6 of the review round follows from it: the analysis that judges `fip` under build flags then covers only the regions. Item 53b as first specified is dropped.

**Point 2 revised (2026-12-16, evening; item 70, decided, not built).** I had told the owner the cost of "62-2: A" wrong (one `dup` for each argument lent); measured, a caller that keeps a list of 1000 and passes it to an owning `fip fn` makes it count 1004 times, once at the call and once for each cell the walk meets while the list is shared. Asked again with three options (always owning; an owning body plus a borrowing copy for a `fip fn` that only reads a parameter; a read-only `fip fn` always borrows), the owner took none as put: "fip cannot generate dupes, so the error message when it was impossible for the compiler was the correct answer. It's meant for developers to get that feedback."

What is built from it, as I read it:

- A `fip fn` still owns its parameters in the code built, and the check reads that code (the first step stays).
- A caller does not duplicate a value to hand it to a `fip fn`. Where it would have to (the value is used again after the call; the caller only borrows it; it is a field of a value that stays), the program is refused with `E110`, reported at the call and naming the `fip fn` and the argument. This holds for every caller, `main` included: before the first step the same program was refused at the `fip fn`, with a message about its body; the place is now the cause.
- "Impossible for the compiler" is taken at its word: where a `fip fn` only reads the parameter and a borrowing copy of it is free of count operations, the call that keeps its argument goes to that copy and passes with no `dup`. The agent had checked that copy as sound; it is built on the region copies. Where no such copy exists, the refusal above.

**A limit, put to the owner:** the refusal sees a `dup` at a call. A value that was already shared when its holder received it, and is then moved into a `fip fn`, has no `dup` there, and the `fip fn` counts at run time on the shared path of the runtime (Rule PR6.1.a). The contract is on the code emitted, as it has been; no uniqueness of values is tracked.

## 2026-12-22: the compiler remembers a counterexample of `fixed falsify` (decided; the compiler's side built)

Found in the review of the specs, and reproduced: the decision of 2026-11-27 ("The lock") had the falsifier write a `failed` line for an `assume prop`, and Rule P7.1.b had every compile ignore `failed` lines and prove again, "so the error is reported each time". That holds for a refutation of the prover. An input only the falsifier finds is by definition one the prover does not, so the next compile wrote `assumed` over the line and trusted a prop known to be false.

Two options: the compiler remembers, or the falsifier writes nothing and only fails its own run. The owner: "yes, make the compiler remember falsify counterexamples because it useful to speed up testing, it can always start by running the counterexamples first".

What is built or specified from it, as I read it:

- A `counterexample` record in `props.lock` with the inputs, for an open prop as for an `assumed` one. It refutes the prop in every compile while the code is the same (Rule P7.1.b; built).
- The record outlives a change of the code, so that the falsifier can try its inputs first (Rule P8.3.a; not built, as `fixed falsify` is not).
- "The same code" is the hash of the tokens of the package's sources. The props' keys could not serve: they cover no function's body, so a fix of the function a prop calls would have stayed refused.

**A limit:** any change of the package's code lifts the refusal until `fixed falsify` runs again, an unrelated change included.

## 2026-12-22: `props.lock`: proving without it, and a hash per record (decided and built)

Issue 01 of the review of the specs. The decision of 2026-11-25 ("`props.lock` is trusted input") accepted that a record edited to `proved` removes a check, until packages from other authors are compiled with their locks. Packages are now compiled, each with the lock beside its sources. Reproduced on `6d3bcbfa`: `prop wrong: false` with its record edited passes `--require-proved`, and `fn add(a: u8, b: u8) -> u8 = a + b` with its range goals edited compiles without `Overflow` and prints 44 for 200 and 100.

The design of 2026-12-16 (plan item 50) was a hash of the sources and one of the whole lock, with an optional signature. The owner agreed to this instead:

- `--no-prop-cache` (Rule P7.6) takes no result from the lock, for range goals as for props. It is the answer to a forged lock, and needs no key. Measured on 12 small files with props: 30.0 s without a lock, 25.5 s with one, so about 0.4 s a file.
- A hash in each record, not one over the file: a hash over the file changes on every write, so that parallel branches always conflict, and a mismatch would throw away the counterexamples with the results.
- No hash of the sources: a record's key is already the hash of what was proved.
- Signing stays open; it is needed only to take another's results without proving them again.

What I chose in building it:

- A counterexample whose hash does not fit blocks its prop, whatever code it was found on, until the record is restored. It only ever refuses, so this is the safe reading of a record nobody can vouch for. No compile writes a fitting hash into it.
- Two counterexamples for one prop, as a merge of two branches leaves them, both stay. They were dropped as duplicates, which let the prop pass.
- A version 1 lock and the older text format have no hashes, so only their budgets are taken, and the code that read results from the text format is gone. The first compile after the change proves again and writes version 2.
- With the flag, the recorded budget and the counterexamples still apply: neither can admit what a proof would refuse.

**Limits:** the hash has no secret, so it finds an accident and not a forgery. A counterexample record that cannot be read at all, or whose prop name was changed, blocks nothing. A dependency's compiled artifact is not proved again.

## 2026-12-22: cost props wait for a future release (decided)

Issue 19 of the review of the specs. `spec/cost.md`, the grammar and the editor grammars have `prop getSteps: steps(get) is O(1)`; the compiler does not parse it (`P014`), and a numerical bound (`steps(get) <= 3`) is `T001`, "not found: steps". The plan said that a cost prop is left open by the static prover, which was wrong. The specs read as if the feature were there.

Put to the owner: accept these props now and report them as open, then decide how much checking to build. The owner: "Let's leave that out as planned for a future release".

- The design stays in `spec/cost.md`, and the specs, the plan and the site say it is deferred.
- A cost prop stays an error. A bound that nothing checks is not accepted.
- `--explain-selection` printed `steps=O(1), netCells=O(1), open` for every member of every candidate of a source build, a recursive walk of a linked list included. The value was a constant in the code. The owner agreed to remove it: no bound now counts as *other* (Rule CT8.3) for every candidate alike, so the scores printed are lower and the choices are the same.
- `fip` on function declarations and selection by measured costs are not part of this.

## 2026-12-22: a line that starts with `-`, and dropped values (decided)

Found while the imaging benchmarks were written (`docs/plans/phase-5.1-numeric-arrays.md`, slice S4): `let g = a * 2` followed by a deeper line `- 1` gave 10 for `a = 5`, with no diagnostic. The second line was a statement of its own, and its value was dropped.

The owner: "It should have been 9 AND it should warn about dropped expressions".

- A line that starts with `-` and is indented more than its block continues the line above (`spec/syntax_grammar.ebnf`, Leading continuation).
- A value that a block drops is `W070` (`spec/quantities.md` Rule Q5.10.a).

What I chose in building it:

- At the block's own indent, a line that starts with `-` stays a statement, so that `-g` can end a block. If its value is dropped, `W070` says how to continue the line above.
- The warning does not depend on effects: `next()` called only for its effect is reported too if it returns a value. `let _ = next()` says that the value is not wanted.

## 2026-12-22: a frame cell may have a hole (decided)

Rule MM7.1 said that a cell with a hole is never a frame cell, because its hole may be filled with a heap reference, which a frame's reset would owe a drop. The same rule has constructors in tail position fill a hole of the destination, and the destination may be the caller's frame. The owner, on the ban: "Why that makes no sense".

- The reason given holds for any field, not for holes: a field given at construction is checked for its class (Rule MM4.1), and a fill can be checked the same way.
- The rule now: a cell with a hole may be a frame cell where what fills it is static or in the same frame or an outer one. Anything else falls under Rule MM4.2, as for any field.
- First in the Lean model (`formal/Fixed/Memory/Runtime/`): a reset owes no drop, with holes filled or open. The C runtime and the device runtime already fill such a hole rightly; the replay covers it.
- Built in the compiler on 2026-12-23 ("Lists and trees follow", below). The checker of counted code accepts a frame cell with one under this rule, but for a borrowed heap reference filled in, and the analysis (`Memory.scala`) gives a value filled in the lifetime of the cell with the hole (`docs/plans/result-areas.md`, "Results").

Measured on the 19 programs of `bench/runtime` with a throwaway build, default mode, strings not counted: the hidden destination parameter (F1) removes none of the 11.06 million heap cells while the ban stands, and 21 % without it (`bintrees`, `scratch_tree`, `generic_sum`). Whether to build it is open: the trees took about the same time.

`generic_sum` took a third longer at first. The step of its `unfold` makes a temporary per list cell; with the list built on the caller's scratch stack, the step cannot reset its temporaries, so they stay between the cells, 64 bytes apart instead of 32, and each walk reads twice the cache lines. With results on a second stack and the temporaries on the first, it took as long as today (1 % less). So F1 needs two stacks.

## 2026-12-22: results and temporaries on two stacks (decided)

The owner: "go with two stacks". Rules MM6.2 and MM7.1 change to match.

- A function keeps its own cells on the stack its destination does not use. A callee whose result the caller only uses itself builds it on the caller's own stack, so the roles swap at each call.
- More than one destination a function (a `partition` whose two results live for different times) would need a stack for each and one more. Not built: such results go to the longer-lived place.
- First in the Lean model, stated for `k` destinations on `k + 1` stacks (`formal/Fixed/Memory/Runtime/Stacks.lean`): moving one stack back to its mark frees the cells of the closing scope and no other; after a call, or a loop of any number of steps, that stack is as it was and the others have gained cells of the results only. The two stacks are its case for one destination.
- Not in that proof: fibers and lanes, a handler that resumes, an abort that leaves several activations at once, and a tail call to another function with another destination. A value of a callee that the caller only uses itself still lies among the caller's own temporaries.
- Both runtimes (`fixed_rt.c`, `fixed_rt_gpu.cpp`) have the two stacks, and the replay of the model covers them: 181,290 programs agree, and a runtime that keeps a function's own cells on the first stack always is caught.

**The parameter is a pointer to the area to build in, null for the heap (decided).** The owner: "have the hidden parameter include a pointer to the area to build in". The alternative was a flag for the heap and the two stacks. A counted region is one of many, so a flag would need a second parameter for it; with a pointer it is one more area and no calling convention changes. Measured in the throwaway build, a pointer against a flag, best of 40: seven of eight programs within 1 %, `tree_twice` 4 % slower (9 % more instructions).

**Direct calls pass the parameter (built; `docs/plans/result-areas.md`, part 1).** The `#frame` versions are gone. What I chose in building it:

- *A destination cell is in the result on every path that returns.* Otherwise it is on the heap. Without this, a loop that builds a cell and gives it up at each step, or a search of a tree that returns one of two results, leaves cells in the caller's area until the caller returns, and the stacks grow with the number of steps. The `#frame` versions placed one such case, two cells built before the choice between them; both are now on the heap.
- *A result has a count word, always.* A `#frame` version whose every caller only read the result left it out. The caller now uses such a result from behind the word on, so nothing counts it, as before; the cell is 8 bytes larger (`temps` without scalar replacement: 64 to 80 MB of frame cells over the run, all of them reused at each step).
- *The scope closes as soon as nothing that follows uses it (F5).* More results on frames means more functions with a scope, and a reset after the last call would keep a tail call from being one. A first version closed it only for a tail call to a known function; programs that ran before then overflowed the stack (`modes/frame_calls` has them). Two functions that call each other in tail position 3,000,000 times, each with a temporary, overflowed the stack before this change; they run in constant stack now.
- *A cell of the scope is not given to a tail call that may lead back to the function,* through closures and tables too.
- *A result whose callee passes its destination on is on the heap in a function that is itself reached again by a call not in tail position.* No function's text bounds the size of such a result: recursion builds it, or a chain of calls. On the frame, every level would hold its dead one: a recursion 20,000 deep with a tree at each step needed over 1 GB, against 2 MB on the heap. A first version looked only for recursion in the callee; a chain of functions that each build two of the next one's results then needed 563 MB against 3.7 MB. A call that another package's function or closure may make counts: of a closure given to it, or of an exported function. The price is that a divide-and-conquer function does not get its intermediate lists on its frame.
- *A function whose parameters fill the six integer registers of x86-64 takes no parameter for its result.* A seventh goes on the native stack, and LLVM keeps no tail call to a function that needs more of it than its caller has. A first version refused only a function that another one calls in tail position. Then a caller outside a `fip fn`'s region could change its verdict, against the owner's decision on compositional `fip` (Rule MM18.1.b). The price: a `fip fn` that keeps on its frame the result of a function with six such parameters is now refused (`E110`); the `#frame` versions accepted it.
- *An exported function has two entries where it takes the parameter:* its own, and the package's symbol, which passes null. With the symbol alone, a `fip fn` that calls a `pub fn` of its own package and keeps the result on its frame would be refused.
- *A `fip fn` may not use a destination it only passes on:* it may be the heap. Only its own scratch stack counts as no allocation.

**Lists and trees follow (built, 2026-12-23; `docs/plans/result-areas.md`, part 2).** Frame placement follows holes and fills, so a list built from its first cell on, or a tree built node first, lies in its caller's area. What I chose in building it:

- *What is known of a parameter is checked at every call.* A loop that fills the hole it is given cannot know where the cell with the hole is. The analysis first takes for granted that every argument is a cell of the destination, or the hole of one, and withdraws that where a call disagrees, until nothing changes. The checker of counted code does the same.
- *Not in what a `fip fn` reaches.* There nothing is assumed of an argument. A first version did, and a caller outside the region changed the verdict of a `fip fn`, against the owner's decision (Rule MM18.1.b). The price: a list that such a function builds from its first cell on is on the heap, as before.
- *The area is reset between large results.* Before that, a function that built and folded ten lists in turn needed ten times the memory it needs on the heap; now it needs the same. Lists whose lives overlap still all stay until none is used, up to a factor that the text of the function bounds (the plan has the numbers). **Accepted for now (owner, 2026-12-23):** ten lists of 1,000,000 elements, each mapped from the one before, which is read once more after that, peak at 346 MB, against 64 MB on the heap. The heap frees each list after its last use; the area is never empty between two of them. Where the old list is dead when `map` is called, frames cost nothing: 33 MB with them and without. So reuse of frame cells in place (F3) does not remove this cost, as the owner was first told. **Limit (owner, 2026-12-23, built):** a large result goes to the heap where another one on the frame is dead but cannot be freed yet. The ten lists then peak at 93 MB and run faster than on the heap; lists that are all in use at once stay on the frame (`docs/plans/result-areas.md`).
- *The rule against large results in a function that is reached again stays as it was.* A loop that hands its destination to itself in tail position does not fall under it. A list that is dead before the recursive call does fall under it, so it stays on the heap, though a reset before the call would do; no program of the corpora needs it.

## 2026-12-22: a copy of a function for a source its caller keeps (built)

Part 3 of `docs/plans/result-areas.md`, first step: a `map` over a list that its caller still uses counted, tested and released every cell of the list, and could reuse none. Rule PR8.2.a (`spec/memory_management.md`), `Kept.scala`.

What I chose in building it:

- A copy, not one convention for every caller: a function that only reads is borrowed for all its callers, but here a call on a last use must keep the version that reuses.
- A copy for each choice among the first two parameters that can have one, three at most for each version of the function, so that a call which keeps one list and gives the other away still reuses the second. Without a bound there would be one for each set of kept lists.
- A function that only reads has no copy of its own for the calls of ordinary code, which borrow as before (Rule PR8.2). With such copies too, no count of a program in `bench/runtime` changed, and five of those programs grew by 256 to 880 bytes.
- Only where a recursion walks the value. A function that takes a fixed number of cells apart would save that many tests a call.
- Not in the region of a `fip fn`: its verdict and the words of its refusals stay the source's.
- Uncharged, and none with `--no-specialise` or `--no-ownership-clones`. Machine code did not grow in all on the benchmarks and examples, but it can (`docs/plans/result-areas.md`, "Size"). If a real program grows like that, the copies should be charged to the budget.
