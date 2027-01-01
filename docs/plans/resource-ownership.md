# Resource ownership and deterministic cleanup

**Design draft · implementation-plan item 52 · 2026-12-21**

The goal is to let a library declare how to release a resource and let the compiler track who owes that cleanup. Opening two files creates two independent obligations, even if both use the same effect handler. Passing one file to a helper can move its obligation. Reading it can leave ownership with the caller.

## Decisions and scope

- Use compiler-recognized capabilities on data types. `Resource` requires a cleanup operation. `AffineResource` alone permits disposal when no other obligation requires cleanup. Both prohibit implicit duplication of ownership.
- A borrow leaves the obligation with the owner. A move transfers it to the recipient. Only terminal handling discharges it. An explicit release and automatic cleanup use the same release implementation.
- Generate `finally` semantics in the compiler. Each acquired mandatory resource gets exactly one terminal cleanup attempt on supported exits. Release may report failure. Continue with the remaining obligations without retrying the failed attempt. External success cannot be guaranteed.
- Parameterize resource effects by their handle type. The native package keeps `FileHandle` private and handles `File of FileHandle`. A mock package can use its own private `MockHandle` and handle `File of MockHandle`. Effect rows describe what code may perform. Rule E3.5 governs resumption per operation invocation. Neither counts open files.
- Keep ordinary data and existing ownership optimizations working. Resource safety must hold in every build mode, including generic code without specialization.

The snippets propose a surface for review. The compiler does not yet support these resource contracts or package visibility. Effect parameters on capabilities, parameter ownership annotations and the trusted terminal operation need decisions. The existing `std.io.FileSystem` convenience API has not been changed.

## Singular capabilities

The proposed `singular cap` modifier gives a capability at most one satisfaction per concrete data type, across all `of` arguments. Only the package defining the data type may declare that satisfaction. It must be unnamed and cannot be selected or replaced through `using`. Ordinary capabilities retain Rule 8.4.

For `Resource`, this means explicit and compiler-inserted release always use the same satisfaction. `Resource of E` extends `AffineResource`. A mandatory resource therefore satisfies both. Ownership obligations survive abstraction through a weaker bound.

For example, a helper taking `consume value: is AffineResource` and discarding it without cleanup can accept an affine-only value. Reject a call that transfers a mandatory resource to that helper, even through generic forwarding. A helper that only borrows the value or transfers ownership intact can accept either kind. Check this contract even when specialization is disabled.

## File example

```fixed
singular cap AffineResource

singular cap Resource of E extends AffineResource:
    fn release -> () with E

pub effect File of H:
    fn open(path: String) -> H with Fail of IOError
    fn read(file: H, count: u64) -> Bytes with Fail of IOError
    fn write(file: H, contents: Bytes) -> () with Fail of IOError
    fn close(consume file: H) -> () with Fail of IOError

// Private to the native implementation
data FileHandle:
    FileHandle(descriptor: u64)

FileHandle satisfies Resource of (File of FileHandle + Fail of IOError):
    fn release = File.close(self)
```

The same `H` connects acquisition to every operation. Independent anonymous capability bounds on the result and arguments would allow a caller to supply a different satisfying type (Rule 5.1.1). Under Rule E4.2 the native and mock effects are distinct. Two installations with the same `H` still need a handler identity rule. The resource bound on `H` depends on the cleanup contract and is omitted here. We also need a public entry point that lets clients run generic code without naming a private type (Rule 8.6.a). The examples below use the native package's private scope.

Here `E` stands for the cleanup effect row. The proposed `consume` parameter takes ownership. In particular, `File.close` receives the live obligation. Its signature alone cannot establish that a terminal attempt occurred. `release` has an implicitly owning receiver. Other resource parameters in this example borrow for the duration of a call.

The library must hide the constructor and descriptor from clients. Even two independently constructed wrappers around a copied integer could refer to the same external file. A native handler needs a trusted operation that accepts the owned handle, consumes the language-level handle and attempts to close the descriptor once. A mock handler needs an equivalent terminal action for its own representation. The following is pseudocode for the relevant handler clause.

```fixed
File.close(file) =>
    nativeCloseOwned(file)  // consumes file even if it raises Fail
    resume(())
```

Only the trusted implementation can perform this terminal action. Merely destructuring a wrapper or calling a function named `close` proves nothing about an external resource. For ordinary composite resources, move the owned parts to their respective terminal operations. Never schedule `release(self)` again on exit from its own implementation. Reject an implementation that relies on implicit cleanup of that receiver or recursively delegates the same obligation without progress. The trusted boundary and how a handler proves termination are open design questions.

```fixed
fn copy(source: String, destination: String) -> () with File of FileHandle + Fail of IOError =
    let input = File.open(source)
    let output = File.open(destination)
    let contents = File.read(input, 4096)
    File.write(output, contents)
```

This example copies one block. Under the proposed reverse-acquisition cleanup order, its exits behave as follows.

| Exit | Cleanup, in order |
|---|---|
| Opening input fails | None |
| Opening output fails | Release input |
| Reading or writing fails | Release output, then input |
| Normal completion | Release output, then input |

```fixed
fn acquire(path: String) -> FileHandle with File of FileHandle + Fail of IOError =
    let file = File.open(path)
    file
```

Returning `file` moves the obligation into the result. The callee emits no cleanup on that successful return. A caller that explicitly releases the result cannot use it again. A caller that keeps it until scope exit owes the cleanup effect even if it performs no explicit file operation.

## Compiler rules proposed for review

### Ownership and control flow

Track ownership per live value and owned field. A new binding can rename or move an owner, never create a second owner. A borrow cannot escape its owner, enter a longer-lived closure or survive destruction. Returning a borrow requires an explicit lifetime relationship or rejection. An owning closure inherits its captured obligations. A closure that consumes a capture may run at most once. Dropping an uncalled owning closure must clean its live captures.

Analyze paths through branches, short-circuit evaluation, guard failure, loops and calls. Merge ownership states at each join. If only one arm closes a handle, reject later unconditional uses and clean up only on paths that still own it. At a call, evaluate arguments in language order. Preserve cleanup for already evaluated owned temporaries if a later argument aborts before the callee takes responsibility. Specify a single transfer point at call entry. Track partial moves and failed pattern attempts without consuming a resource twice.

A container owns its resource elements. Moving a field leaves obligations for the remaining fields. Handle empty variants, partial construction, nested containers and mixed affine and mandatory fields. Derive structural obligations independently of explicit capability declarations. A containing type with custom cleanup must account for each owned part.

### Effects and cleanup

Generate the equivalent of nested `finally` blocks for normal returns and abortive effect exits. No source-level `finally` syntax is required. Establish an obligation only after successful acquisition. On scope exit, attempt release in reverse acquisition order for each resource still owned there, while its handler evidence is live. Moving a resource transfers its cleanup obligation. Keep a pending owned return value protected until delivery to the caller. If another cleanup failure prevents delivery, clean up that value too.

An explicit or generated release transfers ownership to the release implementation. It must reach a terminal attempt on every supported path, including through helpers. Reject a release that can abort before that attempt without safeguarding the obligation. The terminal operation consumes the handle even when it reports failure. Never retry it during unwinding. This contract permits fallible `File.close` without requiring a separate linear effect or changing Rule E3.5.

### Failure precedence and suppression

**First failure wins.** Preserve the original effect instance, payload and target handler while running cleanup. If the body succeeds, the first failure escaping a release becomes primary. Continue all outstanding cleanup. Attach subsequent failures escaping cleanup to the primary failure in occurrence order, including repeated failures of the same type. A failure recovered inside a release does not escape it.

The receiving handler must be able to inspect suppressed failures programmatically, including their effect identity and original typed payloads. Keep the primary `Fail of E` contract intact. For example, if a query raises `Fail of DatabaseError` and closing two files raises `Fail of IOError` twice, the database handler receives the original timeout and can inspect both I/O failures in close order. Neither close failure takes over the pending transfer. If the query succeeds and both closes fail, the I/O handler receives the first close failure with the second suppressed.

Use `Fail.suppressed()` inside the receiving clause. Existing handlers can ignore it.

```fixed
handle export(database, path):
    Fail.fail(error) =>
        let suppressed = Fail.suppressed()
        ...
```

The lookup reads the current clause's failure directly, without performing another effect. It returns an empty collection when there are no suppressed failures. A nested `Fail.fail` clause sees its own collection. After it returns, the outer clause again sees its original collection.

Save the pending outcome and its payload while each cleanup runs. Keep suppressed failures associated with that occurrence of the primary failure so unrelated failures cannot inherit them.

**Typed inspection (Rule E3.3.a).** `Fail.suppressed()` returns a `List of SuppressedFailure` inside the receiving prelude `Fail.fail` clause. Each opaque entry exposes its effect instance through `effectName()`. `payload()` takes its type from an expected `Maybe of E` and returns `Just` only for an exact match. An ordinary payload can be retained.

```fixed
fn asIO(e: SuppressedFailure) -> Maybe of IOError = e.payload()
```

For a resource-bearing payload, a matching projection borrows from the active receiving clause. The compiler retains ownership independently of the snapshot and cleans up even if the clause never reads it. Borrowed access ends before exit cleanup. An escaped snapshot retains ordinary payloads and names without extending resource lifetimes. Forwarding or re-raising a suppressed failure remains open.

### Handler identity and limits

**Handler identity deferred until library development.** Revisit this with two installations of `File of H` for the same `H`. Compare a logging handler that forwards reads with two handlers that manage independent descriptor tables. Decide which operations may be intercepted, where cleanup runs and whether handles may outlive their acquiring handler. Confinement and retained evidence remain open options.

Check cleanup on discarded continuations as well as resumed ones. Specify progress guarantees for suspension and divergence, panic unwinding, cancellation and nested cleanup before claiming guarantees on those exits. Process termination and external device failure require explicit limits.

Include inserted cleanup in effect inference, package signatures, cost and `fip` checks, ordering, and optimization legality. Reconcile effect inference with ownership analysis before final row checking. Cleanup must remain observable even when the value is otherwise dead. Reference counting alone cannot determine when effectful cleanup runs.

### Generic code and abstraction

Infer borrow, move, duplication and disposal requirements from visible bodies. Require explicit contracts or trusted summaries at opaque boundaries. Export verified requirements for callbacks, capability members, handler operations and generic functions. Check implementations against the advertised contract. Reject an unconstrained duplicating use on a resource, including through aliases, witnesses, generic containers or a closure that may be invoked repeatedly. An identity function can move a resource without cleanup.

`Clone` controls explicit cloning today. Its absence alone does not prevent sharing through reference counting. Forbid deriving or invoking a clone that duplicates ownership. A library may expose an explicit effectful operation that acquires another independent resource. Protect private representations from reconstruction through patterns, derived operations, serialization and generic code. A second satisfaction must never weaken a type's resource obligations.

## Proposed implementation sequence

1. **Settle the contract.** Decide on effect-row parameters, ownership syntax and defaults, the trusted destruction boundary and supported exits. Specify capability coherence and compatibility with ordinary generic code.
2. **Check ownership on typed code.** Infer function summaries, validate borrows and transfers, and diagnose double consumption, escape and invalid joins with both source locations. Start with explicit release and normal returns.
3. **Elaborate cleanup.** Lower nested `finally` semantics to explicit control-flow exits, preserving pending results and failures across fallible releases. Recheck effects, termination and handler evidence. Add abort cleanup before enabling implicit release for fallible operations.
4. **Preserve guarantees through lowering.** Carry obligations through closure conversion, specialization, handler lowering, ownership inference and reuse. Keep semantic cleanup distinct from memory reclamation. Verify native and supported alternate targets.
5. **Publish and migrate.** Document the approved syntax, interface metadata, diagnostics and runtime limits. Provide the file API alongside the existing convenience operations and record any migration separately.

## Acceptance checks

Use a recording handler with distinct resource IDs. Assert the exact event sequence, including one terminal event per acquired mandatory resource, rather than relying on allocation counters. Compare default builds with specialization, fusion and ownership optimizations disabled.

- Exercise two files, repeated reads, early release, return, nested transfers and failure at each acquisition or operation. Verify reverse order and no cleanup for failed acquisitions.
- Inject failures in explicit and implicit close, both closes together, and a write followed by failing closes. Assert one attempt per acquired handle, continued cleanup and no retry. Check an owned return value whose delivery is interrupted by cleanup failure.
- Verify the receiving handler can inspect the primary payload and every suppressed payload in order, including different `Fail` instances, repeated types, nested cleanup and an empty suppressed list. Check that nested `Fail.suppressed()` lookups preserve the outer collection and that locally recovered failures and unrelated later failures remain separate.
- Accept native and mock implementations with private constructors. Reject external construction and passing a mock handle to a native operation. Run the same generic client with each implementation.
- Reject foreign, named and duplicate satisfactions of a singular capability, including duplicates with different `of` arguments. Reject `using` selection for singular capabilities and keep ordinary capability selection working.
- Reject double close, use after move, escaped borrows, copied owners, forged handles, recursive release and an unverified terminal handler. Verify that changing a binding name cannot bypass a check.
- Cover branches with different ownership states, false guards, abort during argument evaluation, partial moves, container destruction, unused closures, repeated callbacks, handler shadowing and discarded continuations.
- Check inferred cleanup effects through generic wrappers and opaque interfaces. Verify that a caller cannot silently discard a mandatory resource via an affine bound. Check that ordinary shared data retains existing behavior.

## State of the implementation (frontend)

Built: `singular cap` and `pub singular cap` (`Trees.CapDecl.isSingular`), `consume` parameters (`Trees.Binding.isConsume`), both contextual words; an effect row as an `of` argument (`Resource of (A + B)`, `Trees.EffectRow`, a `Type.TupleType` of effect references); the prelude's `AffineResource`, `Resource of E extends AffineResource` and `effect Cleanup of T`, appended after the prelude's other declarations; release bodies and calls checked against the substituted row; row arguments validated wherever a capability is written, in satisfactions and bounds (`Satisfaction.checkWritten`, `Resources.rowParams`; `T010` for a non-effect, `T001` for an unresolved name; effect aliases expanded by the Namer; `()` and parameterized effects accepted; Rule E8.4.a); structural expansion of a performed `Cleanup of X` (`fixed.typer.Resources.cleanupRow`, Rule E8.4.b) as a per-data-type fixpoint over each type's own parameters, so nested repeated data, recursion and swapped or growing arguments terminate without losing effects (an unsettled row stays `Cleanup of X`); singular coherence, `E066` (Rule 8.4.e). Ownership inference and checking, inferred `Cleanup of T` rows and generated cleanup belong to the analysis and backend slices. Named satisfactions and `using` are not built (`P099`), so singular capabilities need no rejection there yet.

## State of the implementation (analysis)

Built (`fixed.qtt.Ownership`, run inside `QuantityPhase`; `QuantityTable.ownership`; `OwnershipSuite`): per-parameter modes inferred from visible bodies to a fixpoint across functions, prelude included (Rule Q7.6): `identity` transfers, `exchange` transfers both, `duplicate` duplicates, an ignored parameter borrows with no cleanup, `discard(consume x: T)` disposes and needs `Cleanup of T`. Only values whose type is or holds an `AffineResource` (directly, through `Resource`, or through fields) or mentions a type parameter are tracked, so ordinary data keeps its behavior. Checked, as `E072`: use after move and double release of a concrete owner (through renaming too), a concrete owner given to a duplicating parameter (nested containers and generic forwarders included), a closure or handler clause that consumes a captured concrete owner, a mandatory resource given to an imported affine-only disposal, and a `release` that re-releases `self` or leaves owned fields of `self` undischarged; as `E085`, an escaping closure capturing a borrowed owner; as `E080`, a cleanup (exit, drop, branch join, or a callee's `Cleanup of T` instantiated at the call and expanded structurally) whose effect neither the written row nor an enclosing `handle` provides. Inferred `Cleanup of T` needs no written row; a written one is read from the source row. An affine bound does not weaken cleanup: `consume x: T is AffineResource` still needs `Cleanup of T`, so a mandatory instantiation needs its release effects. Tabled for the backend: exit cleanups per scope (reverse acquisition order), dropped values, branch-join cleanups, call-site cleanup evidence with its plan (`TypeCleanup`: release, evidence, structural with recursive back edges, none), and the identifier at which each obligation moves; summaries are exported through `OwnershipTable.summaries` and imported contracts are read through `Ownership.withImported`.

Selection moves only the selected part. Using the whole owner afterwards, leaving obligations behind or moving different parts across branches gives `E072` for a concrete owner. A polymorphic split that cannot be discharged marks the source parameters duplicating. Named function values retain their ownership restrictions through aliases and are checked at instantiation, including whether the function type exposes required cleanup evidence.

The compiler follows `extends` when checking ownership and choosing a release body. A type satisfying only `Closeable` inherits the obligations of `Resource of Console` when `Closeable` extends it. Explicit and inherited paths may share a release implementation. Conflicting arguments, competing bodies and attempts to add a singular satisfaction to a foreign type give `E066`, including through a child capability.

The bodies of all members of capabilities are walked since 2026-12-28 (`Walk.member`; `spec/quantities.md` Rule Q7.6.c; `modes/resource_members.fixed`, `modes/resource_members_abort.fixed`). Before, only `release` was: a resource that another member's body acquired was never released, and nothing reported it. The same work closed two more faults. A temporary that a member's call, an operator, a field selection or a `match` borrowed was never released (`CleanupPlacement.withTemporaries`). The elements of a container that a `fold` or a `map` gave to a function were released twice: by the function and with the container.

Operands that wait are owners since 2026-12-29 (`WalkMoves.operands`; `spec/quantities.md` Rule Q7.6.0; `modes/resource_waiting.fixed`). Before, the backend cleaned such a value where it could, and nothing said where it could not: a build with `--no-specialise` and a function of a package lost it without an error, the row did not name the effects of its release, and a `multishot` operation released it twice. The backend holds a value now only where the analysis finds an abort after it (`OwnershipTable.waits`).

A member takes `Cleanup of T` for each type parameter of its own since 2026-12-29 (owner's decision; `Cleanups.memberCleanups`, `Walk.cleansFor`, `qtt/Holding.scala`; `spec/quantities.md` Rules Q7.6.c, item 4, and Q7.6.c.1; `modes/resource_members.fixed`). So the results that a member holds are cleaned at an abort, also in a `map`, `unfold` or `fold` that the compiler makes. The programs that tested it showed more faults, closed in the same work: a `fold` released its `init` twice where that was an owner; `foldMap` lost what it had combined; a derived `map` lost the owned parts that it does not map; `head`, `tail` and `orElse` handed on a part that they only borrowed; `par`, `parMap` and `parFoldMap` lost the results of earlier lanes, or ran in order without a word (now `E113`); a temporary under a type ascription was not released.

What the analysis still does not see:

- The bodies of the prelude's members: what they do with an owner is known by name (`Walk.partsTo`). An `Array` of resources is not built: `B005` where the element is known, `E085` at a call that gives a resource to a type parameter which the function, or one it calls, keeps in an array (2026-12-29, also across packages; before, such a program compiled with `--no-specialise` and never released them).
- `par` with a result that needs a release, before a lane that can abort: refused (`E113`), as a fork has no release after its lanes have joined.
- A package without a `Resource` of its own, with a member's body that drops a value of a parameter of its type: a program that gives it a resource for that parameter gets no error.

A closure that leaves the scope of an owner it reads is `E085`, whatever takes it out, as the row of its type names the owner ([P15](../decisions/P15-reading-an-owner.md), `typer/OwnerReads.scala`, 2027-01-01). A use of one after its owner moved is `E072`. Where the owner is of a type parameter, the function takes no resource there. A value of type `Self` in a default body is followed in the same way, so a default body that returns `self`, or a closure that reads it, takes no resource, in a direct call and through a bound. A default body that drops a value of type `Self` takes no resource either, as it has no cleanup for one (`WalkBase.unreleased`). A value that only a bound names, `is Optional of H`, is followed as the data type that stands for the bound (`qtt/Representation.scala`, which the analysis and the backend share; `spec/quantities.md` Rule Q7.6.e; `modes/resource_bounds.fixed`). A function records each member that it calls on a value of a type parameter (`FnSummary.uses`, `memberUses` in a package interface), and the call that gives the type looks at the body that runs there, or at what the result can hold where no body is known (`Walk.used`). Remaining work also includes automatic cleanup of leftover fields, owning and run-once closures, polymorphic values without a tracked source parameter and resumable operation parameters. A call in a member's body passes the cleanup evidence that its callee takes (`Cleanups.callRow`; `modes/resource_parse.fixed`).

## State of the implementation (packages)

The interface exports ownership modes, `consume`, affine-only restrictions, result ownership, cleanup requirements and `singular`. The loader reconstructs the defining package's effect imports so a `Resource of Console` satisfaction still refers to `std.io.Console`. Hidden witnesses, capability tables and effect evidence precede the source parameters in Core. The exporter omits these hidden positions from source-level demand and escape facts. The package content hash covers these facts. Rebuild older provisional interfaces before importing them. A `pub data` type's satisfaction of `Resource` or `AffineResource` is exported whether it is `pub` or not: an importer releases such a value and may not copy it, and only a `pub` one lets it call `release` by name. `OwnershipInterfaceSuite` checks downstream calls, contract validation and single- and multi-effect cleanup rows.

## State of the implementation (backend)

Before the typer removes unused effects, it includes effects performed by generated cleanup. A private function whose only use of `Console` comes from a release must still expose that effect to callers. A closed executable without a `Resource` satisfaction can omit inferred cleanup evidence. Exported functions and packages with dependencies retain the open calling convention.

Structural cleanup reuses a closure for exact recursive types. If changing type arguments exceed the lowering limits of 64 nested closures or 4096 type nodes per instantiation, the compiler reports `B005`. Generating a finite routine for arbitrary polymorphic recursion remains open.

### Cleanup evidence and structural release

For `H of T` with a release row of `Console + Cleanup of T`, the checker substitutes the actual argument before computing effects. Releasing `H of String` requires only `Console`. Releasing `H of R` also requires the effects of cleaning `R`. Explicit and implicit releases use the same evidence, including across package boundaries.

If a release row requests its own cleanup evidence, directly or through another release, the compiler reuses the closure under construction. Requesting evidence alone does not call the release. The totality rules still apply to actual calls.

The checker expands up to eight nested cleanup requests along a path. Beyond that limit it keeps the unresolved `Cleanup of X` requirement, so a missing declaration gives `E080`. The backend reports `B005` when generating new evidence for a type deeper than 16 levels. These limits can conservatively reject finite programs.

An explicit release in `fn close(consume x: T is Resource of E) -> () with E = x.release()` uses one inferred `Cleanup of T` closure. The same rule applies when the bound reaches `Resource of E` through `extends`. Callers supply the closure under their current handlers. Shared code and specialized copies use the same calling convention.

The typer solves a mixed capability row before checking the call's effects. For `Resource of (Console + E)`, it matches `Console` and assigns all remaining instances to `E`, including the empty row when `Console` is the only effect. `ResourceTypingSuite` checks missing effects and distinct instances. `ResourceCleanupRunSuite` checks direct and forwarded releases in both compilation modes.

When a function value takes `Cleanup of T` but the expected callback type names the concrete release effects, the compiler adapts the evidence at invocation. For example, a callback accepting `Tagged` with `Console + Tag` supplies its `Tag` handler to the cleanup closure for `Tagged`. The two closures take different arguments. `FunctionValueCleanupRunSuite` tests direct and aliased values under different handlers.

An explicit `x.release()` through a capability table passes the handler evidence of the concrete release row between the member witnesses and the receiver. The compiler follows `extends` with the bound's type arguments to find that row. `ResourceCleanupRunSuite` exercises both direct and inherited bounds with specialization disabled.

Each written or inferred `Cleanup of T` occupies one slot in the callee's row (Rule CM4.3). Inferred slots follow the written effects in type-parameter order. When `A` and `B` have the same actual type, the caller still supplies both slots. The types at a call are those that the typer solved there (`TyperState.solvedAt`, 2027-01-01). Before, the analysis read them off the callee's type, which has no `A` for `C is Folding of A`, so such a call was `B002`, or `E114` at a constant. Where the bound of the argument does not name the element (`D is Folding`), the typer has no type to give: an instance takes it from the type it is built at, and a cleanup of such an element is `E080`, since no caller can pass its evidence. A nested function's slots are inferred like those of a top-level one (2027-01-01); before, one that dropped a value of its own type parameter released nothing. A generic function used as a value forwards the slots its arrow carries and builds missing closures at the instantiation. Cleanup evidence alone does not force `Steps` to specialize a function. A function type that owns type parameters (`spec/type_system.md` Rule 5.1.4) has a slot for each of them, last in its row and in their order; the call that picks the types builds the closures.

A concrete resource's closure runs its `release` body with the effect evidence available in the cleaning scope. A type parameter forwards its caller's closure. Plain data and affine-only values need no action. Structural closures select the active variant and clean fields in reverse order. A written tuple parameter uses the prelude pair's plan, including nested components.

A failed field release leaves the remaining fields scheduled. Each subsequent attempt saves the pending failure, runs under `Catch` and restores the primary outcome. A list cleans its tail first, so the first recursive call needs no saved failure. Other recursive fields can require one saved failure per level. `StructuralCleanupRunSuite` covers nested containers and a list of 300 failing elements.

### Ownership during evaluation

`OwnershipTable` determines where cleanup runs. The backend protects function and lambda parameters, block locals, case binders, branch joins and locals inside `release`. A release body never schedules another release of `self`.

- **Before transfer.** `Cleanups.untilMoved` protects an owner from acquisition through the move recorded by `movedAt`. An abort between field moves releases only the parts still held. Owners that remain live across a branch or call join the same reverse-acquisition order.
- **During argument evaluation.** `protectedArgs` holds transferred values and borrowed temporaries while evaluating later arguments, constructor fields and collection elements. An abort releases held values in reverse order. Borrowed aliases stay with their existing owner.
- **At call entry.** Ownership passes to the callee. The caller retains borrowed temporaries until the call ends. `AtCall` distinguishes an abort during operand evaluation from an abort inside the callee, including for binary operators.
- **On discard.** `droppedValue` releases discarded statements, `let _` values and wildcard parts immediately. If the release aborts, enclosing pending owners still run in reverse acquisition order. For a wildcard part, `Lower.fields` (and `Decision.bindRow` across the columns of a `match` row) first loads every field the pattern binds or drops, and the drop protects the siblings still owned: binders bound before it and parts not yet bound, other dropped parts included, through `held` (`Cleanups.siblings`, `boundOwners`, `holding`). A guard binds with `drops = false`, so the drops run once, when the case is taken, in the tree and the row-by-row lowering.
- **Before result delivery.** `delivering` protects a result while exit cleanups or borrowed-temporary cleanups run. If a cleanup aborts, the scope releases the undelivered result once, after those attempts. A body that aborted produced no result to clean. A delivered result belongs to its receiver.

The analysis checks cleanup effects at abortive operations, calls and cleanups. It includes open row variables, instantiated method rows and written or inferred `Cleanup` requirements. A handler clause runs in the enclosing invocation, while a lambda starts another. A handler that catches a concrete abort protects owners acquired before entering it. Borrowing and duplicating parameters acquire no cleanup obligation. A missing concrete effect gives `E080`. Generic forwarders can infer `Cleanup of T` even when their successful path returns `T` unchanged.

The native tests cover these boundaries in `MoveAbortCleanupRunSuite`, `ScopeAbortCleanupRunSuite`, `ArgumentAbortCleanupRunSuite`, `PendingAbortBoundaryRunSuite`, `WildcardSiblingCleanupRunSuite`, `GenericAbortCleanupRunSuite` and `ResultDeliveryCleanupRunSuite`. `ResourceCleanupRunSuite` and `FunctionValueCleanupRunSuite` exercise evidence passing.

### Failure records and snapshots

The receiving clause owns a caught abortive payload. An explicit `return(p)` clause owns the successful subject result. Both use the same move checks, wildcard drops and exit cleanups (Rule Q7.6.a, `PayloadOwnershipRunSuite` and `ReturnOwnershipRunSuite`). Without a return clause, the subject result passes straight to the caller.

**Implemented 2026-12-21.** If the body raises `Fail.fail(H.H(1))` and a release raises `Fail.fail(H.H(2))`, the receiving clause owns the first handle and the compiler retains the second. When both remain live at clause exit, release 2 precedes release 1. `SuppressedPayloadRunSuite` checks actual releases with and without lookup and on abortive exits.

`Handlers.taken` takes the suppressed failures out of the caught one before that is freed. `Cleanups.releaseObligations` walks them, the last first, and attempts the cleanup of each payload once. An abort during cleanup preserves an existing primary failure and protects any result awaiting delivery. Rule 7.4.h.1 covers dependencies on further releases, including mutual cycles. The current checker assumes no structural decrease for implicit edges.

`fx_abort` takes the effect instance, payload and value witness, and makes one counted cell of them (`spec/memory_management.md` Rule MM14.2). The witness says whether the payload is a reference, which the cell then owns. Immediate bits, arithmetic failures and decode offsets need no reference release. `fx_abort_suspend` and `fx_abort_resume` preserve the first failure and attach later failures to it, including nested failures; the cell's chain has the last first, and a clause reads them in occurrence order. `fx_abort_rejoin` propagates a pending abort past the scope's continuation.

**Inspection.** When a receiving clause uses `Fail.suppressed()`, `Handlers.suppressedSnapshot` builds one owned list before `fx_abort_caught_end` frees the caught failure at clause entry. Each entry is the suppressed failure's own cell, shared, with its payload and tagged effect instance; it keeps the failures suppressed before it. Repeated reads share the snapshot. A nested clause gets its own snapshot, and either list can outlive its clause. The caught failure can therefore go before the body runs, even if the body aborts.

`effectName()` uses the program's table of known instance names. `payload()` compares exact instance tags before sharing the payload. An untagged failure of the requested effect exits with status 104. Reading suppressed failures forces concrete versions of generic `Fail of T` perform sites. A projection without a lowerable instance gives `B005`. See Rule E3.3.a, `SuppressedLookupSuite`, `SuppressedLookupRunSuite` and the two `SuppressedFailure` suites.

Forwarding or re-raising suppressed failures and `Show` or `Eq` for entries remain open.

### Suppression across boundaries

`FnSummary.suppresses` carries possible resource payloads across partial handlers and forwarding functions. The compiler computes these summaries to a fixpoint and substitutes generic arguments at calls. If an inner handler catches only `Fail of H`, the outer string clause still releases any suppressed handle. Generic receiving clauses may need concrete versions even with `--no-specialise`.

Package ownership contracts encode suppressed instances and their payload types with defining module identities. They also record which type parameters a function uses for borrowed projections. Importers validate the operation and its payload type before using these facts. A downstream package must list the dependency that defines a transitive payload type. The producer currently reports `E085` if an exported suppression requires a private type; a private `Resource` satisfaction is no obstacle, because the interface lists it and importers release through it. A public release has a compiled entry point even with `ship-bodies` disabled.

The totality checker follows stored components after substitution. A phantom argument alone adds no dependency. The `Phantom of H` regression runs without `Diverge`. An unknown parameter may conservatively reach every release.

Native packages derive instance identities from qualified names and type arguments. The compiler checks for conflicting identities within a module and the linker checks across modules. In the two-package regression, the library closes handle 2 while a string failure is pending. The application catches the string and releases handle 2 exactly once. A separate generic package test verifies that `Cleanup of String` requires no extra effect and that explicit and scope-exit releases both call the defining package.

### Remaining backend gaps

An unknown callback can also hide a generic payload from the static summary. The runtime stops with status 105 if an owned suppressed payload has no matching release plan. Polymorphic recursion requiring unavailable concrete versions can report `B005`.

Direct field selection is limited to single-variant types by `Members.field` (`T001` otherwise). Multi-variant data uses pattern binders, which have their own cleanup plans. If field selection expands to multiple variants, extend partial-move cleanup to dispatch on the variant first. A block argument is held by the same rule, but the backend does not yet lower a `do` block in argument position, so no test covers it. A `match` row whose subpatterns are all wildcards across every row loads no field (`width` 0); such a row binds nothing, so the analysis records no drop there and the arm cleans the scrutinee whole.

Splitting one supplied row between multiple unconstrained row variables is unresolved. Owning closures remain open.

## Related rules

[Implementation plan, item 52](implementation-plan.md) · [Quantities and ownership, §§4 and 7](../../spec/quantities.md) · [Effects, §§3.5 and 7](../../spec/effects.md) · [Borrowing and handlers, §§13–14](../../spec/memory_management.md) · [Clone, §4.11](../../spec/stdlib.md) · [Interface tier, §7.1](../../spec/compilation_model.md)
