{%
laika.excludeFromNavigation = false
%}

# Design Manifesto

> Just as Quine showed that logic does not need bound variables,
> Fixed shows that programming does not need bound data types.

This page says what Fixed is for, which decisions follow from that, and what
each of them costs. The [tour](tour.md) shows the language as it runs today.
Here we describe the aim, and we say where the compiler has not reached it
yet. The rules themselves are in the [specification](type_system.md).

## What we are aiming for

1. **Describe what values can do, not how they are represented.** Programs
   state the capabilities they require. The compiler chooses a suitable
   representation and manages layout, ownership, borrowing, and parallelism.
2. **Keep routine bookkeeping out of the source.** The compiler handles
   bookkeeping and derives operations that follow from a data type's structure.
3. **Use proof to guide both correctness and performance.** Checks shown to be
   unnecessary should not appear in the generated program; checks that may
   fail should be visible in the type. The language may impose constraints when
   they help the compiler and prover make reliable decisions.
4. **Support general-purpose programming at large scale.** Packages compile
   once, and code written against capabilities remains valid when a type's
   representation changes. Programs should also be competitive with those
   written in systems languages. The [benchmarks](benchmarks.md) show where
   Fixed meets that goal today and where work remains.
5. **Make the compiler's work legible to people and tools.** Compiler output
   should be useful at the terminal and accessible to automated tools through
   the same interface.

## Capabilities come before data

Many functional languages ask programmers to choose a type such as `List`,
`Vec`, or `Either` early. That choice may not compose well with later needs, or
may prove inefficient; changing it can require rewriting the program. John De
Goes made a related argument in ["The Death of
Data"](https://degoes.net/articles/kill-data): programs should ask for the
operations they need. W. V. O. Quine made a similar move in logic. His
[predicate functors](https://en.wikipedia.org/wiki/Predicate_functor_logic)
combine predicates without naming their variables.

A capability is a predicate over types. Fixed uses operations analogous to
Quine's to combine capabilities:

| Quine | Fixed |
|---|---|
| Cropping: hide a variable | return `is Sequencing`, and name no type |
| Padding: add a variable that says nothing | a phantom type parameter |
| Permutation: change the order | `A + B` is `B + A` |
| Reflection: make two variables one | `N is Numeric` used for two parameters |
| Composition: join predicates | `extends`, and `+` in a bound |

This applies tagless-final encoding to an entire language. Programs are
written against interfaces; the compiler interprets those interfaces for the
chosen representation.

The `data` construct remains as a way to teach the compiler new representations.
It declares the shape of a type—a GADT describing how its parts relate—through
variants and fields, without specifying a layout.

More: [Capabilities, not data](cookbook/capabilities-not-data.md).

## Representation choices preserve program behavior

The compiler may choose among representations and implementations, but that
choice must not change a program's observable behavior. This principle has
several consequences:

- Operations such as `show`, `==`, and `clone` require an explicit bound. A
  default `show` could format a list and an array differently, allowing a
  program to observe which representation the compiler selected.
- `inspect` and `trace` may print values without adding an effect, because a
  program cannot read their output.
- Measurements may guide the choice among implementations that are already
  correct. A check can be removed only when it is proved unnecessary or
  explicitly assumed unnecessary.
- Parallel execution must produce the same result as sequential execution,
  including the failure that is reported.
- If a capability has more than one candidate, with distinct results or effects, the program must disambiguate which
  candidate is selected.

This last rule can require additional annotation. A type may satisfy a
capability in more than one way, so the intended implementation must sometimes
be named. The `using` syntax is specified but not yet implemented. Types that
give different results may also compete for one value: a `Decimal` may be a
`BigDecimal`, which keeps every digit, or a `Decimal64`, which keeps sixteen.
The program then chooses by the type of the values it builds, by a pin in the
lock file, or by asking for `ExactDecimal`; the compiler does not choose for it.
The compiler learns that the results differ from the effect `Rounding`, which a
program's own types can declare too.

## Structure instead of recursion

Functions terminate unless their type includes `with Diverge`. If a function
may not return, that behavior must be explicit in its type.

The compiler derives `fold`, `para`, and `unfold` from a data type's structure.
These operations follow the structure of finite data and therefore terminate.
For lists, folds use bounded stack space and can fuse with the code that builds
the list. The prover can reason about a fold as a single step. Recursive
functions require separate evidence for these properties.

Fixed therefore favors folds. Explicit recursion must be marked `rec fn`, and
the compiler warns when it is used. The long-term design may exclude general
recursion.

Some cases remain difficult to express with folds:

- algorithms where two structures decrease in turn, such as merging sorted
  lists;
- traversals indexed by an integer and guided by a proof, such as following
  parent links in a tree stored in an array.

More: [Recursion schemes](cookbook/recursion-schemes.md).

## Effects are explicit and handled explicitly

Input, output, failure, division by zero, overflow, and rounding are effects. Function
types list the effects a function may perform. Handlers interpret or remove
those effects, without requiring layers of monadic abstractions.
The prover helps the compiler eliminate an effect whenever it can establish
that the effect cannot occur.

- **Overflow is explicit.** Arithmetic neither wraps silently nor terminates
  unexpectedly on overflow. When the prover establishes that a result fits,
  the overflow effect is eliminated. Wrapping arithmetic is requested with
  `wrappingAdd`.
- **Rounding is explicit.** A floating-point sum is the nearest value the type
  has, not always the exact one, and the function's type says so with
  `Rounding`. It is a mark: it costs nothing when the program runs. Code
  without it gives exact results.
- **Related effects share a name.** `Arithmetic` stands for overflow, division
  by zero, and rounding together, so numeric code declares one name instead of
  three. A program names its own groups in the same way.
- **Effects specify how often a handler may resume.** The default is at most
  once. This allows an effect to compile to a returning call or an exit jump,
  while preserving ownership guarantees. Operations that may resume multiple
  times, such as a search that explores every answer, must request `multishot`
  and pay its associated cost.
- **Effect lists are part of function types.** A higher-order function inherits
  the effects of the function it receives. As a result, `map` does not need a
  separate version for each effect set.

One consequence is that a generic function over `Numeric` declares
`with Arithmetic` even when called with floating-point values, which cannot
overflow, or with integers, which are never rounded. Its type remains the same
for every caller.

More: [Effects and handlers](cookbook/effects-and-handlers.md).

## Proofs, assumptions, and open claims

A law is written alongside the code it governs, and the compiler attempts to
prove it on every build. Proofs constrain program behavior by establishing
which outcomes are permitted. A claim the prover cannot establish remains
**open**: it is reported and counted, but cannot justify a compiler decision.

Each property has a clear evidence status: proven, accepted as an explicit
assumption, or falsified by a counterexample. Property-based testing can help
find counterexamples, but cannot establish a proof.

- **Knowledge is expressed in Fixed.** To provide a fact for the prover, write
  a law in the program rather than changing the compiler.
- **Proof results are independent of machine speed.** The prover's budget is
  measured in steps rather than time, so the same build does not pass on one
  machine and fail on another due to runtime limits.
- **Assumptions are explicit.** The programmer writes `assume prop`, and the
  report identifies the assumption. The compiler does not introduce
  assumptions implicitly.
- **Property-based testing helps find counterexamples.** It checks generated
  cases against a property and can reveal a failure; a passing run does not
  change the property's status to proven.
- **Testing is not proof.** A search that finds no counterexample leaves the
  property unproven. (`fixed falsify` is planned.)

Routine arithmetic should require no additional proof from the programmer.
Proofs for more complex laws, whether written by a programmer or an agent,
remain proposals until they are evaluated.

More: [Properties](cookbook/properties.md).

## Soundness and resource guarantees

Fixed does not trade soundness or consistency for perceived efficiency. The
compiler must preserve program behavior, and it checks the resource guarantees
that its optimizations depend on.

Values are immutable. When a value has no other owners, the compiler can update
its storage in place without changing the program's behavior. Shared values
can be read by multiple threads without a lock.

The compiler infers both how often each binding is used and who owns each
value. These are separate properties: a binding used once may refer to a value
that has other owners. Programs do not annotate either property, including at
package boundaries. Fixed has no garbage collector; memory is managed with
stack allocation where possible and reference counting where necessary.

When a function or operation requires a particular resource guarantee, the
compiler checks that requirement. A `fip` function that would allocate is
rejected, as is a `par` call that cannot be split across threads. Explicit
recursion must be marked `rec fn`; the compiler permits it but does so with a warning.

More: [Memory management](memory_management.md).

## The package is the boundary

A package is compiled once, and its users link against the compiled package.
Declarations remain private unless marked `pub`. A function's calling
convention is determined by its interface rather than its body, so changes to
the implementation do not break callers. When users depend on a value only
through its capabilities, its representation can change without changing
their code.

Generic code has one implementation that works for every type. The compiler
may add specialized versions for selected types, within a defined budget.
Specialization may change performance or layout, but not the program's result.

More: [Compilation model](compilation_model.md).

## Inference and derivation

The compiler handles bookkeeping and derives operations that follow from a
type's structure. Programmers write the behavior that cannot be inferred.

- **Bookkeeping is inferred.** Programs do not specify a value's layout,
  ownership, or deallocation.
- **Operations follow from structure.** Declaring a type's shape provides
  operations to construct it, deconstruct it, and transform its elements
  (`unfold`, `fold`, `para`, and `map`), along with `==`, `compare`, and `show`.
- **Derivations can be extended.** A member defined once over a type's fields,
  such as a printer or hash, can be derived for data types whose fields support
  that member.

Behavior that cannot be derived remains an ordinary, readable function. The
standard library follows the same order: derive a member when possible,
otherwise implement it in Fixed, and use the runtime only for operations Fixed
cannot express. Syntax macros remain possible, but are considered after these
options.

More: [Derivations over the
fields](cookbook/recursion-schemes.md#derivations-over-the-fields).

## Compiler feedback for people and agents

Each error includes a code and source location, with a suggested fix where
available. These diagnostics give programmers and agents concrete guidance
for locating and resolving issues. When several valid options exist, the
compiler presents them and leaves the choice to the programmer or agent.
Fixed is deliberately strict: its types and compiler checks constrain agent
changes to explicit, reviewable behavior while giving agents clear feedback
to make progress.

The compiler also reports its own work: allocations, copies, parallel
execution, effects it can eliminate, and the number of states in a type.
Reports are available as text and JSON, and each class of error has a distinct
exit code. People and agents use the same interface to inspect the compiler's
guidance and reports.

The language keeps a compact syntax: every construct is an expression, with
no statements, semicolons, references, or layouts.

## Link-time optimization across abstraction boundaries

Each capability narrows the set of representations that can satisfy a type.
`Folding` permits many representations; `RandomAccess` together with `Sized`
points toward an array. Programs guide performance by stating the operations
they require.

The package that declares an abstract type cannot know how the rest of the
application will use it. Choosing a representation would require compiling the
entire application at once, which does not scale. Instead, each package is
compiled **once**, into code that supports every permitted representation.
The application selects a representation at link time. That choice is recorded
in a lock file, where it can be reviewed and pinned. Changing the choice does
not require recompiling packages.

*Today*, the compiler makes some choices while lowering source code and others
when linking packages. Choosing across all compiled packages is not yet
implemented.

More: [Application link](compilation_model.md).

## Deliberate language exclusions

- **Mutable state and references.** In-place reuse is an optimization with a
  contract, rather than a feature exposed to programs.
- **Source-level layout declarations.** Programs state required capabilities
  and inspect the compiler's representation report.
- **Whole-program compilation.** Packages compile independently and link at
  the application boundary.
- **A built-in scheduler, `async`, and `await`.** Tasks and channels are
  modeled as effects and handled in Fixed. The handlers exist; a scheduler
  built on them does not.

## Principles for language development

- **The specification directs the language.** The compiler implements it
  incrementally as development progresses.
- **Decisions record alternatives and rationale.** The
  [decision records](https://github.com/Constructive-Programming/fixed/blob/main/docs/decisions/README.md)
  document the options considered so decisions can be reviewed and revised.
- **Measurements can change a decision.** We previously stored every value
  wider than 64 bits behind a pointer. Measurements on an MRI reconstruction
  showed the cost, so we changed the design: runtime fell from 6,355 million
  cycles to 2,621 million.
- **We prove models and test implementations.** [Lean proofs](proofs.md) cover
  small models of memory, lanes, and layouts. They do not prove the compiler
  implementation itself.

## Specified, not yet implemented

The following features are specified but not yet implemented, or have only
partial compiler support:

- representation selection across separately compiled packages;
- `using`, which selects among multiple ways to satisfy a capability;
- the `fixed falsify`, `fixed test`, `fixed bench`, and `fixed release`
  commands;
- cost contracts that allow a capability to require constant-time operations,
  such as `get`.

The [implementation plan](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md)
tracks this work.

## References and Inspirations

Fixed takes ideas from other languages, and owes a debt to each:

- [Koka](https://koka-lang.github.io/koka/doc/index.html): effects compiled by
  evidence passing, precise reference counts, and reuse in place. It is the
  base that Fixed builds on.
- [Idris 2](https://www.idris-lang.org/): quantities, from Quantitative Type
  Theory.
- [Goose](https://github.com/aardappel/goose): data stacks, which free memory
  without counting.
- [Neut](https://vekatze.github.io/neut/): generic code that learns the size of
  a type at run time.
- [Bend](https://github.com/bendlang/bend): work split near the root of a tree
  until every core is busy, and plain sequential code in the leaves.
- [ParLang](https://github.com/vansweej/parlang): closures treated as data, so
  that a call becomes a choice between known functions.

The [bibliography](references/bibliography.md) names the papers behind these
and other ideas, and says what Fixed takes from each.
