# Fixed Language — Implementation Plan

## Overview

Fixed is a purely functional, capability-only programming language inspired by Quine's predicate functor logic and De Goes' "Kill Data" philosophy, compiling to LLVM IR via Perceus-style reference counting.

The compiler is bootstrapped in **Scala 3**, using `dotc` (the Scala 3 compiler) as its structural reference. See `docs/references/scala3-compiler-reference.md` for the pattern map — phase architecture, parser organization, typer pipeline, and the `cc/` capture checker as the closest analog to Fixed's capability checker.

The programmer never defines concrete data types. All abstraction flows through **capabilities** (what other languages call traits/typeclasses). The compiler owns all representation decisions — it analyzes the set of capabilities a value must satisfy and selects the optimal concrete representation.

---

## Core Syntax Philosophy

Fixed's syntax is designed around the insight that if the programmer never names concrete types, the syntax for type parameters should be minimal and readable. Key principles:

### Capabilities, not types

The `cap` keyword defines a **capability** — what a value can *do*. There are no structs, enums, or classes. The word "type" in Fixed refers to the compiler's internal representation choice, never to something the programmer writes.

### The `is` keyword

Declares that a value satisfies a capability. Two forms:

```
// Named alias — N can be reused to relate parameters
fn fib(n: N is Numeric) -> N

// Anonymous — the compiler infers independently
fn count(collection: is Folding) -> u64
```

### The `of` keyword

Specifies what a capability operates over. Replaces angle brackets:

```
is Folding of i64           // a collection of i64s
is Folding of (N is Numeric) // a collection of some numeric type N
is Optional of u64           // an optional u64
```

Multi-parameter capabilities use tuple-style `of`:

```
cap Sized of (Part, Size is Numeric)
cap RandomAccess of (Part, Index is Numeric)
```

### Dependent types — functions that generate capabilities

A capability with value parameters is already a function from values to a constraint. Fixed makes this explicit: **`fn` can return `cap`**, making capabilities first-class and value-dependent.

#### The `fn -> cap` syntax

```
fn between(min: N is Ord, max: N) -> cap of N =
    prop inRange: min <= Self && Self <= max
```

At use sites, a cap-generating function is called wherever a capability name would appear:

```
fn validateAge(age: N is Numeric + between(0, 150)) -> N

type Port = u16 + between(1, 65535)
type Username = String + minLength(3) + maxLength(32)
```

Constraints are declared at first use of the type variable (same rule as function params). `of N` names the type being refined. Bare `Self` in props refers to the constrained value (sugar for `forall (v: Self) -> v > 0`).

#### Cap-generating functions are first-class

Because `fn -> cap` produces a regular function, cap generators compose like any other value:

```
// Pass a cap generator as an argument
fn validate(
    value: N is Numeric,
    constraint: (N, N) -> cap of N,
    lo: N,
    hi: N,
) -> N is constraint(lo, hi) =
    if value < lo: Fail.fail("too low")
    else if value > hi: Fail.fail("too high")
    else: value

// Compose cap generators
fn strictBetween(min: N is Ord, max: N) -> cap of N =
    prop inRange: min < Self && Self < max    // strict inequality

// Return a cap generator from a function
fn rangeFor(unit: String) -> fn(f64, f64) -> cap of f64 =
    match unit:
        "celsius" => between
        "kelvin" => (lo, hi) ->
            prop inRange: lo <= Self && Self <= hi
            prop absolute: Self >= 0.0
```

#### Symbolic value params

Value arguments can be literals or in-scope bindings — the compiler verifies props symbolically:

```
fn clamp(value: N is Numeric + Ord, lo: N, hi: N) -> N is between(lo, hi) =
    if value < lo: lo
    else if value > hi: hi
    else: value
```

#### `cap Name(params)` as sugar

A named capability with value params is sugar for a cap-generating function:

```
// These are equivalent:
cap Between(min: N is Ord, max: N) of N:
    prop inRange: min <= Self && Self <= max

fn between(min: N is Ord, max: N) -> cap of N =
    prop inRange: min <= Self && Self <= max
```

The `cap` form is convenient for simple, named refinements. The `fn` form is the general mechanism — use it when you need first-class cap generation, composition, or conditional logic.

#### Refinement capabilities are zero-cost

Whether defined via `cap(...)` or `fn -> cap`, refinement capabilities are **Marker** caps (no methods, zero-sized, compile-time only). They add zero constraint on representation — only prop obligations. A value `N is between(0, 100)` is still just an `N`.

### Quantities — how values interact with types and runtime

Fixed uses Quantitative Type Theory (QTT) to track how each binding is used. This is what makes dependent types (`fn -> cap`) sound with Perceus reference counting.

| Quantity | Meaning | Fixed example |
|----------|---------|---------------|
| **0** | Erased — type-level only, no runtime code | `fn -> cap` value params, `prop` expressions, inferred-phantom type params |
| **1** | Used exactly once | The continuation of each linear operation invocation |
| **ω** | Used any number of times | General values, captured closures |

Quantities are **inferred by the compiler**, not written by the programmer. Reference counting and in-place reuse are not decided by quantity: they follow **demands** (`0`, `read`, `own`, `exclusive`) and **exclusive ownership**, also inferred (`spec/quantities.md` §4.1). A binding used once does not make its value exclusively owned. The programmer sees capabilities; the compiler decides which values need RC, which can be reused in-place, and which are erased entirely.

The soundness argument: in `fn clamp(value: N, lo: N, hi: N) -> N is between(lo, hi)`, the return type mentions `lo` and `hi`. QTT assigns quantity 0 to these type-level uses — they generate no runtime code. The runtime uses of `lo` and `hi` in the function body are quantity ω (they may be used multiple times in comparisons). Total quantity per binding: ω. Perceus manages their lifetime normally. The type-level mentions are erased.

This replaces three ad-hoc mechanisms with two inferred analyses, quantities and demands:

| Before QTT | After QTT |
|---|---|
| "Compile-time only" refinements (ad hoc) | Quantity 0 — erased by the type system |
| Perceus reuse analysis heuristic for FBIP | Exclusive ownership (demands) — reuse is unconditional for an exclusively owned value and follows a run-time `rc == 1` test for a shared `Heap` value (`spec/memory_management.md` Rule PR6.3) |
| Perceus RC for everything else | Demands — `read` borrows, `own` takes a counted reference (`spec/quantities.md` §4.1) |

### `Part` — the implicit element type

Inside cap definitions, `Part` refers to the element type without needing an explicit type parameter:

```
cap Folding:
    fn fold<R>(init: R, f: (R, Part) -> R) -> R
```

This eliminates `<A>` boilerplate. When a cap has multiple type parameters, they're named explicitly in `of`.

### `Self.fn` vs `fn` — static vs instance methods

```
cap Sequencing:
    fn head -> is Optional                  // instance method (called on a value)
    fn tail -> Self                          // instance method
    Self.fn cons(h: Part, t: Self) -> Self   // static/constructor (called on the type)

cap Empty:
    Self.fn empty -> Self                    // static constructor
```

Static methods are called via dot on the type alias: `C.empty`, `C.cons(x, acc)`.

`Self.fn` constructors are **abstract** — they define what must exist, not how it's built. Concrete data types provide implementations via `satisfies` declarations that map data constructors to `Self.fn` names using `as`.

### `extends` for supertrait relationships

```
cap Optional extends Functor + Folding:
    fn isDefined -> bool = self.fold((_) -> true, () -> false)
    fn orElse(other: Self) -> Self = self.fold((_) -> self, () -> other)
```

### `satisfies` for type-provides-cap implementation

`extends` is cap-to-cap (structural inheritance). `satisfies` is type-provides-cap (implementation provision):

| Keyword | Relationship | Example |
|---------|-------------|---------|
| `extends` | Cap inherits requirements from another cap | `cap Monad extends Functor` |
| `satisfies` | Type provides concrete implementation of a cap | `Maybe satisfies Optional: ...` |

A `satisfies` declaration maps data constructors to capability constructor *requirements* by name using `as` (the cap declares the requirement; the data type provides the implementation):

```
data Maybe of A:
    Just(value: A)
    Nothing

Maybe satisfies Optional:
    Just as some
    Nothing as none
```

Satisfactions are modular — brought into scope via `use`:

```
use shop.box.Box satisfies Optional

fn wrap(x: A) -> is Optional of A =
    Optional.some(x)   // a choice point: Box is a candidate through the imported satisfaction
```

`use Type satisfies Cap` does two things in one line: it imports the type *and* brings the satisfaction mapping into scope.

#### Several satisfactions and `using`

There is no coherence requirement. A package may declare a satisfaction for a type and a capability it does not own, and a link unit may hold several satisfactions of one (type, capability) pair. A satisfaction may be named, and `using` chooses one:

```
Money satisfies Ord as ByAmount:
    fn compare(other: Self) -> is Ordering = self.amount.compare(other.amount)

sort(prices) using ByAmount          // at the call site
fn byAmount(s: Set of Money using ByAmount) -> u64   // in a type
```

Resolution is innermost first: `using` at the call site, in a type, at file or package scope; the one satisfaction in scope by `use`. Otherwise the site is an error that suggests a named `using`, because two satisfactions of one pair differ in results, not in speed (`spec/type_system.md` Rule 8.4). For a bound on a data type's own parameter the satisfaction is part of the type (`Tree of Money[Ord = ByAmount]`, Rule 8.4.a), so a set built under one order cannot be searched under another. (`named` is a provisional keyword.)

Constructor requirements that the satisfying type does not implement are marked `impossible`. Calls to them through the cap lower to a runtime panic (see spec/type_system.md §8.2 for the precise rule):

```
u64 satisfies Optional of Self:
    Self as some
    impossible as none   // u64 is always present; `Optional.none` on a u64 panics at runtime
```

### `Self of B` for higher-kinded returns

```
cap Functor:
    fn map<B>(f: Part -> B) -> Self of B
```

`Self` is the container shape, `of B` changes the element type. This replaces the `F for <_>` machinery with something more intuitive.

### Type aliases

`type` creates a shorthand for a set of capabilities. It does **not** create a new type — anywhere you write `is ArrayLike` the compiler sees the expanded capability set.

```
type ArrayLike = Sequencing + RandomAccess + Sized + Empty
type Collection = Sequencing + Functor + Folding + Filtering + Empty
```

Used in signatures just like any capability:

```
fn take(collection: C is ArrayLike, n: u64) -> C
fn binarySearch(sorted: C is ArrayLike of (A is Ordered), target: A) -> ...
```

#### Parameterized type aliases

Type aliases can take value parameters, making them functions from values to capability sets:

```
type PortRange(min: u16, max: u16) = u16 + between(min, max)
type BoundedString(max: u64) = String + maxLength(max)
type Clamped(lo: N is Numeric + Ord, hi: N) = N + between(lo, hi)
```

At use sites, they are called like cap-generating functions:

```
fn parsePort(s: String) -> N is PortRange(1024, 49151) with Fail of String: ...
fn readName() -> S is BoundedString(255) with Console: ...
```

This is consistent with the `fn -> cap` story: `type Name(params) = expr` is sugar for a function that returns a capability set. The compiler expands it at every use site, just like plain type aliases.

### Data declarations — planning structure

`data` is where structure gets planned. When you need a specific **closed set of variants** — enumerations, tagged unions, domain-specific value types — the `data` keyword lets you express the shape. The `data` keyword defines a general algebraic data type (GADT):

```
// Simple enumeration — all unit variants
data Direction:
    North
    South
    East
    West

// Mixed variants — some carry data, some don't.
// Capability constraints work inside data definitions.
data Color:
    Red
    Green
    Blue
    RGB(red: N is Numeric, green: N, blue: N)

// Recursive data — the compiler handles allocation
data Expr:
    Lit(value: f64)
    Add(left: Expr, right: Expr)
    Mul(left: Expr, right: Expr)
    Neg(inner: Expr)

// Phantom-typed data — Tag is inferred phantom because it doesn't appear
// in any field (see spec/type_system.md §5.9).
data Tagged of (Tag, Value):
    Tagged(value: Value)

// Single-constructor sugar — when there's only one variant,
// the indented body and repeated name are unnecessary:
data Config(host: String, port: u16, debug: bool)
// Equivalent to:
//     data Config:
//         Config(host: String, port: u16, debug: bool)
// Construction: Config("localhost", 8080, false)
// Pattern match: Config(h, p, d) => ...
```

Key properties:
- **The compiler still owns the representation** — `data` declares the shape (variants and fields), not the layout
- **Data types automatically satisfy capabilities** their shape supports (e.g., a multi-variant data gets `Folding` for free, a data with fields gets accessors)
- **Explicit `satisfies` declarations** map data constructors to capability constructor *requirements* by name using `as`, bridging the gap between abstract `Self.fn` requirements and concrete data variants
- **Pattern matching** uses dot syntax: `Expr.Lit(v)`, `Color.RGB(r, g, b)`, `Direction.North`
- **`of` works on data** just like on caps: `data Tagged of (Tag, Value)` introduces type parameters (Tag is inferred phantom; see type_system.md §5.9)
- **Capability constraints inside data fields**: `RGB(red: N is Numeric, green: N, blue: N)` — all three fields share the same numeric type

### When to use `data` vs `cap`

| Use `cap` (capability) when... | Use `data` when... |
|---|---|
| You want the compiler to choose the representation | You need a specific closed set of variants |
| Multiple representations could work | The shape itself is the point (e.g., Red/Green/Blue) |
| You want maximum reusability across callers | You want exhaustive pattern matching on known variants |
| You're defining *what something can do* | You're defining *what something is* |

Use `satisfies` to **bridge** between data and capabilities — mapping data constructors to capability constructor requirements. This lets functions written against capabilities (`Optional.some(x)`) resolve to concrete data constructors (`Maybe.Just(x)`) at compile time.

### `match` vs `fold` — data vs capabilities

**`match` only works on `data` types** (concrete, closed variants). Capabilities are abstract — they don't expose a shape, so pattern matching on capability-qualified names is not valid.

**Capabilities are destructured via `fold`** — an abstract eliminator declared by the cap. Each cap that wants to be "opened" declares `fn fold<R>(...)` with one callback per constructor. This is the only way to case-split on a capability value.

| Operation | Data types | Capabilities |
|---|---|---|
| **Destruction** (case-split) | `match json: Json.Null => ...` | `opt.fold((v) -> ..., () -> ...)` |
| **Construction** | `Json.Null`, `List.Cons(x, xs)` | `Optional.some(x)`, `Result.err(e)` |
| **Constructor casing** | Capitalized: `Json.Null`, `List.Cons` | lowercase: `Optional.some`, `Expr.lit` |

Rules:
1. **`match` cases may only use data-qualified patterns** — `Json.Null`, `List.Cons(h, t)`, `Direction.North`, `Tuple(a, b)`, etc.
2. **Capability destruction uses `fold`** — `opt.fold(onSome, onNone)`, `expr.fold(onLit, onVar, ...)`, `result.fold(onOk, onErr)`, `ord.fold(onLt, onEq, onGt)`
3. **Construction through a cap's constructor *requirement* is valid** — `Optional.some(x)` is resolved via `satisfies` to a satisfying type's actual constructor (e.g., `Maybe.Just(x)`) at compile time
4. **Data constructors are Capitalized** — `List.Cons`, `List.Nil`, `Tuple`, `Json.Null`
5. **Cap constructors are lowercase** — `Optional.some(x)`, `Expr.lit(v)`, `Result.ok(v)`, `Ordering.lt`, `Pair.pair(a, b)` (these are `Self.fn` names)

**Stdlib classification** (see `spec/stdlib.md` for the normative version):

| Stdlib name | Kind | Notes |
|---|---|---|
| `List`, `Json`, `Tuple`, `Nat` | **data** | Matchable; `List.Cons`/`List.Nil`, `Json.Null`/…, `Tuple(a, b)`, `Nat.Zero`/`Nat.Succ` |
| `Optional`, `Result`, `Pair`, `Ordering`, `Boolean`, `Empty` | **cap** | Destructure via `fold`; cap constructors lowercase (`Optional.some`, `Pair.pair`, `Ordering.lt`, …); `Optional`'s `isDefined` and `orElse` and `Boolean`'s `not` have default bodies, built (item 54 of the coordinator's queue, 2026-12-16): the prelude's `Maybe` writes the same bodies, `bool`'s `not` is `!`, a program's satisfier gets the defaults (a capability's `Self.no` in a default body builds the variant it maps to), and `!a` on a type other than `bool` that satisfies `Boolean` is `a.not` (`spec/stdlib.md` §4.1, §4.5) |

`Pair` is a cap (abstract two-projection container); `Tuple` is the canonical concrete `data` type that satisfies it. `Ordering` is a cap; its canonical satisfier is the prelude's `data Order: Less | Equal | Greater` (`spec/stdlib.md` §3.6).

### Everything is an expression

Fixed has **no statements**. Every construct — `let`, `if`, `match`, `handle`, `use` — is an expression that produces a value. There are no semicolons. Block expressions return the value of their last sub-expression.

```
// `let` introduces a binding, the block returns the last expression
let x = 5
let y = x + 1
y * 2              // this block evaluates to 12

// `if` is an expression
let absN = if n < 0: 0 - n else: n

// `match` is an expression
let name = match direction:
    Direction.North => "North"
    Direction.South => "South"
```

### Functions are total — recursion lives in data

Functions in Fixed are **total** unless their row says otherwise (`spec/type_system.md` Rule 7.4.h). Recursion is driven by structural operations on recursive data — primarily `fold` (catamorphism), `para` (paramorphism) and `unfold` (anamorphism). A function may also call itself when every recursive call passes a strict sub-value of one parameter (structural recursion, still total); any other recursion needs the effect `Diverge` in the function's row, and without it is `T027`, whose diagnostic shows the rewrite with `fold`, `para`, `unfold`, a `match` or `with Diverge`. A default body of a capability may never reach itself through `Self` (`T028`, Rule 7.4.j). A recursive function is written `rec fn` (`T035`), and is discouraged: the compiler warns of it (`W117`), and a future version may not allow recursive calls at all (Rule 7.4.h.2, `docs/decisions/P13-recursion.md`).

This is a deliberate design choice:
- **Totality** — fold over a finite structure always terminates; a function without `Diverge` returns (`spec/type_system.md` Rules 7.4.h, 7.4.i and 7.4.n)
- Makes recursion **explicit and structural** — you can see the recursion scheme being used
- Enables **fusion** — the compiler can fuse unfold-then-fold (hylomorphism) to eliminate intermediate structures
- Aligns with the capability philosophy — recursion follows the shape of data unless a row says `Diverge`

```
// T027 — `n - 1` is not a sub-value of `n`:
// fn factorial(n: u64) -> u64 = if n == 0: 1 else: n * factorial(n - 1)

// Accepted: structural recursion on a `Nat` (with `Overflow` where its arithmetic is not proved: `spec/effects.md` §3.6)
rec fn factorial(n: Nat, k: u64) -> u64 with Overflow =
    match n:
        Nat.Zero => 1
        Nat.Succ(m) => k * factorial(m, k - 1)

// Accepted: general recursion, declared
rec fn collatz(n: u64) -> u64 with Diverge + Overflow =
    if n <= 1: 0 else: 1 + collatz(if n % 2 == 0: n / 2 else: 3 * n + 1)
```

### Additional syntax

| Feature | Syntax | Replaces |
|---|---|---|
| Arrow function types | `Part -> B`, `(R, Part) -> R` | `fn(Part) -> B`, `fn(R, Part) -> R` |
| Arrow lambdas | `(x, y) -> x + y` | Rust-style `\|x, y\| x + y` |
| Parenthesless zero-arg methods | `fn head -> is Optional` | `fn head() -> is Optional` |
| Multi-line lambdas | `.map((x) ->` + indented body | Removed brace block lambdas in v0.3 |
| Dot static calls | `C.empty`, `C.cons(x, acc)` | `C.empty()`, `C.cons(x, acc)` |
| Type aliases | `type ArrayLike = Seq + RA + Sized + Empty` | Repeating capability bundles everywhere |
| Parameterized type aliases | `type PortRange(min, max) = u16 + between(min, max)` | Repeating parameterized refinements |
| Data declarations | `data Color:` + indented variants `Red`, `Green`, `Blue`, `RGB(...)` | No prior equivalent (escape hatch) |
| Single-constructor data sugar | `data Config(host: String, port: u16)` | `data Config:` + `Config(host: String, port: u16)` |
| Satisfaction decl | `Maybe satisfies Optional:` + `Just as some`, `Nothing as none` | Haskell's `instance`, Rust's `impl Trait for Type` |
| Impossible mapping | `impossible as none` | Partial satisfaction — requirement with no implementation; calls panic at runtime per type_system.md §8.2 |
| Satisfaction import | `use shop.box.Box satisfies Optional` | Brings satisfaction mapping into scope |
| No semicolons | Newlines separate expressions | `;` statement terminators |
| Cap-generating functions | `fn between(min, max) -> cap of N:` + indented `prop ...` | Separate type-level and value-level abstractions |
| Cap sugar | `cap Between(min, max) of N:` + indented `prop ...` | `fn between(min, max) -> cap of N:` + indented prop (equivalent) |

### Visibility

Declarations are private to their package by default. `pub` makes a `fn`, `data`, `cap`, `effect`, type alias or `satisfies` declaration public (`spec/type_system.md` Rule 8.6). There is no opaque-type feature: `pub data` exposes its variants, and a package hides a representation by making the capability public and keeping the `data` private, so that its values leave the package as a choice point (`-> is C`).

### Diagnostics: `inspect` and `trace`

```
inspect(x)                          // any value, any type, no bound; returns x
trace"balance = $b, acct = $a"
```

The native runtime writes diagnostics to standard error. `inspect(x)` returns `x` unchanged. `trace` takes a string literal and returns `()`. Neither adds an effect to the row. `trace"…"` and `unreachable"…"` interpolate expressions of any type, including an unbounded type parameter. The program cannot read back the formatted text. Ordinary uses of `show`, `==` and `clone` still require `Show`, `Eq` and `Clone` respectively.

`fixed ship` keeps diagnostics. The planned `fixed release` command will strip calls to the prelude's `inspect` and `trace` before quantity inference unless given `--keep-diagnostics`. Messages on `unreachable` stay in every build (Rule DG3.5). See Phase 4.2, items 5, 8 and 23 for implementation status.

### `prop` — invariants specified in place

Properties are built into the language as a form of **lightweight theorem proving**. The `prop` keyword declares invariants directly inside capability or data definitions. The compiler verifies them statically during package compile (SMT and compile-time finite enumeration); the compiler-owned falsifier `fixed falsify` searches the props it leaves open for counterexamples, and the runners `fixed test` and `fixed bench` handle integration testing and performance measurement (`docs/decisions/P8-pbt-repositioning.md`, as the owner amended it).

```
cap Sorted extends Sequencing:
    prop sorted: fold(true, (acc, prev, curr) -> acc && prev <= curr)

cap Stack extends Sequencing + Sized:
    prop pushIncrements: forall (s: Self, x: Part) ->
        s.size < 18446744073709551615 implies s.push(x).size == s.size + 1

    prop popDecrements: forall (s: Self) ->
        s.size > 0 implies s.pop().size == s.size - 1
```

Key properties of `prop`:
- **Lives where the capability is defined** — not in a separate test file. Properties are part of the interface contract.
- **Machine-checked documentation** — properties serve as documentation that the compiler verifies.
- **Compiler optimization hints** — a `prop sorted` on a collection lets the compiler assume sortedness and choose binary search over linear scan. Only `proved` and `assumed` props justify such a decision; an open prop never does (`spec/properties.md` Rule P7.8).
- **Quantity-0 verification** — prop bodies are checked at quantity 0 and excluded from the compiled artifact. Combined with `fn -> cap`, they express zero-cost refinements.
- **The falsifier** — the static prover runs at package compile; a prop it leaves open is searched for counterexamples by `fixed falsify`, the compiler-owned property-based testing with derived and composed generators, which gives no status.

Properties can also appear on `data` types:

```
data Nat:
    Zero
    Succ(pred: Nat)

    prop nonNegative: fold(() -> true, (inner) -> inner)
```

And on functions, as postconditions:

```
fn sort(collection: C is Sequencing) -> C is Sorted =
    prop resultSameSize: result.size == collection.size
    ...
```

---

## Agent-Friendly CLI and Compiler Output

See [available commands and reports](../../README.md#available-commands-and-reports) for the current CLI. Text is the default. Property verdicts, memory reports, cardinality reports and effect summaries support JSON output. The tables below also track planned commands and flags.

### The CLI

The target CLI has two core builds plus opt-in execution runners (`spec/compilation_model.md` §8, `docs/decisions/P8-pbt-repositioning.md`): a **package compile**, done once per package, produces code that works for every choice of representation; the **application link** makes the choices that depend on how the whole program uses a type, from usage summaries, and binds them; separate runners (`fixed falsify`, `fixed test`, `fixed bench`) handle counterexample search, integration tests, and benchmarking.

| Command | What it does | State |
|---|---|---|
| `fixed <file>...` | Checks each file and prints its diagnostics | built |
| `fixed compile` | Package compile to LLVM IR: typer, static prover, quantity inference, polymorphic Core, demand and memory inference, cost checker, baseline code and clones, interface tier, body tier, usage summaries | Built for single files and provisional v1 packages with interfaces, optional Core bodies, LLVM exports and partial usage summaries. Cost checking is deferred to a future release (item 43). |
| `fixed link` | Application link: selects the remaining choice points from the summaries, writes the **lock file**, binds the choice points' symbols, generates accessors and the type table; a release build also builds clones for the chosen types | partial (item 7) |
| `fixed release` | Builds the release executable: application link with link-time clones, `inspect` and `trace` stripped unless `--keep-diagnostics` (`spec/compilation_model.md` §8). `fixed ship` builds the development executable | planned |
| `fixed ship` | Builds an executable from a single file through the target toolchain without the planned application linker; `--target=<triple>` cross-compiles, `wasm32-wasip1` builds a WASI module | built (wasm32: `WasmSuite` against native runs, CI with wasi-sdk, `bench/runtime/run.sh` counters lane `WASM=1`; closure cost `docs/baselines/runtime-2026-11-25-wasm-closures.md`, removed by the code pointers' return to the payload slots, with every pointer stored into a slot zero-extended: `docs/baselines/runtime-2026-11-26-closure-slots.md`; `amdgcn`: one work item through HIP with the device runtime `fixed_rt_gpu.cpp`, whose decimals are the prelude's, as the host's (2026-12-28, `docs/plans/runtime-into-fixed.md`, step 4), every program the host builds, `GpuSuite` against native runs on the machine's GPU, not in CI, `spec/memory_management.md` Rule MM16.4); there is no link step yet: the IR goes to `clang`, which links the runtime into it as bitcode before optimising |
| `fixed falsify` | The falsifier: property-based testing of the open and `assumed` props, with derived and composed generators, `suchThat` as a hint for generation, and shrinking (`spec/properties.md` §8); tries the inputs recorded in `props.lock` first (Rule P8.3.a); records a counterexample there, which fails every compile of the same code (Rule P7.1.b); without one, reports `no counterexample in N tries` with its seed and writes nothing | planned; the compiler's side of the record is built (`PropsLock.refuted`) |
| `fixed test` | Runs effectful Fixed tests, integration probes, and region execution coverage (`spec/properties.md` §8.6, `spec/reports.md` §3) | planned |
| `fixed bench` | Runs controlled size-sweep benchmarks into the target **profile file** and checks asymptotic growth warnings (`W120`, `spec/properties.md` Rule P7.9.a) | planned; `W120` waits for cost props (item 43) |
| `fixed test + ship` | Run tests, then build the executable (any commands compose with `+`; `fixed verify` is retired, P8) | planned |

The application link reads and writes two files kept with the application (`spec/compilation_model.md` Rules CM8.5, CM8.6; their encoding is OQ-CM2):

- the **lock file**: the choice made at each choice point (no satisfaction site: each is resolved at package compile, `spec/type_system.md` Rule 8.4.b). It is checked in; a build from it is reproducible, the application may pin a choice in it, and a changed choice shows as a diff;
- the **profile file**, one per target: what `fixed bench`, `fixed test`, or an instrumented production run measured. Continuous integration builds from the lock file and does not re-measure.

Flags named in the specs:

| Flag | On | Effect | State |
|---|---|---|---|
| `--no-specialise` | `compile`, `ship` | Only mandatory specialisations, no clones by score; the reference behaviour clones are compared against (Rule CM5.7) | built |
| `--explain-memory [--format json]` | `compile` | Memory report, with the clone report of Rule CM5.8 | built: the text form is indented, one field per line, with `-` before each list item; `--format json` gives the same fields. Per function: `function`, `fip` (`none`, `fip` or `fip(strict)`), `params` (`name`, `demand`, `parts`, `escape`), `allocations` (`name`, `at`, `class`, `placed`, `escapes`, `reasons`), `frame_calls`, `forks` (`loop`, `at`, `fork`, `reason`), `copies`, `unfused` (`at`, `reason`: each fold of a fresh producer's structure left unfused, Rule 7.4.b.1, item 39; and each value of codata that is built, Rule 7.7.d), `handlers`, and, except for a clone or a `fip fn`'s shared entry, `baseline_size`, `clones` and `candidates`; then `data`, one entry per lowered data type with its layout and why. Not printed: quantities, whether RC operations are emitted, drop lists, counted regions, the rest of the signature facts of `spec/memory_management.md` §20.2, and cost figures |
| `--explain-effects [--format json]` | `compile` | The effect summary table of each function of the file (`spec/effects.md` Rule E3.6.e.4) | built (Phase 4.2, item 32): `fn <name>`, then per arithmetic effect `never removable` or `<n> entries`, a line `result: <premises> => result == <term>` where the result is known, a line `size:`, `width:` or `height:` for the size of an array or the sides of a grid returned, after a line `tests:` the entries whose proof at a call removes a test there (Rules E3.6.e.5, E3.6.e.6), and each entry as `<file>:<line>:<column>: <premises, ;-separated> => <goal>`, the variables `name#symbol`, a callee's renamed apart with `~c` at each call |
| `--explain-selection` | `link`, and `compile` / `ship` of an application | Per choice point: candidates, scores, the disambiguation rule that decided, measured or static (`spec/reports.md` Rule RP5.4) | built in text and JSON for source inputs and for compiled packages via `link` |
| `--explain-cardinality [--format json]` | `compile` | State and implementation spaces (`spec/reports.md` §4) | Built for standalone files. Reports top-level functions, labels upper bounds and retains symbolic expressions for unresolved counts. Package export filtering and interface storage remain open. |
| `--coverage` | `test` | Coverage report (`spec/reports.md` §3) | planned |
| `--keep-diagnostics` | `fixed release` | Keeps `inspect` and `trace` (`spec/diagnostics.md` Rule DG3.5) | planned |
| `--require-proved` | the check, `compile`, `ship` | `spec/properties.md` Rule P7.6 | built: an assumed or open prop is `E106`, class `20` |
| `--no-prop-cache` | the check, `compile`, `ship`, `link` | `spec/properties.md` Rule P7.6 | built: props and range goals are proved without `props.lock`, which is rewritten |
| `--prop-iterations=N`, `--prop-timeout=Ts`, `--prop-discard-threshold=R`, `--seed=S` | `falsify` | `spec/properties.md` Rules P8.3, P5.4.d (`--no-pbt`, `--strict-pbt` and `--no-measure` are retired, P8) | planned |
| `--prover-steps=N` | the checker, `compile`, `ship` | The static prover's budget per prop and per range goal (`spec/properties.md` Rule P7.1.a) follows the order CLI, manifest, lock, default | built (item 30) |
| `--constant-steps=N` | the checker, `compile`, `ship`, packages | The steps that the compiler runs for one constant, 5,000,000 by default (`spec/compilation_model.md` Rule CM5.9) | built |
| `--max-step-inline-size=N`, `--no-step-copies` | `compile`, `ship` | Bound, or turn off, the optional general copies for known closures (mandatory derived fold/unfold/unfoldN specialisations ignore them) | built (Phase 4.2, item 37; mandatory specialisations in `backend/Steps.scala`) |

The compiler also takes flags the specs do not name: `--budget <n>`, which sets the clone budget of Rule CM5.3 instead of the reference value, for measurement; `--no-flat-values`, which keeps data of more than 64 bits in cells (`docs/plans/flat-values.md`); `--no-ownership-clones`, which builds no ownership clones but those a `fip` body needs, and no copy for a value its callers keep; `--no-frames`, which keeps every cell on the heap, `--no-fusion`, which turns off the fusion of Rule 7.4.b.1, `--no-scalar`, which builds every cell that is only read (`ScalarReplace`), and `--no-recursive-inline`, which turns off bounded self-inlining and dominating pure-call sharing (`RecursiveInline`), the merging of continuation frames (`YieldRests`), handlers without a saved continuation (`LocalClauses`), helpers in place of their calls (`Rebuilds`) and folds of a list in sight (`Spines`), all for measurement and differential testing; `--no-parallel`, which builds a program that never forks (`spec/quantities.md` Rule Q5.13.d); `--save-temps` on `ship`, which leaves the files of the build beside the output; and `--stats` on `ship`, which builds the runtime's counters into the executable (`FIXED_RT_STATS=1` prints them). A release build is requested by the command `fixed release`; there is no `--release` flag (P6, fourth round).

The `+` operator composes commands. Each stage is incremental — if source hasn't changed since the last run, that stage is skipped. `fixed test + ship` (or `fixed falsify + compile` during prop authoring) is the standard development loop. Not built; `docs/plans/incremental-compilation.md` has the agreed steps that make compiles faster and incremental.

### Output design principles

- **Structured errors**: every diagnostic has a code (e.g., `E042`), a location, and a human-readable explanation. Copy-pasteable suggestions where applicable (see ambiguity resolution below).
- **Verdicts.** A check prints a summary per file on standard output. Successful `compile -o` and `ship` commands print the property counts required by Rule P7.7.b. Report commands reserve standard output for the requested report.
- **Incremental feedback**: long-running `falsify` / `test` / `bench` runs report progress per prop or target.
- **Streams**: diagnostics on the standard error, requested output on the standard output (`spec/reports.md` Rule RP5.5; owner's decision of 2026-11-25). Built in `Main`; `--explain-memory` prints a build's warnings too.
- **Exit codes**: `0` for no failure and one number per error class, for every command, in the one table of `spec/reports.md` Rule RP5.5 (P6, fourth round; the class list is confirmed by the owner, with `99` for "not supported yet"). Built in `Main` for the commands that exist; `a + b` is not (Phase 4.2, item 18).
- **JSON output.** Checks and successful builds support [JSON property verdicts](../json-reports.md) under Rule P7.7.b. `--explain-memory`, `--explain-effects` and `--explain-cardinality` support `--format json`. Diagnostics remain plain text on standard error.
- **Incremental and partial-result-tolerant by default**: every phase consumes possibly-incomplete input and emits as much output as it can. The parser produces an AST with explicit gap nodes when a production fails, instead of halting; the typer types as much of the AST as it can, leaving holes for unresolvable references; capability closure proceeds with whatever satisfaction declarations resolved. This is the precondition for LSP / IDE integration and for incremental compilation, and it makes the compiler usable mid-edit rather than only at quiescence. See `docs/plans/phase-2.1-incremental-parser.md` for the parser's instantiation of this contract.

### Why this matters for AI

An AI agent running `fixed falsify + compile` or `fixed test + ship` gets:
1. Clear pass/fail per property (not buried in a test log)
2. Structured errors with exact locations and suggested fixes
3. Deterministic exit codes for control flow
4. The same output a human reads — no translation layer needed

The compiler treats the developer's terminal and an AI's stdin/stdout as the same interface.

---

## Right-Bias and Ambiguity Resolution

### Right-bias convention

When the compiler auto-derives capability instances for multi-parameter types, it uses a **right-bias** convention. The rightmost (last) type parameter is the "active" one:

- A **Tuple of (A, B)** is both a `BiFunctor` (mapping over both `A` and `B`) and a `Functor` (mapping over `B` only). The `Functor` instance is derived automatically because of right-bias — `B` is the rightmost parameter.
- A **Result of (E, A)** is a `Functor` over `A` (the success value, rightmost), not `E` (the error).
- A **Map of (K, V)** is a `Functor` over `V` (the value), not `K` (the key).

This matches Haskell's convention and the natural reading: the "main" content is the last parameter, context/metadata comes first.

### Ambiguity resolution via compiler suggestions

When the compiler encounters an **ambiguity** — multiple valid ways to derive a capability instance — it does **not** silently pick one. Instead, it:

1. **Halts compilation** with a clear error describing the ambiguity
2. **Lists all valid options** as concrete code snippets the developer can copy-paste
3. The developer picks one and adds it to their code, resolving the ambiguity explicitly

Example compiler output:

```
error[E042]: ambiguous Functor instance for Pair of (A, B)

  Pair satisfies Functor in multiple ways:

  Option 1 — Functor over B (right-biased, conventional):
  │  cap Pair of (A, B) extends Functor {
  │      fn map<C>(f: B -> C) -> Pair of (A, C) { Pair(first, f(second)) }
  │  }

  Option 2 — Functor over A (left-biased):
  │  cap Pair of (A, B) extends Functor {
  │      fn map<C>(f: A -> C) -> Pair of (C, B) { Pair(f(first), second) }
  │  }

  hint: Option 1 is the right-biased default. Copy one of the above
        into your code to resolve this ambiguity.
```

This design principle applies broadly:
- **Auto-derived capabilities** use right-bias as the default heuristic
- **When right-bias is insufficient** (e.g., a type with three parameters, or a non-obvious "natural" parameter), the compiler asks
- **The developer always has the final word** — the compiler suggests, never silently decides on ambiguous cases
- **Suggestions are copy-pasteable code**, not abstract descriptions

---

## Capability-Driven Representation Selection

This is the central compiler innovation. The programmer never names a data structure — they declare **what capabilities** they need, and the compiler selects the best concrete representation.

### How it works

1. The compiler collects all capability bounds on a value across its entire lifetime. A value whose type is a named type parameter gets its representation from the user of the declaration and is used through its witness (`spec/compilation_model.md` Rule CM3.4). A value whose type is an anonymous bound (`-> is C`, a field `xs: is Sequencing`) is a **choice point**, with one choice for the whole program: made at package compile when its values never leave the package, and otherwise at the application link, from the usage summaries of every package, the lock file and the profile file (Rules CM8.1, CM8.3, CM8.4)
2. It builds a **capability set** — the intersection of all representations that satisfy those bounds
3. It selects the optimal representation from that set, considering performance characteristics

### Capability → representation mapping

| Capabilities requested | Compiler likely selects |
|---|---|
| `Folding` only | Anything — linked list, array, tree, stream |
| `Sequencing + Folding` | Linked list or array (both support cons/fold) |
| `RandomAccess + Sized` | Contiguous array (linked list cannot satisfy RandomAccess efficiently) |
| `Sequencing + RandomAccess + Sized + Functor + Filtering` | Resizable contiguous array (all constraints force this) |
| `Folding` with a profile showing sequential-only access | Contiguous array (measurements narrow further, through selection at link, never by cloning code; `spec/compilation_model.md` Rules CM3.4, CM8.4) |

### The key insight

The **more capabilities** you request, the **fewer representations** qualify. This is a feature: it means the programmer controls performance characteristics *indirectly* by expressing what operations they need, and the compiler handles the rest. A function that only needs `Folding` is maximally reusable; one that needs `RandomAccess + Sized` gets guaranteed O(1) indexing.

---

## Phase status

| Phase | State |
|---|---|
| 0 Example programs | done |
| 1 Specification | drafts under `spec/`, amended by decisions P1–P6, P8 (`docs/decisions/`) |
| 2, 2.1 Parser | done |
| 3 Type checker | base typer (M1–M5), capability closure (M6), effect inference (M7) and quantities, demands and lifetimes (M10) done (1 against ω read by no pass, `docs/plans/phase-3.4-qtt.md` §3.1); property verifier (M9) in part (static prover, Phase 4.2 item 29; no property-based testing) and the full representation selector (M11) remains open. For selection already available during lowering and linking, see [Phase 4.2](#phase-42-resolution-round-p6), item 7. |
| 4.0 Naive backend slice | done |
| 4.1 Polymorphic baseline and specialiser | 4.1.M0–M8 done, 4.1.M9 (cleanup) open; parts of it superseded by P6 (`docs/plans/phase-4.1-baseline-specialiser.md`) |
| 4.2 Resolution round P6 | In progress. See the [item tracker](#phase-42-resolution-round-p6) for the status of each change, including package linking (7), the static prover (29), linear effects (51), resource ownership (52) and multi-shot continuations (53 to 56). |
| 4 Code generation | partial: LLVM IR emission and Perceus-style counting exist, with borrowing of parameters and of fields read from borrowed values (`backend/Consume.scala`, `backend/Rc.scala`) and direct calls of a loop's known closure (`backend/Steps.scala`); frame allocation is built for the scope of a function activation, with cells that only code compiled for them reaches laid out without the count word (`backend/Frames.scala`, `docs/baselines/runtime-2026-11-23-frames.md`); fusion of an `unfold` with a `fold` is built at one site, through a builder function, through a consumer function that folds its parameter and through transformers and chains of them, generic ones in their mandatory clones (`backend/Fusion.scala`, `docs/baselines/runtime-2026-11-23-fusion.md`, `docs/baselines/runtime-2026-11-25-generic-fusion.md`); the runtime is linked into the program as bitcode, allocates from free lists per cell size, drops any shape in bounded native stack and has its counters only in builds that ask for them (`docs/baselines/runtime-2026-11-23-runtime.md`); evidence passing is built (`backend/LowerEvidence.scala`, `backend/Handlers.scala`, `backend/Yields.scala`, `backend/DirectEvidence.scala`, `fixed_rt_continuation.h`): persistent 6-slot handler cells, yield-bubbling continuation frames, direct scalar operation dispatch, per-site monomorphic `fx.resume.<site>` dispatchers (link-tagged closures in package mode), a local LIFO `fx_kframe` area, and lane-local capturing handlers; bounded-unfold seed invariants and tail-only fusion are built (`typer/UnfoldBounds.scala`, `backend/Fusion.scala`); the rest of region lowering is not |
| 5 Standard library | Phase 5.1 (numeric arrays, binary input, float maths for imaging workloads): `docs/plans/phase-5.1-numeric-arrays.md`; S1 built (`sin`, `cos`, `exp`, `log`, `floor`, `truncateToI64`, `truncateToU64` in `Float`; `ToFloat` with `toF64`, `toF32`; `spec/stdlib.md` Rules S4.9.i, S4.9.j); S2.0 built (`RandomAccess`, a tag over `DenseIndexed`, Rule S4.16.a; its cost law waits for cost props, item 43); S2 built (`OutOfBounds`, `boundsOrNone`, `at` on `DenseIndexed`, `Updating`: Rules S4.16.b, S4.16.c; selection binds a type's parameters from its satisfaction; the built-in `Array of A` for integer and float `A`, selected for `RandomAccess + Updating`, `set` in place when held alone); S3 built (`Bytes` a prelude alias of capabilities that selects `Array of u8`, laid out as a string; `LittleEndian` with `u16Le`, `f32Le`; `Console.readAll`; `spec/type_system.md` Rule 5.8.a and §6.5.1: a bare alias of capabilities is its bound, `Alias.m(…)` its capability's static call, and a choice point takes the bounds of its uses); S4 built (`bench/imaging`: filtered back-projection, an image filter chain and Beer-Lambert line integrals with C twins, `ImagingSuite`, `docs/baselines/imaging-2026-12-22-s4.md`; cone-beam reconstruction of a volume, of a phantom and of a measured walnut, added 2026-12-23); S5 built (a read whose index the prover shows in range has no test, within one body or, in a version of the callee, at a call: Rules S4.16.e and S4.16.g; the same for a grid's reads, by the invariant `Raster.full`); S6 built (`Grid of A`, values by column and row, and its satisfier `Raster`, written in Fixed over the packed array, which now works at an unknown element type; Rule S4.16.f); constants built (a top-level `let`, computed by the compiler to static data; `spec/type_system.md` Rule 5.13, `spec/compilation_model.md` Rule CM5.9; decision D8 of that plan) |
| 6 PGO | not started |
| Editor support (`editors/`) | six highlighters (TextMate, Zed, tree-sitter, Pygments, highlight.js, `project/FixedSyntax.scala` for the site) against grammar v0.4.17; `editors/check.sh` lexes and parses every program of the repository (Pygments, tree-sitter) and checks that the generated parser is current; MIT like the repository |
| Examples (`examples/`) | checked at `e678240` with `fixed ship`: `01`, `03`, `04` and `05` compile to native code and run, in the default and `--no-specialise` modes, against pinned output (`examples/golden/`). `02` and `06` type-check with no diagnostics; the backend does not compile them (`B005`). `07`, `08` and `11` still have errors: 53 at item 46 (2026-12-08), and five `T005` warnings with `09`'s and `10`'s. `07` fails on names the prelude does not provide yet (`max`, `concat`, `foldLeft`, `toF64` of `u64`; `T001`) and on float literal patterns (`E098`). Since item 46 (2026-12-08), `09` type-checks: its `map(argFns, f)` is `argFns.map(f)`, a free `map` being none of the prelude's; two `T005` remain (the type of `env` in the lambdas `eval`'s fold returns), and the backend stops at `do` (`B005`). `08` and `11` fail on such names (`splitLines`, `parseU16`, `reverse`, …) and on type mismatches (`T002`); `08` also on an effect that a function type does not declare (`E080`) and on a `data` type used as a value (`T008`). `11` also on `T010`, `T022`, `T023` and `E103`. Since item 46, `10` type-checks: `area`, `perimeter` and `distance` take `f64` shapes, `Numeric` having no conversion to `f64`; a box is built `BoundingBox.BoundingBox(…)`, a data type's name being no value; `boundingBox` declares `Overflow`. One `T005` remains (a struct literal, not typed yet), and the backend stops at the struct literal (`B005`). Since item 50 (2026-12-14), `09` and `10` call `x.sqrt()`, `x.abs()` and `f64.pi` (`spec/stdlib.md` Rule S4.9.h) where they called `builtin.sqrt`, `builtin.abs` and `builtin.pi`. The test suite runs all eleven through the parser and the type checker |

## Phase 0: Example Programs — COMPLETE

11 example `.fixed` programs stress-testing the language design:

| # | File | Exercises |
|---|---|---|
| 1 | `examples/01_basics.fixed` | `main`, `Console` effect, string literals, `is Numeric`, named/anonymous aliases |
| 2 | `examples/02_collections.fixed` | Capability-driven collections, type aliases, `data` declarations (Direction, Color, Tagged) |
| 3 | `examples/03_option_result.fixed` | `Optional`/`Result` caps, `Fail` effect, `satisfies`, fold for cap destruction |
| 4 | `examples/04_json.fixed` | `data Json` (6 variants), deep pattern matching on data types |
| 5 | `examples/05_phantom_types.fixed` | Phantom-typed state machines (Door, TcpSocket), unit-safe arithmetic (Quantity) |
| 6 | `examples/06_functor_monad.fixed` | HKTs, `Functor`/`Monad` hierarchy, `do` notation, `Optional extends Monad` |
| 7 | `examples/07_recursive_data.fixed` | Recursive data (Tree, Expr, Nat), BST ops, catamorphism/anamorphism/hylomorphism/paramorphism |
| 8 | `examples/08_effects_handlers.fixed` | Multiple effects (Fail, Log, Channel, Async), handler composition, concurrency as effects |
| 9 | `examples/09_interpreter.fixed` | `cap Expr` (8 constructor requirements), fold-based eval, `satisfies` (AstNode), effects for eval errors |
| 10 | `examples/10_geometry.fixed` | `type` aliases, `data` declarations, geometry ops (area, perimeter, bounding box) |
| 11 | `examples/11_properties.fixed` | `prop` invariants, `forall`/`implies`, `impossible`, `fn -> cap` refinements, type aliases with refinements |

---

## Phase 1: Specification

Formal specification documents that pin down semantics before implementation.

### Deliverables

| File | Contents |
|---|---|
| `spec/syntax_grammar.ebnf` | Complete formal grammar covering all syntactic forms |
| `spec/type_system.md` | Capability classification rules, `of`/`Part`/`Self of B` semantics, representation selection, inference |
| `spec/effects.md` | Algebraic effects semantics, effect rows, evidence-passing compilation |
| `spec/pattern_matching.md` | Desugaring rules (`match` → `fold`), exhaustiveness checking algorithm |
| `spec/memory_management.md` | Lifetime classes and regions, class witnesses, reference counting insertion, reuse analysis (FBIP), drop specialization, borrowing, `fip` contract (formerly `spec/perceus.md`) |
| `spec/properties.md` | `prop` semantics, static verification (SMT + compile-time finite enumeration), `forall`/`implies`, composability with `extends`, the falsifier `fixed falsify` and the runners `fixed test`, `fixed bench` |
| `spec/quantities.md` | QTT quantity inference (0/1/ω), interaction with Perceus RC, erasure rules for 0-quantity bindings, linearity checking for 1-quantity bindings, soundness argument for dependent types + RC |

### Key decisions to formalize

- **`of` and `Part` semantics**: How `Part` is resolved in multi-parameter capabilities. How `of` interacts with named aliases. How `Self of B` works for HKT returns.
- **`Self.fn` vs `fn`**: Static vs instance method distinction. Rules for when each is allowed. How static methods are dispatched via dot syntax on type aliases.
- **`extends` inheritance**: How capability extension works. Multiple inheritance via `+`. Diamond problem resolution.
- **Capability-driven representation selection**: The algorithm by which the compiler narrows representation choices from capability sets. How conflicting heuristics are resolved. PGO integration points.
- **Capability classification**: compiler-inferred categories (sum, product, recursive, capability-only, marker) based on signature shape
- **No statements**: everything is an expression; no semicolons; blocks return their last expression
- **Functions are total**: recursion is via fold/para/unfold on recursive data, structural recursion on a strict sub-value, or recursion under the effect `Diverge` (`spec/type_system.md` Rule 7.4.h)
- **No explicit layouts**: the programmer never writes references; the compiler handles all borrowing/moving/cloning via Perceus
- **`prop` semantics**: how properties are verified statically, what expressions are allowed inside `prop`, how `forall` and `implies` work, how properties on capabilities compose with `extends`, and how the falsifier `fixed falsify` and the runners `fixed test`, `fixed bench` consume them
- **Dependent types via `fn -> cap`**: how cap-generating functions are type-checked, how symbolic value params are tracked through prop verification, equivalence between `cap Name(params)` sugar and `fn name(params) -> cap`, how first-class cap generators compose and are passed as arguments
- **QTT quantity inference**: how the compiler determines 0/1/ω for each binding. Type-level positions (cap params, props, inferred-phantom type params) force 0. Single-use patterns yield 1. Everything else is ω. Interaction with Perceus: 0 → erased; reference counting and reuse follow demands and exclusive ownership, not quantity 1 (`spec/quantities.md` §4.1)
- **Erasure soundness**: 0-quantity bindings generate no runtime code. The compiler must verify they are never used at runtime — only in types, props, and inferred-phantom positions. This is what makes `fn -> cap` sound with RC.
- **Exclusivity and FBIP**: an exclusively owned value is reused in place unconditionally, a shared `Heap` value after a run-time `rc == 1` test (`spec/memory_management.md` Rule PR6.3); a linear clause can run repeatedly and confers no exclusivity on its captures
- **Effect handler linearity**: ordinary clauses resume at most once per invocation. Declared linear clauses must tail-resume exactly once (Rule E3.5)
- **No explicit `self`**: instance methods don't declare a self parameter; the compiler infers it
- **Coherence rules**: there is no coherence requirement. Satisfaction declarations (`Type satisfies Cap`) are modular — they must be brought into scope via `use Type satisfies Cap` to be visible, and are visible only where a `use` imports them or in the declaring package. A link unit may hold several satisfactions of one (data type, capability) pair; `using` chooses (`spec/type_system.md` Rule 8.4, `spec/compilation_model.md` Rule CM6.6).
- **Recursive capability detection**: Self in constructor parameter position
- **`satisfies` semantics**: How `Type satisfies Cap:` + indented `Variant as name` declarations map data constructors to capability constructor *requirements* (caps declare requirements; types provide constructors — see spec/type_system.md §8). How `impossible as name` records that the satisfying type provides no implementation, lowering to a runtime panic per Rule 8.2. How `use Type satisfies Cap` brings satisfaction mappings into scope.
- **Constructor resolution**: How the compiler selects among in-scope `satisfies` declarations when a `Self.fn` constructor is called on a capability. Context-based resolution via return types and assignment targets. Ambiguity errors with copy-pasteable suggestions.

---

## Phase 2: Parser + AST

Scala 3 implementation of the front-end. Structural model: `dotc` at `compiler/src/dotty/tools/dotc/`. See `docs/references/scala3-compiler-reference.md` §3 for parser patterns and §3.5 for the single-`Tree[T <: Untyped]` hierarchy we adopt directly.

### Project layout (sbt)

```
build.sbt
project/
compiler/src/main/scala/fixed/
  ast/                 — Trees, untpd, tpd, Desugar
  core/                — Names, Symbols, Phases, Contexts, Types, Denotations
  parsing/             — Tokens, Scanners, Parsers, ParserPhase
  typer/               — Namer, Typer, ProtoTypes, Inferencing  (Phase 3)
  caps/                — Capability closure, satisfies resolution, prop verifier  (Phase 3)
  qtt/                 — Quantity inference  (Phase 3)
  repr/                — Representation selection  (Phase 3 / 4)
  transform/           — MiniPhase + concrete phases (match→fold, etc.)  (Phase 4)
  perceus/             — Dup/drop/reuse insertion  (Phase 4)
  effects/             — Effect inference, evidence passing  (Phase 3 / 4)
  backend/             — LLVM IR emission  (Phase 4)
  Compiler.scala       — phase plan: List[List[Phase]]
  Driver.scala         — argv parsing, settings
  Main.scala           — entry point
  Run.scala            — one execution of the phase plan
  CompilationUnit.scala
compiler/src/test/scala/fixed/
library/src/main/fixed/   — stdlib in .fixed (Phase 5)
examples/                  — already exists
spec/                      — Phase 1 deliverables
```

### Deliverables

| Component | Description |
|---|---|
| **Tokens & Scanner** (`parsing/Tokens.scala`, `parsing/Scanners.scala`) | `TokenKind` enum, `Token` case class + lexer. Keywords: `cap`, `fn`, `is`, `of`, `extends`, `satisfies`, `impossible`, `as`, `effect`, `match`, `handle`, `with`, `let`, `if`, `else`, `do`, `use`, `mod`, `pub`, `Self`, `data`, `type`, `prop`, `forall`, `implies` (`phantom` removed in v0.4.1 — inferred from usage) |
| **Parser** (`parsing/Parsers.scala`) | Hand-written recursive descent producing untyped trees. Mirrors `dotc`'s `Location`/`ParamOwner`/`ParseKind` enums for context tracking |
| **ParserPhase** (`parsing/ParserPhase.scala`) | Wraps the parser as a `Phase`; per-unit `runOn` populates `unit.untpdTree` |
| **AST** (`ast/Trees.scala`, `ast/untpd.scala`, `ast/tpd.scala`) | Single `Tree[T <: Untyped]` hierarchy split into untpd (parser-output) and tpd (post-typer) |
| **Phase plan** (`Compiler.scala`) | `phases: List[List[Phase]]` with `frontendPhases` initially containing only `Parser` and a stub `TyperPhase` |

### AST node types needed

- **Items**: `CapDef`, `EffectDef`, `DataDef`, `TypeAlias` (optionally with `ValueParams`), `FnDef`, `PropDef`, `UseDecl`, `ModDecl`, `SatisfactionDecl`
- **Satisfaction**: `SatisfactionDecl` (`Type satisfies Cap:` followed by indented mappings), `ConstructorMapping` (`Variant as capConstructor`), `ImpossibleMapping` (`impossible as capConstructor`)
- **Cap members**: `InstanceMethod`, `StaticMethod` (the `Self.fn` distinction)
- **Capability refs**: `IsCap` (anonymous), `NamedAlias` (`N is Numeric`), `OfApp` (`Folding of i64`), `SelfOf` (`Self of B`), `CapCall` (`between(10, 30)` — cap-generating function applied to args), `UseSatisfaction` (`use Type satisfies Cap` — satisfaction import)
- **Cap generation**: `CapReturnType` (`cap of N` as return type), `ValueParams` (definition-site `(min: N is Ord, max: N)`), `ValueArgs` (use-site `(10, 30)`)
- **Expressions**: `Match`, `If`, `Let`, `FnCall`, `MethodCall`, `StaticCall` (`C.empty`), `Closure`, `BlockLambda`, `Do`, `Handle`, `Block`, `Literal`, `BinaryOp`, `UnaryOp`, `FieldAccess`, `ListLiteral`, `Pipe`, `Forall`, `Implies`
- **Data**: `DataDef` (multi-variant with `:` + indented variants, or single-constructor sugar with paren-form fields), `DataVariant` (unit variant, tuple variant with named fields), `PhantomParam`, `OfParams`
- **Patterns**: `DataVariantPat` (`Expr.Lit(v)`, `List.Cons(h, t)`) — only data-qualified patterns allowed in `match`; no `CapConstructorPat` (capabilities are destructured via `fold`, not `match`), `WildcardPat`, `BindingPat`, `LiteralPat`, `DestructurePat`, `GuardedPat`
- **Types**: `ArrowType` (`A -> B`), `TupleArrowType` (`(A, B) -> C`), `CapBound` (`is Cap + Cap`), `OfType` (`Cap of X`), `CapType` (`cap of N` — capability as return type)

### Milestone

All 11 example programs parse successfully into AST.

---

## Phase 2.1: Incremental & Resilient Parsing

Phase 2 produces an AST on the happy path. Phase 2.1 makes that parser **functional, error-tolerant, and trivia-preserving** so the same front-end can serve an LSP/IDE without a separate "tooling parser". Three small layers:

- **Functional API** — `Parser.parse(SourceFile): ParseResult` returns tree + diagnostics + trivia. No caller-supplied `Reporter`. Internals stay imperative for performance; the seam is the public API.
- **Error recovery with gap nodes** — synchronisation points at decl/block/expression/type boundaries. New `Trees.Error` and `Trees.Missing` nodes replace today's `Ident("<error>")` placeholder. A syntax error in one top-level decl no longer destroys the rest of the file.
- **Trivia retention** — comments and blank lines preserved in a side table keyed by token offset. The AST is unchanged; printers, formatters, and LSP hover can recover original-source detail.

Layer 2 (lossless concrete syntax tree, on-edit incremental reparse) is deferred to **Phase 2.2** and gated on a concrete LSP consumer driving requirements.

See `docs/plans/phase-2.1-incremental-parser.md` for the full plan, milestones, and recovery anchor table.

### Milestone

Every `examples/*.fixed` corrupted with one syntactic error per top-level decl produces a `CompilationUnit` whose `items.length` matches the un-corrupted parse, with one diagnostic per injected error and no token-skip cascades.

---

## Phase 3: Type Checker

### Deliverables

| Component | Description |
|---|---|
| **Namer** (`typer/Namer.scala`) | Index pass: enter symbols for every top-level definition with lazy completers (mirrors `dotc/typer/Namer.scala`). Enables mutual recursion across `cap` / `data` / `fn`. |
| **Typer** (`typer/Typer.scala`, `typer/ProtoTypes.scala`, `typer/Inferencing.scala`) | Bidirectional base typing via prototypes — `is` bounds at parameter sites, `fn -> cap` symbolic args, and `satisfies` resolution all flow through `pt: Type` |
| **Capability classifier** (`caps/Classifier.scala`) | Analyze capability signatures → sum/product/recursive/capability-only/marker |
| **Type alias expander** (`typer/TypeAliasExpander.scala`) | Expand `type` aliases to their underlying capability sets |
| **Data type analyzer** (`typer/DataAnalyzer.scala`) | Analyze `data` declarations: variant shapes, auto-derive capabilities, GADT type parameter constraints. Validate `satisfies` declarations: verify constructor arity/type compatibility, check `impossible` soundness (no reachable code path invokes the marked constructor) |
| **Capability closure** (`caps/CapClosure.scala`) | Recheck phase: close capability sets under `extends`, resolve `satisfies` mappings in scope, verify coherence |
| **Effect inference** (`effects/EffectChecker.scala`) | Infer and propagate effect rows, verify all effects handled |
| **Exhaustiveness checker** (`typer/Exhaustiveness.scala`) | Verify `match` cases cover all constructors of the matched data type. Built in `typer/Patterns.scala` (`44b932a`): the pattern matrix of `spec/pattern_matching.md` §6.1, `E091` (item 55 of the coordinator's queue, 2026-12-16, gave it the spec's number), which names one value no case matches and suggests the cases to paste; a type variable, a bound and `!` count as covered; a `match` with a pattern in error is not checked; a handler that misses an operation is `E093`, with the clause heads to paste; a `match` with no case after `:` is one `P001`. Built (`Patterns.reachable`, 2026-12-17): reachability `W092` of Rule M7.1 by the pattern-matrix usefulness test against earlier unconditional cases (guards remove coverage only when provably always true), naming the offending pattern and its covering case(s), including nested patterns, or-pattern alternatives, duplicate literals and joint coverage. Not built: the refinement-aided check of Rule M6.2 |
| **Property verifier** (`props/Props.scala`) | Static verification of `prop` invariants, by proof and by finite enumeration; the falsifier `fixed falsify` runs property-based tests, with derived and composed generators and `suchThat` hints, on the props left open. Resolves value params in refinement capability props (e.g., `Between(lo, hi)` binds `min`/`max` to `lo`/`hi` in prop expressions) |
| **Quantity checker** (`qtt/QuantityPhase.scala`) | Recheck phase: infer QTT quantities (0/1/ω) for all bindings; built: `W021`, `E072` and handler kinds. Verify erasure: 0-quantity bindings used only in type/prop/inferred-phantom positions. Check the linear resumption contract separately from invocation counts (item 51). Reference counting and reuse follow demands, inferred on Core, not quantities (`spec/quantities.md` §4.1) |
| **Representation selector** (`repr/RepresentationSelector.scala`) | Recheck phase: analyze capability sets → narrow to viable concrete representations |

Implementation note: capability closure, prop verification, quantity checking, and representation selection are layered as separate **Recheck phases** (the pattern from `dotc/transform/Recheck.scala` + `dotc/cc/CheckCaptures.scala`). Each re-traverses the typed tree and refines node types without re-running the base typer. See `docs/references/scala3-compiler-reference.md` §5.4.

### Capability classification rules

| Category | Detection rule | Representation |
|---|---|---|
| **Sum** | Multiple `Self.fn(...) -> Self` constructors + `fold` method | Tagged union |
| **Product** | Single `Self.fn(...) -> Self` constructor + accessor methods | Flat struct |
| **Recursive** | `Self` appears in constructor parameter types | Heap-allocated (optimizable) |
| **Capability-only** | No constructors returning `Self` (only instance methods) | Witness passing in the baseline version; direct code in a clone |
| **Marker** | No methods at all | Zero-sized, compile-time only |
| **Refinement** | No methods, has `prop` + value params | Zero-sized, compile-time only (subtype of Marker) |

### `Self.fn` constructors and the cap-to-data bridge

`Self.fn` declarations in capabilities define **constructor requirements** — abstract construction interfaces where `Self` is not yet a concrete type. Functions can summon values (`Optional.some(x)`, `C.empty`) so construction must be expressible at the capability level.

**`satisfies` declarations** connect abstract constructors to concrete data types. The mapping is by name using `as`:

```
data Maybe of A:
    Just(value: A)
    Nothing

Maybe satisfies Optional:
    Just as some
    Nothing as none
// fold is auto-derived from the two variants
```

Key design rules:
- **`extends` vs `satisfies`**: `extends` is cap-to-cap inheritance (`cap Monad extends Functor`). `satisfies` is type-provides-cap implementation (`Maybe satisfies Optional`).
- **Satisfaction declarations are separate** from data definitions — they can live in the same module or a different one. Third parties can write them.
- **Brought into scope via `use`**: `use shop.box.Box satisfies Optional` makes the satisfaction mapping available at the use site.
- **Multiple satisfactions possible**: different packages can map the same data to different caps, and to the same cap more than once; `using` chooses between satisfactions of one pair (`spec/type_system.md` Rule 8.4).
- **No orphan surprises**: a satisfaction is visible only where a `use` imports it or in its own package. Where several satisfactions of one pair are visible and nothing chooses, the site is an error when its package is compiled, in a library as in an application (Rule 8.4.b).

### Constructor resolution

When a `Self.fn` constructor is called on a capability (e.g., `Optional.some(x)`), the compiler resolves to a concrete data constructor using `satisfies` declarations in scope.

**Context-based resolution** — the compiler infers the backing type from context:

```
// Return type provides context:
fn wrap(x: A) -> is Optional of A =
    Optional.some(x)   // resolves via in-scope satisfaction

// A field or parameter type constrains (there is no `let x: T`, P6 M18):
fn answer() -> is Optional of u64 = Optional.some(42)
```

**Several satisfying types are not an ambiguity.** When the expected type is an anonymous bound (`-> is Optional of u64`, a field `y: is Optional of u64`), the call is a choice point and the satisfying types are its candidates, selected at package compile or at link (`spec/type_system.md` §8.5). **Two satisfactions of the same pair are**: the site is an error unless `using` chooses (Rule 8.4):

```
error: two satisfactions of (Money, Ord) are in scope, and nothing chooses between them
  --> report.fixed:12:5   (level 4: in scope by `use`)
   |   shop.money.ByAmount   (use at report.fixed:2)
   |   shop.money.ByDate     (use at report.fixed:3)
  help: write `using ByAmount` at the call, in the type, or at the top of the file
```

**Direct data construction always works** — no resolution needed:

```
let z = Maybe.Just(42)
```

### Partial satisfaction with `impossible`

Any type can satisfy a cap; constructor *requirements* the type does not implement are marked `impossible` (calls to them lower to runtime panics — see spec/type_system.md §8.2):

```
u64 satisfies Optional of Self:
    Self as some
    impossible as none
```

Meaning: `u64` is always present (`some` = identity); the `none` requirement has no implementation (`impossible`). Calls to `Optional.none` whose resolution targets `u64` lower to a runtime panic — see spec/type_system.md §8.2 (Rule 8.2) for the runtime-panic semantics. The compiler does not statically verify reachability; users who need that guarantee add a `prop` excluding the offending path (per spec/properties.md, Rule P9.2 — verified props discharge the panic).

```
data NonEmptyList of A (head: A, tail: is List of A)

NonEmptyList satisfies Sequencing:
    Cons as cons
    impossible as empty
```

### Capability-set representation narrowing

New compiler pass: given all capabilities a value must satisfy, determine which concrete representations are viable:

1. Collect all `is` bounds on a value across its entire usage scope
2. Collect all `satisfies` declarations in scope for each bound
3. For each candidate representation (data types with matching `satisfies` declarations, plus compiler-known built-in representations), check if it can satisfy all bounds
4. Rank remaining candidates by score: usage × cost, measured where a profile exists, from cost bounds otherwise
5. Select the best candidate; a tie never halts the build (lock file, then the capability's own package, then declaration order; `spec/type_system.md` Rule 6.5.5). Where the choice depends on other packages, steps 1–5 run at the application link (`spec/compilation_model.md` Rule CM8.4)

### Milestone

All 11 example programs type-check with correct capability classifications, representation selection, and effect tracking.

---

## Phase 4.0: Naive backend slice (before M10)

Runs after M7 and **before** M10. Fixed's memory model (`spec/memory_management.md` §21) and representation scoring (`spec/type_system.md` §6.5.4, provisional weights) are hypotheses until measured, and nothing can be measured without running code. This slice produces running code and a baseline as cheaply as possible, so that M10, M11 and Phase 4 proper are each judged by what they change in the numbers.

### Scope

Sub-plan: `docs/plans/phase-4.0-backend-slice.md`.

Programs compile to LLVM IR, link and run with correct output. The required set is examples `01` and `03` plus a small set of benchmark programs. Examples `01`–`06` all type-check with no diagnostics (`docs/Phase3Conformance.md`), but `02`, `04`, `05` and `06` could not run as written: each called a member that no rule defined yet (sub-plan §3). `04` and `05` joined the slice when their blockers closed and run since 4.0.M6. `06` and `02` are left out: `06` pending a decision on `Monad` members for sum data, `02` until M11.

The slice is deliberately naive, and does not conform to the spec's guarantees:

| Concern | Slice behaviour | Replaced by |
|---|---|---|
| Quantities | Every binding treated as ω | M10 |
| Placement | Every boxed value is `Heap` with a header | M10 lifetime classes, Phase 4 region lowering |
| Reference counting | `dup` at every additional use, `drop` at last use. No reuse, no borrowing | Phase 4 Perceus inserter |
| Representation | One fixed default per capability classification (the rule table in `phase-3-typer.md` §5.8). No scoring, no packed layouts | M11 |
| Folds | Fused sites (Rule 7.4.b.1): no intermediate structure, lambdas inlined (Rule 7.4.b.2). Elsewhere a closure call per step; a fold of a parameter fused where the consumer is inlined at a call with a fresh `unfold` (2026-11-23, later), generic consumers and transformers in their clones, in every mode (2026-11-25); not fused: a right fold of a list, a fold of a parameter passed a kept structure, effectful steps | Phase 4 fold specializer (`backend/Fusion.scala`) |
| Effects | Runtime effects as direct calls, abortive operations by checked abort. No capturing handlers in the slice | Phase 4 evidence passer: direct tail resumes, capturing handlers with yield-bubbling continuation frames, persistent handler cells, per-site `fx.resume.<site>` (built) |
| Parallelism | On the CPU: `tabulate` of the built-in array in lanes (`backend/Lanes.scala`, `fx_lanes` in `fixed_rt.c`), and the independent calls a function makes of itself, a tree's `fold` included, and the arguments of a call after `par`, with `parMap` and `parFoldMap` in the prelude over it (`backend/Forks.scala`, `fx_fork`) | `docs/plans/parallel-lanes.md` |

### Deliverables

| Component | Description |
|---|---|
| Core IR, minimal monomorphizer and lowering | Only what the required set exercises. Abortive effects by checked abort; no evidence vectors yet |
| Naive RC inserter | The table above |
| **LLVM IR emitter** (`backend/EmitLLVM.scala`) and a small runtime (allocation, counts, console) | Kept and extended by Phase 4 |
| `ExampleRunSuite` | Golden standard output per example for a fixed standard input, plus a leak check (allocations equal frees) |
| Runtime benchmarks (`bench/runtime/`) | Five programs, each stressing one thing a later milestone claims to improve: binary trees, a counted loop, a list pipeline, a record-heavy workload, an abort-heavy loop (sub-plan §4.9) |
| Baseline record (`docs/baselines/`) | Per benchmark: wall time, peak resident memory, allocation count, RC operation count. The runtime keeps the two counters |

### Milestone

`ExampleRunSuite` passes for `01` and `03`, and the baseline record is committed (sub-plan milestone 4.0.M5). M10 may start then. Every later milestone that claims a runtime effect reports the same four numbers against the baseline.

---

## Phase 4.1: Polymorphic Baseline and Specialiser

The goal is a compiler that complies with `spec/compilation_model.md`. Every function reachable from a root gets one polymorphic baseline version that receives witnesses for its type parameters (value witnesses, capability tables, evidence) and operates on values of parameter type through them. Specialised clones, keyed by known type, ownership, lifetime class and handler, are built on top of the baseline under one size budget per function and in the order of their score, and the `--no-specialise` build mode builds only the mandatory specialisations. The monomorphic lowering of Phase 4.0 is replaced.

The detailed plan and milestones are in `docs/plans/phase-4.1-baseline-specialiser.md`. The milestone: every example that ran before still produces the same output in both build modes, and the runtime benchmarks are re-measured against the previous baseline in `docs/baselines/`.

Decision P6 superseded some of the rules this phase was built against (ownership clones by score, the lexical weight, tables per instance, the caller-chosen / callee-chosen result rule, coherence); the sub-plan's note lists them.

---

## Phase 4.2: Resolution round P6

In progress. What must be built for the compiler to meet decision P6 (`docs/decisions/P6-resolution-round-2026-11-20.md`) as written into the specs. Ordered by dependency; each entry says what it depends on and opens with its state: **Done**, **In part** (with what remains) or **Not started**. What was found and fixed on the way is listed in `docs/decisions/P0-spec-review-2026-11-20.md` §4. Several entries need **packages** (more than one package compiled separately, floor entries, the interface and body tiers, `spec/compilation_model.md` §6–§7), which no phase has built: Phase 4.1 compiles one program as one package.

| # | Work | Spec | Depends on |
|---|---|---|---|
| 1 | **Not started. Table-call convention derived from signatures.** A requirement's parameter is `own` iff a value of its type can become part of the result, `read` otherwise (a value of type `Self` contains its capability's `of` parameters, a type variable only itself, a function type only a function type or a data type with a function field); the exclusive pointer covers only `own` parameters of type `Self`. Today every table call passes every argument under `own` | Rule CM4.6, P6 D9 and amendment B1 | the capability tables and adapters of 4.1.M6 (built) |
| 2 | **Not started. Benchmark with capability-bounded parameters**, measuring the convention of 1 against `own` everywhere, before the convention is frozen | OQ-CM18, P6 D9 | 1, with the current convention kept selectable |
| 3 | **In part. `pub`.** Packages default to private declarations. The parser accepts `pub`, the interface exports public declarations and the typer checks for private types in exported signatures (E063). Dropping unreferenced floor entries remains open. | Rule 8.6, Rule CM6.2, grammar §2 | parser, typer and packages |
| 4 | **In part. `using`, named satisfactions, and the satisfaction recorded in a type.** Done: `E066` for an unnamed satisfaction of a pair that has a built-in or prelude one (`typer/Declarations.scala`); after `E066` the declaration is not checked further; its message names `as X`, which does not parse yet (`P001`); a derived satisfaction of a prelude data type is not covered (`Order satisfies Show` is accepted and its body used). Since item 56 of the coordinator's queue (2026-12-16) the scanner reserves `using` (as a name it is `P010` or `P001`, as any reserved word) and the parser answers each of its three places (`using X` at top level, `f(xs) using X`, `Set of T using X`) with `P099`, satisfaction choice not built. Not started: grammar (`as` for the name of a satisfaction), resolution in four levels replacing the coherence check of capability closure, `E061` at package compile for a site that levels 1–4 do not decide, with both ways out in its help (Rule 8.4.b), the automatic names of an unnamed satisfaction (`DefaultMoneyOrd`, `DerivedMoneyOrd`, Rule 8.4.d), and operators and tables that follow a named one where it is selected (Rule 8.4.c; today a program's `i64 satisfies Eq` body is ignored), `Tree of Money[Ord = ByAmount]` in type equality, and table and clone symbols formed from the satisfaction's identity. Satisfactions are already keyed by symbol (17) | Rules 8.4, 8.4.a–8.4.d, CM6.5, CM6.6 | capability closure (Phase 3.1, built); the satisfaction in a choice point's pool, on 7 |
| 5 | **In part. Diagnostic sinks and bounds on generic values.** An unbounded type parameter gives `T022` for `show`, `==` and `clone` (P6 D10). Issue 18 (2026-12-18) added the prelude's `inspect` and `trace`, name and field interpolation in literal messages. Since 2026-12-28 a message with values is an interpolated literal, `trace"b = $b"`, and a hole takes any expression. Bare `unreachable` and `unreachable("…")` panic with exit 101 when reached on native builds. Generated printers handle concrete and generic values and function locations without `Show`. The prover treats `inspect(e)` as `e` and ignores `trace`. Quantity inference counts diagnostic reads and the `fip` check excludes formatting. Covered by `DiagnosticsFrontendSuite` and `DiagnosticsRunSuite`. Still open are release stripping and `--keep-diagnostics` (item 7), concrete type prefixes for choice points and the link-time type table (item 8), and device output on AMDGPU, where the runtime sinks are stubs. | `spec/diagnostics.md` Rules DG3.1–DG3.6, Rule CM8.8, P6 D10 and D11 | 7, 8 and choice points |
| 6 | **In part. Immediates, `width` and accessors.** Done (`8e8bcd6`, `6c3f118`, `e732747`): Rule CM3.5 with its draft layout for every data type whose fields do not take their layout from a type argument, in clones and baseline versions alike; the immediate is an `i64` built by shifts and ors and read by a shift and a truncation, and baseline code receives the witness `imm` for it; a type with more than 256 variants is a cell; `Order` is an immediate; `--explain-memory` lists each data type as `imm1`–`imm8` or `cell` with the reason. `points` runs 39% fewer instructions and allocates no `P` cell (`docs/baselines/runtime-2026-11-23-immediates.md`). Done (`da514af`): an instance of a parameterised type at known arguments (`Tuple of (u32, u32)`, `Maybe of u8`) is an immediate where its layout allows, in a program whose code reached from `main` has no baseline version; one reachable baseline version makes every parameterised instance a cell (`backend/Immediates.scala`, `docs/baselines/runtime-2026-11-24-layout.md`), so `--no-specialise`, which reaches baseline versions, never has these immediates. The owner kept that rule until the witnesses and accessors below exist (decided 2026-11-24, P6, round of 2026-11-24, item 13). Done (branch `s2-width`): the witness family `imm1`, `imm2`, `imm4`, `imm8`, `ref`, the record `{ kind, dup, drop, copy, width }` (`fixed_rt.c`), and the accessors of Rule CM3.7 for parameterised layouts, so the all-or-nothing rule is gone: a baseline version holds an open instance (`Maybe of A`) as a slot whose witness it computes on entry from its arguments' witnesses (`fx_w_size`, `fx_max`, `fx_w_fit`), builds it by a branch on that witness (bits by `fx_imm_put`, or the cell), reads a field by `fx_open_get` and a `match`'s variant from the low byte or the cell's tag (`backend/Accessors.scala`, `EmitLLVM`); a clone and a baseline version give an instance one layout, so `pairs` allocates the same with `--no-specialise` as by default. A type nested in itself that is not recursive (`Maybe of Maybe of u8`) is now an immediate. `--explain-memory` lists a parameterised type held by its witnesses as `witness`. The accessors are runtime routines inlined from the bitcode, not entry points per type (author's choice, Rule CM3.7). Done (owner's choice (a), 2026-11-25): a baseline version reuses the cell of an open instance where its witness says it is one (`fx_reuse_open`, `fx_reuse_excl_open`; a null token otherwise), and a field read of a borrowed open instance stays borrowed (`Rc.lentFields`); `swap`, `fold_positions` and `rose_functor` reuse as before the width witnesses. A `fip` violation names the constructor or the value's type, never a compiler variable. Costs: a baseline version drops and duplicates an open instance through its witness (with `--no-specialise` every benchmark makes 1 witness call more per line of input it reads, for its `Parsed`), and `generic_sum` with `--no-specialise` runs 9.8% more instructions: its calls at `u32` and `u64` now pass two witnesses, `imm4` and `imm8`, where they passed one, so `clang` no longer turns their witness calls into nothing; `pairs` with `--no-specialise` runs 40% fewer and allocates 862,000 cells fewer (`docs/baselines/runtime-2026-11-25-width.md`). Done (owner's choice (c), 2026-11-25): scalar replacement takes a constructor of an open instance too, so an open instance only read in a baseline version is not built (`poly_recursion` allocates 21 by default and 23 with `--no-specialise` again, 27 and 29 before). Done (owner's choice "A", 2026-11-25): a `dup` or `drop` through a witness tests its `kind` first and calls nothing for an immediate; the runtime's witness-call counter (`wops`) counts reference witnesses only. `generic_sum` with `--no-specialise` then runs 512.3 M instructions (536.3 M with the width witnesses, 488.3 M before them), and with `--no-specialise` the other 17 benchmarks run the same instructions; the default mode does not move. Not started: accessors of the first kind (choice points), flat containers at the witness's width, per-type accessor symbols for a `pub data` type if the package ABI needs them (open). The bit layout stays provisional (OQ-CM13) | Rules CM3.5, CM3.6, CM3.7, MM7.3, P6 D7, D8 | the witnesses of 4.1 (built); accessors for a layout that depends on a choice point, on 7 |
| 7 | **In part. The link stage.** The CLI links LLVM package modules and supports selection reports, target profiles, application locks, viable pins and deterministic objectives (cycles, time, energy, average power or a JSON expression). Source lowering can apply selected representations. Usage summaries count method calls and record constructor argument types through local aliases, helpers, pipes and field patterns. Direct cross-package edges for choice points, dynamic aliases, unresolved representation references in package LLVM, link-generated accessors, cost-prop inference, the type table and release clones remain open. The v1 formats are provisional (OQ-CM2). | CM8.1–CM8.8, CT8.2.a–b | items 3, 6, 8 |
| 8 | **In part. Link-unique tags and the type table.** Done, for a program compiled from its source: closures have tags of their own and no code pointer, and a call of one is a branch on the tag (`backend/Dispatch.scala`, Rule PR5.6.a). Done, for packages: the link gives closures their tags and writes their calls (`backend/ClosureLink.scala`, Rule CM8.8.a), and compiles the packages and the runtime as one module. Not built: assign the tags of data at link, subtract the type's base in `match`, and read size and field kinds from the table in `evacuate` (a witness has no `copy` since 2026-12-28). The layout remains provisional until measured (OQ-CM13). Generic diagnostics currently find the generated printer for a concrete cell through a slot in its type witness (item 5). Move this lookup to the link-time table when available. | Rules CM8.8, CM8.8.a, PR3.1, PR5.6.a, P6 D11 | 7 |
| 9 | **Replaced on 2026-12-27 by rows as a part of types** (`docs/decisions/P12-effect-rows.md`). Done: the unnamed row variable and the comparison of rows (`typer/Rows.scala`, Rules E8.5 to E8.7), the current handlers of a thread (`fx_ev_*`, `backend/LowerEvidence.scala`, Rule E7.8), on the GPU too. The capture of evidence and the confinement check (`typer/Confinement.scala`) are removed. Not built: an abort that passes a handler which is not its own (Rule E7.8, "Aborts"); a way to ask for a parameter without effects (OQ-E13) | Rules E5.5.a, E7.8, E8.5–E8.7, P12 | nothing |

Added by the owner's decisions after the consistency review (P6, third round), in the order they should be done:

| # | Work | Spec | Depends on |
|---|---|---|---|
| 10 | **Done (`087327e`). camelCase rename.** The prelude, the examples, the benchmarks, the test programs and the compiler's built-in member names use camelCase for value-level names; 157 names, golden outputs unchanged | `spec/stdlib.md` Rule S1.1 | — |
| 11 | **In part. `assume prop` and the open state** (from the other session's `38dec3d`, adapted). Built: the parser takes the contextual `assume` before `prop` in `cap`, `data`, `satisfies` and refinement-cap bodies (`DeclParsers.isPropStart`, `PropDecl.assumed`); a prop declared anywhere else, or inside another prop, is `E100` (Rule P4.3.a); the status `PropStatus` (`proved`, `assumed`, open, failed): an assumed prop the prover proves is `proved` with `W108`, one it refutes is `failed` with `E102` like any prop (owner's decision of 2026-11-26; `W109` retired), one it leaves open is `assumed`; `--require-proved` makes an assumed or open prop `E106` (class `20`); the props line counts the four; `props.lock` records an `assumed` line with the reason it is open and reads it back like any other line where no line of its file is `failed` (Rule P7.1.b). The owner's decision of 2026-11-27 ("The lock": a counterexample to an `assume prop` writes a `failed` line) is met for the static prover and its enumeration, as built before. Not built: a facts-lane decision that reads a status (none exists yet); `E102` and the `failed` line from the falsifier for an `assume prop` | `spec/properties.md` Rules P4.3.a, P7.1, P7.6, P7.7, P7.8 | `fixed falsify` for its half of `E102` on assumptions |
| 12 | **Done. `Clone` on request, honoured as written.** The typer derives `clone` only for a type that declares `T satisfies Clone` without a body (`Satisfaction.onRequest`); the prelude declares it for its data types and `String`. The backend builds it in both modes (`Lower.resolved`, `Tables`): the derived `clone` returns the receiver with its count raised, in one step and with no allocation (a list of 1,000,000 cells, `EmitSuite`); a program's `satisfies Clone` body runs where the type has one, a type parameter goes through its table, whose entry for a derived `clone` is the same share. Since the owner's decision of 2026-11-25, the result of a `clone` of a data cell at a known type, derived or written, goes through the runtime's `fx_clone` (`Methods.heapClone`): the cell itself, a use that is no read, so scalar replacement keeps the cell and frame placement keeps it and its receiver off the data stack; the memory analysis gives the receiver an unbounded escape (`cloned, at …`, class `Heap` in the report); ownership takes the result as shared, since it is the receiver's cell; a checked build (`FX_CHECK_FRAME`) stops on a frame cell given to `fx_clone`. A table's arguments escape anyway. Nothing is copied: no evacuation is needed or built (`W110` is never given). `modes/clone_heap` pins a heap cell and no frame cell for ten cases (`CloneSuite`), `modes/clone_shared` that neither the receiver nor the result is reused in place while the other is live. The notice `W111` (`qtt/CloneNotice`, a phase after the quantities, so a check shows it): a derived `clone` whose result is only read in its function, by field reads or a `match` that binds no whole value, outside lambdas and nested functions, with a hint to write `let q = p` instead. `fixed compile -o` and `fixed ship` print the warnings of a build that succeeds, before the line of the props (owner's decision of 2026-11-25; until then they printed diagnostics only when the build failed) | `spec/stdlib.md` §4.11, `spec/memory_management.md` Rules MM3.4, MM5.5.a | — |
| 13 | **Built.** Lower-case selectors in `use` import public functions from compiled package dependencies. | grammar `UseSel` | 3 |
| 14 | **Not started. No witness with an anonymous result; one choice point per requirement.** The backend today returns nothing of the kind, but treats a result as caller-chosen by inference from the body; the rule is now read from the signature, and a requirement's anonymous result is one choice point shared by every satisfaction (P6, fourth round) | Rule CM4.5 | 7 for the binding; the signature rule itself needs only the typer |
| 15 | **Dropped on 2026-12-27. Captured-evidence bit on closures**: the row of a function type says what a call performs (item 9) | Rule Q5.13.a.1 | nothing |
| 16 | **In part. Bounded native stack for derived `unfold` and `map`.** Done for linear data (a list, `Nat`): both run as one loop that builds the cells in order, each cell written into the hole its predecessor left (`Generated.inOrder`, `spec/memory_management.md` §7.1; P6, "Frame allocation: design points (2026-11-23)", F6), with no reversal; the generated `size` of a list is a loop. Done (`00e0213`): the `unfold` of a branching tree that fusion leaves, whose step is a closure built in view, has its step inlined into the recursive function that builds the tree, so no layer is a cell. Done: a tree's derived `unfold` and `map`, that inlined `unfold` and the copy of Rule Q9.3 allocate a node before its children, by the same holes (`Generated.nodeFirst`; P6, round of 2026-11-24, item 15). Measured (`docs/baselines/runtime-2026-11-25-holes.md`): `bintrees` from 1.64 to 0.61 times C's cycles, its hardware cache misses from 0.83 M to 0.07 M (cachegrind, which models no prefetcher, counts the same misses before and after: the traversals now read the nodes in address order); `tree_twice` half the cycles; `shared_map` 21% fewer instructions. Done (owner's decision of 2026-11-25): a function proved unable to abort (`Aborts.total`: no `fx_abort`, no checked operation aborting to a handler, no closure or table call, only calls of proved functions, recursion included; every function in a program that aborts nowhere) writes no hole marker and fills with a plain store (`EmitLLVM`); a step passed as a closure keeps it unless a step copy (`Steps`) makes it known (`modes/hole_total`, `HoleSuite`). Instructions, default mode: `shared_map` −1.75%, `scratch_tree` −1.13%, `bintrees` and `tree_twice` −1.02%, `points` −0.91%, `pairs` −0.76%, two more under 0.1%, the rest unchanged (`docs/baselines/runtime-2026-11-25-hole-markers.md`). Done (2026-12-27): the `foldRight` that a program's own linear data gets with `Folding` is the derived `fold` (`typer/PartFolds.scala`, `modes/part_folds`). As a `match` it ended a list of 3,000,000 elements with a stack overflow in every build, unless LLVM made a loop of it; now it takes 96 MB there, where the `match` with enough stack took 190 MB. Not started: trees, rose trees and snoc lists still take one native frame per level (data with several recursive fields needs a heap work list of (seed, hole) pairs); a cell with a hole is not built in the hidden destination of Rule MM7.1 | `spec/type_system.md` Rule 7.4.b.3, `spec/memory_management.md` §7.1, Rule PR7.3, OQ-PR5 | nothing; it is a change to how constructors flow through every backend pass |
| 17 | **Done. Satisfactions keyed by symbol**, and the bodies of `satisfies` blocks lowered by the backend (`Symbols.satisfactionsOf`, `backend/Satisfied.scala`), in both build modes | `spec/type_system.md` Rule 8.4 | — |

Added by the owner's decisions of the fourth round (P6, "Owner's decisions (fourth round)" and the sections after it):

| # | Work | Spec | Depends on |
|---|---|---|---|
| 18 | **In part. Exit codes by error class.** Done: every diagnostic code has its class (`DiagCode.errorClass`, beside the codes; a code the compiler reports only as a warning has `0`, and such a code is a `W` code and no other is, checked in `CompilerSuite` and by `Diagnostic`; `W021`, `W081`, `W092` were `T021`, `E081`, `E092` until 2026-11-25), and `Main` exits with the smallest class among the errors of the run (`Main.exitCode`): `2` for a usage error and for an input file that cannot be read, `18` for `B004` and for an output that cannot be written, `1` for an uncaught exception (the JVM's own). Not built: `a + b`, which needs composed commands. Of the table's codes the compiler emits `E066`, `E067`, `E068`, `E069` (item 47), `E072`, `E080`, `E083` (item 51, class 12), `E085`, `E090`, `E091`, `E093`, `E095`, `E100`, `E102`, `E103`, `E106`, `E107`, `E108` (item 47), `E109` (item 26), `E111` (item 49) and `E110` besides its own `E`, `P`, `T` and `B` codes (`T013` is retired, item 47); its warnings `W021` (an unused binding), `W060` (item 23), `W061` and `W069` (item 47), `W062` (a qualified call of a member the receiver's bound excludes, owner's decision of 2026-11-30, item 3; `Typer.excluded`), `W081`, `W092`, `W108` (item 11), `W111` (a `clone` not needed, item 12) and `W112` (a program's own `Eq` or order on a primitive, item 26) have `0` (`W109` is retired); the table's other codes (`E060`–`E065`, `E070`, `E071`, `E082`, `E084`, `E086`–`E089`, `E094`, `E101`, `E120`, `T024`, `T026`) are not emitted yet (`E104` is retired, item 47; `E105` was never emitted and is retired with Rule P10.3, owner's decision of 2026-11-30, item 2). The compiler's `T015` for an undeclared effect became the spec's `E080` (item 31) | `spec/reports.md` Rule RP5.5 | nothing; classes of commands not built yet (`link`, `verify`, `release`) come with them |
| 19 | **In part (`T029` for an empty `[]` of unknown element type is built; the ascription is built). List literals as choice points, and type ascription.** Built (2026-12-04, the coordinator's queue, item 21): the parser's `AscribedExpr` (`e is T`, postfix, one per operand, between `*` and prefix `-`: `-128 is i8`, `2 * (3 is u16)`; `Trees.Ascribed`), and the typer's Rule 5.11 (`typer/Ascriptions.scala`): `e` is checked against `T` and `e is T` has the type `T`, so `[] is List of u8`, `[1, 2, 3] is List of u8`, `255 is u8`, `1.5 is f32` and `need(Mb.Nothing is Mb of String)` compile, `256 is u8` is `T023`, a string, char, bool or float at an integer type and `xs is List of u16` for a `List of u8` are `T002`, `is C`, `A is C`, `cap`, a capability's name, an alias of capabilities and a refined type are `T024`, and a type name not in scope is `T001`; the `T029` hints of the empty list and of a bounded argument (`typer/Unsolved.scala`) give the `is` form. The backend lowers `e` (no code of its own), and the range goals read through it (`modes/ascription`, both modes; `AscriptionSuite`, `ParserSuite`); the tree-sitter grammar had the form. Built (2026-12-07, the coordinator's queue, item 25): every other reader of an expression's shape reads `e` through the ascription with one helper, `Trees.bare` (Rule 5.11, item 6): the totality check's descent and callee, a guard's scrutinee binding, the quantity phase's callee, argument and `let`-bound lambda, the prover's fragment, and the backend's callee, so `(g is A -> B)(x)` with a top-level `g` builds and runs (`modes/ascription`; `TotalitySuite`, `ArithmeticSuite`, `QuantityPhaseSuite`, `PropsSuite`). Not built: the rest of this row. The typer types a list literal as an abstract constructor call through `Sequencing` (today it gives every literal `List of E`; at an array type it is to be one allocation and `n` stores, not `n` calls of `cons`, `spec/stdlib.md` Rule S4.14.c), gathers the context's requirements into the bound of its choice point, then examples 02 and 11 return to literals (`[1, 3, 5, …]`, `[5, 2, 8, 1, 9, 3]`) | `spec/type_system.md` Rules 5.10, 5.11, grammar v0.4.14 | the parser and typer for the ascription and for cases 1 and 2 of Rule 5.10; a choice point bound at link (case 3), on 7 |
| 20 | **Done (`0d864ba`). Loop form of the derived `fold` of linear data**, adopted by the owner: the spine reversed (in place only where exclusively owned, into a copy otherwise), then folded from the end in a loop (`Generated.foldDown`), so `fold`, `para`, `unfold` and `map` of linear data all run in bounded native stack. Measured on `nat_loop`: 8.1% more instructions, 23% fewer best cycles (`docs/decisions/P0-spec-review-2026-11-20.md` §4). Trees keep one frame per level (16) | `spec/type_system.md` Rule 7.4.b.3 | — |
| 21 | **Not started. Derived `Functor` through a function result** (`u64 -> A`): `map` composes `f` after the field. Built: `Functor` derived only where `map` reaches every occurrence of the rightmost parameter, with a diagnostic naming the blocking field, and with no declaration needed | `spec/type_system.md` Rule 7.4.c; P6 fourth round, "Derived `Functor`" | — |
| 22 | **In part. `Overflow` and `DivideByZero` effects** on integer arithmetic (P6 fourth round, confirmed). Built (coordinator's queue, item 28): a program's data type that satisfies `Numeric` takes the operators, both bound forms and integer literals (`fromI64`, `T023` outside `i64`), running its block's members directly, in a clone and through a table (`modes/numeric_data`); a literal is a `fromI64` edge of Rule 7.4.h. The six `checked…` members have default bodies in the prelude's `Numeric` (coordinator's queue, item 30), typed (`TyperPhase.preludeDefaults`) and lowered at the program's type (`Satisfied.defaults`), so the block may leave them out. Done (`docs/baselines/runtime-2026-11-24-arithmetic.md`): the prelude's effects, `Arithmetic`, `ArithmeticError`, `arithmeticOrNone`, `arithmeticOrError`; effect aliases expanded in `with` clauses; the rows of `Numeric`'s requirements and its `wrapping…` and `saturating…` members (on the primitive types, directly and in tables); operations on bounded integers and on type parameters perform the effects (`typer/Ranges.scala`), floats none of the two (`Rounding`: item 61); `T025` for constant arithmetic; removal by the static prover's range goals (premises: types, `if` conditions, `match` literals, binders and guards, an earlier case's guard in a later case where its pattern covers the later one (owner's decision of 2026-11-30, item 8; `typer/Guards.scala`, binders as paths of the scrutinee through `Context.paths`; on a binding typed only by bounds, each variant pattern read as the type it names, item 45), fields read twice, `/` and `%` by a literal, `%` by a variable, and since `3632db7` the range of a list's elements in a `map` function or left-fold step where the list's builder is in view, Rule E3.6.d, item 4, confirmed by the owner on 2026-11-24, item 6; decided during typing, in rounds, under the package's budget, and recorded in `props.lock`, item 30); Rule E3.6.e.3, `W081` and removal of an unused declared effect, for every effect (the language has no `pub` yet); checked operations in the emitter (`llvm.*.with.overflow`, a divisor test, `MIN / -1`, narrowing `fromI64`) branching to `fx_panic_arith`, or, in a program where code that `main` reaches installs a handler (a `handle` that only unused code holds, such as the prelude's `arithmeticOrNone` behind a table no clone calls, does not count: `docs/baselines/runtime-2026-12-15-round7.md`), to an abort for every failed check; the runtime's handler at `main` (position, status `101`); `T032` for `i128` and `u128`; a checked operation counts as an effect wherever the backend asks whether a step is pure, so it keeps a `fold` or `unfold` from fusing and a tree fold from being a fork site (`spec/quantities.md` Rule Q5.13.a); the examples, benchmarks and test programs declare what they perform. Built since the decision of 2026-11-25 (P6, last item): the position of an operation called through a capability table travels as a hidden last argument of every entry of a prelude requirement whose row has `Overflow` or `DivideByZero` (`Numeric`'s ten), an entry over a `satisfies` body ignoring it (`spec/compilation_model.md` Rule CM4.6); the runtime's global and `fx_arith_at` are gone, the messages unchanged, and `generic_sum` in `--no-specialise` runs 4.0 M (0.8 %) fewer instructions. Built (owner's decision of 2026-11-25, Rule E3.6.b): an operation, or a `Numeric` member call, typed while its type is still a variable (a numeric literal's, a lambda parameter's) performs nothing once a round solves that type to `f32` or `f64`, in a lambda's row as in a body's; the next round types it as a float operation (`Ranges.floats`), and the rounds end when that set no longer changes. Prop bodies (Rule E3.6.g; owner's decisions of 2026-11-27 and of 2026-11-30, item 6): a prop body is typed in an erased context, so its calls of functions with refined parameters give no `E107` and its operations perform nothing but decide their range goals (item 29); a call in it takes its callee's effect summary table (item 32) as in a body, a call of a member of `Numeric` that stands for an operator (`add` … `negate`, `wrappingDiv`, `wrappingRem`, `saturatingDiv`) decides that operator's range goals (`Ranges.asOperator`), and an arithmetic effect a call keeps is `E103` at the call (`PropTyper.unprovedCall`). An integer literal at a type parameter in a prop performs nothing, a negated one being a literal with its sign (owner's decision of 2026-11-30, item 7); it is checked against each integer type that a written instantiation (a capability or data type applied to arguments, a satisfaction's capability) or a refinement of an integer parameter by its generator gives that parameter, `T023` at the instantiation (`typer/PropLiterals.scala`); an instantiation made by inference is not checked. Not built: Rule E3.6.e.2 (a refined second function, which waits on the grammar of refinements); `widen` and `T026`; data invariants and props as premises; refinements other than on integer parameters of top-level `fn`s (a return, a field, a `let`, a constructor's result, an alias's use), `assume prop`; Rule E3.6.e.1 beyond calls of a `fn` by name (built as the effect summary table, item 32); Built (owner's decision of 2026-11-24, item 8, "refined parameters with `E107`"): refinements on integer parameters of top-level `fn`s, premises in the body and proved at each call by name or `E107`, recorded in `props.lock`; a `fn` with one named as a value, and an integer refinement written anywhere else, are `E107` (`typer/Refinements.scala`, `Ranges.established`, `Ranges.callerKnows`, the seam where a call meets what its caller knows; `spec/effects.md` Rule E3.6.e as built; `RefinementSuite`, `modes/refined_params.fixed`); the guard (`if n > u64.max / 3: Overflow.overflow() else: …`) stays the other way to bound an input; a branch straight to a known handler (§3.6, "Compilation"); `N.max` on a type parameter bounded by `Limits`; `u64.max` as a constant operand (`u64.max + 1` is not `T025`; the prover knows it as its value since item 32). Built since the decision of 2026-11-24 (P6, round of 2026-11-24, item 8): the prelude's `cap Limits` with the static members `min` and `max`, which every integer type satisfies, the compiler providing the constants (`u64.max`; a primitive type's name is the qualifier of its static members, `spec/stdlib.md` Rule S4.9.a), for a guard that bounds an input (`if n > u64.max / 3: Overflow.overflow() else: …`, the accepted way for now; `list_pipeline` writes it so, with the same output and 5 allocations); and the source position in the panic of `Overflow.overflow()` and `DivideByZero.divideByZero()` performed by name, which record their kind and position as a failed check does (`fx_abort_arith`). The owner's answers of 2026-11-24 to the baseline's questions (P6, round of 2026-11-24): `main`'s row and units with errors under Rule E3.6.e.3, and `List.length` as a generated member, stand as built (items 3, 4); when range goals are decided, and their budget and record, are built (item 30). Rule 7.4.b.1, condition 4, as the owner confirmed (2026-11-23, answer A), leaves `01_basics`' `fibIter` unfused: its generic step performs `Overflow`. `list_pipeline` and `fresh_map`, left unfused by it at first, fuse since `3632db7`: `list_pipeline` bounds its size by a guard that performs `Overflow`, and `fresh_map` writes its `map` function at the call, where the element premise proves it in range (`docs/baselines/runtime-2026-11-24-ranges.md`). A function proved in range, or one that handles the effect itself (`arithmeticOrNone`, a `wrapping…` member), fuses | `spec/effects.md` §3.6, `spec/stdlib.md` §4.9, §4.13, `spec/type_system.md` §5.7 | effect inference (M7, built), abortive operations in the backend (built), the static prover (29, in part); refinements at the other places a value meets a refined type wait for those forms (8.5.1 stage C) |
| 23 | **In part. Prelude names: hiding, a path, renaming imports** (P6 fourth round). Done: the prelude's own scope, syntax and derivation naming the prelude's entities, no derivation of a program's capability, and `T004` for `IDENT is Bound`. Built (2026-11-30, the fault the owner's round of 2026-11-30 named): `W060` at each top-level declaration of a data type, capability, effect, type alias or function whose name the prelude declares (`typer/Hiding.scala`), without the help line, which names `use std.prelude.<Name> as …`; examples 02, 03, 04, 06, 07 and 08 get it (02 `Sequencing`, `Folding`, `Filtering`, `Empty`, `Optional`, `Sized`; 03 `Optional`, `Fail`, `Map`; 04 `Json`; 06 `Optional`; 07 `Nat`; 08 `Fail`). Issue 18 (2026-12-18) extends this to `inspect` and `trace`. A program's declaration hides the prelude sink with `W060` and behaves as an ordinary function, as in example 05's `inspect` (Rule DG3.1). Not started: `W060` where a `use` hides a prelude name; the package `std.prelude` and `use … as …` (grammar `UseRename`) in the parser and namer; diagnostics and hints that print `std.prelude.<Name>` or another package's path instead of the internal `prelude.<name>`; `T003` for a declaration and a `use`d name, or two `use`s, with one name; `T004` for a bare `of` parameter and a row variable named like a bound name. | `spec/type_system.md` §4.3, grammar v0.4.15 | the prelude scope of 4.1 (built); exports to importers need packages (3, 13) |
| 24 | **In part. Totality.** Done (`typer/Totality.scala`): recursion between named functions is accepted when structural or under the prelude's effect `Diverge`, and is otherwise `T027` with the ways out (`fold`, `para`, `unfold`, a `match`, `with Diverge`); a cycle among a capability's default bodies through `Self` is `T028`. Done (`typer/Ranking.scala`, 2026-12-26): a cycle is accepted where its calls end by measures, each a line of parameters that the calls pass whole or in part, or an integer made of the parameters that the prover shows to fall, or to rise, at the calls (since 2026-12-31 wherever it starts and whatever bounds it, since it ends by its `Overflow`): a count down or up, several counters, two lists merged, several functions; since 2026-12-31 also a field of a record or an element of a tuple, the size of any argument, the weight of a value (`typer/Weights.scala`: a filtered or mapped list, trees still to visit), and a counter of a type parameter's type, judged at each instantiation. Done (`typer/TotalityReport.scala`, 2026-12-28): the mark `rec` and the warning of Rule 7.4.h.2. A call through a member a data type derives from its fields (`show`, `==`, the order) is an edge to the bodies its fields' types give the member, so `compare` written as `W.W(self) < W.W(other)` is `T027` (`T028` in a default body). Done (`typer/UnfoldTermination.scala`, `typer/Members.scala`, `backend/Generated.scala`, `backend/Fusion.scala`): derived `unfold` performs traversal-induced `Diverge` by default unless its step is proved to terminate (by the measures of `typer/Ranking.scala`, as a function of the seed that calls itself; Rules 7.4.i, 7.4.b.1 exclude unproved `unfold`s from fusion), while preserving all effects performed by the step itself including `Diverge` (Rule E5.5.a); derived `unfoldN(limit, seed, step, end)` bounds unfolding depth (returning `end` without invoking `step` at `limit == 0`), adds no traversal-induced `Diverge` while preserving `step`'s own effects, and fuses with `fold` (including with non-empty `end` values, folding `end` in order when depth reaches 0) when `step` is pure (Rule 7.4.i.1). Not started: prop-based `assume prop` termination discharge for arbitrary `unfold` step shapes (OQ-T4); the two shapes the check rejects though they terminate (a `match` on a tuple of parameters, `t > t2` inside `compare`; a nested `fn` called on a sub-value is accepted since item 22); a structural recursion through a wrapper or a tuple (`W.W(l) == W.W(l2)`, `(t, t).show()`) descends again (2026-12-03, the coordinator's decision B: `Totality.strictOf` follows the arguments of a constructor or a tuple of a type that derives the member, all of one parameter's strict sub-values, a mix staying `T027`; `TotalitySuite`). A struct literal, untyped (`T005`), is read the same way, and a call on a value built with one, or left untyped, has an edge to every body of a member of that name and to its default, a field of unknown type reaching (`Totality.unreadable`; a `let` bound to a literal is never a sub-value) (2026-12-03, the coordinator's queue, item 10: before, `W { a: self }.show()` inside `L.show` passed the check and stopped at `B005`). A cycle that passes through a `satisfies` body and back into a default body is the type's `T027`: each default a program's block runs is walked again as the type's body (`Totality.inherit`) (2026-12-03, the coordinator's queue, item 12: before, it was accepted and looped at run time). A function nested in such a default is walked once for each type that runs it, and one nested in a written body is the type's too (2026-12-04, the coordinator's queue, item 18: before, a cycle through it was accepted and looped). The measure of descent (2026-12-04, the coordinator's queue, item 22; owner's decision, item 15): each call of a cycle is smaller, equal (the parameter passed whole) or unknown, and a cycle is structural when, along one line of positions, no call is unknown and the equal calls alone close no cycle (`Totality.structural`, `acyclic`; a nested `fn`'s declaration is no call, its uses are; `T.n(a)(b)` and `b |> T.n(a)` are now an edge of `T.n(a)`, where they were one of `T.n(b, a)`, which misread the descent), so `Tr satisfies Sized: fn left = via(self)` with `via`'s arm calling `l.left()` is accepted, top-level and nested (`modes/descent`, both modes); of `TotalitySuite`'s refusals one flipped, `f(xs) = g(xs)` with `g` calling `f(t)`, which ends (each way round passes the tail), and its test now refuses `f(xs)` instead. Calls through a bound (2026-12-07, the coordinator's queue, item 23; owner's decision, item 15, second change): `x.sz()` with `x: T is Sz`, and `T.mk()`, is an edge to the bodies of the types the calls of its function pass at `T`, followed through generic callers (`Totality.bind`, `throughBounds`; a generic function a node per instantiation its calls give with closed types, up to four levels and 32 instantiations, else one node for every caller with the types of all its calls, 2026-12-08; a field read of a parameter, `self.k`, a strict sub-value, so a helper used at several levels of a program's types runs, `modes/bound_instances`, both modes), and to every body of the member where the type is not known (a function used as a value, an argument the typer does not settle, a capability member's type parameter), so `W satisfies Sz: fn sz = size(self)` is `T027`, also through a generic caller, while `V.sz = size(self.w)`, a recursive type through the helpers and a helper on a value of another type run (`modes/bound_edges`, both modes); of `TotalitySuite`'s acceptances two flipped, both loops: `T.show = shown(self)` with `shown` calling `x.show()`, and a default `plus(x: T is Sz) = x.plus(x)`; no file under `examples/` or `bench/` that compiled gets a new `T027`. An arithmetic operator is a call of `Numeric`'s member (`+` of `add` … prefix `-` of `negate`), an edge on a value of a bound (2026-12-08, the coordinator's queue, item 26; `TotalitySuite`): a program type satisfies `Numeric` with written bodies and reaches `a: is Numeric` and a named `T is Numeric` alike: an anonymous bound in a parameter is a type parameter (Rule 5.1.1), its function a node per instantiation (2026-12-08, the coordinator's queue, item 36, pinned in `TotalitySuite`), so `M.add` calling `sum(7 is u8)` with `fn sum(a: is Numeric)` runs `u8`'s `add` there and is accepted (at the node for every caller it would reach `M.add` again, `T027`), while `M.add` calling `sum(self)` is `T027`; a nested `fn` is taken per instantiation as a top-level one since item 40 (2026-12-08; `TotalitySuite`): `M.add` declaring `fn h(a: is Numeric)` and calling `h(7 is u8)` was a false `T027`, and runs in both modes; `h(self)` is still `T027`. Since item 45, a type parameter only the result names takes the type the call's context expects: `W.fromI64` of a generic `W` written as `W.W(lift(n))`, with `fn lift(n: i64) -> T is Numeric`, was a false `T027`. Found on the way and fixed: in a default a type runs, `fn h(a: is C) -> u8 = a.foo()` called as `h(M.M(0))` from `foo` was accepted and looped (a cycle of the type's copy alone, taken for the default's); it is `T027` now. A default a type runs reads its capability's parameters at the satisfaction's arguments (`Totality.typeAt`), and counts as the type's body where a member would otherwise be derived from fields (`Totality.writes`) (2026-12-21: `T satisfies K of u8` with `K`'s default `eq` on `self.k()` was a false `` `K.eq` and `T.eq` call each other``, `LawsSuite`; `K of T` and a mutual `K of V`/`K of U` stay `T027`, pinned in `TotalityDispatchSuite`). Type-aware totality for generic data and capability parameters (issue 06, `typer/Totality.scala`): `Node.Body` is now specialised per concrete instantiation of its data, capability, and method type parameters (bounded by depth 4 / width 32) and resolved to a fixpoint (`settle`) together with generic functions and indirect bound calls, with conservative fallback to `instances` / `every(member)` whenever arguments are non-closed, exceed depth/width, or arrive via unresolved dispatch (`W.sz -> Box.sz -> W.sz` directly and via `size(a)`, capability parameters, method parameters, nested/mutual/growing wrappers are now `T027`, while safe generic instantiations such as `Box.Box(K.K(...)).sz()`, `Box2 of W` structural descent, and `Nest of (Box of A)` structural descent pass; pinned in `TotalitySuite`). Fallback completeness (2026-12-17): receiver types are also recorded from every constructor site (including nested functions and indirect forwarding) and from successful generic/body instantiations, and a type parameter with no recorded instantiation now reaches `every(member)` instead of dropping its edge; `TotalityConcrete` resolves nested functions and preserves nested scopes, so a `hide` nested in `W.sz` and 20 forwarding calls past the inference depth are `T027` (`Box.read` and `W.sz`), while `control`, `safe`, `bounded_bodies` and `long_lists` stay valid, pinned in `TotalitySuite`. Limits: forwarding inference past depth 16 or type arguments past depth 4/width 32 degrade to unknown and thus every body of the member (sound, possibly over-approximating); an untrackable constructor argument (unsolved choice point, abstract bound) likewise degrades to every; calls through a closure value are not edges; construction and instantiation evidence is whole-unit only. Done (`typer/Positivity.scala`, 2026-12-30): what uses a field or an operation through which a function can be given itself performs `Diverge` (Rule 7.4.n, which closes OQ-T5). Remaining gap: cycles across packages, when a generic body is only instantiated in a downstream package, or a type of an importer ties a knot through a capability in a field | `spec/type_system.md` Rules 7.4.h, 7.4.i, 7.4.j, 7.4.n | — |
| 25 | **Done. Derived `para`**, in both build modes; since 2026-12-28 a callback takes a function for each recursive field, which folds it where it is called (`typer/Paras.scala`). Where every callback calls each function on every path: for linear data in bounded native stack, keeping every original sub-value alive (one allocation per cell, no reuse in place) | `spec/type_system.md` Rule 7.4.g | 20 |
| 26 | **Done. Derived `Show`, `Eq` and `Ord`** in the backend (`Generated.derivedShow`, `derivedEq`, the derived `compare`; since 2026-12-28 default bodies of the prelude, written out by `backend/Derivations.scala`), at known type arguments, `show` and `eq` also through tables built at run time; a program's `satisfies` body takes precedence. Built 2026-12-01 (owner's decision of 2026-11-27, "Equality", item 1; `spec/stdlib.md` §4.8, Rule S4.8.a): the ladder `Eq`, `PartialOrd extends Eq` (`lt`, `le`, the operators; laws `reflexive`, `transitive`, `antisymmetric`), `Ord extends PartialOrd` (`compare`, law `total`) (replaced on 2026-12-02 by the three tiers, below); a table of `Ord` takes `lt` and `le` from `compare` as the hidden entries did, a satisfaction of `PartialOrd` alone writes them; the prelude's laws are typed in every unit and offered as `proved` premises at a type parameter, a bound or a data type whose order is derived (`props/Premises.scala`, `LawsSuite`); a data type with a declared order discharges them as props of its own, `assumed` where open. Built 2026-12-01, evening (owner's decision of that evening, item 2): a type that declares its `Eq` derives no order, nor does a type with such a field at any depth (`Satisfaction.derived`), and `<`, `compare` or a bound of `PartialOrd` or `Ord` on it is `T010` with the hint to write its order (`Satisfaction.noOrder`). Built 2026-12-01, evening (item 1 of that evening's decision; `spec/stdlib.md` Rule S4.8.a): those laws are decided, with the definitions `T.eq#body`, `T.lt#body` and `T.le#body` (the last two from a written `lt`, `le`, or `compare` read as `Less` and not `Greater`, `PropBody.bodyDefinition`, `Premises.definitions`) and the derived `==` as identity (`Premises.ofLaw`) as hypotheses; a counterexample of data values is confirmed by evaluation (`prover/Witness.scala`, for a prop whose data types carry no invariant, `Obligation.free`); a law not decided is `E112` until `assume prop <law>` (a third form of `PropDecl`, `Trees.LawRef`; `editors/tree-sitter-fixed` too); `modes/bounded_bodies` writes the assumptions of its generic orders. Prover version `+8` (`+9` with the search before the solver). A written `lt` or `le` in an `Ord` block is read as well, as the code runs it (coordinator's probe, 2026-12-02). Built 2026-12-02 (item 6): reads of the structure are found by their site (`typer/ReadSites.scala`): one not on a parameter of its owner, in a lambda, a generic function or another type's member, is `E109` there; a reader's prop proved through `Substitutive` is no evidence (`Props.unaided`); a member a derived field accessor serves is a reader (`Substitution.accessors`), and `Substitutive[N]` at a bound is offered at every type, but in a unit where a declared one has arguments or a derived member taking a function (`Substitution.unchecked`). Built 2026-12-02 (two holes found by the coordinator): a reader's prop covers the member its call resolves to, by member identity, and no other of its name (`Substitution.applied`, `Substitution.defined`; a body of another capability's member of the name no longer hides a derived accessor or `show`), and the type its `==` compares must be `Substitutive` at every depth, else `E109` names it (`Substitution.unsubstitutive`, through `Merges.structural`). Built 2026-12-02 (item 9 of 2026-12-01, evening; `spec/stdlib.md` §4.8): three tiers, `StrictPartialOrd` (`lt`, laws `irreflexive`, `transitive`; no `Eq`), `PartialOrd extends StrictPartialOrd + Eq` (`le`, `nonStrict`, `congruent`, `congruentRight`), `Ord` (`compare`, `total`); `<` and `>` ask for the first (`Typer.typedBinOp`, `Lower.slotOp`, `Satisfied.ordered`), `<=` and `>=` for the second; the laws of `<=` (`reflexive`, `antisymmetric`, `transitive`) are no longer stated; a type that declares a lower tier derives no higher one it does not declare (`Satisfaction.derived`); a satisfaction of `StrictPartialOrd` alone discharges its two laws (`Premises.reachesEq`); the data-counterexample search evaluates only definitions by a body (`Obligation.definitions`), not a law of the same shape. The canonical order of a table of `Ord` is `compare, le, lt, eq`. At a bound of `PartialOrd` the prover derives `a <= a`, the antisymmetry and transitivity of `<=` and the substitution of `<` and `<=` on either side from these laws and `Eq`'s (`LawsSuite`, "item 9's theorems"); none is given as a law. Built the same evening: those laws, proved or assumed, are premises at the type with their status (`Premises.declaredLaws`), and a satisfaction's own prop named as a law it discharges is `T003` (`PropTyper.clash`); not built: the laws of a derived order that rests on a declared one (`Wrap(r: Rev)`). Built 2026-12-02 (item 8): `Ord`'s law `consistent`, `a.compare(b).fold(() -> a < b, () -> a == b, () -> b < a)`, in the prover's fragment through the predicates `T.compare.Less` and `T.compare.Equal` (`PropBody.folded`) and the definitions `T.compareLess#body`, `T.compareEqual#body` of a written `compare` (`Premises.bodies`); discharged where a type writes `compare` beside `lt` or `le`, by construction where it writes `compare` alone (`Premises.fromCompare`); a premise at a bound of `Ord`. Prover version `+14`. Built 2026-12-02 (item 9, the derived `le`): a type that writes `lt` and no `le` gets `le` as `a == b || a < b`, so a missing `le` is no longer reported (`Declarations.undefined`'s `fromLt`, `Satisfied.derivedLe`, a table's entry too), read by the prover as `T.le#body` (`PropBody.derivedLe`), and discharges no `nonStrict` where its satisfactions are the prelude's (`Premises.derivesLe`; a program's capability may give `le` a default body); a written `lt` beside `compare` is what `<` runs and the `le` derived from it what `<=` runs (`OrderEmitSuite`); `modes/derived_le`, with a generic `Box` through a table. Built 2026-12-02 (item 9, floats; Rule S4.9.f): `f32` and `f64` satisfy `StrictPartialOrd` in the prelude, `<` and `>` on a plain float type and run `fcmp olt` (`Typer.typedBinOp` keeps `T010` for `==`, `!=`, `<=`, `>=`), directly and through a table; `modes/float_order` (NaN, `-0.0`, the infinities). Built 2026-12-03 (item 5 of 2026-12-01, evening, as item 9 reshaped it; Rule S4.7.b): the `E109` "it has an order" is gone; a type that declares its `Eq`, satisfies `Substitutive` and `PartialOrd` reads its structure freely in its written `lt`, `le` and `compare` (prelude blocks only) as in `eq` (`ReadSites.of`), their substitution resting on `congruent`, `congruentRight`, `nonStrict` and `consistent`; with `StrictPartialOrd` alone `lt` stays a reader of two values, `E109`; `modes/substitutive_order` runs a generic prop resting on `Substitutive[N]` at such a type; `assume prop` of a law that holds by construction (`consistent` beside `compare` alone, `nonStrict` beside a derived `le`) is `W108` (`Premises.needless`); a law that stands for the substitution of `==` or of the order (`Eq`'s, `irreflexive`, `transitive`, `nonStrict`, `congruent`, `congruentRight`, `consistent`) proved through `Substitutive` is `E109` (`Substitution.circular`, from `Props.unaided`; no program reaches it today, unit-tested); the prover reads a member a type does not write (`le` from `lt`, `lt` and `le` from `compare`) only where every satisfaction of the type is of a prelude capability, `Substitutive` among them (`Premises.bodies`, `preludeBlocks`; before, a program's capability that gave `le` a default body beside a `lt` in a block of its own let the prover prove `nonStrict` from a `le` that does not run). Built 2026-12-03 (item 10 of 2026-12-01, evening; Rule S4.9.f): a program's own satisfaction of `Eq`, `PartialOrd`, `Ord` (or a capability of its own that extends one) on a primitive discharges the laws of the capabilities its block reaches under the regime of a data type (`Premises.discharges`, `owes`, `selfOf`), every law of a float `E112` until assumed, an `Eq` block owing nothing of the float's own `StrictPartialOrd`; none by construction (`Premises.byConstruction`); `W112` at each such block (`Premises.primitive`), `E109` in place of `W112` where it reaches `Substitutive` *(author's choice, kept)*, `E066` for a body of `Eq`'s `eq`, or the order's `lt`, `le` or `compare`, on another primitive through a capability of the program's own, matched by member identity and given written or by a program capability's default (`MemberTables.orderedBodies`, `Premises.orderedOf`); a type declares its `eq` or order by the same identity, a default included (`TyperPhase.declaredEq`, `Premises.declaredOrders`), so a capability's own unrelated `compare` declares nothing; such a default runs as any other default (below); `modes/primitive_capability`; item 11 (2026-12-03): `==`/`!=` on a float the program gives `Eq`, `<=`/`>=` on one it gives `PartialOrd`, are legal and run its members, the float case of `Typer.typedBinOp` now going through `requireBound` like any type, whose `T010` on a float keeps the hint of `Floats.byName` (literals included); a comparison of floats in a prop is outside the prover's fragment (`PropBody.isFloat`: before, a call's float result was read as an integer term, so `nan() == nan()` could be proved; prover version `+15`); `modes/primitive_operators`; the program's written `eq`, `lt`, `le` are what `==`, `<`, `<=` run on the float, directly, through a bound and in a derived member (`Satisfied.ownScalar`, `Lower.ownOp`, and `Satisfied.hasBody`, where a program's body on a scalar now outranks the compiler's comparison in tables and member calls; before, the compiler's IEEE comparison ran); no law reaches the prover at a float (`PrimitiveLawsSuite`, `modes/primitive_eq`, `modes/primitive_order`). The componentwise order on a pair is the spec's and the site's example of a `PartialOrd` that is not total: every law proved, `compare` `T010`, `a <= b || b <= a` refuted at `P(0, 1), P(1, 0)` (`LawsSuite`). Built the same evening (item 3): `Eq` carries `reflexive`, `symmetric`, `transitive` in the prelude, discharged by a type that writes its `eq` under the same regime (`Premises.discharges`, `PropTyper.discharged`), premises at a bound of `Eq`, at a derived `Eq` and, with their status, at a declared one; `assume prop Eq.transitive` names a law of two capabilities alike (`E067` for the short name); the search for a data counterexample runs before the solver. Built 2026-12-01 (items 7 and 8 of the same decision, in part; `spec/stdlib.md` §4.9, Rule S4.9.f): `Numeric` extends nothing, the integer types satisfy `Ord` in the prelude, `f32` and `f64` satisfy `Numeric` and `Float` (`ieeeEq`, `ieeeLt`, `ieeeLe`, `isNaN`, provided as `fcmp oeq`, `olt`, `ole`, `une` directly and in tables; since 2026-12-14, the coordinator's queue, item 50, Rule S4.9.h: `sqrt` and `abs` as `llvm.sqrt` and `llvm.fabs` of the type, `pi` as the nearest constant of the type, directly, through a bound and in tables, `modes/float_math`; required of a program's satisfier by the owner's decision of 2026-12-01, evening, item 19, "A", `modes/float_own`, a program's own member of one of these names on a float making the call `E067`; since 2026-12-15, the coordinator's queue, item 51, `spec/type_system.md` Rule 5.7: a member of `Float` on a float literal not yet solved (`let z = 2.0` then `z.sqrt()`) bounds the literal by `Float` and a later use may still make it `f32` (`Typer.literalMember`, `modes/literal_members`); the totality check takes `f64.pi` and `u64.parse(s)` as the primitive type's own member, where it took every body of the name, `T027` for a block whose `pi` called `f64.pi`); Rule S4.9.g: the prelude's `data Ordered of (F is Float)` with `Eq`, `PartialOrd` and `Ord` by the IEEE comparisons, `x.ordered()` (a prelude body on `f32` and `f64`, none for NaN and `-0.0`; a table entry of a primitive now falls back to the prelude's `satisfies` body), `T033` for `Ordered.Ordered(…)` outside the prelude, `T010` with the members to use for `==` and `<` on a plain float (for `<` until 2026-12-02, item 9, floats, above), `E098` for a float literal pattern outside `Ordered.Ordered(…)` (`typer/Floats.scala`). Both decision-tree and row-by-row lowering support `Ordered` float literal patterns at field precision, including field syntax, alternatives and guards (`MatchTreeSuite`). Built 2026-12-15 (the coordinator's queue, item 51): the members of `Float` on a float literal whose type is not solved yet (`spec/type_system.md` Rule 5.7). Built 2026-12-01 (item 4 of the same decision; `spec/stdlib.md` §4.7.a, Rule S4.7.b): `cap Substitutive extends Eq`, derived where `Eq` is derived and every field type has it, provided on the integer types, `bool`, `char`, `String`, declared by the prelude's `Ordered`; the merge item's test (`Merges.structural`); a declared one checked after the prover (`typer/Substitution.scala`, `E109`): each reader of the structure, a top-level function, a written member or the derived `show`, has an empty row and a `proved` or `assumed` prop `a == b implies f(a) == f(b)`, and a type with an order was refused (until 2026-12-03, below); the prover's premise `Substitutive[T]`, `a == b` as identity, at a derived one that rests on no declared `Eq`, and at a type parameter or bound only where no type of the unit declares one (until item 6 of 2026-12-01, evening: below) (`Premises.substitution`; the readers' check sees what a reader writes, not derived accessors, `fold` or `map`). Not built: `using` (its grammar is not started, item 4), so no site selects another `Eq`; `pub`, so every reader counts. Built 2026-12-01 after the rebase onto `cap Decimal`: `BigDecimal satisfies Substitutive`, `PartialOrd` through `Ord` (`lt`, `le` from the provided `compare`), `Json.Number(value: is Decimal + Show + Eq + Ord + Substitutive)`; the prover gives no law at `BigDecimal` until data invariants are checked at construction (`Premises.provided`). Built 2026-12-01 (item 5; Rule S4.7.c): the props of a type's `satisfies` blocks are premises where a binder has the type (`Premises.ofNamed`), and the definition of a written `eq` in the fragment, `T.eq#body` (`PropBody.bodyDefinition`, `Premises.equalities`), so the prop of a function's substitution is proved, not only assumed. Built 2026-12-01 (item 6; `spec/pattern_matching.md` Rule M3.4.d): `W063` for a constructor pattern with a literal field against a type with a declared `Eq`, in a `match` case at any depth (`Patterns.literalFields`); patterns were already structural. Built 2026-12-01 (the `checked…` members of `Numeric`, `spec/stdlib.md` §4.9): six members, with prelude bodies `arithmeticOrNone(() -> self.add(other))` and kin on each primitive numeric type, compiled like any prelude `satisfies` body, directly and in tables (24 entries in a table of `Numeric`); `modes/checked_members.fixed`. `Json` still cannot use them (`B005`: its field `is Map of (String, Json)` has no representing data type). Built 2026-12-03 (Rule 6.1, a fault found by an agent): the backend compiles a capability's default bodies, once per satisfying type, `Self` that type and the capability's parameters at the satisfaction's arguments, through `extends` too, a written body of the member in any block of the type replacing it (`Satisfied.defaultBodies`, the scope's `bounds` mapping the capability's own bound to the type; `modes/default_bodies`, `default_orders`, `default_float_order`). A default that uses `Part` (2026-12-03, the coordinator's queue, item 3): typed with `Part` rigid, the `Self` of a capability without parameters being its bound at `Part` (`Declarations.defaultSelf`), and compiled with `Part` the satisfying type's last argument (`Satisfied.defaultScope`); before, the typer left it unsolved (`B005` on a type variable); `modes/default_part`. Built 2026-12-03 (the coordinator's queue, item 7; Rule 5.3): `Part` in a capability with an `of` clause is its first parameter a member's signature or an `extends` clause uses (`Members.partParam`), substituted into its members' signatures by the namer (`Namer.partOf`) and bound in its default bodies (`Declarations.scope`); none is `T034` at each use; a `satisfies` body reads the capability's parameters at the arguments its clause gives, through `extends` too (`Declarations.clauseOf`, `Members.argumentsAt`; before, they were fresh, so `fn get = "x"` passed for `Coll of u8`), in the backend too (`Satisfied.satisfactionBody`); a call on a data type whose clause names the type's parameter reads it at the receiver's argument (`Members.capMember`); a type without arguments satisfying a capability without `of` whose members use `Part` is `T010` (`Declarations.elementless`), not `B005`; the prover reads a default's capability parameters at the satisfaction's arguments (`Ambient.params`), so `T satisfies K of u8` with a default `eq` over `self.k()` proves its laws, through `extends` too; `Part` written in an `extends` clause is the capability's own (`Namer.partOf` rewrites its info too); an `of` clause's value parameters take no type argument, at a call and in a body (`Members.typeArgs`; before, `Fix of (3, u8)` read `A` as `3`); an `extends` clause that writes the element type of a capability without `of` (`cap Bytes extends Pick of u8`) satisfies it for a type without arguments; `modes/part_of`. Not built: a `satisfies` clause that names an alias of several capabilities (`Two satisfies CC of u8`) reads their parameters fresh in its bodies, as before. Built 2026-12-03 (item 12 of 2026-12-01, evening; `spec/stdlib.md` §5): a program's body of a built-in member of a primitive, `String` or a prelude data type is the type's member on every path (`Satisfied.satisfier` keys `String` too, `Satisfied.ownMember` in `showValue`, so a derived `show` over such a field calls it), `W113` at each block (`typer/Replacements.scala`, `MemberTables.givenBodies`); `Numeric`, `Limits` and `Float` on a primitive are `E066`, `Numeric` on a float too *(author's choice)*, `Float` since `Ordered`'s trusted laws read it; a program's default now also wins over a body the prelude writes (`Satisfied.preferred`); `modes/replaced_members` (`u8`, `u16`, `String`, `bool`, `ParseError`, `List`, `Maybe`, a generic `Box`). Built 2026-12-03 (the coordinator's queue, item 8): a replaced static member (`Parseable.parse` on `u8`, `Boolean.yes` on `bool`) runs the program's body, written or a default of a program's capability, as a written static body of a data type without parameters now does (`D.make(4)`; before, any written `Self.fn` body was `B005`): `Satisfied` compiles `Self.fn` bodies without `self`, `Methods.ownStaticCall` calls them on a primitive and a data type; `W113` in place of `B005`, and none at a block whose default another block's written body replaces (`Replacements.diagnostics`); `modes/replaced_static`. Built 2026-12-03 (the coordinator's queue, item 9): `Satisfaction.derived` remembers its answer per type, capability and assumptions within one check (`answers`), so a type reached by several paths (two fields of one type nested 26 deep: 38 s before) is decided once and the walk is linear in the types; no answer changes (`TyperSuite`). Built 2026-12-03 (the `Part` fix): a generic bound's arguments (`fn via(c: C is Coll of A, d: A)`) are those the satisfaction gives, through `extends` too, in the specialiser as in the typer (`Satisfaction.provided`, `TypeOps.solve`); they were the type's last arguments, and `via(Two.Two("a", "b"), five())` stopped the build (`modes/bound_of`). `Part` in a capability with one type parameter is that parameter though no member names it; `T034` has a hint naming the parameters, and the `T010` of a bare `extends Pick` names `extends Pick of A` (`SatisfactionSuite`). The `require` of `EmitLLVM.direct` stays: no program reaches it now. Built 2026-12-03 (the coordinator's queue, item 11): a static member through a bound (`T.parse(s)`, `T.make()`, the compiler's members and a program's), through the bound's table in a baseline and at the type in a clone; on a generic data type (`Box.wrap(5)`); with an anonymous result (`-> is Result of (String, Self)`), whose variant pattern binds at the bound's arguments (`Patterns.atBounds`; two satisfactions of the bound that type the pattern differently are `T011`, item 15); and `Self.m(…)` in a default or a `satisfies` body (`Self.fn nine -> Self = Self.fromN(9)`), `T028` in a cycle of defaults. The typer records the type a static call's qualifier names (`TypeTable.staticSelf`), and the backend calls by it (`Methods.staticOn`; `modes/static_members`, both modes). A data type's argument nothing fixes is `()` at the end of inference where its parameter has no bound, `T029` under a bound of any kind (owner's decision 2026-12-04, item 14; `Unsolved.erase`, Rule 5.9.a; `modes/unsolved_args`, both modes; item 16: before, `B005` `values of type ?11`). `Self.m(…)` in a primitive's `satisfies` block is the primitive's member, the program's or the compiler's (2026-12-03, the coordinator's queue, item 13; `modes/primitive_self`, both modes). Built 2026-12-03 (the coordinator's queue): the prover's definitions of `eq`, `lt`, `le` and `compare` are found by the member's identity in a block of any capability, a program's capability's default read with `Self` as the type (`Premises.bodiesGiven`, `PropBody.operatorDefinition`'s ambient); a written `compare` through `cap MyOrd extends Ord` proves the laws as in a block of `Ord`, and a `le` its capability gives a default or its block writes is read in place of the derived one (`LawsSuite`); a member renamed in an `extends` block is read by its identity, and two defaults of one member in a chain give no definition (`MemberTables.orderedBodies` lists each); `Premises.preludeBlocks` is gone. Prover version `+16`. | `spec/stdlib.md` §3.2, P6 D10 | 17 |
| 27 | **Done. Literal patterns** in the backend (`backend/Cases.scala`): integers, `bool`, `char` and `String`, also nested in tuple and variant patterns. Float literal patterns (the backend cannot express their bitwise equality) and a literal in a `let` pattern are `B005` | `spec/pattern_matching.md` §3.3 | — |
| 28 | **Done. UTF-8 strings and decoding.** Order and equality by code point; source text is read as UTF-8 (`E004`); prelude `effect Decode` (`invalidUtf8(at: u64) -> !`), `DecodeError`, `Decoded`, `decodeOrNone`, `decodeOrError`; built-in `Bytes` backed by a flat buffer satisfying `Sequencing of u8`, `Eq`, `Ord`, `Clone`, and `Substitutive`; `Console.readBytes -> Bytes with Console`, `String.fromUtf8(bytes: Bytes) -> String with Decode`, `Console.readLine -> String with Console + Decode`; RFC 3629 UTF-8 validation (preserving embedded NUL, rejecting invalid leading/continuation bytes, overlongs, surrogates, out-of-range scalars, and truncated sequences with the first invalid byte offset) and unhandled `Decode` panic (`status 101`, offset in message) in both host/WASI (`fixed_rt.c`) and AMDGPU (`fixed_rt_gpu.cpp`) runtimes. A capability constructor call at a concrete expected type (`Sequencing.cons` / `Sequencing.empty` returning `Bytes`) keeps that type, and `Bytes.cons`, generic table and anonymous-bound `Sequencing` calls convert list tails through `Sequencing` so a list is never read as a flat buffer. Regression tests in `TextSuite` and `EffectsSuite` | `spec/stdlib.md` Rules S3.7, S3.7.a | — |
| 29 | **In part. The static prover** (P6 fourth round, OQ-P1: Princess; amended by P8; from the other session's `d9013a3`). Done: `fixed.prover` — an obligation over integer terms (`+`, `-`, a product with a constant side, truncated `/` and `%`, `if` terms, uninterpreted function and member calls, with or without a typed binder beside them, with the range of the callee's declared integer result type wherever they stand, premises' instances included (owner's decision of 2026-11-26, "A"): `g(d) + 0 == g(d)` and `g(d) <= 255` are proved for `-> u8`, `g(d) < 255` is not; a field read is the data type's selector wherever it stands, so `E.E(x).k + 0 == x` is proved) with variables of the bounded integer types, `bool` and opaque sorts (`Self`), mathematical integers with each variable in its type's range; result `proved`, a counterexample checked by evaluation, or open; the budget counts Princess's check points on the compiler's thread (default 100 000, `--prover-steps=N`, Rule P7.1.a), with the same count in every run and process (the suite compares two runs; across processes checked by hand). An obligation outside linear arithmetic takes Princess's theory pipeline on the same thread; one the solver leaves open whose finite domain has at most 1 024 cases (`Prover.cutoff`) is enumerated within the rest of the budget, one step per case, props and range goals alike (Rule P7.3, owner's point 4 of 2026-11-25); over the budget it is open as `budget exhausted`, so the lock re-proves it for a range goal (item 30); a prop's open line is read back like any other where no line of its file is `failed`. `typer/PropTyper.scala` types prop bodies (`cap`, `data`, `satisfies`, `fn -> cap`; `forall`, `implies`, `Self` and `Part`; `E100` for an effect other than an arithmetic one, and for a prop declared outside a prop's home, Rule P4.3.a; `E103` for a call that keeps an arithmetic effect after the prover's removals, owner's decision of 2026-11-30, item 6, item 22). The phase `Props` after the typer sends every prop whose body is in the fragment (`forall` binders of the integer types, `bool` and `Self`, `suchThat`, literals, `+`, `-`, `*` by a constant, `/` and `%` (defined where the divisor is not zero), unary `-` on a signed type, `if`, `let`, comparisons, `&&`, `||`, `!`, `implies`, uninterpreted calls) through the compilation unit's prover to the prover. A prop body has quantity 0 (Rule P4.2): the typer types it in an erased context (`Context.erased`), so its operations perform nothing and give no `E107`; since 2026-11-27 (owner's decisions "Prop arithmetic" and "Division in a prop", which revise point 8 of 2026-11-25) each operation's range goals are decided as a body's are (`Ranges.operation`, recorded in the lock's range section), with the left side of an `implies`, a `suchThat`, and the left operand of `&&` and `||` among the premises besides those of code (`PropTyper.typedImplies`, `typedForall`, `rightOperand`), and a call by name or of a member on named arguments is one variable wherever the body writes it (`Ranges.Goal.callName`, author's choice); one not shown free of `Overflow` and `DivideByZero` is `error[E103]` (class `10`, `PropTyper.unprovedArithmetic`), one on a type parameter or a choice point always, with the hint to use `wrapping…` or `saturating…`, and a constant one that does not fit is `T025`. The prover reads the operations as integer arithmetic, which then agrees with the machine's; the definedness conjuncts ("a prop that divides by zero is false") are removed, and a comparison with a `Self` value is an uninterpreted predicate, since `Self`'s `==` and `<` are its own. Results: `proved`, `error[E102]` with the counterexample, or open; every other prop is open; an `assume prop` is `assumed` unless proved (item 11); a check, `fixed compile -o` and `fixed ship` print `props: P proved, A assumed, O open, F failed` (Rule P7.7.b). `props.lock` beside the source file, versioned JSON Lines (`spec/properties.md` Rule P7.1.b, issue 17): header `{"kind":"header","format":"fixed-props-lock","version":1}`, then sorted `prop`, `goal` and `budget` records with separate JSON strings `file` and `name`, `dependencies` arrays, `reason` strings, deterministic field order, exact file matching, valid legacy text migration, rejection of malformed and duplicate records, read-modify-write serialized under the stable sibling `props.lock.lock` (OS lock plus JVM mutex), and atomic replacement through a cleaned-up temporary sibling; written by every compile that reaches the prover and read before proving: a line whose key (SHA-256, cut to 128 bits, of the prop's name and of every prop of its file with its `assume` flag and its obligation, `Props.lockKeys`; `-` outside the fragment), prover version (library and translation) and budget match is taken without calling the prover; a `failed` line is never taken, and neither is any line of its file, so every prop of the file is proved again on each compile and the error reported each time. Built since (from the other session's `38dec3d`, adapted; prover version `+4`; `+5` since 2026-11-26 for the keys of Rule P7.1.b, the field selectors everywhere and the declared ranges of calls; `+6` since 2026-11-27 for prop arithmetic at its type): `data` binders as Princess ADT values (constructors, fields as selectors with their integer ranges, variant tests), a `match` in a prop (variant, binder, wildcard and literal patterns, nested patterns, guards, or-patterns that bind nothing; `props/PropMatch.scala`), a comparison of data values as an uninterpreted predicate, a member call's function named after its receiver's sort, and premises (Rule P7.2, `props/Premises.scala`): the other props of the declaration, the props of the bounding capabilities and their `extends` closure, and the invariants of the data types named; offered in rounds once they are `proved` or `assumed`, and only where the candidate's proof does not rest on the prop, through the premises of its premises (a round tries its props one after another, `Props.restsOn`), instantiated at the goal's ground terms, and the status weakened to the weakest premise the proof used: a first attempt from the `proved` premises alone, then from all usable ones; a proof found is minimised by dropping premises one at a time in the candidates' order, within the prop's one budget, keeping the smallest set proved so far where the budget runs out (author's choice) (Rule P7.7; owner's decision of 2026-11-26, "C"); `props.lock` writes `dependencies` for such a proof; every record is read back where its key matches and is final, the key covering every prop of the file with its `assume` flag, and the records are read only where every prop of the file has one and none is `failed` (owner's decision of 2026-11-26, "B"; the file-wide key and the all-or-none read are the author's choice; a second compile of an unchanged file with no failed prop calls the prover for no prop; reasons are reported with their white space collapsed, as recorded, in a separate JSON `reason` field from `dependencies`). Not started: the transitive key of Rule P7.4 beyond the package; premises across packages; refinements as premises of props. `core/Cardinality.scala` (the count of `spec/reports.md` §4; since `38dec3d` with a finite power exact up to 200 000 bits, and a recursive step multiplying the base's count) is built and tested. `typer/Positivity.scala` (strict positivity) is wired since 2026-12-30: item 24. The range goals of integer operations in function bodies are built (22), decided in rounds under the package's budget and recorded (item 30); a product of two variables is outside the fragment, so the operation keeps `Overflow` | `spec/properties.md` Rules P7.1, P7.1.a, P7.1.b, P7.2, OQ-P1; `spec/effects.md` Rules E3.6.d, E3.6.e | — |

Added by the owner's decisions of 2026-11-24 (P6, "Round of 2026-11-24: eighteen questions", cited below as "item n" of that round). Each entry states what is built. The decisions that the work above already covers are written into its entries: items 3, 4, 6 and 8 into 22 and 29, item 13 into 6, item 15 into 16.

| # | Work | Spec | Depends on |
|---|---|---|---|
| 30 | **In part. Range goals decided in rounds, under the package's budget, and recorded** (round of 2026-11-24, items 1, 2, 7). Done: `TyperPhase.typeBodies` types the unit in rounds (`typer/Rounds.scala`); a round reads what the round before learnt, the summary of each called builder (its elements as formulas over its parameters, `Ranges.facts`) and the effects removed by Rule E3.6.e.3, a call of a builder typed earlier in the round takes the round's summary, the prelude's summaries are found once per process, and the rounds end with the first in which every call took the summary the round found (`Ranges.settled`); the diagnostics are the last round's; a call within a cycle of builders gives no premise; the bound ((functions + 2) × (declared effects + 2) + 1, since the effect summary tables of item 32) is asserted. Each range goal is decided once per compile (`RangeGoals`), through the prover the `CompilationUnit` carries (`prover`, a seam the tests count through). `props.lock` is versioned deterministic JSON Lines (issue 17): one header `{"kind":"header","format":"fixed-props-lock","version":1}`, sorted `prop`, `goal` and `budget` records with lossless separate `file` and `name` strings, `dependencies` arrays and `reason` strings, exact-file matching that cannot collide on prefixes, safe migration of valid legacy text records, rejection of malformed or duplicate input for reuse, and a read-modify-write serialized under the stable sibling `props.lock.lock` with atomic replacement and temporary cleanup; a proof or a refutation within the budget, and a goal outside the fragment, are taken from a `goal` record, any other open goal is proved again; the budget is `--prover-steps=N`, else the lock's, else 100 000, and the prelude's goals keep the default; an undeclared effect whose goal ran out where the lock recorded a larger budget gets a hint. Every example and benchmark takes one round (a builder declared after its caller takes two, a chain of three in the worst order four), and the rows, IR and diagnostics are unchanged; the typer's CPU time per pass (`TyperCpuBench`, thread CPU time; load average 3 to 17 during the runs) is 28.1 ms on the benchmarks and 17.3 ms on the examples at the base, 43.3 and 21.7 ms with two rounds everywhere (`a3e67f1`), 31.0 and 17.9 ms now. Package builds read `prover-steps` from `fixed.json` after the CLI override and before the lock and default. Since 2026-12-29 (`docs/plans/incremental-compilation.md`, step 1) a goal is recorded by the obligation as stated, with its variables named by their order (`Obligation.numbered`, `RangeGoals.decide`, `GoalProof`), and a compile reads the lock once and parses only the lines of its file (`PropsLock.read`). | `spec/effects.md` Rule E3.6.e, `spec/properties.md` Rules P7.1.a, P7.1.b | 22, 29 |
| 31 | **Done. `E080` for an undeclared effect** (round of 2026-11-24, item 5): the compiler's `T015` became the spec's code, everywhere; the exit status is unchanged, both codes being of class `8` | `spec/effects.md` Rule E5.2; `spec/reports.md` Rule RP5.5 (class `8`) | — |
| 32 | **In part. The effect summary table** (round of 2026-11-24, item 9; answers `spec/effects.md` OQ-E11; Rule E3.6.e.4). Done, for `Overflow` and `DivideByZero` within one compilation unit (`typer/EffectTables.scala`, the entries built by the prover's `Goal` in `typer/Ranges.scala`): each `fn` gets a table, per arithmetic effect its body performs, of an entry per site: the range goal an operation did not prove, the negation of the premises of an operation performed by name (the guard idiom of item 8), and, at a call of a `fn` by name, the callee's entries the caller does not prove, renamed apart, the parameters equal to the arguments; a site of any other kind (closure, capability member, cycle, generic operation, lambda, row variable) makes the effect never removable, and so do more than 32 entries. At a call outside a cycle the prover tries each entry under the caller's premises, through `Ranges.callerKnows`, the seam the refinements of `E107` use too; an effect all of whose entries are proved leaves the call's row (Rule E3.6.e.1 for calls of a `fn` by name). The tables are found in the rounds of item 30, taken from the round before or from a callee typed earlier in the round, and part of the fixpoint (`Ranges.settled`); a `fn` without an arithmetic effect has none, so a program takes more than one round only where a function with one is called before its declaration (every example and benchmark: one round). The goals are range goals: once per compile, the package's budget, `props.lock`. The prover knows `u64.max` and its kin as their values. Since the coordinator's probe of 2026-11-25: an integer `let` binding equals its initialiser's term in every goal where it is in scope (`TyperState.lets`, read where a binding becomes a variable, `Goal.premise`), and the table records a callee's result as a term where its body is one integer expression after `let`s (`Returned`, read at a call that certainly ran); every example and benchmark still takes one round. `fixed compile <file> --explain-effects` prints the tables. Typing only: the IR of every benchmark and of examples 01 to 06 is byte-identical to the base's in both modes; `bench/runtime/strings.fixed`'s `main` loses `DivideByZero`, which the table proves at `step`'s call (`key`'s divisor is the list's bound, above each element). The typer's CPU time per pass (the passes of `TyperCpuBench`, fewer of them, thread CPU time, prover called afresh in each pass, load average 5 to 9, two runs each, back to back): examples 19.1 to 19.5 ms at the base, 19.9 to 20.0 ms now (least of nine samples), the benchmarks 31.9 and 33.5 to 34.0 ms; the medians move by the load more than that. A compile that reads `props.lock` calls the prover only for goals the lock does not record. Since 2026-12-29 a table also states an effect that a function declares and does not perform, so that a chain of them settles in one round, and no table removes an effect that a `release` may perform (a correction: such a call lost the effect). Not built: the tables in a package's interface and their check by semantic versioning, which wait for packages (3, 7; what the interface carries and what "weaker" means: Rule E3.6.e.4); effects other than the arithmetic ones; a clone of a callee without the checks a call proved; the size of a sequence performs nothing since 2026-12-29 (`spec/stdlib.md` Rule S4.14.a), so the stand-in for a `List` is gone. Proposal, not built: a generic body's entry "`N` is an integer type" for Rule E3.6.c, item 2 | `spec/effects.md` Rules E3.6.d, E3.6.e.1, E3.6.e.4, OQ-E11 | 29, 30; packages and the interface tier for `pub` functions (3, 7) |
| 33 | **Done. A duplicate handler clause is unreachable** (round of 2026-11-24, item 10): a second clause of the same operation and effect instance, and a second `return(…)` clause, are the warning `W092`, and the first clause wins in both cases: the parser keeps the first `return` clause and drops the others (their bodies are not typed), the typer warns on a second clause of an (effect, operation), and the backend tests the clauses in order. The typer compares the effect, the instance a clause picked (Rule E6.1.a, item 41) and the operation. Rule M7.1 makes an unreachable `match` arm the same warning (owner's decision of 2026-11-25), built in `Patterns.reachable` (2026-12-17): a case is dead when its own pattern has empty intersection with the space left after earlier unconditional cases; guards remove coverage only when always true; the warning names the pattern and the covering earlier case(s) | `spec/pattern_matching.md` Rule M7.1; `spec/effects.md` Rule E6.1.a | — |
| 34 | **Done. A one-element tuple is `T031`** (round of 2026-11-24, item 11): `(e,)` and `(p,)` get "a tuple has exactly two elements; without the comma, `(x)` is `x`" at the expression or pattern, and so does a type `(T,)` in value position; the grammar keeps the form so that the message can be given. Also built: `T031` for a tuple expression, pattern or type of three or more elements, also behind doubled parentheses (`Box of ((A, B, C))`, `((A, B, C)) -> D`); parentheses around one expression or pattern group it, and `()` is the unit, as an expression and as a pattern | `spec/type_system.md` Rule 5.12, `spec/pattern_matching.md` §3.5 | — |
| 35 | **Done, but for the move out of the prelude. Parsing numbers in the standard library** (round of 2026-11-24, item 12; 2026-11-25). Done: `cap Parseable` with `Self.fn parse(text: String) -> is Result of (ParseError, Self)`, which every integer type satisfies, the compiler providing it (`u64.parse(s)`, runtime `fx_parse_int`): decimal digits only, the whole string, leading zeros accepted, one leading `-` for a signed type, white space, `+`, the empty string and a value out of range errors (`spec/stdlib.md` Rule S4.9.b; `modes/parse_int`); `builtin.parseU64` is gone, and every benchmark, example and test uses `u64.parse` (outputs unchanged). `f32.parse` and `f64.parse` (decision of 2026-11-25, Rule S4.9.c): the bytes are checked against `-?digits[.digits][(e|E)-?digits]`, then `strtod` or `strtof` reads them (correctly rounded, `strtof` straight to `float`; the runtime never calls `setlocale`, so `.` is the point), and an infinite result fails (runtime `fx_parse_f64`, `fx_parse_f32`; `modes/parse_float`). `cap Text` (Rule S3.7.b): `trim` takes off the 25 `White_Space` code points, matched as UTF-8 at the two ends, a byte that is not valid UTF-8 stopping it; `trimAscii` the six ASCII ones, a byte scan (runtime `fx_str_trim`, `fx_str_trim_ascii`); with nothing to trim both return the receiver, no allocation (`modes/trim_text`, `TextSuite`). The prelude's `Parsed of A` (`Ok`, `Err(ParseError)`, decision of 2026-11-25, Rule S4.9.d) satisfies `Result of (ParseError, A)`, so `match u64.parse(s): Parsed.Ok(v) …` needs no declaration (`modes/parse_bare`); so does the same `match` on a parameter typed `is Result of (ParseError, i8)` or `R is Result of …` (`Patterns.boundOf`; 2026-12-04, the coordinator's queue, item 19: before, it was `T002`, and it stays `T002` where the bound does not fix the pattern's arguments, `r: R is Eq` with `Maybe.Just(x)`), as on a `let`, a field and a call's result (`modes/anonymous_pattern`, both modes; the baseline version leaves such a `match` to the instances, `Cases`). Such a `match` covers the variants of the pattern's type at the bound's arguments (`Patterns.matched`): a missing `Parsed.Err` arm, or `Parsed.Ok(0)` alone for the `Ok`s, is `E091`, where before a value typed by bounds counted as covered and the program read the wrong cell at run time. To keep a program's own `Result` type working, the slice's stand-in for representation selection (`backend/Representation.scala`) and the typer's choice of a variant for `Result.ok`/`err` (`Satisfaction.constructor`) let `Parsed`, and no other prelude type, give way to a type the program declares (the prelude's own code builds `Maybe`, `Order` and `Tuple` whatever the program declares, so those stay ambiguous, `B005`), and the stand-in now checks the capability's arguments (a program's `Result of (ArithmeticError, A)` type does not take a `parse` result); a `match` whose variant patterns are of another type than the chosen one is `B005` (`Cases.foreign`), where it read the cell as the wrong type before; since 2026-12-08 (the coordinator's queue, item 34) such a pattern matches the chosen type's variant that implements the same constructor requirement (`Parsed.Ok` is `Outcome.Good` where both map `ok`), where one capability pairs all the variants of the two types at equal numbers of fields; another pairing, or none chosen, stays `B005`. The namer binds the type parameters of the satisfying data type in a `satisfies` header, so `Parsed satisfies Result of (ParseError, A)` names `Parsed`'s `A` instead of introducing a variable of its own. The error is the prelude's `ParseError` (decision of 2026-11-25, Rule S4.9.e): `Invalid` for text outside the type's grammar (the empty string among it, author's choice), `OutOfRange` for digits whose value is outside the type or a float that would be infinite; the runtime records which, and `ParseError`'s `show` is a prelude `satisfies` body (`"not a number"`, `"out of range"`), which the backend takes before the derived member, directly and in a `Show` table; `Eq` is derived (`modes/parse_bare`, `parse_int`, `parse_float`). The benchmarks, `examples/03_option_result` and the cookbook declare `Result of (ParseError, u64)`. A `Parsed of (ParseError, u64)` holds no reference, so by default `readSize`'s result is now a frame cell (not dropped) where it was a heap cell holding the error text: per line of input one heap cell and one `drop` fewer, one frame cell more (`EmitSuite`, `FrameSuite`); instruction counts of the 18 benchmarks unchanged within the counter's noise (from −6 to +164 on 18 M to 865 M). Not built: `Parseable` outside the prelude, since the compiler's standard library modules (`std.io`, `typer/Stdlib.scala`) hold only declarations without bodies or satisfactions. Since 2026-12-28 `parse` and the trims are Fixed code in the prelude, and the runtime functions named here are gone (`docs/plans/runtime-into-fixed.md`, steps 3 and 6) | `spec/stdlib.md` §4.9 | — |
| 36 | **Done. The compiler's stack** (round of 2026-11-24, item 14): the entries of the compiler, `Compiler.compile`, `Backend.analyse` and `Backend.emit`, run on a worker thread with a stack of 256 MiB (`stack/Deep.scala`), so `fixed` and the tests go through the same entries, and the test-only `-Xss4m` of `build.sbt` is gone. `CompilerSuite`: a `main` of 2000 `Console.printLine` statements compiles and lowers, and overflows when lowered on a 1 MiB thread | — | — |
| 37 | **Done. Mandatory step inlining and optional step-copy flags** (round of 2026-11-24, item 16): a known lambda or statically known function on an auto-derived `fold` (including the prelude `Folding` left fold), `unfold` or `unfoldN` of a statically known data type is always specialised (Rule 7.4.b.2, Rule CM5.5), independent of size caps, the clone budget, `--no-specialise`, `--no-step-copies`, `--max-step-inline-size=0` and fusion. `backend/Steps.scala` propagates known code and captures through aliases, forwarded parameters (a forwarder feeding a mandatory derived callback is copied mandatorily too), recursive loops, concrete clones and non-escaping wrapper lambdas (including nontrivial wrapper bodies and known closures with their own captures, recursively), copies `g@k:code,…` drop the known closure parameters and take captures explicitly, and call an explicit-capture helper `code@explicit` (with nested structure in the name when a capture propagates) or inline a known body or named-function wrapper; no closure is allocated at a non-escaping site and no indirect callback call remains there. Nested propagation stops at a repeated code or `Steps.maxCaptureDepth` (8) levels, passing the nested closure opaquely and materialising it where used, so recursive wrapping terminates while the result is preserved. Each known argument is specialised individually beside unknown ones; escaping closures, closures loaded from data and nested `fip` values stay values, called by a branch on the closure's tag in a program (item 8) and through a code pointer in a package (Rules PR5.6, PR5.6.a, MM18.3). `--max-step-inline-size=N` and `--no-step-copies` bound or turn off only genuinely optional general copies; `code@direct` remains for nested direct copies and fallback environment-taking code. `backend/Steps.scala`, `backend/SpecialisationSuite.scala` | `spec/type_system.md` Rule 7.4.b.2; `spec/compilation_model.md` Rules CM5.3, CM5.5; `spec/memory_management.md` §10.6 | — |
| 38 | **Done. Keys of the memory report** (round of 2026-11-24, item 17): the key of a step copy names its step, so keys are unique: `@2:lambda.77 3:cell`, `@direct 1:cell` (`Versions.reportKey`); the ranking still uses the canonical key, so no clone choice changed. `examples/golden/01_basics.memory.json` regenerated; `FipSuite` checks that the keys of every function of example 01 are distinct (before, `lambda.118` and its direct copy both had `1:cell`) | `spec/memory_management.md` §19 | — |
| 39 | **Done. Fusion of generic builders, consumers and transformers, and of chains of transformers** (round of 2026-11-24, item 18; `docs/baselines/runtime-2026-11-25-generic-fusion.md`): condition 1 of Rule 7.4.b.1 has the wording proposed in `docs/baselines/runtime-2026-11-23-fusion.md`. By default a generic one was already fused, in its clone; with `--no-specialise`, or past the budget, its baseline version was called and nothing fused. A clone that such a site needs is now mandatory (Rule CM5.5, item 1; `Fusion.needed`, `Specialise`), so the site fuses in every mode. A builder or transformer may be a chain of calls of others (`fn twice(xs) = bumped(bumped(xs))`), which left one list per round before, with lets without effects and closures used once anywhere among the calls (`fn both(xs) = wrap(bang(bang(xs)), (s) -> …)` builds its closure after the inner calls; `modes/fusion_strings`). The memory report lists each fold of a fresh structure left unfused, with why (`unfused`, `spec/memory_management.md` §19). Built since the owner approved issue 08: an internal may-panic analysis (`backend/Panics.scala`) over lowered Core, independent of public effect rows and with no public `Panic` effect, requiring termination, empty observable effect rows and absence of reachable language panics for producers and intermediate transformations before interleaving them with consumers. It covers `unfold`, `unfoldN`, builders, map chains, known callbacks and transitive calls; unknown callbacks and indirect table calls are conservative. `unreachable` and `impossible` constructor mappings lower to runtime panics (`backend/Lower.scala`, `Rhs.Panic`, `fx_panic_message`); a panic path is discharged only by relevant `proved` or explicitly `assumed` facts in the facts lane (`spec/properties.md` Rules P7.8, P9.2), never by unrelated, open or failed props. Capability tables hold panic entries for `impossible` constructor mappings (Rule 8.2). `backend/FusionSuite` and `backend/PanicsSuite` cover positive and negative sites; a producer panic after one element with a printing fold prints nothing with fusion enabled or disabled. Not built: a call in a baseline version whose type arguments are its own type parameters (not required by the rule as written, and reported); inlining a baseline version through its tables; a language panic through an unknown closure or untyped runtime call that the analysis cannot see (reported conservatively as may-panic, not proved safe); `unreachable` with an optional diagnostic message (the parser has no message form) | `spec/type_system.md` Rule 7.4.b.1, `spec/compilation_model.md` Rule CM5.5 | — |

Rules that do not come from P6, with their state:

| # | Work | Spec | Depends on |
|---|---|---|---|
| 40 | **In part. Pattern forms.** Done: struct-destructure patterns in `match` and `let` (a field named twice is `E099` wherever the pattern is bound, item 42; a field left out without `..` is `T006`; a type whose one variant is not named like the type is `T001`; the backend lowers them as the variant pattern of the one variant); or-patterns and guards parse and are typed, and the exhaustiveness check treats a guarded case as Rule M5.6.e says. Since 2026-12-07 (the coordinator's queue, item 24): a variant pattern below the top of a case (`O.S(B.T)`, inside a tuple pattern) builds and runs, its variant tested by a `Switch` (`Cases.variantOf`, `Lower.bindPattern`), and on a value typed by bounds there (a tuple's element `i8.parse(s)`, a field `r: is Result of (ParseError, i8)`) it is checked for its cases, `E091` (`Patterns.column`, at every column of the matrix); variant patterns of two data types at one such place are `E097` (`Patterns.mixed`); an or-pattern without a guard runs as one case per alternative with the same body (`Cases.matchExpr`), and alternatives that bind different names are `E095` (Rule M5.5.a), at different types `T002` (`modes/nested_variants`, both modes). A nested variant pattern binds its fields in the branch of a `Switch` on its variant (2026-12-08): read after the test alone, a field of another variant was indexed by the scalar replacement of a value built in the caller, which crashed the compiler on `(Q.W(_, t), Q.X(u)) | (Q.X(u), Q.W(_, t))`. The quantity walk counts an or-pattern per alternative and joins where its alternatives bind different names (Rule M5.5.b; 2026-12-08, the coordinator's queue, item 35; `QuantityPhaseSuite`, which runs the walk past `E095`); with the same names, as `E095` makes them in every program that compiles, the first alternative stands for the others, as before. Guards run in the backend (2026-12-08, the coordinator's queue, item 32; `Cases.matchExpr`): a guarded case binds its pattern, evaluates its guard and binds it again for its body, or goes on with the next case (Rule M5.6.c); an or-pattern with a guard is one case whose guard runs under the first alternative that matches (§5.7); on literals, variants, nested variants and tuples, with an effect in the guard (`modes/match_guards`, both modes). A guard or `if` branch that keeps a binder (stores it, or aborts with it) does not keep it past the branch, so the body may update it in place (2026-12-08, the coordinator's queue, item 37: settled from `Demands.forward`, no fault; `BranchKeepSuite`, both modes and with every cell built, under the test build's check of every unconditional reuse). A guard in a `fip fn` at a type parameter is `E110` (`FipSuite`), as a rebuild there already is without a guard, against Rule CM4.7's "may move": the rebuild's field reads outside a branch are owned, so they duplicate through the witness. The guard adds no reason of its own since 2026-12-15: a branch borrows what is live after it (`spec/memory_management.md` Rule PR5.4.a), and the guard only reads (Rule M5.6.b). A refutable pattern in a `let` is `E090` (2026-12-08, the coordinator's queue, item 33; `Patterns.irrefutable`, the pattern matrix of one row), and an irrefutable one (a binder, `_`, a tuple of them, a struct pattern, the variant of a type with one, nested) runs (`modes/let_patterns`, both modes; `LetPatternSuite`). The same check holds a handler's operation clause, its `return` clause and a do-bind to irrefutable patterns, `E090` naming the place (ruling A, 2026-12-08, the coordinator's queue, item 39; `Patterns.bindIrrefutable`, Rule M10.1); irrefutable clause patterns run (`modes/clause_patterns`, both modes), and `do` is still `B005`. A `let`, a clause or a bind has no or-pattern, and a struct pattern that names a field twice is `E099` (item 42), so `E097` does not arise there. A non-`bool` guard is `T002`, as every other non-`bool` condition, and `E094` is retired (coordinator's ruling B, item 38; `TyperSuite`). Not built: a variant pattern of another type than the representing one where no capability pairs all their variants (`B005`). Since 2026-12-08 (the coordinator's queue, item 34), a variant pattern of another type, the prelude's `Parsed` on a value the program's own `Result` type represents among them, matches the variant that implements the same constructor (`Cases.retargeted`, `SymbolTable.counterpart`; `modes/parsed_retarget`, both modes) | `spec/pattern_matching.md` §3.6, §4, §5.5, §5.6, §5.7 | — Item 64 (2026-12-16): the arms a nested variant pattern's test excludes and the fall-through of an exhaustive `match` are unreachable in Core (`Lower.never`, a `Switch` with no case): `Rc` places nothing there, the emitter writes `call @fx_unreachable` and `unreachable`, and a test build's runtime stops there; a nested pattern that moves every counted field is no longer a false `E110` (`FipSuite`, `NestedSuite`). Item 66 (2026-12-16): a `match` is a decision tree (`Cases.Decision`, Maranget 2008 without backtracking): each cell is taken apart once per path, with the other fields of its cell a case still needs, each nested variant decided by one switch, a field bound where its test succeeds; guards run in a lent branch and, false, leave every cell whole; `Bx.Bx(Inner.A(x), l) => L.C(x, l)` under `fip` counts nothing (`FipSuite`, `modes/match_tree`); the binding's second switch and its unreachable arms are gone (`modes/nested_variants` 49 to 0); a `match` whose tree would pass 64 leaves (counted from the patterns, `Cases.leaves`; the largest in the repository has 14) is lowered row by row as before (`RowByRow`), so that a tree cannot grow exponentially, and keeps that lowering's counts under `fip` (`MatchTreeSuite` runs programs through both lowerings). |
| 41 | **In part (2026-12-19). Several instances of one effect.** Built: a clause parameter may carry its type (`HandlerParam`); where the subject performs one effect at `of` arguments that do not unify, a clause handles the one instance its parameters fit (`ClauseInfo.picked`), and one that fits several is `E096` (Rule E6.1.a); coverage (`E093`), the residual row and `W092` are per instance; a call picks its instance by its arguments' types and one that fits several declared instances is `E096` (Rule E6.1.b.1, b.3). At run time a failure's effect id carries its instance's tag in its high 32 bits (`Handlers.instanceId`, interned per program by the instance's types, not its layout), suppressed failures included; a catch of a picked clause takes its own instance only, an untagged one every instance; a generic function that performs an abortive effect at its own type parameter (`Fail of T`) gets a mandatory clone per call's types in every mode once a program picks an instance, and a tagged catch ends the program (status 104) on a failure whose instance is not known. Not started: an alias as a clause's or a call's instance (Rules E4.5.c.1, E6.1.b.2, `E086`), the expected result type deciding a call (Rule E6.1.b.1, second sentence), linear (non-abortive) effects at several instances, and `E084` (Rule E4.5: an alias that mixes capabilities and effects is accepted today). Tests: `EffectInstanceSuite`, `EffectInstanceRunSuite`, `EffectInstanceRuntimeSuite` | `spec/effects.md` §4.5, §6.1 | — |
| 42 | **In part. A body under `-> !`.** Done: `T002` where a function body, a capability's default body, or a `satisfies` body whose requirement returns `!` does not have type `!`. Not built: elsewhere the unifier accepts any value where `!` is expected (a lambda given as `() -> !`, an argument for a parameter of type `!`), because the compiler also gives `!` to an expression in error | `spec/type_system.md` §5.6 | — |
| 43 | **In part. `fip` and cost.** Done: `fip` and `fip(strict)` on a function declaration, checked by `spec/memory_management.md` §18 (`E110`). Was open (2026-12-08, the coordinator's queue, item 37): the check reported only `dup`s and `drop`s through a witness (`Core.witnessOps`), while Rule MM18.1(2) allows none at any type, so `fip fn d(xs: L) -> Q = Q.Q(xs, xs)` passed, and a guard's extra `dup`s and `drop`s at a concrete type (three of each for a pair of lists, in both modes) were not reported. Decided 2026-12-08 ("E17. A"): enforce it as written, in two steps. Step 1 built 2026-12-15 (the coordinator's queue, item 47; `spec/memory_management.md` Rules PR6.1.a, PR3.2.a): a cell a `match` takes apart and then reuses or frees moves its read fields out of it where its count is 1 at run time (`fx_drop_moved`, `fx_reuse_excl_moved`, `fx_reuse_moved` with a mask of the moved slots, `backend/Rc.scala`), and duplicates them where it is shared; a variable bound to a static object takes no count operation; `bump`, the tree fold under `fip`, the chain `outer` to `pass` to `bump` and `once` count no `dup` and no `drop` of their own (`modes/fip_moves`, `MoveSuite`). Step 2 built 2026-12-15 (the coordinator's queue, item 48; Rule MM18.1(2), v0.5.11; `FipCheck.counts`): a `dup` or `drop` of a reference left in a `fip fn` or in what it reaches, a counted parameter the body never uses, and the end of a cell a `match` took apart whose mask leaves out a counted field of the variant taken are `E110`, naming the value, the operation and the path (`` `outer` reaches `pass` ``); `twin`, `head`, `forget` and a `_` over a counted field are refused, and a guard counts nothing of its own: a branch borrows what is live after it (Rule PR5.4.a), and a read-only call on a field the case reads again borrows it (Rule PR8.2), so `big` with guards on its head, on its tail and on a nested pattern passes, while a guard whose call consumes a field is refused (`FipSuite`); the verdict is judged with frames placed whatever `--no-frames` says. Item 52 (2026-12-15): a cell built unconditionally in the memory of a consumed one is not an allocation for Rule MM18.1(1) (a tested reuse still is), so `rev` with an accumulator passes (`FipSuite`), and the whole check, both halves, reads the default mode's analysis whatever the build's flags (`Backend.compile` analyses a second time only under a flag that shapes the analysis (not `--no-frames` or `--stats`) and only for a program with a `fip fn`); a read-only call on a field borrows only where `Rc` lends that field (Rule PR8.2, `MoveSuite`), which undoes the `dup`-and-release item 48b's wider rule had made in `cat`-like callees. Measured: `match_guards` 4/44 to 0/40 `dup`s/`drop`s, `rbset` 4603985/7301970 to 0/2697985; the closure that code without captures receives takes no count operation (Rule PR3.2.a). Item 53 (2026-12-16, the owner's decisions "point 1: A", "1a: A", "1b: A"; Rule MM18.1.a, v0.5.13): every `fip fn` is checked whether `main` reaches it or not, lowered as an extra root (`Lower.roots`, inside an `attempt`) of the default-mode analysis that judges the contract only (`Backend.build`), so the program built is unchanged (the IR of the 151 programs of `examples/` and `compiler/src/test/fixed/` is byte-identical); a nested `fip fn` is recorded where `nestedFn` lowers it and checked under its source name, a capture reading as one; `W114` (not checked) for a generic `fip fn` with no instance, an unreached one whose lowering fails for a reason that is not the contract (with the reason, the program builds; `B005` once reached), a nested one in a function not lowered, and a generic nested one (`FipSuite`). `fip` on members stays unbuilt (`P014`, `P016`). Item 53c (2026-12-16, "1c: A"; `spec/compilation_model.md` §4.3 v0.3.9): a nested function that is not generic calls itself by name directly, a call of its direct copy `code@direct` with the closure it holds (`Nested.selfCall`), so a tail self-call is a jump and a self-recursive nested `fip fn` (`go(t, L.C(h, acc))`) gets its top-level twin's verdict; for the check alone a nested `fip fn` is `fip` to versioning with typed parameters (for the build too since S3); of the 170 programs of `examples/`, `compiler/src/test/fixed/` and `bench/runtime/` only `modes/nested_recursive` changes IR (same output, allocs, frees; dups/drops 13/32 to 9/28 in the default mode, instructions 208533 to 208324; `NestedSuite`). Item 57 (2026-12-16, "point 5: A"): the field check fails closed: a cell ended in the code a `fip fn` reaches whose fields are not known (no type recorded, or no variant for a cell of several) stops the build with the backend's internal error ("internal: fip check: no type recorded for the cell `x` that `f` ends") instead of passing; `Lower.countedFields` tells that apart from a cell with no counted fields, and reads a closure's counted captures for the closure its code receives. Item 57b (the coordinator's ruling of 2026-12-16): the cell of a product capability's value (`productFields`) is read like a data cell, so `Two.two(a, b).a()` under `fip` is `E110` ("drops the field `b` of the constructor `Two.two`"); only a scalar, an immediate or a string answers no field, and a type with no known layout stops the build (`FipSuite`). Item 66: a `match` past the lowering's budget of leaves is counted as lowered row by row (Rule MM18.1). Item 62, first step (2026-12-16, "compositional fip: A", Q2; v0.5.17): a `fip fn` owns its parameters in the code built as in the code judged: `Consume` never borrows one, nor one of a nested `fip fn`'s direct copy, and a caller that keeps the value duplicates it (`fn twice(l) = g(l) + g(l)` no longer refuses `fip fn g(xs) = sz(xs)`; replaced by item 70's refusal at the call and the borrowing copy); the check reads the code built in the default mode (`FipSuite`); the IR of the 163 programs of `examples/`, `compiler/src/test/fixed/` and `bench/runtime/` that compile is byte-identical. Item 62, second step: the clones a function a `fip fn` reaches requests are mandatory on both axes (`Specialise`, `Versions`; Rule CM5.5 v0.3.11), so three calls of a large generic `bump` at another type from `main` no longer refuse `fip fn g` that reaches `bump` through `mid` (`FipSuite`); IR of the 163 programs byte-identical. Item 62, third step (Q3): the count operations on the way out of an abort are not counted (`FipCheck.counts` skips the branch after `fx_aborting`), so a `handle` of `Overflow` or of `Fail` in a function the `fip fn` does not reach no longer refuses it with "drops `xs`: it is not used" (`FipSuite`); a `fip fn` that overflows under a handler releases its cells (allocs equal frees); IR of the 163 programs byte-identical. Item 63 (2026-12-16): the heap half reads the placed code (`FipHeap`, after `Frames`; Rule MM18.1(1) v0.5.20): `fip fn g(x) = sumP(swap(mk(x)))` heap-allocated `mk`'s `Dest` cell (allocs one more than without `swap`) and passed, and `fip fn takeL(xs) = match P1.P1(3, xs): P1.P1(_, l) => l` allocated its cell at every call and passed; both are `E110` now, as is a destination cell handed back through two calls; `mk2`, `sumP(mk2(x))`, `fip_moves`, `rev`, the nested `go` and the tree fold pass (`FipSuite`); IR of the 163 programs byte-identical. Item 68 (2026-12-16): the runtime's functions are classified for the check (`RuntimeCalls`: builds a fresh heap value, drops its operands, both, or neither; an unlisted one counts as both where its call can, and a test walks the runtime's exports): `fip fn g(x: u64) -> bool = x.show() == "3"` allocated and dropped a string and passed; it is `E110` twice now ("builds a string with `show`", "gives a string with `show` to `==` on strings, which drops it"), and so is returning `x.show()`; passing a string on passes (`FipSuite`). Item 67 (2026-12-16): a `handle` inside a `fip fn` was refused ("drops `subject`: it is not used") for the drop of the subject's result in the clauses, where an aborted subject's result is null; `Rc` places no such drop in the code built (19 of the programs with a `handle` lose those drops and 15 more only name the clause variables as the source does, outputs and counters unchanged; `Specialise` still weighs the baseline with them), and a clause's own drops are `E110` naming the clause's `p` and `v` (`FipSuite`). Item 70, first point (the owner's ruling on 62-2): no caller duplicates a value for a `fip fn`; where one would, the program is refused at the call (`FipCalls`, on the reference-counted code of the whole program: a `dup` belongs to the next use that consumes the value; Rule MM18.3); `g(l) + g(l)` is `E110` again, now at the call; no program of the repository but two FipSuite programs is newly refused, and the IR of the 166 compiling programs is byte-identical. Item 62, region step (Rule MM18.1.b): `Regions` copies each function a `fip fn` reaches for it before `Consume`, merges the copies equal to their original or to each other by partition refinement, and names the others `h#b[...]`; a `fip fn`'s verdict no longer depends on a helper's other callers: `g = sz(xs)` beside `h = sz(l) + sz(l)`, two `fip fn`s needing `sz` owning and borrowing, and a `fip fn` that reads `xs` with `sz` and passes it to another `fip fn` all pass (`FipSuite`); IR byte-identical for the 166 programs, `fip_moves` included. Item 71 (the owner's ruling on question 70-1): a `fip fn` has no shared entry; a call that cannot give it exclusively the value it reuses is refused at the call (`Versions.unowned`, `FipCalls`: "shared value at a call"), and the shared entry, `Lower.copy`, `Generated.copyOf`, the evacuation case of `FipCheck` and the memory report's entries for the shared entry are gone; `modes/fip_moves` gives `bump` a copy it makes itself (`bump(cp(ys))`), same output. Item 62, the borrowing copy (the owner's ruling on 62-5; Rule MM18.3): `Regions` also copies a `fip fn` that only reads a parameter as `F#lend`, which borrows it (`Consume.lending`), and `Lending` sends to it the calls that would duplicate their argument, keeping it only where some call goes to it and it is itself free of violations; `g(l) + g(l)` passes with no `dup` (1000 cells: 1004 `dup`s before S1's refusal, 0 now), and a `fip fn` that returns a part of its parameter has no copy, its keeping callers refused (`FipSuite`, `EmitSuite`); IR byte-identical for the 166 programs. Item 72, first part: a refusal at a call names a value by its type and is reported once per call (not again for a closure code's direct copy); Rule MM18.3 says a closure that gives its parameter to a `fip fn` that reuses it is refused. Item 72b: a field read out of a parameter given that part alone (`Versions.parted`; never the closure a closure's code receives) goes to a `fip fn` as its own, and only there: `tl(xs) = match xs: L.C(_, t) => bump(t)` on a value held alone compiles in every mode, the checked runtime silent; the IR of the 166 programs is byte-identical. Item 72c: such a parameter passed whole to a function that is not `fip` but reaches one carries the callee's request cut to the parts it was given (`Versions.toFip`), so `tl2(xs) = tl(xs)` and a three-level chain compile; IR byte-identical. Limits (2026-12-16, open): `let b = f(a); f(b)` where `f` rebuilds a tail through a `fip fn` is refused (a `fip fn`'s result does not carry the parts of its argument it was given); a recursive wrapper that gives a field to a `fip fn` and recurses on another (`walk(p) = ... first(bump(l)) + walk(r)` over a pair of lists) is refused; a closure that gives its parameter to a `fip fn` that reuses it is refused (Rule MM18.3); a nested `fip fn` has no borrowing copy; sharing a caller made before the call that its analysis does not see (a value also stored in a constructor or captured, a field of a shared cell) is not refused, and the `fip fn` then counts on the runtime's shared path; under a flag that shapes the analysis, the copies and clones the default analysis judged may differ from those the flag build emits. Item 62, S3: a program with a `fip fn` is analysed with `checking` for the build too (a nested `fip fn` `fip` to versioning, every nested function's parameters typed), so the default build judges the code it builds; a program without one is compiled as before (typing every nested function's parameters everywhere would cost a nested `swap` one `dup` and one `drop`) (a second, default-mode analysis only for unreached `fip fn`s or a flag build); `nrec` (a `fip fn` reaching a non-`fip` nested `go`) has one verdict under every flag, named `go`; the IR of the 166 programs is byte-identical. A nested `fip fn` that reuses an argument, used as a value, is refused (its one body now runs in the build; the review's `app(bump, xs)` reused a shared cell). `Lending` costs about 0.1 s of a 1.5 s compile of `fip_moves`, nothing measurable elsewhere. The memory report lists each function's copies made for `fip` code (`copies`: version, parameters borrowed, regions that run it; the owner's ruling 62-5: B; §19), reading `Lending`'s build, not `Consume` alone. Deferred to a future release (owner's decision of 2026-12-22): cost props, cost inference, the cost checker (`E120`, `W120`), the size index, and the use of contracts in selection. Until then a cost prop is an error, `P014` for `is O(…)` and `T001` for a numerical bound (`spec/cost.md` §1). A candidate of a source build has no cost claims; the placeholder `O(1)` that `SourceExtractor` gave each one, and `--explain-selection` printed, is gone (2026-12-22). Measured costs in selection are item 7 | `spec/cost.md`, `spec/memory_management.md` §18 | selection, on 7 |
| 44 | **In part. Tail calls.** Done: a self tail call is a jump (Rule PR7.3.a), and a frame is reset on it (P6, "Frame allocation: design points (2026-11-23)", F5). One rule for every other tail call, through a closure or a capability table too (owner, 2026-12-23): the scope closes before the call, unless an argument lives in it. No cell is given to a call that may lead back, nor to a closure or a table (Rule MM5.1; `modes/frame_calls`). Not built: the warning `W087` for a tail call round a cycle | `spec/memory_management.md` Rules MM5.1, PR7.3.a | — |
| 45 | **Done. Declaration forms.** One member, `match` case or `handle` clause on the line after `:` (Rule 7.1.b); a `data` with no body is an empty type (Rule 7.1.a); `T006` for a wrong number of `of` arguments | `spec/type_system.md` Rules 7.1.a, 7.1.b | — |
| 46 | **In part. Idioms of `eo` (named `cats-eo` before its 2.0) in the compiler** (a pilot). Done: `eo-generics` 2.1.1, whose `lens`, `prism` and `plate` run on Scala 3.10.1 (`EoMacroProbeSuite`); the typer's updates of a unifier's `varBounds` and `diverging` through derived lenses (`TyperState.lenses`, `Unifier.lenses`; in objects of their own, as a derived lens in a companion is a cyclic reference); `TypeChildrenSuite`, which fails when a case of `Type` has no sample or holds a type that `children` or `mapChildren` does not reach. `Trees.children` reads a derived plate of `Tree` (2026-12-23), which since `eo` 2.0 also reaches `Option[List[Tree]]` and records that are not trees; two cases stay by hand, a function, whose signature the walks leave out, and `CapReturnSpec`, an enum that the derivation does not look into. The prover's walks over every part of a `Term` or a `Formula` (`names`, `linear`, `applied`, `formulaTerms`) read `plate[Term | Formula]` (2026-12-23); `renamed` stays by hand, as a premise's binders keep their names, and so does `show`. Nested `copy` calls are written with `eo-edit` (`flags.edit(_.ship.stats := true)`, 9 of 13), which leaves nothing at run time; the four on `SymbolTable` stay, as `edit` builds the class with `new` and the table's `satisfies` is private to `fixed.core`. The walks over `Type` go through `eo-schemes` (2026-12-24; owner's decision, for less code and for fusion, at some cost in time): `TypeF` is one layer of a type, its `Basis` and `Traverse` are derived, `children` and `mapChildren` read a layer, and `Type.folded` and `Type.any` are fused folds that some twenty walks written by hand became. `Unifier.any` folds a type while it resolves its variables, so no zonked copy is built. For the derivation a capability's block is an ordinary field of `CapRef` whose equality ignores what it holds, and `EffectRow` and `EffectBound` are generic in the type they hold (`docs/baselines/compiler-2026-11-25-cats-eo.md`). By hand stay the walks that need the type itself beside the results of its parts (`render`, `violations`, `containsFunction`) or stop at a budget. Reported to `eo`: #227 (`edit` and a private field), #228 (`plate`, `lens` and a second parameter list). Surveyed, not built: one capability-based way to add diagnostics (`CanModify` per carrier and focus, one `report` over it). The types that add diagnostics (`CompilationUnit`, appending, 6 call sites of `report`; `TyperState`, newest first, whose `error` also skips repeats and keeps an `errors` count in step, 4 call sites of `report` and 54 of `error`, `warn` and `unsupported`; the Namer's `Ctx`, newest first, 12 of `error`) already add through one helper each, each one or two lines, so no call site repeats a `copy`; `ParseResult` is built once and never added to, and the `Reporter`, backend and quantity-checker buffers are mutable. One `report` cannot serve both orders, `TyperState`'s count would need a focus holding diagnostics and count together (a type made only to fit), and the subject-first syntax `s.modify[A](f)` is not in 1.3.0 (added later, cats-eo #152). The idiom would add more lines (givens, lenses, imports, the extension) than the 3 or 4 it removes, and call sites would stay as they are | — | — |
| 47 | **In part. The sum of capabilities** (owner's decision of 2026-11-26, evening, items 1 to 8). Done: member identity, a member by its declaring capability and name, one through two `extends` paths, a child's member of a parent's name and signature one with it (`MemberTables.identity`); the resolution of a name several members answer to by the argument types alone, in three tiers (a data type's field, its capabilities' members, its derived `fold`), the members in declaration order, `E067` at a use the arguments do not decide, for instance and static members (`Choice.choose`); a `satisfies` body bound to its capability's own member of its name, else the one its chain reaches, `E067` where several are, and every member of the chain required (`X satisfies Optional` no longer covers `Folding.fold`); `W069` at a child's member that takes a parent's parameter types with another result; `E068` where a type's satisfactions give one member two bodies; the prover's uninterpreted functions named by the member chosen (`Cap.member`, by identity, with the instantiation where the receiver reaches the capability at two); at the base the prover named a member call after its written name and proved a prop that equated two members (a fault that predates this item); the backend's tables, `satisfies` bodies and the call graph of the termination check by identity; `B005` where a type's satisfactions reach one capability at two instantiations, which the backend served with one instantiation's body for the other's calls (a fault that predates this item). The qualified call `Stack.push(x, v)` of an instance member, typed as the member call `x.push(v)` among the members `Stack`'s chain reaches and recorded for later phases (`TypeTable.qualified`): the backend, the prover and the termination check (Rule 7.4.j) read that call; `T006` without a receiver, `T010` or `T022` on a receiver without the capability (it was `T001` before). The block summand `{TaskQueue pop -> popFront, -head}` in a bound, an `extends` clause and a `type` alias (grammar v0.4.18, `Trees.AdaptedCap`): the names a `CapRef` carries outside its identity (`Type.CapRef`'s `using` clause, so the bound set is unchanged), applied by member lookup through a bound (`Members.capMember`) and through `extends` (`MemberTables.table`); the alias, the exclusion, the short form (counting instance methods, own and inherited, not static members: owner's decision of 2026-11-30, item 5); `T001`, `T003`, `T005` for malformed items (`Declarations.block`, `Namer.oneBlock`) and for a block after `satisfies`; a satisfaction's bodies under the names an `extends` block gives, every member of the chain still required (an excluded one as `Cap.member`, `MemberTables.entries`); restatement by those names; a qualified call by the capability's own names whatever the bound's block (`warning[W062]` where the bound excludes the member, owner's decision of 2026-11-30, item 3, `Members.excluded`; a qualified call of a member that an `extends` block of a summand renames or excludes is `T001`, not reached); the backend, the range goals and the clone notice reach a member by its own name, whatever name the call uses; the tree-sitter grammar and its corpus (the lexical highlighters need nothing). The diamond check of Rule 6.2 and `T013` are retired. Sources corrected: `examples/03_option_result.fixed` (`MyMaybe satisfies Folding`), `compiler/src/test/fixed/modes/prelude_sees_prelude.fixed` and the tests' own `Optional` types, likewise; a program's `cap Show` on `u64` and the prelude's are two members (`E067`), and `Show.show(x)` names the program's (a test that called `five().show()` now writes the qualified call). Props (item 8): a prop is its home and its name, every prop of every summand a premise, two of one name in a sum two props and two lock lines, `E104` retired (it was never emitted); a satisfaction's props at one of two instantiations of its capability named with the arguments (`Both.Holder[u8].p`, `Props.homes`), which were `T003` before. Built since (2026-11-30, items 3.2, 4, 5, 6): the merge item `m == Other.n` (grammar v0.4.19, `Names.Merge`), `E069` where it cannot hold (other member not in the bound, one member already, different signatures, a result that is not structural by `Merges.structural`, since 2026-12-01 the test of `Substitutive`), `W061` where no use takes it, step 2 of the resolution (`Typer.several`: the first declared member, whatever the order of the sum); the equivalence a satisfaction states (`Merges.stated`): the short form `prop size == Sized.size`, typed as its written-out form (`TypeTable.expanded`), the written-out form in the exact shape, and a delegating body; a type passed to a merging bound recorded as a need (`Merges.discharge`), `E108` from the typer where nothing states it and after the prover where the prop is neither proved nor assumed (`Props.merged`); a value of a type parameter accepted where its own bound carries the item; at a choice point a candidate without the proof is not viable (`Representation.merged`); the prover names the two calls of the prop by the bodies they label and takes the bodies' definitions as premises (`PropBody.definitions`); a restated member with two bodies compiles with the proof, `E068` without, and the backend runs the body of the member's own capability (`Satisfied.preferred`). Not built: the choice by cost (representation selection), named satisfactions (`using`), the definition of a default body as a premise, Zed's grammar pin (`editors/zed`, bumped once the commit with the block is pushed), a table per member (a table holds one member of a name) and a type that satisfies one capability at two instantiations in the backend | `spec/type_system.md` Rules 6.2, 6.2.a–6.2.h; grammar v0.4.19 `AdaptedCap`, `AdaptItem` | capability closure (Phase 3.1); the equality session for items 4 and 5 |
| 48 | **In part. `cap Decimal` and `data BigDecimal`** (owner's decisions of 2026-12-01, "`Json` numbers and the capability `Decimal`" and "`Decimal`: names and the prelude's candidate"). Done: the prelude's `cap Decimal` (`parse`, `fromI64`, `fromU64`, `fromF64`, `toI64`, `toU64`, `toF64`, `isInteger`; since 2026-12-30 it extends `FromInteger`, `Parseable` and `ToFloat`, which give it `fromI64`, `parse`, `toF64` and the new `toF32`, `toF64` is an `f64`, infinite beyond the range, and `cap ExactDecimal extends Decimal` is the decimal of any precision, which `BigDecimal` satisfies; item 60) and `data BigDecimal` (`SimpleInt`, `Split`, `Large`), one variant per value (Rule S4.15.a), with the props `splitCanonical` and `largeCanonical` (the latter through the prelude's bodiless `fn largeCanonical`, an uninterpreted function for the prover; item 49); `BigDecimal satisfies ExactDecimal`, `Show` and `Ord` provided by the compiler (`Satisfaction.providedOnData`), `PartialOrd` through `Ord` (`lt` and `le` from the provided `compare`), `Eq` and `Substitutive` derived, `Large`'s digits carrying `+ Eq + Substitutive` (`0d14520`); a prelude data type with variants is never a candidate through its `Show`, `Eq` or `Ord`, derived, written or provided (`Representation.declares`, `spec/stdlib.md` §5, "Bare bounds"), so a bare `is Show` or `is Ord` is still `String`. `Decimal`'s static members through a bound (`D.parse(s)`, `D.fromI64(n)`, `D is Decimal`) run as `BigDecimal`'s (`Decimals.decimalStatic` reads the qualifier's type, `modes/decimal_bound`, both modes; 2026-12-03, the coordinator's queue, item 14: before, `B005`). Hostile text (a run of 5,000 digits, exponents beyond `i64` before and after normalisation, the forms ECMA-404 rejects) is in `modes/decimal_parse`; the reader was also run once under AddressSanitizer and UndefinedBehaviorSanitizer on such text and a run of 1,000,000 digits, from a harness outside the repository: no read past the text, no allocation by an exponent's size. The backend (`backend/Decimals.scala`) moves a value into the runtime's decimal register (`fx_dec_load_…`, `fx_dec_push`, a loop over the digits) and builds one from it (`fx_dec_kind` and its readers, a loop that conses the digits); the runtime reads ECMA-404 text without expanding the exponent (`OutOfRange` beyond the `i64` exponent), writes the canonical text (ECMAScript's choice of form, author's choice), compares and converts canonical texts; `toF64` is `fx_parse_f64` of the text (Rule S4.9.c), `fromU64` and `fromF64` parse the text of `u64.show` and `f64.show` (`modes/decimal_parse`, `modes/decimal_convert`, every mode, the checked ones among them). `Json.Number` is the choice point `is Decimal + Show + Eq + Ord + Substitutive` (spec/stdlib.md §3.2), so Json numbers compare (`modes/decimal_order`); since 2026-12-30 its candidates are `BigDecimal` and `Decimal64`, and the program chooses (`spec/type_system.md` Rule 6.5.5.a, item 60); `examples/04_json`, its cookbook page and `modes/json_array` build numbers with `BigDecimal`. A program's `BigDecimal.Split` against `splitCanonical` and any `BigDecimal.Large` it writes are `E111` (item 49), so `Ord`, `Eq` and `Substitutive` agree on every value a program can build; the laws of its order are premises wherever a prop names `BigDecimal`, `assumed` with the runtime as reason (`Premises.trusted`, an opaque sort in `PropData.sortOf`), after `modes/decimal_laws` checked `==` against `compare` and transitivity over hostile texts (owner's decision of 2026-12-01, evening, item 7; built 2026-12-02); a type whose order rests on it still offers none. Not built: the derived `Json.show` and `==` of the prelude's `Json` (`Object`'s `is Map` field has no representation, `B005`, as before); the bound `u8 + between(0, 9)` on the digits (a refinement is not a type argument, `E107`); `Decimal` through a capability table. Since 2026-12-28 `BigDecimal` is Fixed code in the prelude: `backend/Decimals.scala` and the runtime's decimal register named here are gone, `largeCanonical` is a predicate with a body, and a program can build a `Large` that is tested with it (`docs/plans/runtime-into-fixed.md`, step 4) | `spec/stdlib.md` §4.15 | — |
| 49 | **In part. Data invariants checked where a value is built** (owner's decision of 2026-12-01, "A"). Done (`typer/Invariants.scala`): a prop of a `data` body that speaks of a value (`self`, a `forall` binder of `Self` or the type) is read of a value of one variant (`Invariants.formula`: literals, `+ - * / %`, comparisons, `&&`, `||`, `!`, `implies`, `if`, `suchThat`, field reads, `match` with variant, binder, wildcard and literal patterns and guards; a further binder of an integer type or `bool` is any value of it) and is an obligation at each constructor call `T.V(args)` or `T.V`, in a body or a prop body (`Invariants.site`, from `Ranges.built`), proved from what the caller knows through the range goals' premises (`Ranges.siteKnows`) and recorded as a range goal, and at each `Variant as ctor` mapping for every value of the fields (`Invariants.mapping`, author's choice: the mapping covers every call of the capability's constructor); a `satisfies` of a prelude capability with a constructor requirement mapped `impossible` while the type has an invariant not written with `assume` is `E111` at the satisfaction, since the compiler's code (`find`, `parse`, the conversions) would build values there unchecked (`Invariants.satisfaction`, coordinator's correction of 2026-12-01); a prelude type's invariant is not a premise of a program's props (left as it is, owner's answer); `error[E111]` (class `11`, does not stop the rounds) where refuted, with the fields of the counterexample, or not shown, with a hint naming a branch, a refinement and `assume prop`; under `assume prop`, only where the prover proves the negation (no value of the site can satisfy it: `Pos.Pos(0)`, `Pos.Pos(n)` under `if n == 0`), every other site resting on `assumed` (coordinator's correction of 2026-12-01; `Invariants.checked`). `Props` records such an invariant `proved` where the prover leaves it open alone (`Pending.atSites`), `assumed` with `assume`; any other prop of a `data` body is ordinary. Prover version `+7`. Programs changed: `modes/decimal_parse` builds the canonical `BigDecimal.Split(15, -1)` in place of `Split(150, -2)` and no `Large`; `examples/11_properties` and its cookbook page write `assume prop inRange` on `Bounded` (its `of` parameters are outside the reading); the prover tests of `PropsSuite` that used a `data` body as a home for props about other things moved those props to a `cap` home. The invariant is a premise of range goals (Rule E3.6.d, item 2) wherever a goal reads a field of a value of the type, a field read of a binding or a `match` binder as a path, over its fields of integer types and `bool` (`Invariants.facts`, from `Ranges.Goal.name` and `path`): `fn f(d: Pos) -> u8 = 10 / d.k` performs nothing; tested against another type with the same fields, another variant, a shadowing binder, two instantiations of a generic type, a `let` of a function's result, an `assume prop` and one outside the reading. An invariant is also a premise of the program's own props with its status (`forall (d: Pos) -> d.k > 0` in a cap is `proved` resting on `Pos.pos`, `assumed` where `Pos.pos` is written `assume`; `InvariantsSuite`, 2026-12-02), in either form: `prop pos: self.k > 0` is quantified over `self` as a premise (`Premises.invariantSelf`, 2026-12-02; prover version `+12`). Since 2026-12-30 a field read of another expression (`mk().k`, an `if`) gives the premise too, a `bool` field is read in a condition, and a type with parameters gives a prop its invariants at each list of arguments (`Premises.places`). Not built: an invariant with a further binder gives no premise. Packages (2026-12-28): an importer that builds a value of a package's type upholds the type's invariants, which are read in the declaring package's scope (`Invariants.declared`; `PackageCompilationSuite`). `BigDecimal.Large`'s invariants are the prop `largeCanonical` through the prelude's bodiless `fn largeCanonical` (an uninterpreted function for the prover), so a program's `Large(...)` is `E111` and only the runtime builds one (`spec/stdlib.md` Rule S4.15.a) | `spec/properties.md` Rules P3.2, P3.2.a, P7.1 | — |
| 50 | **In part. Trust in `props.lock`** (review issue 01; owner's decision of 2026-12-22, which revises the design of 2026-12-16). Done: `--no-prop-cache` proves every prop and range goal without the lock (`PropsLock.reusable`); each record carries a `check`, the hash of its other fields, and one that does not fit is not taken, or blocks where it is a counterexample (format version 2; `PropsLockSuite`); CI proves the range goals of `examples/props.lock` and `bench/runtime/props.lock` afresh and compares (`PropsLockSuite`). Dropped: one digest over the whole lock (it changes on every write, so branches would conflict, and a mismatch would discard the counterexamples), and hashes of the sources (a record's key is already the hash of its obligation). Not started, and needed only to take another's results without proving them again: an optional signature, checked against keys configured outside the lock, covering only freshly verified or authenticated records; no key is needed by default, and a build may require a trusted signature whether or not it can sign | `spec/properties.md` Rules P7.1.b, P7.4, P7.6 | — |
| 51 | **Done. Linear, affine and multishot resumption contracts (issue 21).** The parser accepts `linear`, `affine` and `multishot` on effects and operations (reserving `affine` and `multishot`); a plain mixed effect defaults an unmarked resumable operation to `affine`, and a uniform effect modifier applies to every operation. Rules E3.5 and Q7.4 define the three contracts. `LinearSupport.declarationProblems` and `QuantityPhase` enforce `E083` (class 12): declaration conflicts (uniform modifier versus operation modifier, explicit modifier on abortive `-> !`, abortive operation in a `linear effect`; redundant matching modifiers are allowed), path-sensitive direct tail resume through `if`, `match` guards, blocks and nested scopes, continuation capture (preserving `E072` for affine/ordinary operations), and Rule E3.5.b transitive safety through satisfaction methods, defaults, statics, derived fields, operators, invoked callbacks, implicit checks/arithmetic aborts, `Diverge` and locally handled effects. Recursive verification uses bounded context-sensitive summaries in a monotone fixpoint, failing closed; evidence is lexical. Ordinary, affine and multishot clauses are inferred locally where their checked implementation and evidence permit, with no diagnostic on failure and no strengthening of the declared public contract. For a `multishot` operation `QuantityPhase` admits `resume` at ω, repeated calls and escaping captures. Package interfaces export the effect `modifier` and each operation's `resumption` (legacy decoders default missing fields to plain/`affine`/none) in the JSON and SHA-256 identity; imported contracts feed downstream QTT and linear checks. The backend lowers verified and inferred direct tail-resume clauses direct-style without continuation machinery (PR9.2), preserves abortive/mixed handlers and order, and specializes known handler evidence in every mode (CM5.5 item 4); unknown declared evidence may use the indirect evidence convention. Native/LLVM tests cover Tick twice, captures, helpers, callbacks, mixed handlers, parameterized effects, nested scopes, ordinary local inference and direct LLVM in all modes; general resuming-clause lowering is item 56, resource ownership item 52. | Rules E3.5, Q5.11, Q7.4, PR9.2, CM5.5 and CM7.1 | package interfaces carry the contracts (items 51, 56); resource ownership is item 52 |
| 52 | **In progress. [Resource ownership](resource-ownership.md).** The frontend supports `singular cap`, `consume`, effect-row arguments, `AffineResource`, `Resource of E` and structural `Cleanup of T` (Rules 8.4.e and E8.4). `fixed.qtt.Ownership` infers borrow, transfer, dispose and duplicate modes and checks moves, cleanup effects and named function instantiations. Inherited satisfactions enforce the same obligations and singular coherence as direct ones. Explicit row arguments and aliases ignore ordering and duplicate entries. Package interfaces carry validated ownership contracts and effect imports. Native lowering protects owners during argument evaluation, transfer, scope exit and result delivery. Abortive clauses own their payloads and explicit return clauses own successful results. Structural cleanup attempts remaining fields after a failure. The first failure stays primary. `Fail.suppressed()` returns an owned snapshot in occurrence order, with `effectName()` and typed `payload()` projections (Rule E3.3.a). The compiler supports borrowed inspection and automatic clause-exit cleanup of suppressed resource payloads and checks implicit cleanup dependencies (Rules Q7.6.b and 7.4.h.1). Suppressed obligations survive partial handlers through known calls. Generic calls substitute suppression summaries and package contracts preserve module-qualified payloads and projection restrictions. Native linking checks package-qualified failure identities. Suppression through unknown callbacks remains conservative. The multi-shot resource ownership barrier (Rule Q7.6.d) rejects an owned `Resource of E` or `AffineResource` live across a multishot operation, a call whose row contains an effect with a multishot operation, or a row-variable callback instantiated with one (`E072`), while a linear or affine operation of a mixed effect stays allowed and an outer owner borrowed under a local handle stays allowed (moving it inside the subject is `E072`, capturing it in an escaping continuation `E085`). Function summaries and package ownership contracts carry `nonMultishotRowVars`, with forwarding propagation. Tests cover the barrier in `MultishotOwnershipSuite`, and package import/export in `MultishotPackageSuite`. Verify the remaining [backend gaps](resource-ownership.md#remaining-backend-gaps) before claiming exactly one cleanup attempt on every exit. Open work includes owning closures, automatic cleanup after partial moves, resumable operation parameters, forwarding failures and panic behavior. | Rules Q4.1.d, Q7.4, Q7.6, Q7.6.d and CM7.1 | independent of item 51 |
| 53 | **Done. `unfold` with `build`** (owner's decision of 2026-12-27). The step takes the seed and `build`; `typer/Unfolding.scala` chooses, before the bodies are typed, between a loop over layers (`$unfold…`, with `$skip` and `$done` for a level skipped and a finished value) and the rule as written (`$unfolded…` in the prelude), and types again where typing shows that an effect would move or a row needs `Diverge`. Remaining: fusion of a step that ends in a finished value; bounded native stack for a finished child beside `build(…)`; a loop for a named step. | `spec/type_system.md` Rules 7.4.b, 7.4.i | — |
| 54 | **Done. A native stack of its own** (owner's decision of 2026-12-28). `main` starts the program in a thread whose stack the runtime maps, 16 MiB or `FIXED_RT_STACK` MiB, and the lanes get the same. A fault in the guard below a stack prints `fixed: stack overflow` and ends with status 102. Measured on the 31 benchmarks, one lane, against `FIXED_RT_STACK=0`: about 8,000 instructions and 10 page faults for a run, no difference in cycles above the noise or in peak memory. A plain recursion goes about 500,000 levels deep, and 10,000,000 with `FIXED_RT_STACK=1024`. In WebAssembly the stack is the engine's; since 2026-12-29 the module exports `fixed_stack_overflow` for its host, which gives the same message and status (`examples/wasi.mjs`). A counter of the depth in the module was not built: with one Node a recursion ends at 15,479 calls or at 62,596, by which of its two compilers made the code. Not done: a report that names the recursions that take stack | `spec/memory_management.md` Rule MM6.5, OQ-PR5 | nothing |
| 55 | **Proposed. [Moving the runtime into Fixed](runtime-into-fixed.md)** (asked for by the owner, 2026-12-28). A fifth of the runtime's 4,991 lines is parsing, decimals, `show` and `trim`, half of it written twice, for the host and the GPU. The plan has the order, what blocks it and two decisions. | `spec/stdlib.md` §3.7, §4.9, §4.10, §4.15 | the owner's decisions D1 and D2 of that plan |
| 56 | **Done. Multi-shot continuations and yield-bubbling.** Frontend/QTT/ownership/packages: resumption contracts, QTT/ownership and package ABI (items 51–52). Runtimes: persistent linked-list handler evidence cells (`fx_header`, 6 slots: `effect`, `op`, `clause`, `next`, `rest`, `seq`, in `fixed_rt_continuation.h`) with O(1) `fx_ev_snapshot`/`fx_ev_restore`, yield-bubbling state (`fx_prompt_next`, `fx_yield_start_op`, `fx_yield_start`, `fx_yield_take`, `fx_yield_put`, `fx_yield_catch`, `fx_yield_clause`, `fx_yielding`, `fx_yield_op`, `fx_yield_arg`), a local LIFO `fx_kframe` area, and host/WASI/GPU runtime parity. Backend: lowering of capturing handlers, direct scalar operation dispatch, prompt-scoped `Yields` with per-site monomorphic `fx.resume.<site>` dispatchers (whole-program) and link-tagged closures (`ClosureLink`, package mode), `DirectEvidence` promotion and unused-evidence stripping, parallel lanes with lane-local capturing handlers in `tabulate` and `par`, and the yield-point memory barriers of Rule PR9.4 (exclusivity downgrade, `Heap` promotion, `Rhs.Hole`/`Rhs.Fill` fallback, `fip` yields `E110`). Lean 4: 15 audited theorems (`formal/Fixed/Continuation.lean`: `bubble_equiv`, `tail_resume_equiv`, `multishot_equiv`, `abort_interacts_cleanly`, `mixed_ops_equiv`; `formal/Fixed/Memory/Runtime/Continuation.lean`: `capture_ok`, `dup_shot_ok`, `resume_unique_ok`, `resume_shared_ok`, `drop_unresumed_ok`, `excl_reuse_unsound`, `guarded_reuse_ok`, `frame_across_yield_unsound`, `local_kframe_reset_ok`, `kframe_heap_ref_requires_heap`). | Rules E3.5, E6.4, E7.4–E7.8, Q5.11, Q7.6.d, MM14.1, MM14.3, PR9.1–PR9.4 | items 51, 52 |
| 57 | **In part. [Sets of small numbers](bit-set.md)** (owner's decisions of 2026-12-29). Done, stage 1: `cap BitSet` in the prelude, with `u32`, `u64` and the new data type `BitArray` as providers, and the N-Queens of CI on it (`modes/bit_set`, `BitSetQueensSuite`). Its six laws are open on every provider: the prover does not read bit operations. The laws of every prelude capability, and of the capabilities of other packages, are checked for a program's own provider, and an open one is `W116` (`spec/properties.md` Rule P3.1.b). A broken law is `E102`, also of a capability of the program itself (Rule P3.1.a, owner's decision of 2026-12-30). Open: such a law of another package is no fact of a call in the importer. Not started: stage 2, the compiler choosing the word where it proves the size, and stage 3, a size read at run time; both wait until `BitSet` is in use. | `spec/stdlib.md` Rule S4.9.n | the owner, for stages 2 and 3 |
| 58 | **TODO. One `satisfies` for an alias of several capabilities** (owner's decision of 2026-12-30). With `type Both = Ca + Cb`, `One satisfies Both: …` is `T010`, with a hint to write one `satisfies` per capability or `cap Both extends Ca + Cb` (`spec/type_system.md` Rule 6.3.4). For later: make it work, as one satisfaction per capability, each checked; this needs a rule for a member name that two of them have, and one for the parameters of the alias. | `spec/type_system.md` §6.2 | a program that needs it |
| 59 | **In part. A standard library in modules** (owner's decision of 2026-12-30). Done (2026-12-31): modules with bodies (`Stdlib.compiled`), compiled with the prelude, whose names a program has by a `use` alone; the first is `std.stream` (`spec/stdlib.md` §4.19). For later: chunks, resources and concurrency for streams ([notes](streams.md)). Open: what of the prelude moves to one. The prelude holds what every program needs and also what only some do: the generators for sizes and positions (`ofSize`, `ofSides`, `indexBelow`, `columnOf`, `rowOf`), the binary views `U16s` and `F32s`, `Raster`, and the parsing of numbers (item 35). They are in the prelude for now. For later: a decision, name by name, of what stays in scope everywhere. | `spec/stdlib.md` | — |
| 60 | **Done. `data Decimal64`** (user's request of 2026-12-30). IEEE 754-2008 decimal64 in the prelude, Fixed code over `u64` alone: `data Decimal64: Decimal64(bits: u64)` in the binary-integer encoding, an immediate, with the prop `canonical` (`decimal64Canonical`, Rule S4.20.a: one encoding per value, no NaN, infinity or negative zero, so `Eq` and `Substitutive` are derived); `Ord` (laws `assume prop`), `Show` (the text of Rule S4.15.c), `Limits`, `Numeric` (rounded to the nearest, ties to even, gradual underflow; `Overflow` beyond the range, `DivideByZero`, truncated exact `%`, `wrapping…` = `saturating…`) and `Decimal` (`parse` in the ECMA-404 grammar, `toF64` and `toF32` nearest, Clinger's exact path where it applies, `fromU64`, `fromF64`, `toI64`, `toU64`, `isInteger`). For it to satisfy both `Numeric` and `Decimal` (user's directives of 2026-12-30: "Re-order the capabilities so the Decimal capability inherits from some of the others", "Distinguish between a Decimal and an ExactDecimal to give space for Decimal64"), the capabilities were re-ordered: the new `cap FromInteger` holds `fromI64`, which `Numeric` and `Decimal` extend (one member, one table entry, last in the table of `Numeric`; `Tables.numericParam`, the literal calls in `Operators`, `Methods`, `LinearCheck` and `TotalityConcrete` name `FromInteger`), `Decimal` extends `FromInteger + Parseable + ToFloat`, and `cap ExactDecimal extends Decimal` promises every digit (Rule S4.15.f). A member that another block of the same type writes counts as written (`Declarations.undefined`), so `M satisfies Numeric` may write `fromI64` for `M satisfies Integral`. A call of a member on a prelude data type performs what the prelude's body performs, as one on a program's type does (`spec/effects.md` Rule E3.6.c): the prelude's satisfaction bodies have symbols and effect summary tables as a program's do (`MemberBodies.enter` with `prelude`, joined to the program's), so `BigDecimal.fromI64(n)` and `x.negate()` on a `Decimal64` perform nothing, and `Decimal64.fromI64(n)` only `Rounding` (item 61); through a bound the call has the requirement's row. An operator or an integer literal at a data type is a call of the member it runs (`MemberBodies.ran`, user's request of 2026-12-30, `spec/stdlib.md` §4.9), so `-x` on a `Decimal64` performs nothing, and `x + y` on a program's type what its `add` performs; one whose type only the round before solved included (`OpenTypes`); it had the requirement's row, the builder's choice of 2026-12-08 (`docs/decisions/P6-resolution-round-2026-11-20.md`, commit `edb3bbe`). Ownership reads only the program's bodies (`OwnershipWalk.bodyOf`). Program symbols are numbered after those of the prelude's bodies and their parameters (`examples/golden/01_basics.memory.json`). The choice point of `Json.Number` now has two candidates that give different results; the program chooses (user's directive of 2026-12-30, "what we need to allow is for programs to disambiguate"; `spec/type_system.md` Rule 6.5.5.a): a constructor call that gives a field-local choice point a value of a candidate decides it (`Representation.placed`), as a body decides a function's result; a pin decides at link (`Selector.differing`); `is ExactDecimal` narrows the bound; otherwise `E064`, class 16 (`Places.unchosen`, before lowering, for a constructor call or pattern of such a variant and a top-level `fn` that leaves such a result to selection). It is a candidate, the prelude's only one, at a choice point bounded by `Numeric`, `Parseable`, `ToFloat` or `Limits` (§5, "Bare bounds"), where such a choice point was `E060` before. Tests: `modes/decimal64_text`, `decimal64_arithmetic`, `decimal64_convert` and `decimal64_order` (every mode; text, rounding, ties, range ends, subnormals, arithmetic and its effects, floats, encoding, generic `Numeric` and `Decimal` code beside `BigDecimal`, Json numbers that are `Decimal64`s, `Decimal`'s members, the order's laws over 17 values), `ConstantsSuite` (the Json number a program builds, `E064` for none, for two types and for a `-> is Decimal` result, `ExactDecimal`), `DifferingResultsSuite` (`E064` until a pin chooses), `ArithmeticSuite` (the rows of calls, operators and literals on `BigDecimal`, `Decimal64` and a program's type). Checked against Python's `decimal` (precision 16, exponents of IEEE decimal64, half-even, clamped), from a harness outside the repository: 300,000 random pairs over three seeds (16-digit coefficients, zeros, subnormals, long texts, ties) gave no difference in `parse`, `show`, `+`, `-`, `*`, `/`, `%`, `compare`, `==`, `<`, `toF64`, and, through a Json number, `isInteger`, `toI64` and `toU64`; 200,000 values none in `fromU64` and `fromF64`. Measured on a Zen 5 laptop (AMD Ryzen AI Max+ 395), 20,000,000 iterations, `perf stat`, fewest cycles of five runs: `+` then `-` 39 cycles an iteration, `*` then `+` 122, `/` then `+` 145 (the same loops over `f64`: 4 to 6); `parse` then `show` of one value 203 cycles (`BigDecimal` 238, `f64` 875). The construction test `decimal64Canonical` costs nothing measurable on `+`: the common path (`$d64Exactly`) skips the digit count. Not built: the quantum operations of IEEE 754 (`quantize`, `sameQuantum`), since a value has no quantum (Rule S4.20.h; item 63 has what stands for them), the densely packed (DPD) encoding and `using` to choose a candidate in the source. | `spec/stdlib.md` §4.9, §4.15, §4.20, §5; `spec/type_system.md` Rule 6.5.5.a | items 48, 39 |
| 61 | **Done. The effect `Rounding`, and groups of effects** (owner's decisions of 2026-12-31; `docs/decisions/P14-rounding.md`). `effect Rounding` in the prelude has no operation and marks a result that is the nearest value of its type (Rule E3.6.k). Performed by `+ - * /`, the `checked…` members, `sqrt sin cos exp log`, `parse`, `fromI64`, `fromU64` and `fromF64` on `f32`, `f64` and `Decimal64`, by `toF64` and `toF32` where the source type has values that the target lacks (`Ranges.rounding`, `Ranges.exact`), and by each of these through a bound. `rounded` and `nearest` add and remove it, over the bodyless `$marked` and `$unmarked`, which are lowered as their argument. `Arithmetic` is `Overflow + DivideByZero + Rounding`, and an alias of several effects in a `with` clause is a group (Rule E4.5.f, `Effects.groups`): `W081` only where the body performs none of it. `SymbolTable.silent` says that an effect without operations counts for nothing in a prop, an invariant, an equivalence, a lane, a constant, fusion and the count of outcomes (`LowerEvidence.silent` for a row that is solved at an instance). `E064` is decided by `Satisfaction.rounds`, from the effect tables of the bodies, for every capability; at link by `Candidate.roundedBounds`, which `SourceExtractor` fills from the source and `PackageReader` from the field `rounds` of a satisfaction in the interface. `ExactDecimal` is no name of the compiler any more. The LLVM code of 328 programs is unchanged but for numbers in names. Tests: `RoundingSuite` (the table of Rule E3.6.k, both functions, the quiet places, `E064` for a program's capability), `ArithmeticSuite` (groups), `DifferingResultsSuite`, `PackageLawsSuite` (the interface). Not built: a proof that an operation is exact, such as `toF64` below 2^53. | `spec/effects.md` Rules E3.6.k, E4.5.f; `spec/type_system.md` Rule 6.5.5.a; `spec/stdlib.md` §4.13 | items 22, 60 |
| 62 | **Done. A literal with a point at any type** (user's request of 2027-01-01). `cap FromDecimal` in the prelude, `fromDecimal(digits, places)`, which `Decimal64`, `f32` and `f64` satisfy in Fixed code; `1.25` is `fromDecimal(125, 2)`. `MemberBodies.literal` names the member that a literal of either kind calls and its arguments, and the typer, the totality and linearity checks and the backend (`Operators.literalCall`, a call of a table's entry, of a clone's body or of the program's) read it there. `LiteralChecks.pointLiterals` reports `T010` at a type without the capability, a type parameter bounded by `Numeric` alone among them, and `T023` beyond the digits of an `i64`; before, such a literal reached the backend and was `B005` at each instance but `f32` and `f64`. A literal of a known type performs no `Rounding` (`Ranges.literal`, Rule E3.6.k), which `5 is Decimal64` did. A literal costs nothing measurable: `x * 0.5 + 1.25` at `Decimal64` in a loop of 20,000,000 takes 28 cycles an iteration, as with both values passed in. Tests: `modes/decimal64_literal`, `modes/mixed_literals`, `LiteralRangeSuite`, `ArithmeticSuite`, `FloatsSuite`. Not built: a literal at `BigDecimal`, which is no `Numeric`, and an exponent in a literal. | `spec/stdlib.md` §4.9, §4.20; `spec/type_system.md` §5.7; `spec/effects.md` Rules E3.6.c, E3.6.k | items 60, 61 |
| 63 | **Done. Rounding to places** (user's request of 2027-01-01 for `quantize` and `sameQuantum`). `cap Rounded` has `roundTo(places) -> Self with Rounding`, and `Decimal64` satisfies it beside `f32` and `f64`, so a layout (`f"$price%.2f"`) takes it. `quantize` and `sameQuantum` are not built: a `Decimal64` keeps no zeros at its end, so a quantum is nothing it has (Rule S4.20.h). In the prelude `$d64Without`, the rounding step that was the end of `$d64Near`, serves both. `roundTo` of a float reads its `fixed` text back (marked `ponytail:`). Checked against Python's `decimal` and its float formatting, from outside the repository: 150,000 values over three seeds, half of them ties, one seed with `--no-specialise`, gave no difference in `roundTo`, `fixed` and `scientific` of a `Decimal64` nor in `roundTo` and `fixed` of an `f64`. Measured as item 60, fewest cycles of five or seven runs: `+` then `roundTo(2)` 54 cycles, `fixed(2)` with a `+` 156; the loops of `+`, `*` and `/` are as fast as before (-2, -6 and -1 percent, which is noise). Tests: `modes/decimal64_places`. | `spec/stdlib.md` Rules S4.9.o, S4.10.c, S4.20.h | item 60 |

Also open from P6 and not listed as work: the 8-byte header hypothesis (OQ-CM15). Answered since: the measurement behind ownership clones hides no compiler fault (OQ-CM16), and the 4% on `list_pipeline` and `records` does not reproduce (OQ-CM17), both in `docs/baselines/runtime-2026-11-23-debts.md` (`67feb01`, `b1d0d96`); `fx_drop` frees every shape in bounded native stack (`b746e8d`, Rule PR7.3).

---

## Phase 4: Code Generation (to LLVM IR)

### Compilation pipeline

```
Package compile (once per package)
  Typed + capability-closed + quantity-checked AST; static prover
  → Lowering to polymorphic baseline Core (one version per function, witnesses as hidden parameters)
  → Demand and memory inference; cost checker
  → Selection of the choice points whose values never leave the package
  → Specialisation (mandatory specialisations, then clones by score under the per-function budget; `spec/compilation_model.md` §5)
  → Match desugaring (match → fold calls)
  → Fold specialization and fusion (guaranteed; `spec/type_system.md` Rules 7.4.b.1, 7.4.b.2)
  → Perceus insertion (dup/drop/reuse token placement, guided by demands, exclusive ownership and lifetime classes)
  → Region lowering (data-stack marks and resets, destinations, class witnesses, evacuations)
  → Evidence passing (effect operations → evidence vector lookups)
  → LLVM IR emission (textual .ll for the prototype; in-process bindings later if needed),
    interface tier, body tier (polymorphic Core), usage summaries

Application link
  → Selection of the remaining choice points (summaries, lock file, profile file)
  → Binding of the choice points' undefined symbols; accessors; type table and link-unique tags
  → Release build: clones for the chosen types from the shipped Core
  → llc / clang → native binary

Execution runners (outside core builds, P8)
  → fixed falsify (counterexample search) | fixed test (effectful tests + coverage) | fixed bench / PGO → profile file
```

Capability sets and quantities are pinned by the time codegen starts. The representation of a value of parameter type travels by witness (`spec/compilation_model.md` Rule CM3.4); a choice point is selected at package compile when its values never leave the package and at the application link otherwise (Rule CM8.1). Today the compiler runs the package compile only, for a single package, and hands the IR to `clang` with the runtime compiled to bitcode, which `clang` links into the program's module before optimising (`07d2a7f`). The order built differs from the list above: there is no match desugaring (a `match` is lowered directly, `backend/Cases.scala`), and fusion runs during lowering, before every analysis; then come specialisation, the copies of loops for known closures (`Steps`), demand inference, ownership versions, memory inference, borrowing (`Consume`), frame placement (`Frames`), abort handling and reference counting (`Rc`).

### Deliverables

| Component | Description |
|---|---|
| **Baseline lowering** | Lower each function reachable from a root (Rule CM3.2) to one polymorphic baseline version in Core, with value witnesses, capability tables and evidence as hidden parameters (`spec/compilation_model.md` §3–§4). Built in Phase 4.1; a generic nested function takes its own type parameters' witness records at each call (Rule CM4.3, `modes/nested_generic`), also recursively, and is `B005` as a value |
| **Specialiser** | Build clones of baseline versions by key, in score order and within the per-function budget, plus the mandatory specialisations (`spec/compilation_model.md` §5). Built in Phase 4.1. The weight of a request is `8^d` of its own site, `d` capped at 20; heat (Rule CM5.4) is not built. A `fip fn` body, its shared entry `f#shared` and the clones its body requests are not charged to the budget (`backend/Versions.scala`) |
| **Match desugarer** (`transform/MatchDesugar.scala`) | Convert `match` to `fold` calls, `if` to `bool.fold`. Implemented as a `MiniPhase`. Not built this way: `match` is lowered in `backend/Cases.scala`. On a data value, one `Switch` on the variant, whose branch tries the covering cases in order; on any other value, the cases in order; recursive subtrees are bound raw. There is no decision tree |
| **Fold specializer** (`transform/FoldSpecializer.scala`) | Guaranteed by the spec, not an optimization level: a mandatory specialisation, outside the clone budget and built in every build mode (`spec/compilation_model.md` Rule CM5.5). Inlines or passes explicitly lambda and statically known function arguments of auto-derived `fold`, `foldLeft`, `unfold` and `unfoldN` (Rule 7.4.b.2), propagates known code and captures through aliases, forwarded parameters, recursive loops, concrete clones and non-escaping wrapper lambdas (nested capture propagation is finite, bounded by `Steps.maxCaptureDepth` and repeated codes), and fuses an `unfold` consumed by exactly one `fold` into a loop with no intermediate structure (Rule 7.4.b.1). `toNat(n).fold(...)` compiles to a counted loop. Runs after match desugaring, because desugaring produces more `fold` calls, and before Perceus, so the fused structure never gets reference counts. **In part:** fusion is built as a pass over lowered Core before every analysis (`backend/Fusion.scala`, `docs/baselines/runtime-2026-11-23-fusion.md`), at a site, through a builder and through a consumer that folds its parameter, monomorphic or a generic one's clone, which such a site makes mandatory (item 39); a closure built in view is inlined into the fused loop, and into the recursive function of a tree's `unfold` that is not fused; known callbacks are specialised in `backend/Steps.scala` into copies taking captures explicitly and calling `code@explicit` (or an inlined named function), with no closure allocation or indirect callback call at a non-escaping site in every mode (item 37); a named top-level function is lowered as a closure and its wrapper is inlined at known sites. The shapes fused: a derived `unfold`, or a call of a monomorphic, non-recursive function whose body is `let`s without effects and then one such `unfold`, or a chain of calls of builders and transformers ending in one (a builder); then derived `map`s, and transformers: functions whose body is such `let`s then a derived `map` of their parameter over such a producer, or a chain of calls of transformers, inlined first; its result used once in the same function; consumed by a derived `fold`, or the left fold of a list (possibly through derived `map`s of a list), in that function or in a monomorphic, non-recursive function it is passed to, which consumes the parameter so, after `let`s without effects, and uses it nowhere else; step and `map` functions are lambdas with an empty effect row, or function values whose type has none; the internal may-panic analysis refuses a site whose producer or transformations may reach a language panic, except where relevant proved/assumed facts in the facts lane discharge it (item 39). At a fused site a lambda built in the same function (or in the inlined function) as step, `map` function or fold function is inlined into the loop, and a layer the step returns as a constructor is never a cell; another function value (a parameter, a nested `fn`) is called through its closure, and a step's layer is then a cell. At an unfused `unfold`, `fold` or derived higher-order call, a known callback bypasses its closure via a copy and explicit helper, including when captured by a non-escaping wrapper lambda and transitively through known closures it captures; an unknown callback, an escaping closure or one loaded from data is a closure call; nested propagation stops at a repeated code or `Steps.maxCaptureDepth` levels; optional general copies are bounded by `--max-step-inline-size` and `--no-step-copies`. Not built: a generic builder, consumer or transformer called in a baseline version at its own type parameters (item 39; the memory report lists it); a right fold of linear data whose recursive variant holds more than `Self`; a fold of data that mentions itself other than as `Self`; `map`s before a derived `fold`; a nested `fn` as step or `map` function; `para`; the technical conditions of condition 5 of the fusion report, which no benchmark or test program meets |
| **Perceus inserter** (`perceus/PerceusInserter.scala`) | Insert `dup`/`drop` operations guided by demand × lifetime class (`spec/memory_management.md` §3.2). 0-quantity bindings: erased. `read` borrows; exclusively owned values are reused without a test; Perceus RC only when `Heap` or `Region`; other classes are freed by their region. **Built** as `backend/Demands.scala`, `backend/Versions.scala`, `backend/Consume.scala` and `backend/Rc.scala`: a `read` parameter is borrowed where a caller keeps the argument, a loop borrows a parameter it passes back borrowed, and a field read from a borrowed value is borrowed too (`0c2815a`); a frame cell gets no count operation. Where every call is the argument's last use, the parameter stays owned and the callee frees as it reads (borrowing there cost 18% on `bintrees`); a parameter with an `exclusive` part stays owned; a closure's code and a table entry keep the fixed conventions (Rules PR5.5, CM4.6), except the direct copies of Phase 4.2 item 37. The runtime: `fixed ship` links it as bitcode before optimisation, and every function but `main` has internal linkage (`9b6c7d6`); `ship --stats` compiles in the counters and keeps every function external; freed cells of up to 16 words go to a free list per size, larger ones back to `free`; `fx_drop` is a fast path, and `free_cell`, out of line, walks the children with a work list through the count field, in constant native stack (`compiler/src/test/fixed/modes/deep_drops.fixed`, `docs/baselines/runtime-2026-11-23-debts.md` §2). Free lists, the runtime inlined into the program and the counters out of a plain build (`32b1a32`) take 58% to 72% of the instructions and 27% to 69% of the cycles off the builds with counters before them, in both build modes (`docs/baselines/runtime-2026-11-23-runtime.md`) |
| **Region lowering** (`backend/Regions.scala`) | Chunked data stacks, scope marks and resets, drop lists, counted regions, destinations, class witnesses and evacuations per `spec/memory_management.md` §6–§7. **In part:** the data stack (chunks not aligned to their size, mark and reset, a checked mode that poisons) and `Frame(f)` for a function activation, with the hidden destination parameter of direct calls (Rule MM7.1, "As built"; `docs/plans/result-areas.md`, parts 1 and 2), a function's own cells on the scratch stack its destination does not use, and frame cells without the count word where only code compiled for them reaches them (`#bare` clones, `cbbdebb`), are built in `backend/Frames.scala` and the runtime; drop lists, counted regions, evacuation and class witnesses are not (decided and not built: P6, "Frame allocation: design points (2026-11-23)", F2 and F4; F3, frame cells reused in place, is built where the callee does not return them, `spec/memory_management.md` Rule PR6.3.b; F6, holes, is built, §7.1, on a frame and in the destination too). Chunks start at 4 KiB and double; growable stacks (§6.2) are not built. A cell goes on a frame only if every use is a field read, a `match`, a field of another cell in the same area, an argument of a direct call whose parameter does not keep it, or is only rebuilt in place there (F3), or is to the callee a cell of the area the call gives, or, for a cell in the destination, the result; every other cell, `Region` ones included, is `Heap`. A frame cell points only to cells of the same area and scope or to static cells, so a reset owes no `drop` and there is no drop list. Before any of this, a cell whose every use is a field read or a `match` is not built at all, on the heap or on a frame, once the readers it is passed to or returned from are inlined (`backend/ScalarReplace.scala`, `spec/memory_management.md` Rule MM3.4; `records` and `temps` lose their cells: `docs/baselines/runtime-2026-11-25-scalar.md`) |
| **Evidence passer** (`effects/EvidencePasser.scala`) | Compile effects to evidence vector lookups |
| **LLVM IR emitter** (`backend/EmitLLVM.scala`) | Emit textual LLVM IR (.ll). Prototype strategy: shell out to `llc` / `clang` for native code generation. |

### LLVM IR representation mapping

| Fixed concept | LLVM IR representation |
|---|---|
| Value of at most 64 bits (`bool`, `char`, `()`, integers up to 64 bits, `f32`, `f64`) | Immediate in a 64-bit slot (`spec/compilation_model.md` Rule CM3.3) |
| Data type instance that holds no reference and fits in 64 bits (`Order`, `Pair of (u8, u16)`) | Immediate in the slot: tag in the low byte, fields packed in declaration order, no cell (`spec/compilation_model.md` Rule CM3.5). Built (`8e8bcd6`, `6c3f118`) for every data type whose fields do not take their layout from a type argument, and, in a program that reaches no baseline version, for instances at known arguments (`da514af`); `--explain-memory` lists each type's layout |
| Data cell (sum, product or recursive: `Optional`, `Color`, `Expr`, `Config`, a list cell) | `ptr` to a cell: a header (count, tag, reference map: a bit per payload slot that holds a counted reference) followed by 8-byte payload slots, one per field in declaration order (`spec/compilation_model.md` Rule CM3.3, `spec/memory_management.md` Rule PR3.1). As built, the header is 16 bytes, `{i64 rc, u16 tag, u16 words, u32 refs}` (`words`: the block size the free lists need, `accc4fc`) and the tag is the variant's index within its type, which the `switch` reads with no base to subtract (an immediate's tag is its low byte; a single-variant immediate has none); a frame cell that only code compiled for it reaches has no count word, its descriptor first (`cbbdebb`). The spec makes the tag unique in the link unit, indexing a type table (Rule CM8.8). The layout is the same in the baseline version and in every clone (Rule CM3.4) |
| Capability satisfied by contiguous array (e.g., `RandomAccess + Sized`) | `{ i64 len, i64 cap, ptr data }` |
| Closure | `{ ptr code, ptr env }` (opaque pointers, LLVM 15+) |
| Block lambda | Same as closure (syntactic difference only) |
| Effect operation | Evidence vector load (`getelementptr` + `load`) + `call ptr` indirect call |
| `resume` | Direct `call` (single-shot) |
| Refcount | `{ i64 rc, ... }` header on `Heap` values only; non-atomic ops (`spec/memory_management.md` §17.2). As built, a `Static` cell and a frame cell that keeps its count word hold the immortal sentinel `-1` |

### Milestone

All example programs compile to LLVM IR (`.ll`), `llc` / `clang` produce a native binary, and the binaries run correctly. The emitted IR for a fused `unfold`-then-`fold` contains no allocation for the intermediate structure, and the IR for a `fold` with a lambda argument contains no indirect call per step.

---

## Phase 5: Standard Library

Written in Fixed itself. The standard library defines the core capabilities that the compiler uses for representation selection.

First sub-phase: **5.1, numeric arrays, binary input and float maths** (`docs/plans/phase-5.1-numeric-arrays.md`): `RandomAccess` and `Updating` with a packed built-in array, `OutOfBounds`, numeric conversions, `sin`/`cos`/`exp`/`log`/`floor`, `Bytes` and `Console.readBytes`, and an imaging benchmark suite.

### Deliverables

| File | Contents |
|---|---|
| `stdlib/core.fixed` | `Optional`, `Result`, `Pair`, `Ordering`, `Boolean`, `Empty` |
| `stdlib/capabilities.fixed` | `Eq`, `Ord`, `Show`, `Clone`, `Default`, `Hash`, `Numeric`, `String` |
| `stdlib/collections.fixed` | `Sequencing`, `Functor`, `Folding`, `Filtering`, `Sized`, `RandomAccess`, `Map`, `Set` |
| `stdlib/io.fixed` | `Console`, `FileSystem`, `Clock`, `Random` effects + `Fail` |

### Notes

- Primitives (`i8`..`i64`, `u8`..`u64`, `f32`, `f64`, `bool`, `char`, `()`) are compiler-provided and satisfy relevant capabilities
- The compiler has built-in knowledge of stdlib capabilities for representation selection (e.g., `RandomAccess` implies contiguous storage is preferred)
- `String` is a capability, not a concrete type — the compiler chooses the backing representation

---

## Phase 6: PGO + Optimization

Profile-guided optimization for representation selection and specialisation. Supply-side measurement runs in `fixed bench` (controlled power-of-two size sweeps recording `steps`, `constructs`, `releases`, cycles, cache and branch misses per capability method, satisfaction, size class and target, plus machine facts); demand-side measurement runs in instrumented production binaries (and optionally `fixed bench` / `fixed test`) into a **profile file** per target (`spec/compilation_model.md` Rule CM8.6, `spec/properties.md` Rule P7.9, P8). A production profile, where one exists, takes priority on the demand side. Measurements feed only decisions among alternatives that are all correct: selection at link, clone weights and the hot-function multiplier of the budget. They never enter a decision that would be wrong if a claim were false (`spec/properties.md` Rule P7.8).

### Deliverables

| Component | Description |
|---|---|
| **Supply-side benchmark runner (`fixed bench`)** | Controlled size-sweep benchmarks recording per-method costs and machine facts into the profile file, plus `W120` growth warnings |
| **Instrumented mode** | Compiler flag that inserts profiling counters into generated LLVM IR (or delegates to LLVM's built-in PGO instrumentation pass), for a production profile |
| **Profile reader** | Reads the profile file and feeds it to the application link and the specialiser |
| **Representation optimizer** | Selection at link scores candidates by usage × cost, both measured where data exists (`spec/compilation_model.md` Rule CM8.4). A representation change driven by a profile goes through selection, never through code cloning; a clone may only lay out its private values in its own way (Rule CM3.4) |
| **Profile-weighted specialiser** | Measured request counts replace the static weight in the clone score, and the clone budget is multiplied for functions the profile shows to be hot (`spec/compilation_model.md` Rules CM5.3, CM5.4) |
| **Hot-path specializer** | Inline frequently-called closures, eliminate dynamic dispatch on hot paths. Covers only what Phase 4's guaranteed fold specialization does not: closures passed to user-defined higher-order functions and calls whose target is known only from a profile |

### PGO-driven decisions

- Sequential-only fold access → contiguous array (even if capabilities didn't require it)
- Dynamic dispatch → a clone for the known type, within the budget (when callee is statically known in practice)
- Class witness → guarded direct code or specialization (when one lifetime class dominates a call site, `spec/memory_management.md` §7.4)
- Hot-code evacuation (warning W110) judged by profile instead of the static fold-step heuristic
- Closure allocation → inlined (when closure is called exactly once)
- Linked list → contiguous array (when profiling shows random access patterns despite only `Sequencing` being required)

---

## Lean proofs (`formal/`)

Integrated 2026-11-25 from another session (owner's decision: the proofs join the project;
`docs/decisions/P6-resolution-round-2026-11-20.md`, "Lean proofs"). A standalone Lean project,
no external library; the toolchain is pinned in `formal/lean-toolchain`.

- **Proved, about the Lean models only** (`formal/README.md`, "What is proved"): soundness and
  consistency of a small simply typed core and its checker; the quantity semiring and join of
  `spec/quantities.md` §3; frame lifetimes and reset (Rule MM4.1); ownership tickets, drop lists
  and scoped borrows (Rule MM4.2); recursive drops over exact counts; a resource-aware run of the
  core with capture scaling (Rule Q5.7) and erasure of pure arguments (Rule Q6.1.3).
- **Types indexed by sizes (2026-12-23)**, `formal/Fixed/Indexed.lean`: §3 to §5 of
  `docs/decisions/P10-indexed-types.md`, proved before anything of them is built. The core and the
  resource-aware run have sequences, reads without a bounds check and tests of two sizes. An
  accepted program never reads out of bounds, given a prover that never proves what is false.
- **The runtime heap (2026-12-22)**, `formal/Fixed/Memory/Runtime/`: `fixed_rt.c` function by
  function, with holes, reuse in place, moved fields, static and frame cells, drops on the way out
  of an abort, `Aborts.total` and the failures of cleanup. `formal/conformance/run.sh` repeats its
  runs on `fixed_rt.c` and on `fixed_rt_gpu.cpp` compiled for the host; both agree with it. A change
  to a heap function of either runtime changes the model too. It also has frame cells with holes
  (`spec/memory_management.md` Rule MM7.1, "Frames"), which both runtimes fill rightly;
  `Frames.scala` places them since 2026-12-23, and `Counting/Check.lean` accepts them.
- **Lanes (2026-12-25)**, modelled before they were built (`docs/plans/parallel-lanes.md`):
  `Fixed/Parallel.lean` (any order of the elements ends as the sequential loop, the lowest abort
  included), `Memory/Runtime/Local.lean` and `Lanes.lean` (lanes that only borrow keep every count
  exact in any interleaving, and none touches what another writes) and `Fixed/Concurrent.lean` (a
  program without `race` has one result).
- **Flat values (2026-12-27)**, modelled before they were built, and the default since the same day (`docs/plans/flat-values.md`):
  `Fixed/Layout.lean` (every type has a size of one to eight words, the same in generic and known
  code; it follows the type's sum of products as its cardinality does, and a sum's tag goes into
  patterns that the count leaves unused), `Memory/Runtime/Flat.lean` (counts of values of several words, and the cells they are in) and
  `Address.lean` (a call that passes the address of such a value is the call that passes the value). The replay compares
  the sizes with both runtimes.
- **Borrowing in a sequential walk (2026-12-29)**, modelled before it was built (`spec/memory_management.md` Rule
  PR8.2.c): `Memory/Runtime/Borrow.lean`. A function that only reads a tree may borrow it although an operation that may abort stands
  between its calls of itself: same end, no freed read, same heap after the caller's drop. Where the tree lies decides the
  cost, not the safety. The calls stay in order. `Frames` does not read what `Consume` lends, so there is no cycle:
  `Lending` places the cells, then adds the parameters that get a frame cell at every call (`Consume.onFrames`), then `Rc`
  counts. Measured: `docs/baselines/frame-lent-2026-12-29.md`. Since 2026-12-30 a function whose checked calls are sides of a fork borrows
  its tree anyway (`Forks.standing`), so the rule now pays where the second call needs the result of the first. `Memory/Runtime/Framed.lean` proves the choice of these
  parameters right (`framed_lands`) and the largest possible (`framed_most`), given the origins of each argument.
  `Memory/Runtime/Spare.lean` proves demand inference right (`hits_need`), so that such a parameter is only read
  (`spare_reads`), and the search for texts that grow (`growing_iff`). The compiler copies functions after the inference:
  `CountedCore` infers the demands again from the code built and fails where a copy does more (`CopyNeeds.scala`). Over
  5,800 builds of the corpora and the backend suites' programs, no parameter does. Where the values lie is tested as the
  programs run: a test build calls `fx_framed` for each parameter of `Frames.framed`, on entry and at each round of a loop,
  and stops on a cell of the heap or of a frame already reset.
- **Not true of the compiler as built, or not modelled**: the resource-aware run of the core still
  uses the older heap (counts on every cell, children complete before parents, a cell for every
  closure); values never built are in no model, and of immediates and witnesses only the sizes are, and the heap machine runs no value of several words. Each gap with its rule:
  `formal/Memory.md`, "What the models do not cover in the compiler as built".
- **How it is checked.** `cd formal && lake build`: proofs, examples, and `Fixed/Audit.lean`,
  which pins the axioms of the main results and fails on an admitted proof or a new axiom. CI job
  `lean` (`.github/workflows/ci.yml`) runs the same build, then the replay.
- **Deferred.** The Scala export of compiler terms (`FormalExport.scala`, `FormalExportSuite`)
  waits for the quantity work B1, whose signature-level quantity it will read; no test-only
  accessor returns. Until then the fixtures of `formal/Fixed/Integration/CompilerExport.lean` are
  checked only inside Lean. No proof connects the models to lowering or the LLVM.
- **The counts `Rc.scala` places (2026-12-22)**, `formal/Fixed/Counting/`: a checker in Lean reads
  the counted Core the code generator is given (`CountedCore.scala`, four build modes) and follows
  each reference from where it is made to where it is given up (`formal/README.md`, "Counted code").
  Over the corpora `modes`, `examples`, `bench` and every program the backend suites compile, 3,500
  builds with 74,621 functions, it reports nothing. Of 33 faults put into `Rc.scala` one at a time
  it reported 25. Two only add a drop of a null (`caught`), which does nothing. The other six
  changed the code of no program then; `RcSuite` now covers each case. Programs reach
  two of them: the stop at a branch in `endsFirst`, and the cell in `lentFields` that a `Reuse`
  names, through the accessor of an open instance. No pass makes Core that needs the other four.
  Two are gone, the exception and the `dup` in `Walk` for a cell live after the branch that reuses
  it, which did not cover a branch that never reads the cell: `Rc` now stops on every `Reuse` of a
  cell that does not end before it. The last two stay, tested on Core built by hand: a `Hole` as a
  read, and `fx_reuse_excl` only where every `Reuse` is unconditional. CI job `counted` runs the
  check on each push.
- **Reuse of a cell still in use (2026-12-23)**, `spec/memory_management.md` Rule MM11.5.a:
  generated programs, larger than those of the corpora, showed these faults. The compiler stopped
  with "reuses the cell of …, which does not end before it" where a call had read the cell and its
  callee owned the parameter, or a branch had read it and only a call that ignores it came after.
  And `fx_reuse_excl` took cells with a second reference, so a program could print wrong results:
  `Rc` ended a cell at its last use, while the value it was read out of lived on, and
  `Demands.reuse` let a constructor reuse a cell held by one of its own fields, or one cell under
  two names. `Demands.right` lost the demand on a part read from a slot of an instance with type
  parameters, so a caller did not see that a generic function's result was a part of its argument.
  With `--no-scalar`, a `fip fn` could reuse a value that a cell still held, as the `fip` check
  reads the default mode's analysis, where that cell is removed: code built so now tests
  counts there too. A shared part was recorded under the name of its cell's type and read under
  another name, or none, so it counted as exclusive: in the layer an `unfold`'s step returns, in a
  field whose type depends on the variant, and at a type with a wider effect row. `Versions` now
  takes an unknown name for any part at that slot, and names leave effect rows out.
  The result of a function of another package counted as the caller's alone, though it may be a part
  of an argument; it is now shared, as a closure's result is (`EffectInstanceLinkSuite`).
  `ReuseEndSuite` has a small program for each of the others. The checker in Lean did
  not report them: it takes the claim that a cell is exclusively owned from the compiler
  (`formal/README.md`), and only a build with `FX_CHECK_EXCL` tests it.
- **Aborts and packages (2026-12-23)**: two older faults that generated programs showed. A program
  whose constructor would reuse the unused result of a call that aborted ended in a segmentation
  fault: `Rc` took the token before the test for the abort, from the zero that an aborted call
  returns (Rule MM11.5.a). And a call of another package's `pub fn` leaked an argument that function
  only reads, or passed its arguments in the wrong places where it ignores one: the exported symbol
  was the package's own version, which borrows the first and does not take the second. Such a
  function now has the adapter of `spec/compilation_model.md` Rule CM6.3 as its floor entry
  (`Exports.floor`). Tests: `ReuseEndSuite`, `EffectInstanceLinkSuite`.
- **The checker, tested (2026-12-22)**, `formal/CountingRuns.lean`: random programs run on the
  heap model (`Counting/Run.lean`), and the checker may accept none that a run stops; CI job `lean`
  runs it. It found five faults in the checker, all about holes: a hole left open in one branch, or
  in a cell a branch returns; the open slot read, or its cell given to other code; a cell filled
  into itself; a field of a frame cell or of a shared cell made a hole; and a hole left open by a
  call that aborted, whose handler goes on to use the cell. `Counting/Examples.lean` has each. The
  repaired checker still reports nothing on the 3,500 builds, so the compiler makes no such code. In
  75,000 right programs and 450,000 suspect ones, of five seeds, it then rejected no right one and
  accepted none that a run stops. Of 34 ways to weaken the checker, a rule or an assumption each,
  the test notices 32, two of them only in 25,000 programs. The other two are about code between a
  call and the test for its abort; each has an example that fails without its rule.
- **Frames with holes, and destinations, in that checker (2026-12-22)**: it accepts a frame cell
  with a hole and follows a hidden destination, before the compiler built either;
  `formal/README.md`, "Frames and destinations", has the rules, `docs/plans/result-areas.md`,
  "Results", the counts. This work found faults that were in the checker before it, each but the
  last now with an example: branches that leave the same hole open in different cells; a cell with a
  hole put into one made in a branch; a value borrowed from what only one branch keeps alive; a cell
  read after a call that may have aborted before it filled the hole, without a test; a field read
  before it was made a hole; and a result given before the assumptions had settled.
- **Next candidate, not decided.** Prove that checker: code it accepts makes only calls the model
  calls legal (`formal/README.md`, next obligation 4).

## Open Design Questions

1. **`Part` resolution in multi-param capabilities**: `Sized of (Part, Size is Numeric)` — is `Part` always the first parameter? Can it be renamed? How does it interact with `extends`?

2. ~~**Coherence with capability-only types**~~: **Resolved by P6 D12.** No coherence: a package may declare a satisfaction for a type and capability it does not own, several may coexist, and `using` chooses (`spec/type_system.md` Rule 8.4).

3. **Mutual recursion**: Two capabilities referencing each other's `Self`. The compiler must detect cycles and co-allocate.

4. **Error messages**: Must speak in capability terms, never expose generated struct names. "Expected `is Folding of i64`, found `is Folding of String`."

5. **FFI boundary**: C interop requires concrete types. `extern` blocks declare C functions with concrete primitive types; the compiler generates wrapper functions.

6. **Effect handler composition syntax**: Nested `handle` blocks work but are verbose. Consider a cleaner composition syntax.

7. **`Self of B` vs `F for <_>`**: The new `Self of B` syntax is more intuitive for single-param HKTs. Does `F for <_>` survive for cases where you need to abstract over the container itself (e.g., `fn sequence<M is Monad for <_>>`)?

8. ~~Block lambda vs closure syntax~~: **Resolved in v0.3.** Block lambdas (`{ x -> body }`) removed. Single-line: `(x) -> expr`. Multi-line: `(x) ->` followed by an indented body.

9. **Data auto-deriving capabilities**: Which capabilities does a `data` type automatically satisfy? Multi-variant → `Folding`? With accessors → `Functor`? Recursive → auto-heap-allocation? Right-bias determines which parameter `Functor` maps over. Need clear rules for the full derivation matrix.

10. **GADT type equality constraints**: `data Expr of (A) { Lit(value: A), Add(left: Expr of i64, right: Expr of i64) }` — do we support type-level constraints per variant (true GADT power)? Or is `of` on data purely parametric?

11. **Type alias `of` interaction**: `is ArrayLike of (A is Ordered)` — how does `of` distribute across the expanded capabilities? Does it apply to all of them, or only those that accept `of`?

12. ~~**Codata**~~ **Resolved and built (2026-12-31):** `codata`, a type given by its observations, whose values `unfold` makes and whose known pipelines fuse (`spec/type_system.md` §7.7, [P14](../decisions/P14-codata.md)). The library is `std.stream` (`spec/stdlib.md` §4.19). Open: fusion across packages. Background: [Rethinking Data and Codata through Matrix Transposition](https://hackernoon.com/rethinking-data-and-codata-through-matrix-transposition).

---

## Verification Plan

1. Parse all 11 example programs → AST
2. Type-check all 11 example programs (capability classification, representation selection, effect tracking)
3. Verify QTT quantity inference: 0-quantity bindings in type/prop/inferred-phantom positions only, check single-shot use, verify linear tail resumption per invocation and check `fip` demands separately
4. Verify pattern match exhaustiveness on sum capabilities
5. Verify effect tracking catches unhandled effects
6. Verify capability-set narrowing selects correct representations
7. Compile to LLVM IR → `llc` / `clang` produce native binary → run binaries → verify output
8. Verify erasure: 0-quantity bindings produce no runtime code in generated LLVM IR
9. Verify ownership: exclusively owned values have no dup/drop and are reused without a run-time test in generated LLVM IR
10. Benchmark against equivalent Koka programs
11. Test PGO: verify representation changes improve performance on profiled workloads
