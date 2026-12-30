# Feature matrix

See the [matrix file format](../compiler/src/test/fixed/matrix/README.md) to read or extend the executable cases.

**Measured 2026-12-26 at `cb8914d8`.** How the features of Fixed act on each other: the prover, parallel lanes, generics,
the memory model, effects, packages and targets, and the ideas taken from other languages.

There are far more than three axes, so this is a set of cuts. Each cut fixes most axes and shows three of them: rows,
columns, and slices or the marks in a cell.

**How a cell was filled.** About 630 small programs, one or more a cell, made from templates. A program was type checked, and
where the cell is about running it was built by default and with `--no-specialise`, and each build was run with one lane and with
eight. Results and exit codes had to agree; the one program where they do not is gap 1. Verdicts about lanes and tests come from
`--explain-memory` and `--explain-effects`, counts from `--stats`. A cell is one shape of program, so "yes" means that this
shape works, not that all do.

**The cells are tests.** The programs of cuts 1 to 8 and 10 to 12 and their verdicts are in `compiler/src/test/fixed/matrix`, one file a cut
(its README has the format), and a cell that changes, for better or worse, fails its test. A verdict that is a gap has the gap's
number, and a test keeps those numbers equal to the list below. `WasmSuite` and `GpuSuite` run the programs of cuts 1, 4, 6 and 11
that build once more and compare them with the host's run; the GPU tests run only where `FIXED_GPU_TESTS=1` asks for them, so not in CI.

**Status after 2026-12-29.** The front end accepts `linear`, `affine` and `multishot` resumption modifiers on effects and operations
(uniform `affine effect`/`multishot effect`/`linear effect` and mixed plain effects, with `E083` consistency checks), QTT and ownership
enforce `multishot` `resume` at ω and the multi-shot resource ownership barrier (Rule Q7.6.d), package interfaces export the modifier,
per-operation contracts and `nonMultishotRowVars`. Both runtimes share persistent linked-list handler evidence cells (`fx_header`, 6
slots: `effect`, `op`, `clause`, `next`, `rest`, `seq`) with O(1) counted snapshots, yield-bubbling continuation cells and a local LIFO
`fx_kframe` area, modeled in `formal/Fixed/Continuation.lean` and `formal/Fixed/Memory/Runtime/Continuation.lean` (15 audited Lean 4
theorems). General yielding, capturing and multi-shot clauses are implemented in the backend, including lowering through yield-bubbling
frames, direct scalar operation dispatch (`fx_yield_start_op`/`fx_yield_start`), per-site monomorphic `fx.resume.<site>` dispatchers
(and link-tagged closures in package mode), host/WASI/GPU runtime parity, cross-package linking, and lane-local capturing handlers in
`tabulate` and `par` (`compiler/src/test/fixed/matrix/contracts.matrix` rows 287–299 report `yes`). This matrix was not re-measured, so
its other cells report the 2026-12-26 compiler.

| Mark | Meaning |
|---|---|
| yes | works, or the check or the count is gone |
| test | works through a test at run time |
| seq | correct, but runs in order |
| `E…`, `B…`, `T…` | refused, with this code |
| **gap** | should work by the rules, and does not |
| · | the cell has no meaning, or was not measured |

## The axes

| Axis | Levels |
|---|---|
| Obligation | overflow, division, a read in range, a refined argument, an invariant, the end of a recursion |
| Source of a fact | a condition, a refinement, an invariant, a result, a prop, a law |
| Position of the code | same place, a lambda, a lane, a helper, a member, a generic function, another package |
| Form of parallelism | `tabulate`, a function's own calls, a derived `fold`, `par` |
| Work in a lane | reads, keeps or makes heap values; closures; members; effects |
| Generics | known type, clone, shared version with witnesses, table of members |
| Memory | immediate, frame, heap, reuse in place, borrowed, packed array |
| Effect | none, arithmetic, abortive, handled inside, resuming, `Console`, `Diverge`, cleanup |
| Contract | `par`, `fip`, a refinement, `linear`/`affine`/`multishot`, `consume` |
| Build | default, `--no-specialise`, a package, WebAssembly, GPU |
| Trust | proved, assumed, open |
| Lanes at run time | one, many |
| Who wrote the code | the program, a derived member, a default body, a generator of refinements (`fn -> cap`), an `of` value, the compiler |

## Cut 1: form of parallelism × work in a lane × generics

A cell gives *known type or clone* / *shared version of generic code*, where they differ.

| Work of one step | `tabulate` | own calls, step after them | derived `fold` | `par` |
|---|---|---|---|---|
| computes an immediate | yes / seq | yes / test | yes | yes |
| reads a shared string | yes / seq | yes | yes / seq | yes |
| keeps a shared string | seq | seq | yes, if only read there | yes |
| makes a string and returns it | yes / seq | yes | yes | yes |
| calls a closure it was given | yes | yes | yes | yes |
| calls a member of a capability | yes / seq | yes | yes / seq | yes |
| may abort, arithmetic or `Fail` | yes | yes | yes | yes |
| aborts and handles it inside | yes | yes | yes | yes |
| `Diverge` | seq | seq | seq | `E113` |
| `Console` | seq | seq | seq | `E113` |

- The abortive rows are the strongest part: every form keeps the first failure in order, and it is the same with one lane and eight.
- `parMap` and `parFoldMap` (`spec/stdlib.md` §4.18) have the column of `par`, but for "keeps a shared string": one reference for each
  element is more than the parent can make before the fork, so that is `E113` (gap 17).
- "Keeps a shared string" is the one row where the memory model alone keeps calls in order (Rule MM17.3). A lane of a `par` may pass the
  string on: the parent makes the reference before the fork (Rule MM17.1.a, 2026-12-27).
- Since 2026-12-29 an array holds strings and records, so a `tabulate` can return them; it was `B005`.
- The shared version loses lanes for two reasons: a `tabulate` does not test the witness, and no form looks through a table. A `par` does not
  lose them: the clones it needs are built in every build mode (`spec/compilation_model.md` Rule CM5.5 item 5, 2026-12-29). Until then
  `--no-specialise` and a spent budget ran it in order with no word.
- **Position of the step.** A call of another function *between* the two calls forks since 2026-12-29: it is a side of its own, or,
  where the second call needs its result, a step of that side (`spec/quantities.md` Rule Q5.13.a). Since 2026-12-30 an `if` or a
  `match` between them forks too, where it only computes or fails. One that calls a function or builds a value does not yet, and the
  report says so, and where (gap 5):

```
Tree.Node(run(i - 1), if i > k: 1 else: 2, run(i - 1))        // forks
Tree.Node(run(i - 1), if i > k: far(i) else: 2, run(i - 1))   // runs in order
```

- **What is done with two results** does not matter: built into a value, bound first, added or multiplied, the calls fork. Since 2026-12-30
  that holds for checked `+` and `*` too, also where a check stands between the calls, as in `sum(l) + v + sum(r)`. Two
  calls on the parts of a tree that the function takes apart do not (gap 17). A loop that sums over a range or an
  array is cut into runs, but not where the sum is a signed checked one (gap 18).
- **An `unfold` whose step looks at a part it built** runs in order, and the report does not say so (gap 35).
- **What the prover used does matter, and the fork asks for it.** `y` needs no value of `x` here, but its index is in range only because
  `x` returned, so the two calls run in order:

```
let x = run(k - 1, i, a, j)      // -> u64 is knows(i, a): where it returns, i < a.size()
let p = Known.Known(i, x, a)     // its invariant is i < a.size(), proved by x
let y = run(k - 1, i, p.a, p.i)  // the box is never built, so this is run(k - 1, i, a, i)
```

  They ran in lanes until 2026-12-26, and with an `i` out of range `y` read at `a[i]` with no test before `x` failed: `SIGSEGV`. The pass that
  leaves out the box now marks a call that loses such a read (`backend/Relied.scala`, `modes/forks_known`). The same held for a `match` on
  the box and for a small function put in place of its call. A pair, or data without an invariant, still costs no lanes.
  An argument that the callee uses only as a proof was another way until 2026-12-29: it is erased, and now leaves the same mark.

## Cut 2: obligation × position of the code × source of the fact

**First face: the fact is a condition, `if i < n: …`.** The columns are what it has to prove.

| Position of the operation | `i + 1` | `i - 1` | `n / i` | `a.at(i)` | `a.set(i, v)` | invariant | read by a prop |
|---|---|---|---|---|---|---|---|
| same place, after a `let`, `match` on the condition | yes | yes | yes | yes | yes | yes | yes |
| in the step of a `fold`, in a `tabulate` | yes | yes | yes | yes | yes | yes | yes |
| in a lane of a `par` | yes | yes | yes | yes | yes | yes | yes |
| in a lambda that is passed on | yes | yes | yes | yes | yes | yes | yes |
| in a `handle`, in a member's body | yes | yes | yes | yes | yes | yes | yes |
| in a function at the top level that is called | yes | yes | yes | test | `E107` | `E111` | test |
| in a nested function | **gap** | **gap** | **gap** | yes | **gap** | **gap** | **gap** |
| in a lambda bound by `let`, on its parameter | **gap** | **gap** | **gap** | test | **gap** | **gap** | **gap** |
| after `let _ = if i < n: 0 else: Fail.fail(1)` | **gap** | **gap** | **gap** | test | **gap** | **gap** | **gap** |
| in generic code, `i: N is Integral` | **gap** | **gap** | **gap** | **gap** | **gap** | **gap** | **gap** |

**Second face: the operation is in the same place.** The rows are where the fact comes from. All 49 cells are "yes", but one:
the read by a prop, where the fact is a refined result, is `E107`, as its refinement holds a remainder, `a.size() % 8 == 0`, and
a remainder in a refinement is not matched with the same one in a condition (gap 21; a quotient is). The sources are a condition,
the `else` of its opposite, a refined parameter, a refined result, an invariant read through a field, one read through a
pattern, and the refined parameter of a lambda.

- So *where a fact comes from* hardly matters, and *where the code is* does. Three positions lose everything, and generic code
  loses the most.
- "test" for a function that is called: its own body keeps the test, and the version that a proved call runs has none
  (`spec/stdlib.md` Rule S4.16.g).

## Cut 3: prover × generics × distance

| Fact and use | Known type | Generic, itself | Generic, called at `u32` |
|---|---|---|---|
| condition and operation in one body | yes | **gap** | **gap** |
| condition at the call, operation in the callee | yes | · | **gap** |
| division by a constant argument | yes | · | **gap** |
| refined argument | yes | yes | yes |
| refined result, then `+ 1` | yes | **gap**: `E107`, the condition in its body proves no refinement (2026-12-29; it was accepted unproved) | **gap** |
| a count up to a bound ends | yes | **gap** (`T027`) | · |
| law of the program's own capability, `area() < 100` | yes, by the member's body | yes, where every satisfaction upholds it | · |
| callback that captures a fact, row `E` | yes | yes | yes |
| callback over a literal, `once(5, (k) -> if k == 0: 0 else: k - 1)`, where a `u64` is expected | · | · | yes |
| the same, its result bound by `let` | · | · | **gap** 20; yes with `k: u64` |

- A generic function's own body may be right to keep `Overflow`: `N` has no largest value there. The third column is
  another matter, since at `u32` everything is known. The table of entries (`spec/effects.md` Rule E3.6.e.4) is not read at the
  type of the call.
- A `prop` of a capability is used to prove other props, and by no goal of the code, also where it is `assume`d. A prop at the top
  level is used.
- Elements of a `List` that the function builds carry facts; elements of an array that it fills do not.

## Cut 4: memory operation × effect of the callback × build

1000 elements; a tree of 511 nodes. The callback is pure, may overflow, may `Fail`, handles a failure inside, performs `Console`, has
`Diverge`, or is a closure chosen at run time; the function is generic or not.

| Operation | Default build | `--no-specialise` |
|---|---|---|
| rebuild a list | 1000 of 1000 cells reused, no test | reused after a test; 1000 more heap cells |
| rebuild a tree | 511 of 511, no test | 511 of 511 after a test |
| fold a list made by a call | its spine is in the frame | 1000 more heap cells |
| `a.set` in a recursion | in place, no copy, no test; the list it walks is in the frame | in place; 2000 more heap cells |
| `dup`s | 0 | 0 |

**The effect of the callback changes no number in any row, and neither does being generic.** Effects and memory are
independent, as designed. What the memory model depends on is the build: without clones, frames are lost. (One of the 56
programs, the pure generic `a.set`, did not type check as written.)

## Cut 5: termination × parallelism × data

| How the recursion goes | Accepted | In a lane |
|---|---|---|
| on parts, or by a measure | yes | yes |
| `with Diverge` | yes | seq, or `E113` |
| through a list of closures, or a member | `T027` | · |
| through the children of a node, `List of R`, in a `fold` | yes | yes |
| filling an array, `f(a.set(i, v), i + 1)` | `T027` | · |
| an `unfold` of a record that a `match` takes apart | yes | yes |
| the same, the record read by its fields | `E080` (gap 36) | · |
| through data that holds a function of itself | yes, with no `Diverge` | **gap**: may hang |

The last row is OQ-T5, accepted by the owner until it becomes a problem. With lanes it is one. The left side fails, and a handler
turns that into a value; the right side never ends. In order, the right side is never started:

```
data F:
    F(f: F -> u64)

fn app(x: F) -> u64 =
    match x:
        F.F(f) => f(x)

fn ends(n: u64) -> u64 = if n == 0: 1 else: app(F.F((y) -> app(y)))

handle (par Two.Two(fails(n), ends(n))).a:   // `fails` performs `Fail`
    Fail.fail(e) => e
    return(v) => v
```

It hung in 3 of 40 runs with eight lanes, and in 5 of 20 where the call is in a loop; never with one lane, and never without `par`.
Rule Q5.13.c promises the result of the sequential program, and rests on Rule Q5.13.a.1, that nothing without end enters a lane.

## Cut 6: contract × contract × memory

| | `par` / lanes | generic | abort | in an array | in a closure |
|---|---|---|---|---|---|
| `fip` | `E110` + `E113` | `E110` for any `A` that may be counted | yes | · | · |
| resource, lent | yes | yes | yes, released once | `B005` | yes, released once |
| resource, in a type given for a bound | · | released twice where a member hands on a part (gap 34) | · | · | · |
| resource, made there | `E113` | · | yes | `B005` | · |
| effect that resumes, handled outside | `E113` | · | · | · | · |
| effect that resumes, handled inside | yes | · | · | · | · |
| clause that works on after `resume` | yes | · | · | · | · |
| polymorphic recursion | yes | yes | · | · | · |

`fip` and `par` exclude each other on one function: `fip` has to own its argument to reuse it, and a lane may only borrow. A `fip`
function that could fork runs in order.

## Cut 7: package border × feature × generics

A library with one `pub` declaration, an application that uses it, and the link of both.

| Feature that crosses | Result |
|---|---|
| function on known types; `par` in it; `fip`; `Diverge` | yes |
| closure passed in, closure returned | yes |
| generic function passed in, generic function returned, `(is Show) -> String` | yes, with a resource too |
| generic function that needs no witness, `fn f(x: A) -> A = x` | yes |
| generic function that needs its witness: `show`, a list, an array, a member, a callback; as a value; with a `par` | yes |
| the same, its bound missing at the call | `T010` |
| the same at a type that lacks a member of the bound (`cons`, for an array) | yes if the function never calls it, else `B005` |
| array read, written and built by `RandomAccess` and `Updating` in the library | yes |
| failure suppressed in the library, its payload with a private `Resource` | yes, released once |
| effect of the library, handled by the application | yes |
| effect row `E` with a `Fail of String` through it | yes |
| resource, its satisfaction `pub` or private; generic too | yes, released once; a copy is `E072` |
| the same, `release` called by name | yes with `pub`; `T001` if private |
| written `==`, `show`; members of the library's own capability, static ones and constructors too | yes, the library's code with `pub`; a **private** `==` or `show` gives way to the derived one in the importer |
| `Overflow` that the caller could remove | `E080` |
| refined parameter, refined result, `pub prop` | `E107`, `B005`, `P002` |
| `pub data` | yes |
| `pub data` with an invariant | yes (2026-12-28) |
| closure in a lane, member in a lane | `E113` |
| result chosen by the compiler, `-> is Folding of u64` | `B005` in the library, also if it is an argument given back; in one program, yes (2026-12-29) (gap 22) |
| `parMap`, `parFoldMap` with a lambda, of an array, also through a bound `is Parallel of u64` | yes |
| a recursive `pub data` of the library with `pub Tree satisfies Folding`, folded by the importer | yes; before 2026-12-29 the linked program did not end |
| `pub Tree satisfies Parallel`, or a `map` of its own in `pub Tree satisfies Functor`: a member that builds a `Tree of B` for a `B` of the member | yes (2026-12-29), a resource as `B` too |
| `par` over a value that holds the library's recursive type, whose `fold` is the library's | `E113` (gap 16) |

Each program was also built as one file, where all but the last work, and the `par` over a generic heap value is `E113` as it
should be. The border was the axis with most holes. The test
corpus did not show them, as it compiles a whole program as one package. What is left is what an interface does not say:
refinements, props and arithmetic entries (gap 11).

## Cut 8: target × form × depth of the stack

**First face: the programs of the other cuts.** Each cell of cuts 1, 4 and 6 that builds, on a second target. The result is the
exit code, the standard output and the standard error.

| | Native, 1 lane | Native, 8 lanes | WebAssembly | GPU |
|---|---|---|---|---|
| forms of cut 1 | yes | yes | yes, seq | yes, seq |
| memory operations of cut 4, both builds | yes | yes | yes | yes |
| contracts of cut 6: handlers, resources, linear effects | yes | yes | yes | yes |
| `--stats`, checked build | yes | yes | yes | `B004` |

The first run of these programs on the GPU found that no program with a `tabulate` for lanes was built for it since lanes exist
(`B004`, `fx_lane`): the build made lanes, which Rule MM16.4 keeps to the CPU. A build for the GPU has none now, as with
`--no-parallel`. A link of packages for the GPU was not measured.

One stopped there until 2026-12-28 with a stack overflow: it rebuilds a list of 1,000 elements with a callback that handles a
failure, and 64 KiB for 1,000 calls is 65 bytes a call. A pending failure is one counted cell since then (Rule MM14.2,
`docs/plans/runtime-into-fixed.md`, step 7), so a frame with a handler is smaller, and the program gives the native result.

**Second face: depth.** One cell is one recursion of 1,000, 50,000 or 10,000,000 calls, elements or closures
(`stack.matrix`). The host has a stack of 16 MiB (`FIXED_RT_STACK`), Node its default of about 1 MiB, the GPU 64 KiB.

| Shape | Native, 50,000 | Native, 10,000,000 | WebAssembly, 50,000 | GPU, 50,000 |
|---|---|---|---|---|
| own call, last | yes | yes | yes | yes |
| own call, not last | yes | stack overflow, 102 | stack overflow, 102 | stack overflow, 102 |
| two functions, last | yes | yes | yes | yes |
| derived fold of a list | yes | yes | yes | yes |
| map of a list | yes | yes | yes | yes |
| recursion over a list | yes | yes | yes | yes |
| recursion that rebuilds a list | yes | stack overflow, 102 | stack overflow, 102 | stack overflow, 102 |
| release of a list of strings | yes | yes | yes | yes |
| derived fold of a deep tree | yes | yes | yes | yes |
| own call, not last, in lanes | yes | stack overflow, 102 | stack overflow, 102 | stack overflow, 102 |
| abort from the deepest call | yes | stack overflow, 102 | stack overflow, 102 | stack overflow, 102 |
| closures that call closures | yes | yes | yes | yes |
| equality of lists | yes | yes | yes | yes |
| derived `compare` of a list | yes | yes | yes | yes |
| derived `show` of a list | yes | yes | yes | yes |
| own call, not last, generic | yes | stack overflow, 102 | stack overflow, 102 | stack overflow, 102 |

- **What the library builds has no limit**: maps, folds, equality, comparisons, `show`, releases and chains of closures run as loops.
- **What a program writes has one**, and it is a different one on each target. The host and the GPU say what happened:
  `fixed: stack overflow`, status 102 (`spec/memory_management.md` Rule MM6.5). A WebAssembly module cannot see that its engine's
  stack ended, so its host catches the error and calls the module, as `examples/wasi.mjs` does for Node (2026-12-29; until then
  the engine's `RangeError` was the message, gap 23). `wasmtime` ends the program with a message of its own. No report warns that a recursion takes stack. Until 2026-12-28 the host's build had 8 MiB and died
  by `SIGSEGV`.

## Cut 9: borrowed idea × the axes

| Idea, and where it is from | Prover | Lanes | Generics | Packages |
|---|---|---|---|---|
| Counts and reuse in place (Perceus, FBIP: Koka) | · | lost for what a lane gets | yes, by clones | yes |
| `fip` (Koka) | · | excludes `par` | only where no count is needed | yes |
| Effect rows, evidence (Koka) | removes arithmetic effects | aborts only | yes | yes |
| Forks near the root, blocks in the leaves (Bend) | needs no props | yes | test for own calls and `par` | yes |
| `pcall` (Multilisp), as `par` | facts reach every lane | is the form | seq behind a table | crash with a witness |
| Closures as data (Reynolds, ParLang) | not a cycle for `T027` | made closures possible | yes | at the link |
| Numbered refusals (ParLang) | · | planned | · | · |
| No shared writes (disentanglement: MPL) | · | plain counts, no atomics | yes | yes |
| Witness tables (Swift) | hides facts | seq behind a table | is the form | yes |
| Refinements (Liquid Haskell) | is the form | yes | yes | `E107` |
| Classes with laws (Haskell) | is a form | `Parallel`: `Monoid` owes its laws | is the form | · |
| Quantities (QTT: Idris 2) | erases props | a fork changes none | yes | yes |
| Ownership and affine values | `Cleanup` in the row | lent yes, made no | yes, by evidence | yes |
| Termination by structure and measure (Agda, Lean) | proves the measures | lets a lane in; **gap** 1 | `T027` | · |
| Random testing (QuickCheck), as the falsifier | a false `assume` is `E102` | · | · | · |

Rust is named in the documents for coherence only. The nearest things here are `consume`, resources and inferred borrowing;
no lifetime is ever written. That is the largest difference in use: when a borrow fails, the program has no place to state one.

**Where two ideas meet.**

| Pair | What happens |
|---|---|
| Koka's reuse and Bend's forks | They compete for one tree: reuse needs to own it, lanes only borrow. Today own calls that rebuild their argument stay in order. |
| Koka's rows and Bend's forks | They fit: the row says what may enter a lane. |
| Liquid Haskell and Swift | They conflict: a table hides the type that the fact needs. Clones give it back to the backend, and the prover runs before them. |
| Haskell's laws and Bend's forks | Taken for loops over a range or an array: a sum, a count, or a `foldMap` over any `Monoid`, whose laws are proved or assumed, runs in lanes (site 3 of Rule Q5.13.a). Not for a signed checked `+` (gap 18). |
| Lean's shared counts and Bend's forks | Not taken: atomic counts for marked values would allow "keeps a shared string" in every form. A `par` allows it without: the parent counts before the fork. |
| ParLang's closures and Bend's forks | They fit in a program compiled from its source: a `par` is judged by the closures that can reach its calls, and by no other. In a package a lane may not call a closure at all (gap 16). |
| Agda's totality and Koka's closures | OQ-T5; harmless alone, a hang with lanes. |

## Cut 10: who wrote the code × obligation × source of the fact

Fixed has no macros, but much of what runs, and most of what is proved, no one wrote as such (what is decided about it:
`docs/decisions/P11-metaprogramming.md`). *Derived* is `fold`, `map`, `==`;
*inherited* a default body of a capability; *promised* what a capability states of its members; *generated* a refinement that a function returns; *computed* an `of` value.

| The fact, or the operation, is | `n / i` | `i - 1` | `a.at(i)` |
|---|---|---|---|
| written | yes | yes | yes |
| generated, one or two at once | yes | yes | yes |
| generated by another generator | **gap** 25 | **gap** 25 | **gap** 25 |
| generated, with a computed argument | `T005` 27 | `T005` 27 | `T005` 27 |
| an invariant with an `of` value | **gap** 26 | **gap** 26 | **gap** 26 |
| inherited, with its own condition | yes | yes | yes |
| inherited, the condition at the call | yes | yes | test, **gap** 28 |
| promised: the refined result of a requirement, through a bound | yes | yes | yes |
| promised: a prop of the capability, which each satisfaction upholds | yes | yes | yes |
| the same, which one satisfaction leaves open (`W116`) | `E080` | `E080` | test |
| refined in the capability's requirement | yes | yes | yes |
| derived: a field read | yes | yes | yes |
| derived: the callback of `fold` or `para` (for `para`, the results are functions, which carry no fact) | yes | yes | yes |
| derived: `==` | yes | yes | yes |
| by hand: `==`, with a prop that says it | yes | yes | yes |
| the compiler's clone of a function that takes a callback | yes | yes | yes |

One level of generation works. What is lost is what goes through two: a generator of a generator, a value of a type in an
invariant of that type, an entry through a member.

## Cut 11: who wrote the code × form of parallelism × memory

| Work on a tree | Lanes of its own | In a `par` | Memory, against the hand-written one |
|---|---|---|---|
| `fold` | yes, written, derived and inherited | yes | less: a derived `fold` and `unfold` join, and no tree is built |
| `unfold` | yes, written and derived | yes | less, for the same reason |
| `==` | written, if it compares both parts first; derived no, as it stops at the first difference | yes | the same |
| `show` | written; derived no, as it writes one text in order | yes | another text, so not compared |
| `map` of a list | · | · | the same |

## Cut 12: who wrote the code × package border × trust

| From the library | Linked | One program |
|---|---|---|
| derived `fold`, `map`, `==`, `show` | yes | yes |
| a default body | `T010` (**gap** 31) | yes |
| a generated refinement, on a parameter, on a result, or used by the application | `E107`, `B005` (**gap** 11) | yes |
| an `of` value | `T006` (**gap** 26) | `T001` (**gap** 26) |
| an invariant that is assumed | yes | yes |

Derived code crosses the border, because each package derives it again from the declaration. Nothing that is generated or inherited
does, because the interface has no place for it.

## Gaps, by category

The numbers are names, not an order. "Refused" is a program that should build; "silent" is a loss that nothing reports.

**A. Wrong results.** The compiler accepts the program, and it does the wrong thing.

| # | Gap | Kind | Cut |
|---|---|---|---|
| 1 | Data that holds a function of itself lets an endless computation into a lane; the result depends on the number of threads | wrong result | 5 |
| 34 | A resource inside a type given for a bound, `rest(xs)` with `fn rest(xs: C is Sequencing of H) -> C = xs.tail()`: the call through the bound does not show that the member hands on a part of `xs`, so the part is released twice. The same call on a `List of H` is `E072` | wrong result | 6 |

**B. Facts the prover loses.** The fact is in the program, and a check or an effect stays.

| # | Gap | Kind | Cut |
|---|---|---|---|
| 6 | A generic function: conditions in its body prove nothing, and its entries are not read at the type of the call | lost proofs | 2, 3 |
| 9 | Facts do not reach a nested function, a lambda bound by `let`, or the code after an early abort | lost proofs | 2 |
| 12 | Elements of an array that the function fills carry no facts; those of a `List` do | lost proofs | 3 |
| 20 | A lambda whose parameter gets its type from a literal, `once(5, (k) -> …)`, is judged before that type is known; not where the context expects a primitive type of the call (`spec/type_system.md` Rule 10.2.1) | lost proofs | 3 |
| 21 | A remainder in a refinement, `n % 8 == 0`, is not matched with the same condition | lost proofs | 2 |
| 25 | A generator that returns what another generator returns, `fn again(a) -> cap of u64 = fits(a)`: accepted, and it states nothing | lost proofs | 10 |
| 26 | An `of` value, `data Low of (lo: u64 = 1, …)`: an invariant that names it cannot be shown, `w.lo` is not found (Rule 7.3.b), and an interface leaves it out | lost proofs, refused | 10, 12 |
| 28 | A read in the body of a member keeps its test where the call proves it; a `fn` has a version without it | lost proofs | 10 |

**C. Recursions whose end is not seen.** They need `Diverge`, and with it they get no lanes.

| # | Gap | Kind | Cut |
|---|---|---|---|
| 13 | Filling an array, `f(a.set(i, v), i + 1)` up to `a.size()`, is `T027`: the size of the result of `set` is not known there | refused | 5 |
| 36 | A seed of `unfold` that is a record and whose fields are read, `at.side`, performs `Diverge`; taken apart by a `match` it does not (found by `octree_cast`, 2026-12-29) | refused | 5 |

**D. Lanes that are lost.** The result is right, and the work runs in order or the `par` is refused.

| # | Gap | Kind | Cut |
|---|---|---|---|
| 5 | An `if` or a `match` between two own calls that calls a function or builds a value: no lanes. A call of another function forks since 2026-12-29; an `if` that only computes or fails, and checked arithmetic on the first result, since 2026-12-30. The report names what is left | in order | 1 |
| 14 | `fip` excludes `par` | refused | 6 |
| 16 | In a package, a lane may not call a closure or a member: `xs.parFoldMap(g)` with `g` a parameter is refused too | refused | 7 |
| 17 | A lane may not take a shared value apart, nor keep one, but whole in a `par`: a string that a call of itself returns, a tree it rebuilds, a string that `parMap` puts in each result | in order, or refused | 1 |
| 18 | A checked `+` of signed numbers, and a sum over an array of strings or other counted values, stay in order: the first would need the least and the greatest sum of each run, the second a read that does not count (gap 17) | in order | 1 |
| 19 | The shared version of generic code: a `tabulate` without `par` does not test the witness, and neither it nor a derived `fold` looks through a table | in order | 1 |
| 35 | An `unfold` whose step looks at what `build` returned: no lanes, no word of them in the report, and where the seed is a record of several words a closure for each part (found by `octree_cast`, 2026-12-29) | silent | 1 |

**E. Parts that are not built.** The compiler has no code for a valid program, or an interface does not carry it.

| # | Gap | Kind | Cut |
|---|---|---|---|
| 8 | An array holds no resource, as it runs no release: `B005`, or `E085` where generic code would keep one | refused | 6 |
| 11 | Interfaces of packages carry no refinements, `pub prop` or arithmetic entries | refused | 7 |
| 27 | An argument of a generator that is computed, `is from(1 + 1)`, or a `let` of a body: `T005`, though Rule 6.3.3 admits both. A constant, `let two: u64 = 1 + 1` at the top level, works | refused | 10 |
| 31 | A default body in a `pub cap` is not in the interface: `T010`, "missing twice", for an importer's type | refused | 12 |
| 22 | A type the compiler chooses, `-> is Folding of u64`: `B005` for a `pub fn` or `pub let` of a package, and for a field, an element of a list, the result of a member and that of a nested `fn`, unless it is the type the compiler takes for the bound; the result of a top-level `fn` and a constant work in one program (2026-12-29) | refused | 7 |

Suggestions:

- **1.** `typer/Positivity.scala` finds such data already and is not used by the typer. A function that calls a function field of such
  data would perform `Diverge`; the lanes then refuse it by the rule they have. Decided by the
  owner (2026-12-26): not now; first the proof that a function ends is exposed as an attribute (`docs/decisions/P11-metaprogramming.md`, §9).
- **6 and 7** make the prover and generics one feature, in place of two that hide from each other. They need no new syntax.

## What the Lean proofs say of each interaction

`formal/` proves things of small models, not of the compiler ([README](../formal/README.md)). For the interactions of this page:

| Interaction | In Lean | What it says |
|---|---|---|
| order of lanes × aborts | `Parallel.same_result`, `par_same` | the first abort in order counts, if every element ends |
| `Diverge` × lanes | `Divergence.lanes_same`, `lanes_hang` | that condition is needed: without it a fork hides an abort for ever |
| data that holds a function of itself × totality | `Divergence.no_self_data` | gap 1: where such data exists, not every function returns, whatever the rows say |
| removed checks × lanes | `Facts.lanes_same`, `lanes_wrong`, `lanes_after` | a lane may use what holds before the fork, or what it tests itself (`repeated_ok`), and no more. It need not wait for a check that it does not use (`ahead_ok`) |
| early abort × facts | `Facts.after_ok` | gap 9 can be closed for an `if` that aborts: a lane after one takes it again (`repeated_ok`). It cannot for a check of arithmetic on an earlier result, which a lane does not wait for; `LanesSuite` pins that no proof uses one |
| derived `fold` × prover | `Derived.fold_knows` | the function given to it may rely on the invariant, as the compiler lets it |
| derived `map` × invariants | `Derived.map_keeps` | right that a type with an invariant has none: it holds exactly for the functions that keep it |
| derivations × laws | `Derivation.laws`, `same_fields`, `orders`, `agree`, `ord_laws`, `array_laws`, `array_orders` | laws of the step of `==` are laws of `==` on every type; that each field counts is a prop of its own. The same for `compare`, which gives `Equal` exactly where `==` holds, so every law of `Ord` holds. The derived members run these steps (`spec/stdlib.md` Rule S4.7.e), and so do those of an array, whose elements are its fields (Rule S4.7.f) |
| `assume` × removed checks | `Facts.false_premise` | a false assumption that is used makes the program unsafe |
| associative `op` × lanes | `Reduce.call_same` | however the range is cut, the runs give the fold, given associativity and an identity; also where steps or `op` may fail, if a failure runs the loop again in order |
| the same, where `op` may overflow | `Reduce.assoc_unsigned`, `signed_differs`, `product_differs` | right for a checked unsigned sum, as built; **wrong for a signed one** (gap 18) and for a checked product, which stay in order |
| measures × recursion | `Measure.remove`, `resets` | the rule for counters is sound, and `T027` is right where two counters reset each other |
| measures × arrays, `List of R` | `Measure.fill_ends`, `kids_end` | gap 13: the recursion ends, so to accept it is sound. The second is accepted since 2026-12-27 (`spec/type_system.md` Rule 7.4.h, case 1); it was gap 10 |
| generics × packages | `Packages.export_needs_witness` | no code without the witness is right for two types with one representation, so an importer passes it |
| generics × prover | `Packages.at_instance` | gap 6: what is proved for every witness may be used at each type |
| resources × packages | `Packages.all_released` | an importer releases everything exactly if it sees every satisfaction, so the interface lists the private ones too |
| counts × lanes | `Runtime.Fork.exec_ok`, `stop_ok` | plain counts are enough where lanes only borrow |
| counts × lanes that keep a value | `Runtime.Fork.keep_ok`, `Fork.Ok.unseen` | plain counts are enough where the parent makes the references before the fork |
| effects × reuse, `race` × `par` | `Runtime.abort_drop_ok`, `Concurrent.quiet_unique` | an abort part-way frees what was built; `Concurrent` may not enter a lane |
| resumption semantics × contracts | `Continuation.bubble_equiv`, `tail_resume_equiv`, `multishot_equiv`, `abort_interacts_cleanly`, `mixed_ops_equiv` | direct delimited and yield-bubbling agree; tail resume runs in place; multi-shot chains are immutable; aborts interact cleanly; mixed operations follow their per-operation contracts |
| continuation cells × counts | `Runtime.capture_ok`, `dup_shot_ok`, `resume_unique_ok`, `resume_shared_ok`, `drop_unresumed_ok` | capturing, duplicating for another shot, resuming uniquely or shared, and dropping an unresumed chain preserve exact counts and leak nothing |
| yield points × reuse and frames | `Runtime.excl_reuse_unsound`, `guarded_reuse_ok`, `frame_across_yield_unsound` | a value live across a yield needs guarded reuse; a `Frame` cell live across a reset must be promoted to `Heap` |

Not in any model: `fip` together with lanes and lanes that take apart a shared value (gaps 14 and 17), which need a proof that a lane may
*own* a part of the parent's value; resources in lanes; the compiler's lowering of general resuming handlers and the yield-point memory
barriers of Rule PR9.4; loads from what a lane borrows; floats; the depth of the stack; WebAssembly and the GPU; wrap-around in the
prover's integers. `Concurrent.lean` lets a `par` end by its first abort also where a later side never ends, which the runtime does not:
it waits.

## Axes that were easy to miss

1. **Position of the code** (cut 2). It decides more than the kind of fact.
2. **Order of evaluation** (cut 1). The same three expressions fork or do not by which comes second.
3. **Number of threads.** It should be observable by time only, so each program should be tested with one and with many.
4. **Silence.** `par`, `fip` and refinements fail aloud. Forks, reuse and removed tests fail quietly: only the reports tell.
5. **The whole program.** `E113` judges a call of a closure by the closures that can reach it, wherever they are made. One that
   cannot reach it changes nothing. All calls of one function count as one, so a new call of it with another closure can still
   refuse an old `par`. Within a package this is decided before the link.
6. **Depth of the stack** (cut 8). It differs by target, and no type or report shows it.
7. **Trust.** An `assume` counts as proved for removing checks. `--require-proved` refuses it for a whole build. Of three false
   assumptions tried here, none removed a check: one was refused by its counterexample, and two matched no goal.

## Not measured

- Floats across build and target: the order of a sum, contraction, NaN.
- Time and code size: how clones, prover steps and closures of one type grow together.
- Peak memory with lanes.
- The falsifier with generics and effects.
- resumption contracts (`linear`, `affine`, `multishot`) across packages, and P10, indexed types, which will meet all of cut 3.
- Triples in general: these cuts cover most pairs of the first six axes, and few triples outside them.
