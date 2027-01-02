# Fixed design opportunities from the five-language benchmarks

**Proposal · 28 December 2026 · Fixed [47040ea8](https://github.com/Constructive-Programming/fixed/tree/47040ea8)**

Start with two changes that preserve existing programs. Give fixed-width integers native bit operations and replace the general-purpose unsigned decimal formatter. Then make the efficient collection representation and parallel reduction available through capabilities. The first two changes have controlled experiments behind them. The latter two require decisions about semantics, ownership and cost.

This document records recommendations for discussion. It makes no language decisions. All syntax marked **sketch** is illustrative. The experimental builds changed temporary LLVM or runtime files only.

## Results on the combined compiler

[The 29 December rerun](../../bench/comparison/continuations/integrated/README.md) at `14a3e80f` supersedes the measurements below for the combined branch. Recursive inlining, bounded seed propagation for BST, local continuation frames and lane-local handlers are implemented there. The recursion-free BST no longer needs a manual guard. Further work should target native word operations, proved board bounds, specialization of local multi-shot branches, packed storage and decimal conversion. The earlier experiments below explain how these opportunities were identified.

## Follow-up on the continuation compiler

The [Goose recursion investigation](../../bench/comparison/continuations/recursion/README.md) supports testing bounded recursive inlining after fusion. Two levels exposed duplicate Fibonacci calls that LLVM shared. Four levels cut checked, fuel-free BST from 179 to 45 ms. Measure code growth and preserve effect ordering.

The [three-way Fixed study](../../bench/comparison/continuations/styles/README.md) at 1af4151e adds evidence for seed-bound propagation, fusion diagnostics, capability-based range and indexed folds, specialization of effectful folds, and lane-local handlers. A redundant bound reduced BST peak RSS from 2,606 to 2.11 MiB. The recursion-free generator recorded twice as many heap allocations as the recursive handler version. Track both programs when optimizing resumptions.

## Decision guide

| Order | Opportunity | Strongest evidence | First deliverable |
|---|---|---|---|
| 1 | [Native word operations](#1-native-word-operations) | Identical histogram, 1,209.49 → 44.49 ms on one worker | Unsigned XOR with reference tests and native lowering |
| 2 | [Integer formatting](#2-integer-formatting-and-parsing) | Identical decimal workload, 536.7 → 217.0 ms CPU | Direct unsigned digit writer |
| 3 | [Stack representation](#3-stacks-and-representation-selection) | 123.86 → 32.30 MiB peak RSS with packed storage | One stack client tested against two providers |
| 4 | [Parallel reductions](#4-automatic-parallelism-and-reductions) | Generation parallelizes, bin updates remain serial | Private bins and a checked merge law |
| 5 | [Failure handling](#5-results-optionals-and-failure-handling) | Parsing required explicit provider names | Better candidate diagnostics and provider-preserving map |
| 6 | [Text and recursive data](#6-text-construction-and-recursive-data) | Two temporary strings in the hot loop, nested renderer closures in JSON | Destination writer and context-aware traversal |
| 7 | [Iteration and typestate](#7-iteration-typestate-and-units) | One-pass Fibonacci compiles to a loop, invalid state and unit combinations fail | Executable tutorial, smaller marker declarations |
| 8 | [Layout and diagnostics](#8-tree-layout-and-compiler-feedback) | Goose used 7.75 MiB versus Fixed's 9.87 MiB on trees | Layout experiment and explanations of compiler choices |
| 9 | [Native coverage](#9-get-all-eleven-examples-running) | **Done (2027-01-01)** — all eleven examples (`01`–`11`) compile, run natively, and are golden-tested | Pinned in `EmitSuite` (`01`, `03`, `04`, `05`) and `ExamplesSuite` (`02`, `06`–`11`) |

The order reflects evidence and implementation risk. Documentation, diagnostics and example repairs can proceed independently. A smaller source file alone is a weak reason to change syntax.

### What the comparisons establish

* [Small examples](../../bench/comparison/README.md) measure process launch, I/O and shutdown. Rewriting the four Fixed examples reduced nonblank, non-comment lines from 298 to 189. Removing unused teaching code in example 03 accounts for 66 of the 109 lines saved. JSON and typestate together shrank by only 12.3%. The rewrites showed no convincing CPU speedup on the small fixtures.
* [Single-core scaling](../../bench/comparison/scale/README.md) estimates work per item across four sizes. Fixed and Rust were within 1% on recurrence and GCD. Decimal conversion was substantially different. These measurements support retaining the current numeric loop lowering.
* [Memory workloads](../../bench/comparison/memory/README.md) compare specific representations with matching outputs. Peak resident memory includes the runtime and stacks. Cumulative frame bytes count storage used over the whole run. Neither metric measures peak live payload in isolation.
* [Multicore histograms](../../bench/comparison/multicore/README.md) measure elapsed time. Each speedup uses the same program and work partition at one worker as its baseline. The shared host introduced considerable variance. Treat small differences as provisional.

## 1. Native word operations

The [bit manipulation plan](bit-manipulation.md) specifies the proposed capabilities, shift semantics, compiler changes and experiments for histogram and Queens.

**Finding.** The Fixed histogram of that time (`git show fb3b7c71:bench/comparison/memory/histogram.fixed`) builds XOR from arithmetic on progressively smaller halves. Since 2026-12-30 [the program](../../bench/comparison/memory/histogram.fixed) uses the XOR of the language. Multiplication and division by powers of two express the shifts. Bend's native code uses scalar shifts and XOR instructions. On 16,777,216 keys, replacing only the body of Fixed's XOR helper in temporary LLVM reduced one-worker elapsed time by **27.2×**. At 16 workers the time fell from 160.74 to 31.85 ms. The checksum, histogram, array operations and runtime stayed the same.

**Language proposal.** Separate fixed-width operations into five named capabilities. Keep them independent of `Numeric` so decimal and arbitrary-precision providers need no artificial word width.

| Proposed operation | Contract to specify |
|---|---|
| `Bits` — `and`, `or`, `xor`, `not` | Same-width operands and result, with complement confined to that width |
| `Bits` — `shiftLeft`, `shiftRightLogical` | Unsigned distance, discard shifted-out bits, zero-fill, return zero at or beyond the width |
| `SignedBits extends Bits` — `shiftRightArithmetic` | Signed input, sign extension, all sign bits at or beyond the width |
| `BitSize` — `bitSize` | Full representation width |
| `BitComposition extends BitSize` — `countOnes`, `leadingZeros`, `trailingZeros`, `bitIndex`, `foldSetBits` | Inspect bits from position zero at the low end and fold single-bit masks in ascending order |
| `BitRotation` — `rotateLeft`, `rotateRight` | Distance modulo width |

**Sketch** of the whole xorshift step after introducing those members.

```text
fn mix(x: N is Bits) -> N =
    let a = x.xor(x.shiftLeft(13))
    let b = a.xor(a.shiftRightLogical(17))
    b.xor(b.shiftLeft(5))
```

Keep the primitives pure and propagate callback effects through `foldSetBits`. Keep checked arithmetic and wrapping arithmetic distinct. Guard oversized shifts before emitting LLVM shifts, which do not themselves implement the proposed total semantics. Use direct primitive instructions for known widths and preserve ordinary capability dispatch for abstract callers.

**Acceptance.** Exhaustively test byte operands. For larger widths include zero, all ones, the high bit, alternating bits and shift counts of zero, width minus one, width and width plus one. Check constant evaluation against native execution. Compare supported backends against the same vectors. Confirm that optimized hot loops contain native word operations and pass both [histogram checksums](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/multicore/samples.csv). The 27.2× result applies to this emulated XOR workload only.

## 2. Integer formatting and parsing

**Finding.** The scaled decimal loop costs 68.10 ns/item in Fixed, 55.57 in Rust, 28.53 in Bend and 24.48 in Blood. It formats an integer, prepends a digit, parses the resulting text and accumulates the value. The [controlled formatter experiment](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/format_probe.py) used the same LLVM and changed only `fx_show_u64`. Direct decimal digit generation saved 59.6% of CPU time in that experiment, with all 18 measured outputs correct.

**Runtime proposal.** Write digits backwards into bounded storage and build the result from the occupied slice. Handle zero explicitly. Preserve the Show contract. Use an unsigned magnitude for signed minima when extending the implementation. Keep the probe as a reference during the proposed [migration of runtime code into Fixed](runtime-into-fixed.md). Evaluate a Fixed implementation against the same tests and generated code before maintaining separate host and GPU versions.

**Library proposal.** Factor digit emission so callers can write to a destination without creating an intermediate String. Establish a narrow internal way to construct validated ASCII digits without repeating UTF-8 validation. Keep arbitrary byte input checked. Separate benchmarks for formatting, concatenation, parsing and output will show which remaining costs justify work.

**Acceptance.** Round-trip zero, signed minima, maxima and values on both sides of each power of ten. Compare bytes with the old formatter across randomized inputs and targets. Verify malformed text, overflow and the exact ParseError category separately. Rerun the eight-million-item experiment and count allocations. Float formatting needs independent tests for round-trip bits, signed zero, non-finite values and exponent spelling. Bend's F32-only comparison used tolerance for four fields in example 05. That concession must not weaken Fixed's own f64 tests.

## 3. Stacks and representation selection

**Finding.** Four million pushes followed by four million pops exposed the cost of the representation.

| Implementation | CPU ms | Peak MiB | What the program requested |
|---|---:|---:|---|
| [Fixed list](../../bench/comparison/memory/stack.fixed) | 50.58 | 123.86 | Linked cells |
| [Fixed packed](../../bench/comparison/memory/packed.fixed) | 16.07 | 32.30 | Zero-filled capacity known ahead of time, logical pops |
| Blood Vec | 11.94 | 32.18 | Dynamic growth and actual pops |

Fixed recorded four million 32-byte frame cells for the list and four million exclusive updates for the packed version. In the separate range benchmark, Fixed tabulate and Rust collect both used about 32.4 MiB and 11.5 ms. The packed array path is a good starting point. The stack comparison changes capacity policy and representation together, so it cannot identify the cost of initialization alone.

**Language proposal.** Expose stack behavior through a capability with empty construction, push and a total pop returning an optional pair of element and remainder. Let callers provide an optional size hint. Define the laws before deciding the surface spelling.

* Popping an empty stack yields absence. Popping after a push yields that value and a remainder observationally equal to the prior stack.
* Using an old version after a push or pop must preserve its original contents. A hint affects cost only.
* A value that escapes into a closure or another branch remains live according to the existing ownership rules. Using a binding once does not prove that the underlying storage is exclusive.

**Compiler proposal.** Start by compiling identical client code against explicit packed and linked providers. Prefer a growable packed provider for exclusive last-in-first-out use, with exact capacity when a bound is known. When saved versions or shared tails are common, compare persistent cells, chunked storage and copy-on-write. Preserve any declared cost contracts. Record the evidence behind the choice in the existing representation and memory reports. Avoid switching representation on every operation.

**Runtime proposal.** Measure known-size initialization, geometric growth, spare capacity, shrink policy and the cost of dropping popped references separately. Investigate skipping zero-fill only when every position is initialized before any possible read, including failure paths. A logical pop must release dead references promptly.

**Acceptance.** Run the same source with both providers under empty, alternating, growing, shrinking, aliased and snapshot-heavy traces. Verify exact pop order and retained versions against a model. The current sum would also pass for FIFO order. Measure copies, peak RSS, retained bytes, growth count and time. Include an unknown final size. Connect the work to the [numeric array plan](phase-5.1-numeric-arrays.md) and [ownership rules](../../spec/memory_management.md).

## 4. Automatic parallelism and reductions

**Finding.** Fixed already distributes independent tabulation work through `fx_lanes`. The program carries a single bin array through the counting loop. The compiler leaves that dependency serial. Bend's upstream program explicitly splits the work into 2,048 blocks, counts in private rows and reduces columns.

| 16,777,216 keys | 1 worker | 16 workers | Speedup |
|---|---:|---:|---:|
| Fixed | 1,209.49 ms | 160.74 ms | 7.52× |
| Fixed with experimental native XOR | 44.49 ms | 31.85 ms | 1.40× |
| Bend, 2,048 blocks | 60.15 ms | 28.69 ms | 2.10× |

The arithmetic workaround made parallel generation unusually expensive. Removing it exposed the serial fraction. The experimental Fixed and Bend 16-worker results differ by about as much as the observed variability. The evidence supports testing the counting phase next.

**Library proposal.** Start with a reduction whose identity, per-item contribution and merge are explicit. Provide a standard histogram built on that operation. Keep scheduling, task count and private storage out of ordinary client code. Later recognize equivalent sequential folds only when the compiler can justify the transformation.

**Sketch** of a client-facing operation. The names are provisional.

```text
let bins = keys.histogram(256, (key) -> key, wrappingCounts)
```

**Conditions for a parallel implementation**

1. Each partition starts from a fresh identity. The merge has an identity and is associative for the actual operation and domain. Preserve partition order unless commutativity is also established.
2. Require independent input reads, exclusive local writes and no observable intermediate states. Keep externally visible effects ordered. Preserve the specified failure and bounds behavior, including which failure is reported first.
3. For this benchmark the counts fit in u32. Wrapping addition also has a well-defined associative merge. Checked arithmetic needs a proof that regrouping cannot change overflow or failure. Ordinary floating-point sums keep their sequential order. Follow the [existing parallel lanes decisions](parallel-lanes.md) for exact accumulators and ordered operations.
4. Merge the final bins before the order-sensitive digest. Never treat the digest itself as an unordered sum.

**Scheduling proposal.** Compare per-worker and per-block rows, size them against cache capacity, and avoid false sharing. Include zeroing, merge traffic, synchronization, worker startup and memory bandwidth in the runtime cost estimate. Sample the optimized loop. Permit fewer workers than the maximum and retain a sequential fallback. Compare a materialized key array with streaming generation into private bins only when the keys have no later consumer. Record fusion separately because it removes memory traffic from the workload.

**Acceptance.** Sweep input size, worker count, bucket count, hot-key skew, sparse keys and expensive versus cheap generators. Compare all bins against a serial oracle, include invalid indices and failure-order tests, and rerun with retained inputs. Report both elapsed time and total CPU. Run a matched multi-round comparison with reusable buffers. The existing [128-round preset](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/multicore/sustained.csv) measured Bend alone.

### Why the 13 ms Bend baseline is credible

The original one-block test used 4,194,304 keys, one round and one CPU. An [independent repeat](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/multicore/verification.csv) measured 13.80 ms CPU and 14.27 ms elapsed. Tracing found no worker creation. Assembly contained scalar shifts, XORs, key stores and bin increments. Doubling the number of keys roughly doubled CPU time. The 256 bins occupy 1 KiB. Preserve this baseline separately from the partitioned one-worker result. Their work differs.

## 5. Results, optionals and failure handling

**Finding.** [The compact parser](../../bench/comparison/fixed/03.fixed) keeps ParseError until display but explicitly reconstructs Parsed.Ok and Parsed.Err. An earlier version returning a String error hit T011 on Result.err with candidates Decoded.Err and Parsed.Err. The [prelude contract](../../spec/stdlib.md) ties Parsed to ParseError. Choosing it silently for a String error would be incorrect.

**Language and library proposals**

* Make the common path preserve the input's error type and provider. Offer success mapping, error mapping and chaining with clear constraints on the output provider. When the error type changes, require a compatible provider or an explicit construction at that boundary.
* Use the expected result type to filter candidates before reporting ambiguity. Distinguish zero compatible providers from two valid providers. Explain the required error type, each candidate's error type and where each satisfaction entered scope. Keep genuine ambiguities explicit.
* Make Optional mapping, chaining, fallback and conversion to a typed failure easy to discover. Define whether defaults are lazy. A missing key should stop path traversal without running later callbacks.
* Evaluate concise propagation after the library path works. Rust's question mark and Blood's checked failures show the benefit of a short success path. In Fixed, specify exactly when an operation produces a Result, performs Fail or is handled. Keep effects visible in the inferred row and avoid silently translating unrelated errors to strings.

**Sketch** of the desired parsing experience. The multiplication can still perform Overflow.

```text
fn compute(input: String) -> is Result of (ParseError, u64) with Overflow =
    u64.parse(input).map((n) -> n * 2 / 3)
```

**Acceptance.** Exercise valid input, invalid text, out-of-range input and overflow after a successful parse. Include missing users, nested absence, a custom provider and two equally valid providers. Check effect inference and handler boundaries. Benchmark both successful and failing inputs. The existing example always parses 42 and cannot establish failure-path cost.

## 6. Text construction and recursive data

### Output and interpolation

The [Fibonacci program](../../bench/comparison/fixed/01.fixed) uses chained concat and show calls for one line. Rust format strings, Blood interpolation and Goose's variadic output all give a shorter expression for the same intent. Fixed already gives trace a special interpolation facility.

**Proposal.** Start with a library writer that accepts literal spans and Show values, reserves space when lengths are known, and writes to one destination. Give Console and String construction the same formatting semantics. Decide whether interpolation should reuse the trace grammar after validating the library design.

**Sketch**

```text
Console.printLine("fib({i}) = {a}")
```

Specify literal braces, escaping, left-to-right evaluation, single evaluation of expressions, UTF-8 validity and the behavior of partial output on failure. Preserve source locations in diagnostics. Do not silently reinterpret braces in existing string literals. Consider an opt-in prefix for compatibility. Measure allocations per line and bytes copied. Test a formatter with effects to detect reordered or repeated evaluation.

### JSON, folds and inherited context

[Fixed's JSON port](../../bench/comparison/fixed/04.fixed) folds a tree into functions from indentation to text. That expresses inherited context but requires explicit function types, intermediate renderer lists, repeated padding and string joining. Its navigation helper also recreates Optional mapping. Goose and Blood use library document types and printers. Their shorter source includes a different amount of library work.

**Proposal.** Evaluate two approaches on the same renderer. A context-aware fold lets each child receive the next indentation or path. A destination writer emits tokens directly, avoiding intermediate strings and allowing a streaming sink. Retain the general derived fold and its termination guarantees. Choose the simplest abstraction that also handles a second use case, such as a scoped interpreter or a tree walk with a path.

Build a standard ordered JSON document API with safe string escaping, explicit numeric policy, pretty and compact rendering, object lookup and typed key/index path segments. Specify missing fields, wrong node kinds and duplicate keys. Permit schema-specific codecs later. Keep the handwritten example as a teaching and compiler test.

**Acceptance.** Test empty and nested containers, quotes, control characters, UTF-8, numeric boundaries, missing paths, ordering and duplicate keys. Vary depth and width independently. Compare parse-only, traversal-only and render-only runs with equivalent ownership and escaping requirements. Measure output bytes, temporary allocations, peak RSS and stack depth. The original safe-string fixture is insufficient for a production serializer.

## 7. Iteration, typestate and units

### Teach the existing recursion model

The [original Fibonacci tutorial](../../examples/01_basics.fixed) builds an index list and reconstructs a Nat per index. The [rewrite](../../bench/comparison/fixed/01.fixed) carries a pair forward and decreases an unsigned counter. It performs 20 updates instead of 190 and compiles without Diverge. Its LLVM contains a loop backedge. The tutorial's blanket restriction on recursive calls is misleading.

**Proposal.** Lead with structural descent and the one-pass version. Keep polymorphic unfold and fold as a separate exercise. Add a range fold or counted iteration combinator with an accumulator, a precise order of effects and no intermediate list. Show its equivalent recursive program in the documentation. Provide a diagnostic that identifies the decreasing argument or explains why termination could not be established.

**Acceptance.** Zero iterations leave the initial state untouched, one iteration runs the body once, and large counts run at constant stack depth without list or Nat allocation. Check numeric boundaries and the last iteration for unwanted extra arithmetic. Keep the existing recurrence and GCD kernels as regression controls.

### Keep the static checks and simplify their expression

[The state and units program](../../bench/comparison/fixed/05.fixed) still takes 100 lines. Its pipeline is compact. Much of the remaining code declares marker types, repeats capability bounds and unwraps values. The [negative tests](../../bench/comparison/test_comparison.py) confirm that opening a locked door and adding meters to seconds both produce T002.

**Proposal.** Explore a concise declaration for a zero-field nominal marker, aliases for repeated bounds, and a way for a defining module to implement a validated transition without copying the payload. Prefer deriving the transition from an existing constructor and accessors when the representation is unchanged. Never expose a general unchecked retag. Keep same-unit arithmetic generic and make conversions explicit.

**Sketch** of the declaration and client intent.

```text
marker Locked
marker Unlocked
marker Open

let door = Door.new("front") |> unlock() |> open() |> close() |> lock()
```

A phantom state excludes invalid calls on a particular value. It does not by itself invalidate an earlier alias. For resources such as real sockets, decide whether transitions require single-use ownership. Test stale handles and duplicate sends separately from nominal state errors. Inspect optimized layouts before claiming zero-cost transitions. Compare monomorphic wrappers with capability-polymorphic versions for allocation, witness passing and generated code size.

## 8. Tree layout and compiler feedback

### Compact representations

In the [binary-tree workload](../../bench/comparison/memory/README.md), Fixed used 103.94 ms CPU and 9.87 MiB peak RSS. Goose used 62.39 ms and 7.75 MiB, Rust arena 116.41 ms and 8.11 MiB, and Rust Box 830.87 ms and 17.80 MiB. Fixed's [instrumented run](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/memory/counters.json) recorded 14,898,526 frame cells and 476,752,832 cumulative frame bytes. That works out to 32 bytes per recorded cell. The leaf representation and reclamation strategies differ across implementations.

**Proposal.** Investigate narrower child offsets within a proven region, redundant header removal for exclusive cells and bulk reclamation at known lifetime boundaries. Compare the current representation with index-based pools and compact relative links. Retain wide references or a safe fallback when regions can grow beyond the offset range, values escape or sharing crosses region boundaries. Verify alignment, growth, relocation and reference validity.

**Acceptance.** Separate construction, traversal and release measurements. Add skewed trees, shared subtrees, retained versions and workloads that outlive their builder. Validate traversal contents as well as counts. Record bytes per node, peak live cells, cache behavior where available, copies and fallback frequency. The Goose comparison motivates this experiment but does not isolate layout as the cause of the gap.

### Make compiler choices inspectable

Extend the existing [compiler reports](../../README.md) and [JSON reporting conventions](../json-reports.md). Start with information already available to the compiler. Label static decisions separately from observations that require runtime counters.

| Developer question | Information to expose |
|---|---|
| Why this representation? | Requested capabilities, eligible providers, cost requirements, rejected candidates and the chosen layout |
| Why did this update allocate? | Ownership evidence, an escaping alias, static reuse, dynamic uniqueness test or copy, with the relevant source span |
| Why did this loop stay serial? | Fork location, carried dependency, effect, alias, missing merge law or runtime decision that the work was too small |
| What survived specialization? | Generic versus specialized calls, dictionaries or witnesses, closures, bounds tests and eliminated wrappers |
| Where did memory go? | Separate counts for heap and frame cells, bytes copied, growth, peak live storage and cumulative allocation |
| Why did this constructor fail? | Expected type and effect row, candidate satisfaction origins and the first incompatible constraint |

Add stable, machine-readable reasons to `--explain-memory` and related reports. Keep `--stats` optional. Use source-level snapshots and assertions about decisions rather than brittle tests of full LLVM text. Include examples that explain both a successful optimization and a deliberately ineligible case.

## 9. Get all eleven examples running

The original sweep tried native ship on every file in [examples](../../examples/). Programs 01, 03, 04 and 05 ran. The table records the first failure observed at the benchmark revision. Fixing one may reveal another.

| Example | First observed blocker | Suggested next step |
|---|---|---|
| 02 Collections | **Done (2027-01-01)** — prelude collection caps, Rule 5.8 alias arity-capping, choice-point `TypeVar` + Rule 4.1.a field-local resolution (`List` & `Array` auto-selected from `range`) | Pinned in `ExamplesSuite` (`examples/golden/02_collections.out`) |
| 06 Functor and monad | **Done (2027-01-01)** — `do`-notation removed; algebraic effects replace `Monad`/`do` | Pinned in `ExamplesSuite` (`examples/golden/06_functor_monad.out`) |
| 07 Recursive data | **Done (2027-01-01)** — helpers, `items.fold`, `.ieeeEq` guards, `showTree` via `tree.fold` | Pinned in `ExamplesSuite` (`examples/golden/07_recursive_data.out`) |
| 08 Effects and handlers | **Done (2027-01-01)** — `std.io.FileSystem` runtime (`fx_read_file`/`fx_write_file`), `multishot` `Channel`/`Async` `Step` trampoline, polymorphic multishot flat-resume fix | Pinned in `ExamplesSuite` (`examples/golden/08_effects_handlers.out`) |
| 09 Interpreter | **Done (2027-01-01)** — `DefaultBuiltins satisfies Builtins`, Rule 8.1.a field defaults lowered | Pinned in `ExamplesSuite` (`examples/golden/09_interpreter.out`) |
| 10 Geometry | **Done (2027-01-01)** — `StructLit` typed and lowered via expansion | Pinned in `ExamplesSuite` (`examples/golden/10_geometry.out`) |
| 11 Properties | **Done (2027-01-01)** — `cap Name(params)` sugar, parameterized refinement aliases (`PortRange`, `BoundedBytes`), Rule 6.3.3 `clamp` & `safeDivide` | Pinned in `ExamplesSuite` (`examples/golden/11_properties.out`) |

Start with DoExpr because two programs reach that blocker. For each repaired example add a golden input and output, a negative test for its central guarantee, and a benchmark only when the program does measurable work. Keep teaching versions alongside compact application versions. Label examples that depend on planned features and ensure the documentation build checks runnable snippets.

## 10. How to decide whether a change helped

### Experiments still needed

| Question | Controlled comparison | Decision it informs |
|---|---|---|
| What does capability abstraction cost? | Same source operation through a concrete provider, a capability bound and multiple providers, with and without specialization | Witness passing, specialization thresholds and code growth |
| Where does a packed stack stop winning? | Known and unknown size, saved versions, shared tails, closure capture and bursty growth | Provider selection and copy-on-write policy |
| What is the cost of persistence? | Exclusive update, one live alias and many snapshots over arrays, lists, trees and maps | Ownership inference and region escape rules |
| What dominates JSON handling? | Same documents, parse versus traversal versus rendering, library versus handwritten code | Standard library priorities and fold design |
| Which errors are expensive? | Valid, malformed and overflowing parses at several error rates with Result and Fail | Propagation APIs and effect lowering |
| How well does scheduling generalize? | Cheap and expensive generators, valid associative reductions, mixed effects, serial controls and repeated buffer reuse | Worker thresholds, partition size and fusion |
| What explains startup and size? | Empty program, output-only program, matched linking and stripping, cold and warm runs | Runtime initialization, dynamic loading and deployment size |
| Which results travel across targets? | Repeat supported tests on another CPU architecture and WASI, then on GPU hardware where applicable | Backend parity and acceptable target-specific optimizations |

### Measurement rules

1. Preserve the baseline revision, toolchain versions, flags, input generator, seeds, worker limits and raw observations. Run the existing [launch](../../bench/comparison/run.py), [scaling](../../bench/comparison/scale.py), [memory](../../bench/comparison/memory.py) and [multicore](../../bench/comparison/multicore.py) suites before and after each change.
2. Check semantics before comparing speed. Use an independent oracle, invalid-input probes, empty and boundary cases, and order-sensitive checks. Keep identical inputs for controlled experiments. Report any changed algorithm, numerical precision or library scope.
3. For throughput, supply sizes and seeds at runtime, check a digest, include an empty driver and several sizes, and target at least 100 ms of useful work at the largest size. Fit slopes with a free intercept. Keep short CLI latency separate. Inspect generated code when constant folding or dead work is plausible.
4. For parallel runs, report wall time, total CPU, peak RSS, worker count, CPU affinity and spread. Compare a one-worker run of the same decomposition. Include sustained batches and repeat noisy results on a quieter host. For memory, collect runtime counters separately from timing.
5. For ergonomics, count lines with and without teaching scaffolding, but also record explicit provider names, type annotations, helper declarations, nesting, error messages and which invariants remain checked. Compare like-for-like functionality before adopting syntax.
6. Protect the current strengths. The original sample executables were the smallest as emitted, but toolchains package runtimes differently. Track stripped size, build time and specialization growth before adding mandatory machinery. Recheck simple numeric loops, packed arrays, negative typestate tests and deterministic failure behavior with every relevant change.

**Recommended first review.** Agree on word semantics and the unsigned formatter contract. Run the existing probes against production implementations. Then use the stack and histogram as two end-to-end tests of Fixed's core promise. A program states the operations it needs, and the compiler can justify an efficient implementation without changing observable behavior.
