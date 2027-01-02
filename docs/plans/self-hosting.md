# Self-hosting the compiler in Fixed

[Plans](README.md) · [Architecture](architecture.md) · [Incremental compilation](incremental-compilation.md) · [Moving the runtime into Fixed](runtime-into-fixed.md)

**Status: proposed, 2027-01-01.** Decisions D1–D5 are open and await owner approval before implementation starts.

**In short.** Move the compiler implementation from Scala 3 (75,292 lines across 18 packages) into Fixed itself, compiling natively via LLVM IR with no JVM or Scala dependency at build or run time. The compiler's acyclic package DAG ([`wiremap/model.txt`](../../wiremap/model.txt)) enables a strictly bottom-up, wave-by-wave port verified differentially against the existing 204 Scala suites and 564 `.fixed` corpus programs, culminating in a byte-identical 3-stage bootstrap (`stage2 == stage3`).

---

## 1. Baseline

Measured on the repository as of 2027-01-01:

| Component | Files | Lines | Notes |
|---|---:|---:|---|
| `source`, `stack`, `diagnostics`, `json`, `ast`, `core` | 10 | 2,257 | Foundation packages; leaf or `source`/`json`-only deps |
| `parsing` | 10 | 3,499 | Lexer, trivia, interpolation, parsers (7-file internal cycle) |
| `prover` | 10 | 2,943 | Logic + `props.lock` + **Princess** (`io.github.uuverifiers`, JVM/Scala 2.13) |
| `typer` | 92 | 19,588 | Names, types, effects, ranges, totality (76-file internal cycle) |
| `props` | 9 | 3,257 | Typed `prop`s → `prover` obligations (8-file internal cycle) |
| `qtt` | 15 | 5,040 | Quantities, linearity, resource ownership (9-file internal cycle) |
| `reports`, `specificity` | 8 | 2,155 | Effect/cardinality/prop reports, `W119` |
| `backend` | 92 | 29,061 | Core IR, lowering (`Lower` in 21 traits), analyses, LLVM emission (79-file cycle) |
| `packages`, `linker`, `driver`, `cli`, `fixed` | 30 | 7,492 | Package artifacts, linker/selector, phase driver, CLI, entry points |
| **Total Scala compiler** | **276** | **75,292** | Only 2 `var`s; ~342 local `mutable.` uses; `eo` optics/schemes |
| C/C++ runtime (`compiler/src/main/resources/runtime/`) | 4 | 3,779 | Stays C/C++ (memory, lanes, evidence, witnesses, OS primitives) |
| Fixed stdlib (`compiler/src/main/resources/stdlib/`) | 4 | 2,413 | Already Fixed (`prelude.fixed`, `io.fixed`, `stream.fixed`, `prelude.goals`) |

**What already works in favor of self-hosting:**

- **Cycle-free package DAG:** Every package dependency is explicit and enforced by `sbt architecture` ([`architecture.md`](architecture.md)).
- **Nearly pure code:** Only two `var`s exist in the entire compiler; `eo` (`Plated`, `Schemes`, `lens`) maps directly onto Fixed's derived `fold`/`map`/`para`.
- **Proven native speed:** [Moving the runtime into Fixed](runtime-into-fixed.md) and [Compiler performance](compiler-performance.md) (`rbset` at 1.00× C) show Fixed executes tree/text/array workloads at C speed.
- **Working packages and targets:** Multi-file packages (`fixed compile` / `fixed link`) and native + `wasm32-wasip1` compilation already work end to end.

---

## 2. What blocks self-hosting today

Five concrete gaps prevent writing and building the compiler in Fixed right now:

1. **Missing host/OS effects and runtime entry points.** [`io.fixed`](../../compiler/src/main/resources/stdlib/io.fixed) declares `Console` and `FileSystem`, but only `Console` (`printLine`, `readLine`, `readBytes`, `readAll`, `writeByte`) is wired in `Methods.scala`, `RuntimeCalls.scala`, and [`fixed_rt.c`](../../compiler/src/main/resources/runtime/fixed_rt.c). `FileSystem` has no implementation at all. [`fixed_rt.c`](../../compiler/src/main/resources/runtime/fixed_rt.c) defines `int main(void)` and hardcodes `exit(0)`: programs have no access to `argc`/`argv`, `stderr`, exit codes, environment variables, directory/temp/atomic-write/lock operations (`props.lock`), or subprocess execution (`clang`, `llvm-link`, `opt`, `llc`, `ld.lld`, `hipcc`, `rocminfo`).
2. **Princess SMT dependency.** [`Prover.scala`](../../compiler/src/main/scala/fixed/prover/Prover.scala) calls Princess (`build.sbt`: `io.github.uuverifiers %% princess`) for linear integer arithmetic, uninterpreted functions, Groebner multiplication, algebraic data types, and deterministic step budgets (`Timeout.check`). Princess is a JVM-only Scala 2.13 library.
3. **Compiler data structures missing from stdlib.** [`prelude.fixed`](../../compiler/src/main/resources/stdlib/prelude.fixed) provides `List`, `Array`, `String`, `Bytes`, `BitSet`, `BigDecimal`, and `Json`, but lacks persistent maps/sets (`TreeMap`/`TreeSet`, `IntMap`/`HashMap`), a growable `ByteBuf`/`StringBuilder`, signed arbitrary-precision `BigInt` (used heavily in `Obligation`, `Products`, `Witness`, `Constants`), and SHA-256 (used in `PropsLock`, `ArtifactJson`, `KeptRuntime`).
4. **Package-border gaps in the compiler itself.** [Feature matrix](../feature-matrix.md) cuts 7 and 12 record four gaps that affect multi-package compilers: **Gap 11** (package interfaces carry no refinements, `pub prop`, or arithmetic entries), **Gap 22** (anonymous capability return types across package borders fail with `B005`), **Gap 31** (default bodies in `pub cap` are omitted from interfaces), and **Gap 34** (double-release of a resource behind a capability bound).
5. **Compile-time scaling and internal file cycles.** A 4,001-line single file takes 2.3–6.2 s to check ([`incremental-compilation.md`](incremental-compilation.md)), and `Versions`/`Demands` still exhibit quadratic walks on large functions ([`compile-size-2027-01-01.md`](../baselines/compile-size-2027-01-01.md)). `typer` (19.6k LOC, 76-file cycle) and `backend` (29.1k LOC, 79-file cycle, 21-trait `Lower`) cannot be ported as monolithic single packages without blowing up compile times.

---

## 3. Architectural decisions (Phase 0)

Resolve these five decisions before starting Phase 1; record accepted choices in [`docs/decisions/`](../decisions/README.md) and update [`spec/`](../../spec/) where semantics change.

| # | Question | Options | Recommendation | Status |
|---|---|---|---|---|
| **D1** | How is Princess replaced in `fixed.prover`? | (a) Pure-Fixed solver for Fixed's fragment; (b) C FFI to Z3/cvc5; (c) External SMT-LIB2 subprocess | **Staged hybrid:** Define `effect Solver`. Use a temporary C/subprocess bridge during bring-up (Waves 3–7) while building a **pure-Fixed LIA + UF + ADT solver** with deterministic step counts and zero external dependencies. | Open |
| **D2** | What recursion policy applies to compiler passes (`W117`, [P13](../decisions/P13-recursion.md))? | (a) Strictly `fold`/`unfold`/worklists everywhere; (b) Allow `rec fn` + `with Diverge` everywhere; (c) Mixed | **Mixed:** Use derived `fold`/`para` for structural traversals (AST, `Type`, `Core.Expr`, `Obligation`) and allow `rec fn` + `with Diverge` for non-structural fixpoints (unification, demand/ownership fixpoints, parser recovery). | Open |
| **D3** | How are `typer` (19.6k LOC) and `backend` (29.1k LOC) structured in Fixed? | (a) 1:1 port as two large packages; (b) Split each into 4–5 acyclic sub-packages | **Split into 4–5 acyclic sub-packages each** (~2–5k LOC/package) so single-package incremental rebuilds stay fast and `Lower`'s 21-trait mixin disappears. | Open |
| **D4** | How is Fixed bootstrapped once Scala is removed? | (a) Checked-in/pinned `wasm32-wasip1` compiler binary; (b) Versioned native release binaries; (c) Checked-in LLVM IR | **Portable `wasm32-wasip1` bootstrap binary** (like Zig's Wasm bootstrap), reusing Fixed's existing WASI target so any OS/architecture bootstraps with only `clang` and a WASI runner, zero JVM. | Open |
| **D5** | How does the self-hosted binary access `fixed_rt.*`, `prelude.fixed`, and `prelude.goals`? | (a) Embedded as compile-time constants (plus serialized pre-typed prelude); (b) Loaded from an install directory beside the executable | **Embedded in the executable** (preserving single-binary distribution and cold-start parity with `target/native/fixed`). | Open |

---

## 4. Phased roadmap

### Phase 1 — Host/OS effects and runtime primitives

Extend `std.io` (or add `std.sys`), the backend's runtime-call lowering (`typer/Effects.scala`, `backend/Methods.scala`, `backend/RuntimeCalls.scala`), and [`fixed_rt.c`](../../compiler/src/main/resources/runtime/fixed_rt.c):

1. **Process & CLI (`effect Process`):**
   - Capture `argc`/`argv` in [`fixed_rt.c`](../../compiler/src/main/resources/runtime/fixed_rt.c) `main` and support non-zero exit statuses (`Process.exit(code: i32) -> !` or `main -> i32`).
   - Operations: `args() -> Array of String`, `env(name: String) -> is Optional of String`, `exec(cmd: Array of String, cwd: is Optional of String) -> ProcessResult` (capturing stdout, stderr, and exit code for `clang`, `llvm-link`, `opt`, `llc`, `ld.lld`, `hipcc`, `rocminfo`).
2. **Stream separation on `Console`:**
   - Add `print`, `eprint`, `eprintLine` to enforce stdout/stderr separation ([`spec/reports.md`](../../spec/reports.md) Rule RP5.5).
3. **Implement `effect FileSystem`:**
   - Operations: `readFile`, `readBytes`, `writeFile`, `writeBytes`, `writeAtomic` (temp file + atomic rename), `exists`, `isFile`, `isDir`, `mkdirAll`, `remove`, `createTempDir`, `removeTree`, advisory file locking (`flock`/`fcntl` for `props.lock`), and POSIX permission preservation.
4. **Target behavior:**
   - `wasm32-wasip1`: support `args`, `env`, `stderr`, `exit`, and `FileSystem` reads/writes (sufficient for emitting `.ll` files during bootstrap).
   - `amdgcn`: reject `FileSystem`/`Process` cleanly with `B004` (`FileSystem`: done 2027-01-01, Rule MM16.4).

**Gate 1:** A standalone Fixed CLI program builds via `fixed ship`, parses flags, reads/writes files atomically, prints diagnostics to `stderr`, invokes `clang`, and exits with the specified status code.

---

### Phase 2 — Compiler-grade standard library (in Fixed)

Build reusable stdlib modules outside [`prelude.fixed`](../../compiler/src/main/resources/stdlib/prelude.fixed) (keeping prelude check time unaffected for small user programs):

1. **Persistent maps and sets (`std.collections`):**
   - `TreeMap of (K, V)` and `TreeSet of K` via FBIP red-black trees (generalizing `bench/programs/recursion/rbset.fixed`).
   - `IntMap of V` and `HashMap of (K, V)` for symbol tables, type tables, and SSA maps.
2. **Growable buffers (`std.buf`):**
   - `ByteBuf` and `StringBuilder` backed by doubling `Array of u8` with FBIP in-place mutation when uniquely held, ensuring O(N) LLVM IR and JSON generation.
3. **Arbitrary-precision signed integers (`std.bigint`):**
   - Generalize the multi-limb natural arithmetic already in [`prelude.fixed`](../../compiler/src/main/resources/stdlib/prelude.fixed) (`$limb`, `$times`, `$fives`, `$less`) into signed `BigInt`.
4. **Hashing and text cursors (`std.crypto`, `std.text`):**
   - Pure-Fixed `sha256(bytes: Bytes) -> String` using `u32` `Bits` + `BitRotation`.
   - Zero-copy byte-cursor helpers over `String.bytes()` (`slice`, `startsWith`, `indexOf`, UTF-8 decoding cursor).

**Gate 2:** Differential tests against JVM `BigInt`, NIST SHA-256 vectors, and benchmarks confirming linear-time multi-megabyte LLVM IR emission and FBIP reuse counts via `--stats`.

---

### Phase 3 — Package-border and compile-time scaling readiness

Clear the language and build bottlenecks that a ~20-package compiler codebase exercises:

1. **Close package-border gaps** ([`docs/feature-matrix.md`](../feature-matrix.md)):
   - **Gap 31:** Export default method bodies of `pub cap` in `interface.json`.
   - **Gap 11:** Export refinements, `pub prop`, and arithmetic entries in package interfaces (where compiler packages expose them).
   - **Gap 22 & Gap 34:** Resolve cross-package anonymous capability returns (`B005`) and resource double-release behind bounds (or enforce concrete `data` types at internal compiler package APIs).
2. **Eliminate remaining compile-time quadratic hotspots:**
   - Optimize `Versions` and `Demands` walks identified in [`compile-size-2027-01-01.md`](../baselines/compile-size-2027-01-01.md).
   - Implement Step 5 (SCC body-level incremental checking) and, if `ship --dev` exceeds ~2 s on compiler packages, Step 6 (per-definition development compilation) of [`incremental-compilation.md`](incremental-compilation.md).
3. **Pre-typed prelude loading:**
   - Design a fast binary/Core serialization of the typed prelude (and `prelude.goals`) so the self-hosted compiler matches the cold-start latency of `NativeMain` (~42 ms for a 2-line check) without GraalVM heap snapshotting.

**Gate 3:** A 20-package synthetic Fixed project (~20k LOC total) compiles, links, and executes cleanly, with single-package edit-and-rebuild cycles under 2 seconds.

---

### Phase 4 — Bottom-up port of the compiler DAG

Create a parallel `compiler-fixed/` workspace organized into Fixed packages following [`wiremap/model.txt`](../../wiremap/model.txt). Port strictly bottom-up in seven waves. After each wave, drive the compiled Fixed package from the existing Scala MUnit test suite over JSON/CLI differential harnesses to enforce 100% parity before moving up.

| Wave | Fixed packages | Scala source replaced | Key design notes | Differential exit gate |
|---|---|---:|---|---|
| **1. Foundation** | `fixed.source`, `fixed.diagnostics`, `fixed.json`, `fixed.ast`, `fixed.core` | 2,257 LOC | Replace `eo` (`Plated`, `Schemes`, `lens`) with derived `fold`/`para` | Byte-identical JSON, diagnostic formatting, and cardinality reports |
| **2. Parsing** | `fixed.parsing` | 3,499 LOC | Byte-cursor lexer over `String.bytes()`; `effect Diag` for error recovery | Parse all 564 corpus files + `examples/` + `prelude.fixed`; identical ASTs & parse diagnostics |
| **3. Prover & Props** | `fixed.prover`, `fixed.props` | 6,200 LOC | **3a:** Port `Obligation`, `Laws`, `Products`, `Witness`, `Induction`, `PropsLock`, `props` behind `effect Solver` (backed by temporary SMT bridge). **3b (parallel):** Build pure-Fixed LIA + UF + ADT + enumeration solver | Identical `Proved`/`Refuted`/`Open` verdicts and counterexamples across `prelude.goals` and all 564 corpus files |
| **4. Typer** | `fixed.typer.names`, `fixed.typer.types`, `fixed.typer.check`, `fixed.typer.facts` | 19,588 LOC | Break the 76-file cycle into 4 acyclic packages; `effect Diag` + `effect Supply`; FBIP linear `TyperState` | Type-check all 564 corpus files + `examples/`; identical diagnostics, exit codes, and `props.lock` goals |
| **5. QTT & Reports** | `fixed.qtt`, `fixed.reports`, `fixed.specificity` | 7,195 LOC | Quantities, linearity, ownership tables, effect/cardinality/prop reports, `W119` | Identical `--explain-effects`, `--explain-cardinality`, JSON verdicts, and `E072`/`E085`/`W119` diagnostics |
| **6. Backend** | `fixed.backend.core`, `fixed.backend.opt`, `fixed.backend.mem`, `fixed.backend.emit` | 29,061 LOC | Replace 21-trait `Lower` with explicit state-threaded modules; `StringBuilder` IR emission | Equivalent LLVM IR on all 255+ compilable programs; identical `--explain-memory` and `--stats` counters on `bench/runtime/`; identical native/WASI/GPU outputs |
| **7. Packaging & CLI** | `fixed.packages`, `fixed.linker`, `fixed.driver`, `fixed.cli` | 7,492 LOC | `interface.json`/`body.json` codecs, import hashing, selector, lock files, `fixed` CLI | Full CLI parity (`check`, `compile`, `ship`, `link`, all flags, exit codes, native/WASI/GPU builds) |

---

### Phase 5 — 3-stage bootstrap, verification, and cutover

1. **3-stage fixed-point verification:**
   - **Stage 0:** Scala compiler (`target/native/fixed`) compiles `compiler-fixed/` → `fixed-stage1`.
   - **Stage 1:** `fixed-stage1` compiles `compiler-fixed/` → `fixed-stage2`.
   - **Stage 2:** `fixed-stage2` compiles `compiler-fixed/` → `fixed-stage3`.
   - **Fixed-point gate:**
     - `sha256(stage2.ll) == sha256(stage3.ll)` for every compiler package (and identical final executables).
     - `fixed-stage2` passes 100% of the corpus (564 `.fixed` files, matrix cuts, `examples/`, `bench/`, WASI, GPU, package-linking, import-hash, and runtime-counter checks).
     - `fixed-stage2` meets or beats `target/native/fixed` on compile time (~42 ms on 2 lines, ~324 ms on `mri_sense`) and stays within memory/stack bounds.

2. **Test runner and quality-gate migration:**
   - Keep language tests declarative (`.matrix`, `.fixed`, golden `.out`/`.diag`/`.stats`) and run them through a Fixed-native test runner (aligning with the planned `fixed test` command).
   - Replace `sbt architecture` with native Fixed package DAG enforcement (`fixed.json` rejects cycles by construction) and replace `scalafmt`/`scalafix`/`cpd` with Fixed-native checks as needed.

3. **Retiring Scala and bootstrapping without JVM:**
   - Freeze Scala compiler feature work once Stage 2 == Stage 3 is green in CI for a stabilization period.
   - Generate and pin the Stage-0 bootstrap artifact (per D4: portable `wasm32-wasip1` build of `fixed-stage2`, or versioned native releases) alongside a minimal `bootstrap.sh` (`stage0 → stage1 → stage2`, asserting `stage2 == stage3`).
   - Remove `compiler/src/main/scala/`, `build.sbt`, `project/`, and `scalafix/`; promote `compiler-fixed/` to `compiler/`; update CI, [`README.md`](../../README.md), [`spec/`](../../spec/), [`docs/`](../README.md), and [`site/`](../../site/docs/) in the same commit.

---

## 5. Risks and mitigations

| Risk | Why it matters | Mitigation |
|---|---|---|
| **Solver proof-strength drift** | Replacing Princess could leave previously proved range/invariant goals open, rejecting valid programs or keeping bounds checks | Capture every obligation across `prelude.goals` and the 564-file corpus as a solver regression suite in Wave 3; keep the Stage 3a solver bridge active until the pure-Fixed solver achieves 100% parity |
| **Compile-time scaling on 60–80k LOC** | Compiling the compiler itself will be the largest Fixed codebase by an order of magnitude | Split `typer` and `backend` into 2–5k LOC packages (D3); land `Versions`/`Demands` fixes and incremental Step 5 in Phase 3 before Wave 4 |
| **Native stack exhaustion** | Non-tail recursion uses native stack (16 MiB default; [Feature matrix](../feature-matrix.md) Cut 8) | Prefer derived `fold` (compiled iteratively for lists/trees) for deep AST/Core walks; configure a sufficient default stack floor for the compiler binary, matching [`Deep.scala`](../../compiler/src/main/scala/fixed/stack/Deep.scala) |
| **Scala/Fixed divergence during port** | Concurrent compiler feature work creates a moving target across 75k LOC | Port bottom-up with automated differential CI on every PR; freeze non-essential compiler features during Waves 4–6 |
