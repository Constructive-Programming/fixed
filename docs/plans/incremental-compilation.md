# Incremental compilation

**Status: agreed, 2026-12-29. Steps 1 to 4 are built. The owner took all eight decisions in the table below. Steps 1 to 4 are built in order; steps 5 and 6 wait for the conditions they name.** The owner asked for a design of incremental compilation as a whole, of which a stored typed prelude is one part. Reviewed once for unneeded complexity, coherence, feasibility, scope and hidden assumptions; the findings are worked in.

**In short.** For the programs we have, the wait is not work repeated from the last compile. It is the JVM warming up, a proof's question built again although its answer is on disk, and `clang`. Steps 1 to 3 remove these. They make every compile faster and reuse nothing between two versions of a program. Steps 4 to 6 are the incremental part: packages, then bodies, then machine code.

## The problem, measured

One file is compiled from nothing each time: the JVM starts, the prelude is parsed and typed, every body of the program is typed, the whole program is lowered and specialised, `clang` compiles the C runtime and then the program.

Wall time in milliseconds, 16 cores with other work on them, the best of three, `38af010c`, with a `props.lock` from an earlier check. `warm` is a JVM that has compiled the same file several times, so its `ship` leaves out the runtime, which the process keeps.

| Command | JVM | JVM, archive and one compiler (`sbt launcher`) | JVM 25 AOT cache | JVM, warm | Native image | Native image with the typed prelude in it |
|---|---:|---:|---:|---:|---:|---:|
| check, 2 lines | 3,023 | 1,885 | 2,041 | 70 | 233 | **42** |
| ship, 2 lines | 3,613 | 2,324 | 2,550 | 150 | 613 | **425** |
| check, `mri_sense`, 251 lines | 4,027 | 3,291 | 2,851 | 490 | 687 | **403** |
| the same, first check, no `props.lock` | 6,119 | | | | | **1,263** |
| ship, `mri_sense` | 8,534 | 8,458 | 6,611 | 2,420 | 3,005 | **2,828** |
| check, 1,001 lines | | | | 1,218 | | **1,446** |
| check, 4,001 lines | | | | 4,625 | | **6,187** |

The last two programs are `mri_sense` repeated 4 and 16 times with other names. The copies do not call each other, so they say how cost grows with size and little about a real package of that size, which would have deeper calls and more rounds.

1. **Most of a small compile is the JVM warming up.** The prelude is about 0.2 s of it once the code is compiled.
2. **Most of a large check is goals that are already proved.** At 1,001 and 4,001 lines, 53 % and 67 % of a warm check goes to range goals whose results are in `props.lock`: the obligation is collected, rewritten for products (`Products.linear`, 36 % and 43 % alone) and printed, only to compute the key under which the answer is found. A prototype that remembers the answer by the obligation *before* the rewriting takes 0.6 s in place of 1.2 s, and 2.1 s in place of 4.6 s.
3. **A `ship` of `mri_sense` (2.8 s) is 0.5 s of checking, 0.95 s of our back end, 1.05 s of `clang` on the program and 0.3 s of `clang` on the runtime.**
4. **The level of `clang` on the program**, with the runtime at `-O2` and already compiled (step 3), `ship` in ms:

   | | Today | Runtime kept, `-O2` | `-O1` | `-O0` |
   |---|---:|---:|---:|---:|
   | `rbset` | 718 | 407 | 381 | **264** |
   | `registration` | 1,694 | 1,379 | 1,304 | **1,053** |
   | `mri_sense` | 2,967 | 2,659 | 2,434 | **1,783** |

   All 31 benchmarks give the right result at each level. Of those that run longer than 20 ms, the median runs 4.1 times longer at `-O0` (at most 15 times, `mri_sense`) and 1.02 times at `-O1` (at most 1.4).

   A build without clones (`--no-specialise`) is slower to make, not faster: 3.8 s against 2.9 s for `mri_sense`.

## What others do

| | Unit | What we take | What we leave |
|---|---|---|---|
| **Rust** | a query (the type of this item, that body) [R1] | the stop where a result comes out unchanged; stable names in place of indices; positions kept out of what is compared | a graph of all queries: its fingerprints are "the main reason why incremental compilation can be slower than non-incremental" [R1] |
| **Rust, "relink, don't rebuild"** (a proposal) | a crate, by the hash of its public interface [R3] | the goal, for our packages (step 4) | |
| **Zig** (from a forum thread [Z1]) | a declaration, or the body of a function, by the hash of its source | the body as a unit apart from its signature | patching the executable in place |
| **Unison** | a definition, by the hash of its tree with each name replaced by the hash of what it names; a cycle is hashed as one [U1] | results kept by content; a cycle as one unit | hashes that contain hashes: any change then reaches everything above it, so an unchanged result stops nothing [B1] |
| **Blood** (anomalyco) | not documented; its site says a changed body leaves callers alone and a changed signature rechecks direct callers [L1] | the standard library comes processed, inside the compiler [L2] | the 0.2 s for a one-line change in 3.6 million lines [L4], which has no machine or method |
| **Blood** (jkindrix), another language of that name | a definition, by content | its lesson: hashes built on internal positions "change when an unrelated definition is added to the file" [L5] | |
| **Lean 4** | a file | a prelude mapped into memory in the form it is used in [N1] | |
| **OCaml** | a module | a development build that does not look into other modules, and a release build that does [O1] | |
| **Scala (Zinc), Swift** | a file [S1], [W1] | explicit types at the edge of a unit, which Fixed has; "be conservative" about dependencies | |

Not read: the Zig team's article of July 2026 (the site refused the request).

## What stands in the way of reuse

- **Bodies speak to their callers.** The parameter and result types of a function are as written. Its row is not quite: a private function loses the declared effects its body cannot perform (`spec/effects.md` Rule E3.6.e.3). Typing also learns the summary of a builder, the table of effects and the sizes a type keeps, and it uses laws that hold only if the bodies of all satisfactions uphold them (`BuilderFacts`).
- **Names are numbers.** Symbols are numbered in order of declaration, positions are offsets in the file, types are held by the identity of the tree. An added `let` renumbers what follows it, and the variables of a range goal are spelled with that number, so an edit renames the goals after it. **A function of two lines added near the top of `mri_sense` leaves none of its 265 recorded goals usable**: the next check costs 1,263 ms, not 403.
- **Phases read more than their input.** `props.lock` is read while typing; the ownership contracts of dependencies come through a dynamic variable; Princess keeps global caches.
- **The phases after typing walk the typed tree of every body**: totality, props, quantities, linearity, ownership.
- **An error anywhere hides messages elsewhere**, since a compile stops at the first phase with errors.
- **The interface of a package changes with every edit of it.** Its hash covers the sources, the bodies and the LLVM IR, although Rule CM6.7 says that a changed body is not an ABI change, except for an importer that cloned it.
- **The back end reads the whole program**: demands, closures by where they can flow, fusion, clones under one budget.

## The steps

### Step 1. A proved goal costs a lookup (built, 2026-12-29)

The answer to a goal is recorded under the obligation as the typer states it, before `Products` and `Laws` rewrite it, with its variables named by the order in which they appear. Then an answer is found without building the question the prover is asked, and an edit does not rename the goals below it (`spec/properties.md` Rule P7.1.b, *Keys of range goals*). Since the rewriting uses the lemmas of the prelude, and laws of the program where the goal needs them, their hash is part of the key.

It makes `props.lock` survive an edit, which it did not, halves a large check, helps the JVM form as much as the native one, and needs nothing else on this page. The keys of `props.lock` change: each file proves its goals once more. The prover is given the new names too, since its step count can depend on names; the verdicts of the corpus are compared before and after.

**The lock is read once per check, and only the records of the file being checked are parsed.** One lock serves a directory, and a check read all of it several times, verified every record and wrote it again. With 8,488 records of other files beside it, a file of two lines took 811 ms in place of 71. The lines of other files are kept as text, and the lock is written only if something changed. An index inside the lock was considered and left out: a check needs all the goals of its file, a merge makes offsets stale, and a stale index could hide a counterexample.

**Performance review, 2026-12-29.** A check in milliseconds by a native image with the typed prelude in it, before (`05ffc135`) and after, the best of five (of three for 4,001 lines), 16 cores with other work on them:

| Check | Before | After |
|---|---:|---:|
| 2 lines | 49 | 43 |
| 2 lines, 8,488 records of other files in the lock | 829 | **51** |
| `mri_sense`, with its lock | 4,106 | **1,323** |
| `mri_sense`, first check, no lock | 4,810 | 1,739 |
| `mri_sense`, after a function of two lines is added near its top | 4,970 | **1,325** |
| 1,001 lines, with its lock | 1,472 | **553** |
| 1,001 lines, no lock | 4,710 | 924 |
| 4,001 lines, with its lock | 6,001 | **2,379** |

- After that edit all 79 recorded goals of `mri_sense` are found again; before, none of 242. There are fewer records because goals that differ only in names are one, and because the forms that the prover is asked are no longer recorded.
- The 263 programs of the corpus give the same messages from no lock and with their lock, and the 255 that compile give the same LLVM IR, byte for byte.
- **`mri_sense` missed its target of 0.5 s, and not because of proofs.** On 2026-12-28 it was written with nested folds in place of recursion (`05ffc135`), and its check went from 0.4 s to 4.1 s. Its goals were asked for 6,801 times, of which 559 are different: the typer typed the same lambdas about 33 times. The next section says why, and what was done.
- An open goal with products may ask the prover for a form again that it was asked for on the last compile, where another form ran out of budget. No program of the corpus has such a goal.

#### Each lambda typed once (built, 2026-12-29)

Three causes, each multiplying the others:

1. **The accepted candidate was typed twice.** `x.fold(…)` has several members to choose from (Rule 6.2.b of `spec/type_system.md`). Each was tried on the arguments, and the winner typed again so that the type table holds its typing. Each level of nesting doubled the work. The last one tried is no longer typed again.
2. **A candidate that cannot fit was tried.** `Maybe` has `Folding.fold(init, (acc, x) -> …)` and `Optional.fold((x) -> …, () -> …)`. A lambda with another number of parameters than the function type in its place never fits, so such a candidate is left out before its arguments are typed (`typer/Choice.scala`). Six folds in each other asked for 5,384 goals and now ask for the 10 that one alone does.
3. **One round for each link of a chain of calls.** A function that declares `DivideByZero` and does not perform it loses it at the end of a round, and only the next round showed that to its caller: ten rounds for `mri_sense`, each of which types the whole program. The effect summary table now says it at the call, in the same round (`spec/effects.md` Rule E3.6.e.4).

The same check in milliseconds by a native image, before this and after, the best of five (of three for 4,001 lines), with other work on the machine:

| Check | Step 1 | Now |
|---|---:|---:|
| 2 lines | 42 | 41 |
| `mri_sense`, with its lock | 1,390 | **324** |
| `mri_sense`, first check, no lock | 1,816 | 722 |
| `mri_sense`, after an edit near its top | 1,384 | **324** |
| 1,001 lines, with its lock | 577 | 500 |
| 1,001 lines, no lock | 969 | 899 |
| 4,001 lines, with its lock | 2,479 | 2,294 |

The 263 programs of the corpus give the same messages as before, from no lock and with their lock. The programs of 1,001 and 4,001 lines are the recursive form of `mri_sense`, without nested folds.

What is left: two candidates that both fit by the number of parameters are still both tried, and each round still types every body. The second is step 5's subject.

### Step 2. The compiler as a native image, with the typed prelude in it

GraalVM's `native-image` compiles the compiler ahead of time and stores the objects made while building it in the executable. If the build runs `TyperPhase.prelude`, the typed prelude is in the executable, as Lean's `.olean` files are mapped into memory. This is the stored prelude, without a format, a reader, or a question of when it is stale.

**Built, 2026-12-29:** `sbt nativeImage` writes `target/native/fixed` (52 MB, about two minutes on this machine). Its entry point, `NativeMain`, compiles an empty program while the image is made, so whatever a compile prepares first is in the executable, the typed prelude before all.

- **A missing lookup cannot pass as an open proof.** The first trial had one: a method that Princess's cache was emptied through was not registered, every proof failed, and programs were refused that the JVM accepts. That call (`Prover.clearCaches`) no longer goes through reflection, and the executable ends at once with the name of what is missing. Tried by putting the old call back: exit code 172 and the method's name, in place of refused programs.
- **Classes from an older Scala** (`cats-core`) keep the offset of a field in a static field, and the offset in the image is another. A wrong one would be silent, so the build finds these classes (`project/FixedNative.scala`) and has them initialised at run time. The list of fields behind lazy values that the first trial generated is not needed: GraalVM finds them itself.
- **CI builds it and compares it with the JVM** (`NativeImageSuite`, job `native image`), from no lock: exit code, output, `props.lock` and LLVM IR of the 263 programs of the corpus, one of the eight reports on each, and executables, a WebAssembly module, two packages with their link, and usage errors. Every file is the same byte for byte, the executables too.
- **What an executable needs, decided 2026-12-29** so that one can be published:
  - **Processor: any x86-64** (`-march=compatibility`), as for the programs that `ship` builds. The default asks for x86-64-v3, processors since about 2013. `compile` of `01_basics`, `registration` and `mri_sense` takes 1.4 to 4.7 % more instructions than at that level, and about 5 % more time on a loaded machine. The level between, x86-64-v2, is no better.
  - **C library: glibc 2.34** (August 2021: Debian 12, Ubuntu 22.04, RHEL 9). It needs `libz` too. A build on glibc 2.43 needs no more than that, and `NativeImageSuite` fails if one does.
  - **Licences: none stands in the way.** The libraries are under Apache-2.0, MIT, BSD-3-Clause and the licence of CUP, and GraalVM and its JDK under GPL-2.0 with the Classpath Exception. Their notices have to go with the executable: `sbt nativeImage` writes them to `target/native/licenses` and fails for a library that `THIRD_PARTY_LICENSES.md` does not name.

**A process that stays alive** is the alternative. It is faster on large checks (4.6 s against 6.2 s at 4,001 lines) and slower to first use, and it brings a protocol, a lifetime, and a compiler that can be older than the one on disk. An editor will want one later; nothing here is in its way.

### Step 3. A cheaper `ship`

- **The runtime's bitcode is kept** in `~/.cache/fixed/<hash>.bc`: 0.3 s less on every `ship`. The hash is over the preprocessed runtime (`clang -E`, 30 ms, which covers the system headers), the version of `clang` and the flags. A build for `--cpu=native` is kept too: `clang -v` prints the processor that it found, and that is part of the hash. The file is written under another name and renamed. It is always safe to delete, and nothing else goes into the directory.
- **The other intermediate files** (owner's TODO of 2026-12-28, built 2026-12-29): `ship` wrote `<out>.ll`, `<out>.rt.bc`, the runtime's source and its headers beside the output. They are now in a directory of the build's own under `$TMPDIR`, removed at the end, also when the build fails. The executable is the same byte for byte. `--save-temps` puts them beside the output, for a look at the IR and for the scripts in `bench/comparison` that link it again.
- **`ship --dev`** compiles the program with `-O0`: 24 to 35 % less than with the runtime kept alone, for programs that run about 4 times slower, 15 at worst. The default stays `-O2`.

Both together bring `ship` of `mri_sense` from 3.0 s to 1.8 s.

**Built, 2026-12-29** (`KeptRuntime`). `ship` in ms with the native image, best of five on a loaded machine:

| | Nothing kept | Runtime kept | `--dev` |
|---|---:|---:|---:|
| 20 lines | 587 | 201 | **165** |
| `rbset` | 820 | 437 | **274** |
| `registration` | 1,812 | 1,371 | **924** |
| `mri_sense` | 3,509 | 3,313 | **2,165** |

- **`mri_sense` takes longer than when the plan was written**, since it is now written with nested folds. Most of it was our back end, which `--dev` does not help. The back end computed the type of the same field, and the type that satisfies the same bounds, again at each use. It now computes each once: `compile` of `mri_sense` went from 2.9 s to 1.4 s and that of `registration` from 0.88 s to 0.69 s, with the same code for all 262 programs of the corpus. What is left in the profile is spread evenly. The table has the times after this change. `mri_sense` is still over the target of 2 s (D1).
- **Functions that call each other last took a frame for each call at `-O0`.** Three programs of the corpus stopped with a stack overflow. Only `clang`'s optimiser had made these calls jumps. The compiler now emits them so that they are jumps at every level (`spec/memory_management.md` Rule MM6.5). At `-O2` 30 of the 31 benchmarks are the same file byte for byte, and the other runs the same number of instructions.
- **One program of the corpus still behaves differently.** Of the 255 that ship, 254 give the same output and exit code with `--dev`. `frame_calls` has a recursion of 3,000,000 levels that is not in tail position. `clang -O2` happens to turn it into a loop; with `--dev` it needs `FIXED_RT_STACK=512`.

### Step 4. An importer stays valid until what it reads changes

Today a comment added to a library makes `link` refuse every package compiled against it (`L001`), although Rule CM6.7 says that such a package need not be compiled again. The interface gets a second hash, over what the compile of an importer reads: the exports, with the facts taken from bodies that are part of them (ownership contracts, effects), and nothing of the sources, the bodies or the code. An importer records that hash, and staleness compares it. `link` reads the code of every package, as today, so it always takes the current bodies.

The compile of an importer reads no bodies today. Once it clones one (Rule CM7.3), it records the hash of that body too.

This is the first step that reuses work after an edit. It saves little time now, since a small package compiles in 50 ms; what it removes is the need to compile every importer again, in the right order.

**Built, 2026-12-29** (Rule CM7.1.a). The importer is given a copy of the interface without what comes from sources and bodies, and the hashes are computed from that copy. So it cannot read something the hashes miss, and nobody keeps a list in step by hand.

There is one hash for each public declaration, and an importer records those of all of them. So one more declaration makes nobody stale, and the message names the one that changed. An importer does not record which declarations it uses: a change to one that it never names still makes it stale.

- **Two additions do make importers stale**, because an old importer would be wrong. One is a satisfaction of a capability from elsewhere for a type they know: they derived `show` themselves, or do not release the value. The other is a public type that takes a name an existing signature uses.
- **Some changes to a body make importers stale**, as they must: one that changes which arguments the function keeps, or which members of a bound it needs, since the caller does its part of both.
- **Packages compiled before this** are refused and must be compiled once more: the record has a new form.

`ImportHashSuite` changes 28 items one at a time that make an importer stale and 13 that do not. It links an old importer with a new body, with a library that has more of everything, and with a new layout. All programs of the package matrix also ran with an application compiled before its library got more types, capabilities and functions; that check was done once.

### Step 5. Bodies checked once

For a package too large to check at once. The outline, so that nothing before it goes the wrong way:

- **The unit is a group of functions that call each other** (a strongly connected part of the call graph), checked after the groups it calls. A cycle is always solved from the start, never from old facts.
- **Its key** is the hash of its bodies with relative positions, one hash for the whole package, and the facts of the groups it calls. The hash for the package covers all signatures as written, constants, predicates, props, and the facts that belong to no single function (laws, equalities, own sizes). The prover's version and budget are in it too.
- **The calls of a group are known only after typing it**, so the list from the last check is kept with the entry and tested first.
- **The result** is messages by phase, facts, goals for `props.lock`, and for each later phase what it needs of the body.
- An edited signature checks the whole package again. Splitting the package's hash by name can come later.

**Starts when** a real package takes more than a second to check after steps 1 and 2. None does. It needs its own plan.

### Step 6. Machine code per definition, for development builds

A development build would compile each function once, against the fixed convention that Rule CM6.3 gives public functions, and link. A changed body is then one function compiled and one link. It gives up inlining across functions, the runtime's fast paths included, so its programs may be slower than those of `-O0`, which still have clones.

It does not wait for step 5, since `ship` is already the longer wait. **Starts when** `ship --dev` is too slow for a program someone works on. It needs its own plan.

### Not proposed

- **Keeping the output of whole commands.** After step 2 a repeated check costs 0.05 to 0.4 s, and a key would have to name every input of a command: `props.lock`, the paths, the tools, the environment. A forgotten one gives a wrong answer. `a + b` can pass the checked program from stage to stage in one process.
- **A graph of queries** as in Rust, and **patching the executable** as in Zig.

## How it stays right

- What is kept is found by the hash of all that made it, or not found. No step has entries to invalidate.
- `props.lock` stays the only record of proofs, and `--no-prop-cache` still proves everything again.
- For each input in a key there is a test that changes it alone.

Each step changes its documents with it: step 1 the key in `spec/properties.md`; step 2 README and *Getting started*; step 3 the README's flags; step 4 `spec/compilation_model.md` §6 and §7.

## Decisions

| # | Question | Recommendation |
|---|---|---|
| D1 | What is fast enough? | A small file checked in 0.1 s, `mri_sense` in 0.5 s, and shipped for development in 2 s. No target for large packages until there is one. **Agreed, 2026-12-28** |
| D2 | Are goals recorded by the obligation as stated, at the price of proving each file once more? | Yes, first, with the lock read once and for one file. **Agreed, 2026-12-28**, with a performance review when it is done |
| D3 | Native image or a process that stays alive, and who gets it? | Native image; Linux x86-64 first; the JVM form stays supported everywhere else. **Agreed, 2026-12-28**: GraalVM; Scala Native was considered, and Princess has no build for it |
| D4 | Is the runtime's bitcode kept in `~/.cache/fixed`? | Yes, and nothing else. **Agreed, 2026-12-28** |
| D5 | Is there a development `ship`, and at which level? | `ship --dev`, `-O0`; the default stays `-O2`. **Agreed, 2026-12-28** |
| D6 | Do packages get a hash of their public surface? | Yes, after steps 1 to 3. **Agreed, 2026-12-29** |
| D7 | Is the outline of step 5 right, and does it wait for a package that takes a second? | Yes to both. **Agreed, 2026-12-29** |
| D8 | Does machine code per definition wait for `ship --dev` to be too slow? | Yes. **Agreed, 2026-12-29** |

## Sources

- [R1] <https://rustc-dev-guide.rust-lang.org/queries/incremental-compilation.html>
- [R3] <https://goals.rust-lang.org/2025h2/relink-dont-rebuild.html>
- [Z1] <https://ziggit.dev/t/how-zig-incremental-compilation-is-implemented-internally/3543>
- [U1] <https://www.unison-lang.org/docs/language-reference/hashes/>
- [B1] Mokhov, Mitchell, Peyton Jones, *Build Systems à la Carte*, §4.2.4, <https://www.microsoft.com/en-us/research/wp-content/uploads/2018/03/build-systems.pdf>
- [L1] <https://blood-lang.org/>
- [L2] <https://raw.githubusercontent.com/anomalyco/blood/dev/docs/blood-defaults.md>
- [L4] <https://raw.githubusercontent.com/anomalyco/blood/v0.0.19/README.md>
- [L5] <https://raw.githubusercontent.com/jkindrix/blood/main/docs/KNOWN_LIMITATIONS.md>
- [N1] <https://lean-lang.org/doc/api/Lean/CompactedRegion.html>
- [O1] <https://ocaml.org/manual/native.html>, <https://dune.readthedocs.io/en/stable/reference/dune-workspace/profile.html>
- [S1] <https://www.scala-sbt.org/1.x/docs/Understanding-Recompilation.html>
- [W1] <https://github.com/swiftlang/swift/blob/main/docs/DependencyAnalysis.md>
