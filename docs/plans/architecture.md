# Architecture of the compiler

**Status: the packages are built and checked, 2026-12-30**, by the owner's decisions of that day ("Decisions"). What is left is inside the packages
("Left to do"). The uses are those of the compiled classes, so a use without an import counts too.

## The packages

Each package may use those that its rule in `wiremap/model.txt` names, and the compiler has no circle of packages. It is a tree with shared branches and not a line: `parsing`, `core`
and `prover` do not know one another, and neither do `props`, `reports`, `specificity` and `backend`.

| Package | What it is |
|---|---|
| `source` | source files and positions in them |
| `stack` | a thread with a large stack, for deep recursion |
| `diagnostics` | errors and warnings: codes, messages, suggested edits |
| `json` | reading and writing JSON |
| `ast` | the untyped trees |
| `core` | types, symbols, capabilities |
| `prover` | logic alone: terms, goals, laws, their proof, and the verdicts kept in `props.lock` |
| `parsing` | from text to trees |
| `typer` | names, types, effects and ranges |
| `props` | the `prop`s of a typed program, turned into goals for `prover` |
| `qtt` | quantities and ownership |
| `backend` | from a typed program to LLVM IR |
| `reports` | the reports on effects, cardinality and `prop`s |
| `specificity` | the warning `W119`, which checks the signature it suggests |
| `packages` | the files a compiled package ships |
| `linker` | the link step: which version of each function goes into the program |
| `driver` | the phases and their order; no other package knows them all |
| `cli` | the command line |
| `fixed` | the entry points `Main` and `NativeMain` |

The [architecture page](https://fixed.constructive.dev/compiler/architecture.html) of the site shows what each uses, as a diagram and a table. The site build makes both from
`wiremap/model.txt`, and takes what a package is from the table above.

## Before and after

| | Commit `825e40b0` | Now |
|---|---|---|
| Packages in one circle | 10 of 12 | none |
| Files in the largest circle | 187 of 250, 56,282 lines | 79 of 258, 26,256 lines, all in `backend` |

## What made the circle, and what changed

1. **`CompilationUnit` held the results of all phases, and every phase took it.** A phase now takes what it reads: `typer.Program`,
   `qtt.Quantified` or `backend.Checked`, each an extension of the one before. `CompilationUnit` is in `driver` and implements them. `Phase` is gone.
2. **`SpecificityVerify` compiled a changed program from inside the typer.** It is in `specificity`, with all of `W119`.
3. **`linker` and `packages` took records of the command line and an exit code of `Main`.** Their commands are in `cli`; the exit code belongs to `Diagnostic`.
4. **`TyperPhase` ran `qtt.Ownership`**, and it asks for the laws that props state. The driver passes both in, as `Later`; the typer names what it needs in the trait `PropEvidence`.
5. **`prover` was two things.** The logic stayed. What reads typed programs is `props`. The laws of `Integral` that a range goal rests on are read
   of the prelude's text (`typer/IntegralLaws.scala`); a test in `IntegralSuite` holds them equal to those of the typed props.

`util` is split into `source`, `diagnostics`, `json` and `stack`. `core` does not use `ast`: the props of functions that make capabilities are in `TyperState` and not in the symbol table.

## How it is enforced

`sbt architecture`, a part of `sbt check`, so of the pre-commit hook and CI (`project/FixedArchitecture.scala`). It fails if

- a package uses one that its rule does not name; the message gives two classes as an example;
- packages use one another in a circle, whatever the rules say;
- a package has no rule;
- `wiremap/model.txt` or `wiremap/evidence.txt` is not what the code gives. `sbt architectureUpdate`, a part of `sbt fix`, writes both and keeps the rules.

There is no list of exceptions. Who breaks a rule changes the code, or changes the rule where the reviewer sees it.

The files are those of [Wiremap](https://github.com/ghostdogpr/wiremap), with one departure that is a convention of this repository: a node is a package and not a deployed service, and `call` means "uses".
`wiremap check` passes on them, and Wiremap draws the map and compares two versions of it. The check does not need Wiremap: it does not read code, and with a wrong import added
to a source file it reported nothing.

## How other sbt projects do it

| Way | What it gives | For this compiler |
|---|---|---|
| sbt projects with `dependsOn` | the norm (zinc has many). The Scala compiler rejects a wrong use | possible since the packages have no circle; costs a build with a project for each package |
| [layers-dotty-plugin](https://github.com/lolgab/layers-dotty-plugin) | a compiler plugin for Scala 3: an object per package says what it may use | nearest to ours; young, and it draws no map |
| [acyclic](https://github.com/com-lihaoyi/acyclic) | a circle of files or packages is a compile error | no release for our Scala version |
| [ArchUnit](https://www.archunit.org/userguide/html/000_Index.html) | rules as tests over class files, with a store of old violations | made for Java; ours needs no store |

## Decisions

Owner's, 2026-12-30:

1. Wiremap's model with a check in `sbt check`, after a look at what other sbt projects do.
2. A tree and not a line; `util` split; `core` without `ast`.
3. No exceptions: the code is changed at once until it conforms.
4. The order of the five corrections above.

## Left to do

- **`Lower` is one class in 21 files**: 20 traits, and each sees the whole. The limit of 1,000 lines for a file is met, and says nothing of it.
- **The circles of files inside a package**: 79 files in `backend`, 76 in `typer`, 9 in `qtt`, 8 in `props`, 7 each in `prover` and `parsing`. The check does not see them.
- **Plain data lives in the file of what coordinates it**: `Analysed`, the result of the backend's analyses, is in `Backend.scala`, so each analysis that reads it depends on the whole backend.
- **sbt projects** for the lowest packages, if a check in `sbt check` proves too late.
