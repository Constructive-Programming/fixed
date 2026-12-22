---
name: improve-test-leverage
description: Shrink this compiler's test suite and its running time while it catches at least as much. Measures seconds per test and surviving mutants (stryker4s) for chosen source files, then moves tests up a ladder (example -> property -> table or corpus row), and ends every run with a mandatory consolidation. Use when asked to optimize, speed up, shrink or prune the tests, or to raise mutants killed per test line; to grow tests for a weak file use improve-test-coverage.
---

# Improve test leverage

Ask "which property, or which row of an existing table, kills the largest family of mutants?", then the
question every run must answer: **"which existing tests does that make redundant?"**

Announce: "Using improve-test-leverage (phase: <phase>)."

## What this repository's suite is

- One module with tests that count here: `compiler`, munit 1.0, about 1670 tests in 30 000 lines. There is
  no ScalaCheck: a property is a loop over small cases, exhaustive where it can be, else over
  `scala.util.Random` with a fixed seed (`parsing/CorruptionResilienceSuite`).
- **Time is the main cost.** The suite takes about 33 CPU minutes. Most of it is in the backend suites, which
  compile a program, run `clang` and run the result, often in several modes. A test has 30 s; the slowest ones
  need about 5 s alone, more on a busy machine.
- **Several builds of one program go through `EmitHarness.runs`**: builds with the same IR and flags are one
  executable, the others are built side by side, and a mode is analysed once for its test and plain build. A
  loop that calls `run` for each mode has none of this.
- **Suites run side by side** in one JVM (`Test / testForkedParallel`), the tests of a suite in turn. So a suite
  shares no file, directory or global state with another: `EmitHarness.dir` is the suite's own. One long suite
  sets the least time of a run; a new group of slow tests is better as a suite of its own.
- A test that ships a program costs seconds, one on the typer or the LLVM text costs milliseconds.

## The ladder

| Stage | Artifact | Here |
|---|---|---|
| 0 | example | one source string, one assertion |
| 1 | property | exhaustive over small values, or seeded random (`CorruptionResilienceSuite`) |
| 2 | row | one more row in a table, or a `compiler/src/test/fixed/modes/<name>.fixed` + `.expected`, which `ModesSuite.scala` runs in both modes |

A second axis, for time: **ship and run -> LLVM text -> typer**. Put a test at the cheapest level that still
fails under the bug. Several programs that only print can be one program with several lines.

## Objective

```
suite seconds        must fall, or be equal with more kills
suite test count     net change <= 0 in a run, or justified in the report
kills                no mutant goes from Killed to Survived: compare sets, never scores
```

## Phases

| # | Phase | File | Gate |
|---|---|---|---|
| 1 | Measure | [phases/measure.md](phases/measure.md) | |
| 2 | Triage | [phases/triage.md](phases/triage.md) | |
| 3 | Plan | [phases/plan.md](phases/plan.md) | **the user approves the plan** |
| 4 | Execute and evaluate | [phases/execute.md](phases/execute.md) | |
| 5 | Consolidate (always) | [phases/consolidate.md](phases/consolidate.md) | no kill lost, measured |
| 6 | Report | [phases/report.md](phases/report.md) | |

`loop N`: after phase 3, N accepted rounds of one candidate each (phase 4), then phases 5 and 6. Stop early
after two rejected candidates in a row.

Aliases: `/test-prune` (1, 5, 6), `/test-upgrade` and `/test-fix` (1 to 4).

## Guardrails

- Never weaken an assertion or delete a test only to lower a number.
- Not redundant, whatever the mutants say: a regression test that names a rule of `spec/` or a decision; a
  near miss (the program that must be refused, or must keep its check); golden files; the comparison with
  `props.lock`; a test of running in the other mode (`--no-specialise`), on the GPU or on wasm.
- Mutants see only Scala code. A test may guard the runtime (`runtime/fixed_rt.c`), the emitted code or
  memory use, which no mutant of `compiler/src/main/scala` shows. Read what a test asserts before deleting it.
- A mutant killed by timeout can survive the next run: do not count it.
- A mutant called equivalent needs a reason a reviewer can check.
- Only `compiler/src/test/` changes. A bug found on the way is its own commit.
- Work files under `/var/tmp/fixed-qa`, never `/tmp`. One `sbt` per checkout at a time.
