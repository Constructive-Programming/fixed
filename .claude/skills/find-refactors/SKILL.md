---
name: find-refactors
description: List ranked refactorings of the compiler that remove lines or duplication and read better, with behaviour unchanged. Reads only; the user picks which one to try. Use in a clean-up, or when asked what to simplify next. Usage - /find-refactors [<directory>]
---

# Find refactorings

A candidate must have **all three**: fewer lines (not moved lines), fewer places to touch on the next change,
clearer to a new reader. It touches two files or more, or saves ten lines or more.

Scope: the argument, else ask for one directory under `compiler/src/main/scala/fixed` (`backend`, `typer`,
`prover`, `qtt`, `parsing`, `linker`, `cli`) and offer the largest. Announce: "Looking for refactorings in
`<scope>`; I will give a ranked list and change nothing."

## Passes, in parallel

`sbt cpd` already fails on 25 equal tokens, so plain copies do not exist. Look for what it cannot see:

- **A. Same shape, other names.** Traversals written again: a match over every `Trees`, `Type`, `Core` or
  `Formula` case that only recurses, where `subtrees`, `mapBranches`, `Core.lets` or an optic (cats-eo) does it.
- **B. Repeated idioms.** The same three-step expression in three places; look first for an existing helper.
- **C. Parallel definitions.** Two tables or matches that must list the same things (effects, members, integer
  types, runtime functions), where one can be derived from the other.
- **D. Threaded parameters.** The same three or more parameters passed through many functions; a context or a
  small case class may already exist.
- **E. Dead flexibility.** A parameter with one value at every call, a trait with one implementation, a type
  parameter with one use, an unused definition.
- **F. Tests.** Setup or assertions copied between suites. Redundant tests are for `/test-prune`.

Search by meaning with grepai where it is indexed, callers with its `trace` tools, exact text with grep. A pass
that finds nothing says so in one line.

## Rank

Merge overlaps. 1 to 3 points each for lines saved (under 10, to 40, more), places reduced (one file, 2 or 3,
4 or more) and confidence (needs a prototype, likely, clear).

| # | Name | Score | Files | Lines | Direction |
|---|---|---:|---|---:|---|

Below it, for each: what to try first to confirm or refute it, in two sentences. Give ranges where the saving is
a guess. End with: "Which one do you want to try?"

For the size of a signature or a data type use `cardinality-reduction`; for one diff, `/simplify`.
