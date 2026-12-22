---
name: spec-interview
description: Interview the user about a piece of work, then write a self-contained work order that a fresh agent can build and verify without more questions. Use before a non-trivial change, to stop drift between what was asked and what is built. Usage - /spec-interview [<feature-name>]
---

# Spec interview

Output: `docs/plans/<feature-name>-order.md`, a **work order**. It is not part of `spec/`, which specifies the
language; an order that changes the language lists the rules of `spec/` it changes.

Announce: "Starting the interview. A few rounds of questions, then the order for your review, before any code."

## Rounds, at most three

Use AskUserQuestion. Skip what the user, the plans in `docs/plans/` or the code already answer. Options must be
real alternatives for this feature, not placeholders.

1. **What and where.** The problem it solves; the area: language and typer, prover, backend and runtime,
   prelude, tools (CLI, linker), tests, docs.
2. **Scope and limits.** What is explicitly out. What must not change: rows in signatures, golden files,
   memory layout, compile time, the benchmarks. For a change of the language, whether the owner has decided it
   (`docs/decisions/`), or decides it now.
3. **Acceptance**, if still open. The command that proves it: a suite, a `modes/` program with its expected
   output, a benchmark with a number. "When it works" gets one question back: which command shows it?

What stays unclear is written as `TBD: <question>` where it belongs.

## The order

```markdown
# Order: <feature>

## Goal
One paragraph: the problem, and what success looks like to the user.

## In scope
- files, rules and behaviours to create or change

## Out of scope
- what a reasonable engineer might assume is in, and is not

## Acceptance
sbt "compiler/testOnly fixed.<suite>"      (runnable, with the result expected)

## Constraints
- or "None known"

## Documents
- rules of `spec/`, plans in `docs/`, pages in `site/` that change with it (CLAUDE.md: same change)

## Interface
(only where a signature or a syntax is fixed)
```

Say what, not how: algorithms and internal names are the implementer's.

Show it and ask: "Does this say what you want? Confirm, or tell me what to change." Write the file after the
confirmation, then stop. Implementation is another request; `/diff-vs-spec <path>` checks it afterwards.
