---
name: improve-test-coverage
description: Grow the tests of a weakly tested part of the compiler. Measures coverage and surviving mutants (stryker4s) of chosen source files, plans the smallest set of tests that closes the gaps, waits for approval, writes them and measures again. Use when asked to improve coverage, raise a mutation score or test a new file; to shrink or speed up existing tests use improve-test-leverage.
---

# Improve test coverage

The growing counterpart of `improve-test-leverage`; it uses that skill's files, so the two agree. Paths below
are in `.claude/skills/improve-test-leverage/`.

1. **Measure** (`phases/measure.md`). Run `qa.sh coverage` over the suites of the area. If the user named no
   file, list the files of the area with their coverage and ask which. Then `qa.sh mutate` for that file.
2. **Triage** the survivors (`phases/triage.md`, second list): what must be killed (behaviour), what is cheap,
   what is equivalent.
3. **Plan** the fewest tests (`phases/plan.md`). One property for a function, not one example for a mutant.
   To kill `<=` against `<`, a case must sit on the limit; to kill `filter` against `filterNot`, both outcomes
   must be asserted.
4. **Second reader.** For a plan of more than a few tests, give the plan, the source and the survivors to one
   agent (`compound-engineering:ce-testing-reviewer`): missed edge cases, cases that cannot reach the
   branch, examples that could be a property.
5. **The user approves the plan.** No test is written before.
6. **Write and evaluate** (`phases/execute.md`), at the cheapest level: typer or LLVM text before a shipped
   program. A new rule of `spec/` gets its near miss too.
7. **Consolidate** (`phases/consolidate.md`): fold the new tests with the old ones of the same function.
8. **Report** (`phases/report.md`), with coverage before and after.

If a test shows that the code is wrong, stop: report the bug and its smallest program. Do not pin wrong
behaviour in a test.
