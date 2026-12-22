---
name: test-fix
description: Close measured test gaps: kills surviving mutants and covers branches no test reaches. Use when a mutation or coverage report shows survivors that should be dead. Alias of improve-test-leverage.
---

# test-fix

Follow `.claude/skills/improve-test-leverage/SKILL.md`, phases 1 to 4, with this bias: measured gaps only: each candidate names the surviving mutants it kills. Marking a mutant equivalent, with its reason, counts as a fix.

Arguments (files, suites, `loop N`) pass through. Announce: "Using improve-test-leverage (test-fix)."
