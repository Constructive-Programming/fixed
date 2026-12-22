---
name: test-prune
description: Shrink the test suite without losing a check: folds examples into properties or tables, merges and deletes redundant tests, and proves by mutation that no kill is lost. Use when the ask is only to make the suite smaller or faster. Alias of improve-test-leverage.
---

# test-prune

Follow `.claude/skills/improve-test-leverage/SKILL.md`, phases 1, 5 and 6, with this bias: pure reduction: fewer tests, fewer lines, fewer seconds, every kill held. Add nothing but the property or table a fold needs.

Arguments (files, suites, `loop N`) pass through. Announce: "Using improve-test-leverage (test-prune)."
