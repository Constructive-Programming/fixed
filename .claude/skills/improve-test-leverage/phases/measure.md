# Phase 1: measure

`scripts/qa.sh` does all of it. stryker4s is part of the build; the coverage plugin is not, and the script adds
it for its own run (`scripts/coverage-plugin.sbt`).

```sh
Q=.claude/skills/improve-test-leverage/scripts/qa.sh
$Q times backend.ArithmeticRunSuite                       # seconds of each test, slowest first
$Q mutate source/SourceFile.scala source.SourceFileSuite          # /var/tmp/fixed-qa/mutants.tsv
$Q coverage source.SourceFileSuite                           # coverage these suites give
```

- **Time.** Measure on a quiet machine (`uptime`); run what you compare side by side or in the same state. A
  uniform slowdown is load, not the code. In a suite, the first test includes the warm-up of the JVM.
- **Mutation: always a few files and the suites that guard them.** `SourceFile.scala` with its own suite is 49
  mutants in about a minute and a half, with three runners (`strykerConcurrency`). The whole compiler against the whole suite is not possible: each mutant would run
  minutes of tests. Pick suites that take seconds; a file guarded only by backend suites is a finding (move a
  test to a cheaper level first).
- A mutant that the chosen suites miss may be killed by another suite. Before calling it a gap, look for the
  callers of the code and add their suites to the run.
- String literals are not mutated (messages). `CompileError` mutants are normal and do not count.
- Keep the first `mutants.tsv` (copy it to `baseline.tsv`) and the first times: later phases compare with them.

Count tests with the `times` output, and test lines with

```sh
git diff --numstat -- compiler/src/test | awk '{a+=$1; r+=$2} END {print a-r}'
```
