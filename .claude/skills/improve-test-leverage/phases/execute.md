# Phase 4: execute and evaluate, one candidate at a time

Read a neighbouring suite first and write like it: munit `test("Rule S4.16.e: …")` with the rule in the name,
helpers that exist (`compileCode`, `EmitHarness.ir`, `Backend.ship`), no mocks. Delete what the candidate
replaces in the same change.

Evaluate each candidate:

1. `sbt "compiler/scalafmtOnly <file>" "compiler/testOnly fixed.<suite>"` passes (paths relative to `compiler/`).
2. `qa.sh times` on the suite: the seconds before and after.
3. `qa.sh mutate` with the same files and suites as the baseline, then

   ```sh
   cd /var/tmp/fixed-qa
   with() { awk -F'\t' -v s="$1" '$6 ~ s' "$2" | cut -f1-5 | sort; }
   alive='Survived|NoCoverage'
   comm -12 <(with Killed baseline.tsv) <(with "$alive" mutants.tsv)     # kills lost: must be empty
   comm -12 <(with "$alive" baseline.tsv) <(with Killed mutants.tsv)     # kills gained
   ```

   The key holds the column: two mutants of one line can have the same replacement.

**Accept** if no kill is lost and it saves seconds, removes tests or kills a mutant. **Reject** otherwise:
undo your own edit and note predicted against measured in `/var/tmp/fixed-qa/rejected.md`, so it is not tried
again. A predicted kill that did not happen is explained before you go on.

Commit each accepted candidate by itself, with the user's agreement to commit:
`test(<scope>): <candidate>`, at most 72 characters. The doc-sync hook wants `Docs: none` in a commit that
changes only tests.
