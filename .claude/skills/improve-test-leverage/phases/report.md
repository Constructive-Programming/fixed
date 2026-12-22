# Phase 6: report

Run the whole suite once (`sbt test`, three to five minutes; CI runs `sbt check test`). Then:

| Metric | Before | After |
|---|---:|---:|
| seconds of the suites touched | | |
| tests | | |
| test lines | | |
| mutants killed / survived in scope | | |

- One row for each candidate, accepted and rejected: predicted, measured, verdict.
- Tests deleted, each with what covers it now.
- Survivors left, each `equivalent` (reason), `guarded elsewhere` (suite) or `open`.
- If tests or seconds grew: why.
