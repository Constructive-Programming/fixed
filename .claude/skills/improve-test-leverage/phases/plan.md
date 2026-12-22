# Phase 3: plan, then the user decides

One row for each artifact:

| # | Change | Level and stage | File | Seconds | Mutants killed (file:line:col) | Tests it replaces |
|---|---|---|---|---:|---|---|

Check each row before showing it:

1. Can its cases reach the mutated branch? The most common miss.
2. For each kill: which assertion fails, on which input?
3. For each test it replaces: what else did that test guard (runtime, other mode, a rule of the spec)?
4. Does an existing table take it as a row?

Show the table and the expected totals (seconds, tests, lines), and **wait for the user's approval**.
