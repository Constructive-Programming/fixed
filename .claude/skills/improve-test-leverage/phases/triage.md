# Phase 2: triage

Two lists, each sorted by what it pays.

**Slow tests** (from `times`). For each: what does it assert, and at which level would the same bug still show?

| Cause | Move |
|---|---|
| Ships and runs a program to check a property of the emitted code | Assert on the LLVM text (`EmitHarness.ir`) |
| Ships many small programs, one after the other | One program that prints a line for each case |
| Runs every mode where the mode cannot matter | One mode, with the reason in the test |
| Compiles the same program again | Share the compiled result in the suite (`lazy val`) |
| Large input, no larger effect | The smallest input that reaches the branch |
| Ships and runs, and must (abort codes, leaks, memory) | Leave it |

**Survivors** (`Survived`, `NoCoverage`). Read the source around each one; do not guess from the line number.

| Tier | Artifact | When |
|---|---|---|
| 1 | a row in an existing table or corpus | the path is exercised, not for this shape |
| 2 | a property | an invariant holds over a small domain; its cases must reach both sides of each limit (a budget, a maximum count) |
| 3 | a near miss | a weakened condition (`&&` to `\|\|`, a guard to `true`): only a program that must be refused kills it |
| 4 | an example | one fixed constant; say why no higher tier fits |

Mark equivalent mutants with the reason. Common here: a limit that only bounds work (the prover's caps), a
fast path with the same result, a condition an earlier phase already guarantees.
