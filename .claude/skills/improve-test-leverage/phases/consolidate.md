# Phase 5: consolidate (every run)

It never wins a ranking by kills, since it adds none, so it always runs.

1. **Inventory** the suites in scope: for each test, the function or rule it covers, its level, its seconds.
2. **Fold**, best first:
   - several examples of one path into one property, or into a table `List(input -> expected)`; let the case
     carry its expected result only where the categories are finite;
   - an example that is a case of an existing property: delete;
   - two properties of one operation: merge;
   - the same assertion over several types or modes: one loop, with the case in the assertion's message, so a
     failure still names what broke.
3. **Do not fold** what SKILL.md's guardrails list.
4. **Prove it**: the comparison of phase 4 shows no lost kill, and the touched suites pass. For a test that
   guards the runtime or the emitted code, mutants prove nothing: break the code by hand, see the remaining
   test fail, and undo.

Report the honest ceiling: a suite of pinned rules may only shrink by a tenth.
