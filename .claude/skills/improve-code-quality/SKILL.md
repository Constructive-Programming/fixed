---
name: improve-code-quality
description: A measured clean-up campaign for the compiler. Ranks its source files by change frequency, size and surviving mutants, audits only the weakest ones, writes a correction plan for the user to approve, applies it on its own branch one correction per commit, proves that the numbers moved and behaviour did not, and prepares the pull request. Use when asked for a quality sweep or campaign; for a list of ideas only use find-refactors. Usage - /improve-code-quality [--areas <file,...>] [--skip-mutation]
---

# Quality campaign

Measure everything, work only on the weakest places, prove that it helped, make one pull request.

Announce: "Using improve-code-quality (phase: <phase>)."

## Rules that decide

- **R1 Smaller.** Code lines of the changed main files fall in total, new files included. `sbt cpd` (25 tokens)
  passes, as it must anyway.
- **R2 Mutants.** In each changed file with a mutation baseline no new mutant survives: compare the sets of
  `mutants.tsv` by mutator and replacement, not the score. Lines move, so read each difference.
- **R3 Same behaviour.** `sbt check test` passes with no golden file, `.expected` or `props.lock` changed. If one
  changes, the correction was not a refactoring: undo it or make it a change of its own.
- **R4 Same speed.** Where a hot path changed (typer rounds, prover, lowering), `/bench-compare frontend` or the
  time of a compile shows no loss over 5%.

## 1. Measure

A clean tree, one commit. Work files in `/var/tmp/fixed-quality`.

```sh
W=/var/tmp/fixed-quality; mkdir -p $W
git ls-files 'compiler/src/main/scala/*.scala' | while read -r f; do
  printf '%s\t%s\t%s\n' "$(git log --oneline --since='3 months ago' -- "$f" | wc -l)" "$(grep -cvE '^\s*(//|/?\*|$)' "$f")" "$f"
done | awk -F'\t' '{print $1 * $2 "\t" $0}' | sort -rn > $W/hot.tsv      # score, commits, code lines, file
head -20 $W/hot.tsv
```

For the first ten, run `qa.sh mutate` of `improve-test-leverage` with the suites that guard the file, one file at
a time; `--skip-mutation` leaves R2 out, and the report says so. A file that only slow backend suites guard is
"not measured", not "good".

## 2. Choose

The ten weakest files or fewer, by the score, moved up by survivors. At most three of one package. Not generated
code or tables. `--areas` replaces the choice. Write down for each what put it there.

## 3. Audit only those

For each file, one agent for each view, reading only: `ponytail:ponytail-audit` (what to delete),
`compound-engineering:ce-maintainability-reviewer`, `compound-engineering:ce-correctness-reviewer`, `compound-engineering:ce-testing-reviewer` (with the
survivors). Then one agent tries to refute the merged list: is it real, does the fix cost more than the debt, does
a helper already exist? Keep what survives and moves R1 or R2; the rest is an observation in the report. A latent
bug is reported at once and fixed apart from the campaign.

Tell the user how many agents this starts before starting them.

## 4. Plan, then the user decides

`docs/plans/<date>-code-quality.md`: the measurements, then for each correction

```
C1 <file>: <change>          moves: R1 -<n> lines, R2 -<n> survivors
touches: <files>             risk: <what could break>, seen by <test>
check: <the command that fails if this is wrong>
```

and a list "Not doing", with reasons. No new abstraction under three uses. Corrections with a file in common are
done one after the other; only fully separate groups may go to separate agents and worktrees. Ask: approve,
approve a part, or stop. Nothing is edited before the answer.

## 5. Apply

On a branch `quality/<date>` from `origin/main`. One correction, its check and suites, one commit:
`refactor(<scope>): <summary>`, at most 72 characters. If the check shows that the number does not move, undo it
and write that down. Before a fold that could change behaviour on inputs no test has, add that test first.
Review each diff for what can still be deleted (`/ponytail-review`). After three failed attempts, stop and report.

## 6. Validate and report

R1 to R4 against the baseline; the results go into the plan, failed attempts too. Then the pull request text: why
these files, what moved (before, after), one line for each correction, what was not done, what was not measured.
**Push and open the pull request only when the user says so.**
