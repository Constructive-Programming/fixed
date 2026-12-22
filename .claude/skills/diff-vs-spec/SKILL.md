---
name: diff-vs-spec
description: Check a diff against its work order with fresh eyes. Answers two questions only, what was asked and is not there, and what is there and was not asked, then gives PASS or FAIL. Use after an implementation and before a pull request. Usage - /diff-vs-spec <order.md> [<branch, range or patch>]
---

# Diff vs order

Give this to a fresh agent (Agent tool, `general-purpose`) with only the two inputs: whoever wrote the change
reads it through their own reasons. It judges neither style nor correctness; tests and `/code-review` do that.

**Inputs.** The order, as `/spec-interview` writes it (another plan works if it states scope and acceptance; if
the file is missing, stop and say so). The diff: a patch file, a range, or by default `git diff main...HEAD`
plus uncommitted changes, which the report names.

## 1. Coverage

| Requirement | Status | Evidence |
|---|---|---|
| each "In scope" item, constraint and document listed | COVERED / PARTIAL / MISSING | file:line, or "no change found" |

Acceptance: is the named test in the diff, and does it test the requirement? Do not run it; say `LIKELY`,
`UNLIKELY` or `CANNOT TELL`. An item marked `TBD` is `UNVERIFIABLE` and counts for neither side.

`CLAUDE.md` is a requirement of every order: a change of language semantics comes with `spec/`, and `docs/`
and `site/` in the same change.

## 2. Scope

List each change that no item asks for: `file:lines, what changed, nearest item or NONE`. Not listed: formatting,
imports, regenerated `props.lock` and golden files, and what an item clearly needs.

## 3. Verdict

**FAIL** if a requirement is MISSING, a PARTIAL has no acceptable reason, a constraint is broken, or a change
out of scope is more than incidental. Else **PASS**.

Give the two tables, the acceptance line and the verdict, with one line for each blocking finding. State facts;
no advice on how to fix them.
