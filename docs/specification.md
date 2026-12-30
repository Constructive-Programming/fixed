# Fixed specification guide

The [specification](../spec/) defines the language. Use the tables below to
find a chapter by task or rule number. For implementation progress, see the
[phase status table](plans/implementation-plan.md#phase-status). For build
instructions and examples, see the [documentation guide](README.md).

## Start by task

| If you need to… | Read | Main sections | Related |
|---|---|---|---|
| Read or implement surface syntax | [`spec/syntax_grammar.ebnf`](../spec/syntax_grammar.ebnf) | EBNF productions; version refinements in the header | `type_system.md` §§4–5; `pattern_matching.md` §§3–5, 10; `diagnostics.md` §3.2 |
| Understand types, capabilities, data, satisfactions, refinements, representation selection or totality | [`spec/type_system.md`](../spec/type_system.md) | §4 scoping; §5 type expressions; §6 capabilities and selection; §7 data and derivation; §8 `satisfies`; §9 effects summary; §10 inference | `effects.md`; `compilation_model.md`; `properties.md`; `stdlib.md` |
| Specify effects, rows, handlers or evidence passing | [`spec/effects.md`](../spec/effects.md) | §3 declarations and arithmetic effects (`Rule E3.6`); §4 rows; §5 inference; §6 handlers; §7 evidence; §8 polymorphism | `memory_management.md` §14; `stdlib.md` §4.13; `quantities.md` Rule Q5.11 |
| Match on data or check exhaustiveness | [`spec/pattern_matching.md`](../spec/pattern_matching.md) | §3–5 patterns and matches; §6 exhaustiveness; §7 reachability; §8 `match` and `fold`; §9–10 other pattern positions | `type_system.md` §7.4.a; `quantities.md` Rules Q5.8, Q5.9 |
| Track quantities, demands, erasure and ownership | [`spec/quantities.md`](../spec/quantities.md) | §3 semiring; §4 demands; §5 inference rules; §6 erasure; §7 exclusivity; §8 shared values; §9 arguments and versions | `memory_management.md` §§8–13; `compilation_model.md` §5 |
| Implement memory placement, RC, reuse, borrows, handlers, lanes or `fip` | [`spec/memory_management.md`](../spec/memory_management.md) | §3–5 classes and containers; §6 regions; §7 destinations; §8–13 heap, reuse and borrows; §14 handlers; §15–17 data, aggregates, lanes; §18 `fip`; §19–20 report and M10 | `compilation_model.md` §§3–4; `quantities.md` §§4, 7, 9; `formal/Memory.md` |
| Prove properties, run the prover or use facts in optimisation | [`spec/properties.md`](../spec/properties.md) | §3 placement; §4 prop bodies; §5–6 `forall`, `implies`, `suchThat`; §7 verification, statuses, lanes and PGO; §8 falsifier and runners; §9 facts lane | `effects.md` Rule E3.6; `cost.md`; `reports.md`; `compilation_model.md` §7–8 |
| Look up standard-library types, capabilities, prelude satisfactions or arithmetic effects | [`spec/stdlib.md`](../spec/stdlib.md) | §2 classification; §3 data; §4 capabilities and arithmetic effects; §5 prelude satisfactions; §6 migration | `type_system.md` §7.4, §8; `effects.md` §3.6; `cost.md` |
| Lower code, build witnesses or clones, compile packages, define ABI or link applications | [`spec/compilation_model.md`](../spec/compilation_model.md) | §3 baseline, travel/rest form and immediates; §4 witnesses and tables; §5 specialisation; §6 packages and ABI; §7 interface/body tiers; §8 application link | `memory_management.md`; `effects.md`; `quantities.md`; `cost.md` |
| State or verify cost contracts | [`spec/cost.md`](../spec/cost.md) | §1 scope and deferral; §3 bounded quantities; §4 syntax; §5 size index; §6–7 inference and compatibility; §8 selection | `properties.md` Rule P3.5; `compilation_model.md` §§7–8; `stdlib.md` §4.12 |
| Print values or use `inspect` / `trace` | [`spec/diagnostics.md`](../spec/diagnostics.md) | §3 rules (`Rule DG3.1`–`DG3.6`); §4 why not `Show`; §5 open questions | `compilation_model.md` Rule CM8.8; `memory_management.md` Rule PR3.1; `properties.md` Rule P8.4 |
| Implement reports, coverage, cardinality or CLI exit codes | [`spec/reports.md`](../spec/reports.md) | §3 coverage; §4 cardinality; §5 tool interface, build inputs and exit codes (`Rule RP5.5`); §6 open questions | `properties.md`; `compilation_model.md` §8; `diagnostics.md`; `docs/json-reports.md` |
| Find decisions, work history or current implementation state | [`docs/decisions/`](decisions/README.md), [`docs/plans/`](plans/README.md), [`docs/feature-matrix.md`](feature-matrix.md) | Dated decision records, plans and phase status, measured behaviour | `plans/implementation-plan.md` "Phase status"; root README commands table |
| Check machine-checked results and their limits | [`formal/README.md`](../formal/README.md), [`formal/Memory.md`](../formal/Memory.md) | Proved theorems, runtime replay, counted-code checker, model boundaries | `spec/quantities.md` §3; `spec/compilation_model.md` Rules CM3.8–CM3.9; `spec/memory_management.md` §§4, 7, 11 |

Every Markdown chapter ends with a **Cross-references** table naming the rules
and sections it depends on. The grammar file is cited by the chapters for syntax
and carries its own revision notes.

## Rule identifiers

Rules keep stable identifiers, and retired identifiers are not reused.

| Prefix | Document |
|---|---|
| none (numeric, e.g. `Rule 6.5.5`, `Rule 7.4.h`) | [`spec/type_system.md`](../spec/type_system.md) |
| `CM` | [`spec/compilation_model.md`](../spec/compilation_model.md) |
| `CT` | [`spec/cost.md`](../spec/cost.md) |
| `DG` | [`spec/diagnostics.md`](../spec/diagnostics.md) |
| `E` | [`spec/effects.md`](../spec/effects.md) |
| `M` | [`spec/pattern_matching.md`](../spec/pattern_matching.md) |
| `MM`, `PR` | [`spec/memory_management.md`](../spec/memory_management.md) (`PR` is kept for older Perceus rules) |
| `P` | [`spec/properties.md`](../spec/properties.md) |
| `Q` | [`spec/quantities.md`](../spec/quantities.md) |
| `RP` | [`spec/reports.md`](../spec/reports.md) |
| `S` | [`spec/stdlib.md`](../spec/stdlib.md) |

## Status boundaries

- **Normative text.** Rule statements, grammar productions and definitions in
  [`spec/`](../spec/) are normative. The `Changes from …` paragraphs and
  `Last revised` lines are history, not additional rules. Each chapter's
  **Scope** states what it does not cover.
- **Deferred or planned work.** A chapter may mark a feature deferred or not
  built (for example cost props in `spec/cost.md` §1, function-result
  postconditions in `spec/properties.md` §3.3, or release/falsifier/test/bench
  commands). The [root README](../README.md#available-commands-and-reports)
  and [implementation plan](plans/implementation-plan.md) give the current
  state; the specification still defines the rule where one exists.
- **Decisions and plans are not normative.** [`docs/decisions/`](decisions/README.md)
  records accepted and rejected alternatives;
  [`docs/plans/`](plans/README.md) records implementation order and status.
  A decision changes the specification only when a spec chapter is updated.
- **Site guides are not normative.** Pages under [`site/docs/`](../site/docs/)
  explain and tutor; where a guide and the specification disagree, the
  specification wins.
- **Formal results are about Lean models.** The proofs under [`formal/`](../formal/)
  establish properties of the modeled calculi and machines, not of the Scala
  compiler or emitted code. Read [`formal/Memory.md`](../formal/Memory.md),
  "What the models do not cover in the compiler as built", before applying a
  theorem to implementation behaviour; the runtime model is tied to the C
  runtime by a test, not a proof.
- **Grammar status.** `spec/syntax_grammar.ebnf` defines surface syntax only;
  typing, desugaring and semantics live in the Markdown chapters, and the
  grammar's revision notes point to the rules they follow.

## Contributor guidance

- **Preserve identifiers and anchors.** Do not renumber rules, reuse retired
  numbers, or rename existing headings/anchors that other documents cite. Add a
  new rule or change note instead of silently changing an old one. Keep rule
  text, grammar productions and proof statements intact unless the change is
  intentional and reflected in every citing chapter.
- **Keep the same change aligned.** Per `CLAUDE.md`, update the specification,
  the affected decisions/plans, the site sources and cross-references together
  with any semantic or visible change. Update the chapter's `Status`,
  `Last revised`, `Changes from …` note and its **Cross-references** table.
  When syntax changes, update `spec/syntax_grammar.ebnf` (including its header
  refinement notes) and the typing rules that cite it.
- **Record status where it belongs.** Put normative rules, scope exclusions and
  open questions in the spec chapters; put implementation state in
  [`docs/plans/implementation-plan.md`](plans/implementation-plan.md) and
  measured behaviour in [`docs/feature-matrix.md`](feature-matrix.md), not as
  new normative rules.
- **Check cross-document citations.** Use the chapter's cross-reference table
  and search for the rule or section id across [`spec/`](../spec/),
  [`formal/`](../formal/), [`docs/`](.) and [`site/`](../site/) before changing
  it. Keep relative links valid; this guide is in `docs/`, so links into the
  specification start with `../spec/`.
- **Formal documentation.** When Lean definitions, theorem names, checked
  ranges, or model boundaries change, update [`formal/README.md`](../formal/README.md)
  and [`formal/Memory.md`](../formal/Memory.md) with the exact theorem and file
  names. Do not describe a model result as a compiler guarantee; keep the
  tested-versus-proved boundary explicit.
