# P13 — Folds first, recursion marked and discouraged

**Status:** Built on 2026-12-28. The owner decided §2.
**Specified in:** `spec/type_system.md` Rules 7.4.g, 7.4.b.3 and 7.4.h.2, `spec/reports.md` (`T035`, `W117`, `W118`),
`spec/syntax_grammar.ebnf` (`RecModifier`).

## 1. Question

Rule 7.4.h accepts a recursive function that ends, and any under `Diverge` (owner, 2026-11-21). A `fold` says more: it
ends by its form, it runs in bounded stack on a list, it fuses, and it is one step for the prover. How freely should a
program recurse, and what is missing before it need not?

## 2. Decided

- Recursion stays as it is. A `fold` is what the language steers to.
- A recursive function is written `rec fn`. Without the mark it is an error.
- The compiler warns of recursion outside the prelude, in a `satisfies` block too. The warning says that a future
  version may not allow recursive calls at all.
- `para` folds a field only where the callback asks for it. No elgot algebra (a fold whose step may stop early): the
  lazy `para` is probably enough.

## 3. Why the lazy `para`

A search in a tree and a walk that ends early were the functions that a fold could not say at the same cost. The `para`
that gave each field with its result visited the whole tree. With a function in place of the result, `has` and `insert`
take one path, and a list stops at the first match.

Each program below was written with recursion and again without. The results are the same.

| Program | Written with | Instructions (M) | Cycles (M) | Lines |
|---|---|---|---|---|
| `rbset`: `has`, `ins` | lazy `para` | 554, then 875 | 307, then 298 | 11, then 10 |
| `mri_sense`: the wave transforms, `coils`, `gathered`, `normal` | `fold`, `unfold`, lazy `para` in lanes | 5,788, then 5,774 | 1,012, then 1,098 | 33, then 36 |
| `registration`: `search` | `fold` over the rounds | 1,612, then 1,484 | 775, then 674 | 15, then 16 |
| Merging two sorted lists | a `para` in a `para` that returns a function | 0.6, then 0.9 | | 5, then 8 |

One run of each on one thread, so the cycles are good to some 10 %.

What a fold still does not say well:

- **Two structures that shrink in turn.** The merge needs a fold that returns a function, and a type annotation.
- **A walk by an integer that carries a proof.** `root` in `components` follows `i: u64 is within(parent)`. As a `fold` of
  an `unfold` it loses the refinement of the seed, and the `unfold` is under `Diverge`, since the prover's measures of
  Rule 7.4.h are not used for the seeds of Rule 7.4.i.

Both must be solved before recursion can go.

## 4. Choices in building it (the author's)

- **The mark is in the grammar, the warning is not a choice.** `rec` stands next to `fn`, after `pub` and `fip`. It is a
  word only there, as `singular` is before `cap`.
- **Each function of a cycle is marked, and one warning is given for the cycle.**
- **A call through a bound does not count.** The generic step of a derivation calls the member of each field's type, and
  comes back to the type itself where the data is recursive. That is the way the language recommends (Rule 7.4.k), and
  the function does not say that it comes back. The check of Rule 7.4.h follows such calls as before.
- **A `rec` that is not needed is a warning (`W118`)**, so that the mark stays true.
- **No warning beside `T027` or `T028`.** There the recursion is already an error.
