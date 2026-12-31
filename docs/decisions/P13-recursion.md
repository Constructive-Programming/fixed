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

Each program below was written with recursion and again without. The results are the same. The benchmarks `rbset`,
`mri_sense` and `registration` are the second form since 2026-12-28 (owner). In 16 lanes they take as long as before:
97 ms, then 89 ms for `mri_sense`, and 25 ms, then 24 ms for `registration`.

| Program | Written with | Instructions (M) | Cycles (M) | Lines |
|---|---|---|---|---|
| `rbset`: `has`, `ins` | lazy `para` | 554, then 517 | 285, then 261 | 11, then 10 |
| `mri_sense`: the wave transforms, `coils`, `gathered`, `normal`, `solved` | `fold`, `unfold`, lazy `para` in lanes | 5,441, then 5,437 | 746, then 745 | 42, then 44 |
| `registration`: `search` | `fold` over the rounds | 1,084, then 1,084 | 363, then 354 | 15, then 16 |
| Merging two sorted lists | a `para` in a `para` that returns a function | 0.6, then 0.9 | | 5, then 8 |

The table has `rbset` as it is since a defect of the backend is mended (2026-12-28): a loop of several functions did not
borrow what each of them passes on, so a search counted each node. Before, its `para` took 875 M instructions. Two more
were found with it: a `para` over a type of many variants, and one with a callback of more than 32 operations, built a
function for each field, since the size limit of the optional copies held for it. A search in a type of 15 variants took
4,385 M cycles, and takes 209 M.

`rbset` makes more cells than with recursion, 3,607,321 and not 2,697,985, and 6,340,195 `dup`s where it had none.
`para` releases a node before its callback runs, so `ins` does not rebuild the node in its own cell. The memory at the
peak is the same (13 MB), since the next cell made is the one released, and it is not slower: 278 M cycles, and 300 M
with recursion. A pass that put the callback's code into the loop was tried and not kept (2026-12-28). It gave the
counts of the recursive form and its time, 300 M cycles, and changed no other benchmark.

**One `para`, no eager twin** (owner, 2026-12-28, on the question whether the lazy one costs). A tree of 1,000,000 nodes,
one thread, millions of cycles, with the making of the tree:

| Case | Recursion | `fold` | `para` |
|---|---|---|---|
| Every field needed, 20 walks | 200 | 200 | 201 |
| Fields needed under a condition, 20 walks | 217 | | 247 |
| Search, 1,000,000 of them | 205 | | 165 |
| Search in a type of 15 variants | | | 209 |
| Every field needed, callback chosen at run time, 20 walks | | 236 | 1,900 |

In the second row both execute the same number of instructions (898 M). Only the last case builds functions. An eager
`para` would help there alone, and where the callback does not need the field itself, `fold` does. With two methods a
program could take the wrong one: an eager search visits the whole tree. The memory report lists the calls that build
functions.

The best of five runs of each on one thread, so the cycles are good to some 10 %.

What a fold still does not say well:

- **Two structures that shrink in turn.** The merge needs a fold that returns a function, and a type annotation.
- **A walk by an integer that carries a proof.** `root` in `components`, the one benchmark that still recurses, follows `i: u64 is within(parent)`. As a `fold` of
  an `unfold` it loses the refinement of the seed. It had `Diverge` too, until the measures of Rule 7.4.h were used for the seeds of
  an `unfold` (Rule 7.4.i, 2026-12-31).

Both must be solved before recursion can go.

**A counter ends by its overflow** (owner's decision of 2026-12-31). A recursion whose integer only rises, or only falls, needs
`Overflow` in its row and not `Diverge`, wherever it starts and whatever bounds it: `spin(n + 1)` and, on an `i64`,
`spin(n - 1)` end at the last value of the type, where the operation aborts. Before, a counter had to fall from 0 or above, so
`spin(n + 1)` was `T027`. The proof is `Measure.finite` in `formal/`. `Diverge` still says that a function may not return at all;
it does not say how long one takes that does.

## 4. Choices in building it (the author's)

- **The mark is in the grammar, the warning is not a choice.** `rec` stands next to `fn`, after `pub` and `fip`. It is a
  word only there, as `singular` is before `cap`.
- **Each function of a cycle is marked, and one warning is given for the cycle.**
- **A call through a bound does not count.** The generic step of a derivation calls the member of each field's type, and
  comes back to the type itself where the data is recursive. That is the way the language recommends (Rule 7.4.k), and
  the function does not say that it comes back. The check of Rule 7.4.h follows such calls as before.
- **A `rec` that is not needed is a warning (`W118`)**, so that the mark stays true.
- **No warning beside `T027` or `T028`.** There the recursion is already an error.
