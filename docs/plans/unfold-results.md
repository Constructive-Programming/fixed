# What an `unfold` keeps, carried to the result of its `fold`

**Status:** 2026-12-30. Both facts are built (`typer/UnfoldBounds.scala`, `typer/UnfoldResults.scala`), and
`components.fixed` has the program below. No function of it names `OutOfBounds` since the same day: the areas are
counted at `root(labels, i)`, a position by its type.

## The program

`bench/programs/arrays/components.fixed` found the root of a component with a `rec fn`. Written with `unfold` and `fold`:

```fixed
data Path:
    First(pixel: u64)
    Up(rest: Path)

fn root(parent: is RandomAccess of (u64, u64), i: u64 is within(parent)) -> u64 is within(parent) =
    Path.unfold(i, (i, build) ->
        let p = parent.at(i)
        if p < i: Path.Up(build(p)) else: Path.First(i)
    ).fold((i) -> i, (i) -> i)
```

That it ends is proved now (`spec/type_system.md` Rule 7.4.i). Two facts were missing:

1. **The read is safe.** Inside the step, `i` is a position of `parent`. Without it `parent.at(i)` can perform
   `OutOfBounds`, and such a step does not fuse with the `fold` (Rule 7.4.b.1, condition 4). With
   bounds tests added by hand to make it compile, the program takes 126 ms where the `rec fn` takes 50 ms.
2. **The result is a position.** What `fold` returns is `within(parent)`.

## Fact 1: a seed that its guard states to be smaller never passes its start

`typer/UnfoldBounds.scala` already gives a step the premise `c <= start` where every recursive seed is `c - k`, `c` or
a constant. The change is one more transition: a seed that a condition on the way compares with the counter, `p < c`,
does not increase it, and one with `p > c` does not decrease it. Since 2026-12-31 the prover shows which way a seed goes,
as it shows a measure of Rule 7.4.h, and the two share the code (`typer/Ranking.scala`).

- Here: `i <= start`, the parameter's refinement gives `start < parent.size()`, so `parent.at(i)` is safe.
- Sound by induction on the depth, as the existing cases. The guard compares the new seed with the old, so nothing is
  assumed about what is stored in `parent`.
- Small: one more case of how a seed goes, and its tests; Rule E3.6.d. `UnfoldBounds` was written anew on 2026-12-31: it
  reads a seed with the code that finds the measures of a recursion (`typer/Origins.scala`).

## Fact 2: a property of every leaf is a property of the result

Where `D.unfold(…)` is folded on the spot and the result is expected to satisfy a refinement `P`, prove by induction on
the structure:

- **Fields.** For an integer field, `P` holds of it if `P` holds of the argument at every constructor in the step, under
  the conditions there and the seed facts. Here: `First(i)`, with fact 1.
- **Cases.** For each case of the `fold`, its value satisfies `P`, assuming `P` of the fields that have it and of the
  recursive results. Here both are `(i) -> i`.

Then the whole satisfies `P`. The only candidate tried is the refinement that is expected of the result, so there is no
search. Every obligation is a range goal that the prover takes today.

Limits: `unfold` in view of the `fold`; steps and cases that are lambdas; integer fields. `unfoldN` adds its `end`
value as one more leaf.

- Larger than fact 1: the typer gives a `fold` the type of its cases without a look at its receiver, so the receiver's
  step has to be at hand when the result is checked.
- It also serves any search that returns a position: the smallest index of a heap, a parent in a tree, a slot in a
  hash table.

## What fact 1 gave

The proof alone was not enough. A proved read has no test, but its row keeps `OutOfBounds` (`spec/stdlib.md` Rule
S4.16.e), so the step still had an effect and did not fuse. The compiler now also fuses a step whose only effect is
`OutOfBounds` where each of its reads is proved in range and it calls nothing else. `root` therefore still declares
`with OutOfBounds`; the program above, without it, is `E080`.

`components`, n = 2048, user code on one CPU. The unfold has a `u64` result and one test in `joined`:

| `root` | Instructions | Cycles |
|---|---:|---:|
| `rec fn` | 358 M | 160 M |
| `unfold` and `fold`, not fused | 1,112 M | 361 M |
| `unfold` and `fold`, fused | 351 M | 163 M |
| the same with fact 2, without the test | 358 M | 160 M |

## Order

1. Done: fact 1, and the fusion of proved reads.
2. Done: the measurement. The test in the caller costs no time that shows.
3. Done: fact 2. Time was no reason for it. The reason is the program: without it `joined` needs a branch for a root
   that is no position, which never happens.
4. Open: whether a proved read keeps `OutOfBounds` in its row. A proved `+` does not keep `Overflow`. The rule keeps it
   because the type of the array may be unknown, where only an established `validIndex` could remove it.
   The design is in `docs/plans/proved-reads.md`.
5. Done: `components.fixed` has no `rec fn`.
