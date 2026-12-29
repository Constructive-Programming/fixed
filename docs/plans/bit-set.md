# Sets of small numbers in Fixed

**Stage 1 is built; stages 2 and 3 are proposals · 29 December 2026** · Rule: [`spec/stdlib.md`](../../spec/stdlib.md) S4.9.n · Follows [Bit manipulation](bit-manipulation.md)

A program that keeps a set of small numbers, such as the columns that queens attack, had to choose a word (`u32`) and work on its bits. With the capability `BitSet` it speaks of places and not of words. This document gives the design, and says what the compiler would need to choose the word.

## What users would write

```fixed
cap BitSet:
    Self.fn upTo(size: u64) -> Self with Overflow      // the places below `size`
    Self.fn single(place: u64) -> Self with Overflow
    fn isEmpty -> bool
    fn union(other: Self) -> Self
    fn minus(other: Self) -> Self
    fn lowest -> Self                                  // the set of the least place; empty for an empty set
    fn up(within: Self) -> Self                        // each place one higher, those in `within` kept
    fn down -> Self                                    // each place one lower, 0 dropped
```

The N-Queens of the [CI benchmarks](../../bench/comparison/bitops/queens/queens.fixed) has no mask, no `wrappingNegate` and no width:

```fixed
fn place(all: S is BitSet, rows: u64, cols: S, left: S, right: S, queen: S) -> Board of S =
    let c = cols.union(queen)
    let l = left.union(queen).up(all)
    let r = right.union(queen).down()
    Board.Board(rows, c, l, r, all.minus(c).minus(l).minus(r))
```

Three rules make every provider give the same answer, which a free choice between them requires:

- **A set that does not fit is an effect.** `upTo` and `single` perform `Overflow` where the provider has no such place. They never drop one.
- **`up` takes its bound.** A bare shift drops place 32 in a `u32` and keeps it in a `u64`.
- **There is no complement**, whose result depends on the width. `all.minus(s)` says which places are meant.

Union, difference, `lowest`, `up` and `down` are pure, so a search step that uses them can still fuse.

The names `with` and `without` read better than `union` and `minus`, but `with` is a keyword.

## Measurements

These are the measurements of the proposal; those of the built version are [below](#stage-1-as-built). All 73,712 solutions for 13 queens, with prototypes written as ordinary program capabilities. Medians of 11 interleaved runs, on a shared machine, so differences of one or two milliseconds mean nothing. Rows marked * were timed in a separate run, where `u32` words took 34.5 ms.

| Sets | Places | One CPU |
|---|---:|---:|
| `u32` words, as in CI then | 32 | 35.0 ms |
| `BitSet`, as proposed, on `u32` | 32 | 35.2 ms |
| Prototype on `u64` * | 64 | 35.5 ms |
| Prototype on a data type of two `u64` * | 128 | 94.7 ms |
| Prototype on an array of `u64` (3 runs, not interleaved) | any | about 460 ms |

The first three answer alike for boards of 1, 4, 8 and 10 as well, and so do the last two. `BitSet` on `u32` with a board of 40 stops with `arithmetic overflow`. The two-word set was also checked on each place from 0 to 99, across the boundary of its words.

The abstraction is free on one word. The array is 13 times slower, because each operation builds an array.

### Why the earlier generic version was slow

N-Queens over any word (`W is Bits + BitComposition + Numeric + Eq`) took 191 ms and made 4.7 million allocations. The cause was `free == 0`: at a type parameter the literal is `fromI64(0)`, which performs `Overflow` ([effects](../../spec/effects.md) Rule E3.6.c, item 2). The step then has an effect, so its `unfold` and `fold` do not fuse. With zero passed in as a value it took 37 ms. `isEmpty` avoids the literal.

The rule is deliberate, since a program's own number may not have every literal. It could be relaxed separately for 0 and 1, by requirements `zero` and `one` of `Numeric` without an effect. `BitSet` does not need that.

## What the compiler can choose today

It cannot choose the word. Three things are missing:

1. **Integers are not candidates.** With `u32` and `u64` as the only providers, `BitSet.upTo(100)` with no type named is `error[B005]`.
2. **Several candidates are not ranked here.** With one data type that satisfies the capability it is taken, and `--explain-selection` does not list the choice. With three, it is `B005` again.
3. **Selection does not see the size.** It ranks by the operations used and their cost ([type system](../../spec/type_system.md) §6.5). A provider too small for the size is not excluded. The filter for refined fields (§6.5.3) does not serve: it compares the fields of a data variant with the arguments of its constructor, and an integer has none.

## Stages

**1. The capability. Built.** Add `BitSet` to the prelude, with `u32` and `u64` as providers, and a set of any size backed by an array. The program names the provider once, where it makes the first set. No compiler change is expected. State the laws as props, among them that `lowest` and the rest partition a set that is not empty, and that `up` then `down` restores a place that was kept. The CI example changes to it.

**2. The compiler chooses where it can prove the size.** Admit integers as candidates and close the two `B005` gaps. Add one rule of viability: a candidate is excluded unless each `upTo` and `single` at the choice point is proved not to perform `Overflow` on it. Among those left the existing score decides. `BitSet.upTo(100)` excludes `u32` and `u64`; the array always remains. This changes `spec/type_system.md` §6.5 and the summaries of `spec/compilation_model.md` §8.

**3. A size read at run time.** Nothing is proved about it, so stage 2 takes the array, at 13 times the cost. The program can split the case itself, so that each size meets a word that holds it:

```fixed
if n <= 32: counts(n, u32.upTo(n), u32.upTo(0))
else: if n <= 64: counts(n, u64.upTo(n), u64.upTo(0))
else: …
```

The compiler could write this split, one copy of the code for each word. That makes code larger without the program asking for it. Leave it until a second program needs it.

## Stage 1 as built

No compiler change was needed. The provider of any size is the data type `BitArray`, an `Array of u64`.

The queens program was timed on each provider, by naming only that provider. The table has medians in milliseconds of 9 interleaved runs for 13 queens, on a shared 16-core machine, so differences of one or two milliseconds mean nothing. "Before" is the CI program that worked on the bits.

| Sets | One CPU | 16 CPUs | Allocations |
|---|---:|---:|---:|
| Before, `u32` | 34.2 | 9.6 | 3 |
| `BitSet` on `u32` | 34.4 | 9.4 | 3 |
| `BitSet` on `u64`, as in CI up to 64 rows | 35.1 | 9.6 | 3 |
| `BitSet` on `BitArray` | 389.8 | 56.3 | 46,748,882 |

On a word the search builds no tree. All answer alike for boards of 1, 2, 3, 4, 8, 10 and 13. A board of 33 on `u32`, and one of 65 on `u64`, stops with `arithmetic overflow` (`BitSetQueensSuite`).

- **Laws.** The capability states six: what `union` and `minus` keep, that `lowest` and the rest partition a set, that `up` stays within its bound, and that `up` then `down` gives back what was kept. All six are **open** on all three providers, and none is assumed. The prover reads the operations of `Bits`, and the elements of an array, as unknown functions, so it cannot decide even `a.minus(a).isEmpty()`. `modes/bit_set` runs them on sets at the word boundaries of each provider.
- **`upTo` and `single` have no law.** They perform `Overflow`, which a prop may not. Tests cover them.
- **A program's own provider is checked** (owner's decision of 29 December 2026). Stage 1 did not: the compiler checked the laws of a prelude capability only for those listed by hand in `Premises.tags`. Now it takes every capability of the prelude that states laws. A broken law is `E102` with the values that show it. An open law is `W116`, one for each, until the provider writes `assume prop` (`spec/properties.md` Rule P3.1.b).
- **`==` of two `BitArray`s** compares places. The derived one would tell apart two equal sets of different lengths, so the prelude declares it.
- **`BitSet.upTo(100)` with no type named** is a `BitArray` today, the only candidate that is a data type.

**Larger boards** (owner's decision of 29 December 2026). The CI program splits on the size in `main`, as in stage 3. Two branches are enough, since `u64` counts as fast as `u32`:

```fixed
let found = if n <= 64: counts(n, u64.upTo(n)) else: counts(n, BitArray.upTo(n))
```

No board has too many rows, but counts for large ones do not end in practice: each further queen multiplies the time, from 35 ms for 13 queens.

## Questions for the owner

Answered on 29 December 2026: each as recommended.

1. Is `BitSet` the right name for sets that also move `up` and `down`? The alternative is `BitSet` without them and a second capability that extends it. *Recommended: one capability, until a program wants only half.*
2. Should stage 1 have the any-size provider at once? *Recommended: yes. Without it a program is still bound to 64 places. Its speed can be improved later.*
3. Should stage 2 follow at once? *Recommended: only after stage 1 is used, since it changes the rules of selection for every capability.*
