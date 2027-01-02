# Streams: lanes, resources and concurrency

**Notes · owner's request of 2026-12-31 · decided: no chunks (2027-01-01) · built: lanes (2027-01-01) · the rest is for later**

`std.stream` (`spec/stdlib.md` §4.19, [P14](../decisions/P14-codata.md)) gives one element at a time. These notes say what
three additions need, what the compiler does with them today, and what to decide first. The proposals are the author's.

## Order of work

| Step | What | Waits for |
|---|---|---|
| 1 | ~~Chunks, as stages over `Stream of (E, Array of A)`~~ | decided against |
| 2 | ~~A known pipeline in lanes, without chunks~~ | built (2027-01-01) |
| 3 | A resource held around a whole stream | nothing: it works today |
| 4 | A resource opened and released by a stage | step 3, owning closures ([item 52](resource-ownership.md)) |
| 5 | `merge`, `race`, queues, time | async I/O, `Concurrent`, cancelled lanes ([lanes](parallel-lanes.md)) |

## Chunks

**Decided against** (owner, 2027-01-01). `std.stream` gets no `chunks`, `unchunk` or `mapChunks`, and `Step` keeps one element.
A program can still have arrays as elements: `range(0, n) |> map((i) -> chunk(i)) |> fold(…)`, where `chunk` is an
`Updating.tabulate`, compiles and runs. A stage chosen at run time stays at 3.1 times C
([baseline](../baselines/streams-2026-12-31.md)).

## Lanes without chunks

**Built** (owner, 2027-01-01). The stream is not cut: the loop that it becomes is. A known pipeline over `range` fuses to a
loop that counts, and a loop that counts and only combines by an associative operation is a fork site
(`spec/quantities.md` Rule Q5.13.a, site 3). Nothing is read ahead and no buffer is made.

What fusion gave did not have the form in which the pass for lanes finds such a loop. A pass after fusion,
`backend/CodataLoops.scala`, gives it that form. It works on the copies that fusion makes, in every build:

| Step | What | For |
|---|---|---|
| a | Two parameters that every call gives the same value are one. Beside it, the pass for lanes takes `wrappingAdd` for the step of an index, and a function with `Diverge` in its row that the code shows to end | `range`, `map`, `filter` |
| b | `par` before a `fold`, of any type or library (Rule Q5.13.e.3): lanes, or `E113` with the reason. `parFoldMap` in `std.stream` is written with it (`spec/stdlib.md` Rule S4.19.d) | a program that needs the lanes |
| c | A loop that ends by the first of several counters counts its rounds by one index. Each counter is its start and a multiple of the index | `take`, `drop`, `zipWith`, `iterate` by a constant step, `repeatEval` before a `take` |
| d | A loop that always goes on with one other function gives its result back instead, so that loops which called each other in turn stand one in the other, or one after the other | `flatMap`, also in a `flatMap`, and `append` |

With 16 lanes, 1,000,000 elements of 400 rounds of work take 32 to 36 ms in place of about 310, and no program measured is
slower on one thread ([measurements](../baselines/stream-lanes-2027-01-01.md)).

**What stays in order.** A `take` after a `filter`, `emits`, and `iterate` by any other function have no positions that are
known before the elements are read. `takeWhile` ends where an element says, which waits for cancelled lanes as the first match
does ([lanes](parallel-lanes.md)). It is no obstacle inside the function of a `flatMap`, where one lane runs all of it. Nor is
a comparison of the index with a constant, which is a bound. `scan` needs the state before. A stage chosen at run time, or one
of another package before the link, is no loop that the compiler sees. Nor is there a `map` in lanes with an effect after it in
order: that needs elements read ahead, which is a chunk by another name.

**What building c and d showed for the design.**

- The source of a stage decides whether it can be cut. `drop` kept the number that it has still to pass over in its state for
  every element; now the state says only whether it has begun. `flatMap` looked for its next element in one function with two
  cases, and is now two functions that call each other. A program's own stage has lanes under the same conditions.
- The compiler knows no name of `std.stream`. What it does holds of any `codata`, and a library of streams that a program
  writes has the same loops and the same promise.
- No stage needs to say how it is cut, so `Step` and `Stream` stay as they are.
- `--explain-memory` lists each loop of a stream, also one that is no counted loop, such as the one of a `take` after a
  `filter`, with what keeps it in order. `parFoldMap` makes an error of the same reason.

## Satisfactions

**Decided** (owner, 2027-01-02, [D6](standard-library.md)): streams get no capability of their own, and `parFoldMap` stays a
function. `Stream` satisfies those of the prelude that it can. The refusals for `E080` were tried, the last two rows were not:

| Capability | Result |
|---|---|
| `Concat` | built: `s.concat(t)` is `append(s, t)`, and reads nothing |
| `Folding` | refused, `E080`: `fold` reads the stream, which performs `E + Diverge`, and the member declares no row |
| `Sequencing`, and so `FoldingSequence` | refused, `E080`, for `head`, which reads an element. `empty`, `tail` and `indices` read nothing |
| `Functor`, `Filtering` | refused, `E080`: the stream keeps the function and runs it when it is read, so the effects of the function would be in no row |
| `Monoid` | needs `Eq`, and two streams cannot be compared |
| `Sized` | the number of elements is not known, and may have no end |

**What `Folding` and `Sequencing` need** *(the author's proposal, not decided)*: a row on the satisfaction,
`Stream satisfies Folding with E + Diverge`. A call on a known stream performs it. A function that takes `C is Folding` does not
name it, as it does not name the row of a callback without `with` (`spec/effects.md` Rule E8.5), so the call that passes the
stream performs it. Every analysis that takes a member without a row for one without effects, such as lanes, has to read that row.

**What `Functor` and `Filtering` need** is more: a result whose type names the effects of the function, which `Self of B` does not.

## Resources

**Today**, for a type `H` that satisfies `Resource of Console`:

| Program | Result |
|---|---|
| `H` is an element, `map((i) -> H.H(i))`, and `foreach` reads it | each one is released after its use |
| `H` is a local of the function that consumes the stream, and a stage reads it | released once, after the stream, also where `take` ends it early |
| `H` is in the seed of an `unfold` | refused: `E072`, as a step may run more than once, and `E080` |
| A function makes `H`, and returns a stream with a stage that reads it | refused: `E085`, as the stream would read `H` after its release |

The last row was accepted until 2027-01-01. Now the type of the stream names `H` among its effects
([P15](../decisions/P15-reading-an-owner.md)).

**Why a stage that owns a resource is hard.** A stream is a value: it can be read twice, or left half-read by `take` and
`head`. So neither "at the end of the stream" nor "when the value is dropped" is a moment that always comes once.

**Proposal.** Begin with the second row of the table, the resource around the stream: it needs no new type, and the
existing rules release on every way out. Then decide whether a stage may own one, as `bracket` in fs2 does:

- a stream that is read once, a type of its own or a mode of `Stream`, whose owner releases what is open. It needs
  closures that own what they capture and run at most once, which item 52 leaves open;
- or a scope as an effect, whose handler releases what the stages opened. A stream read twice then opens twice, which
  agrees with Rule S4.19.b, but a resource stays open until the scope ends, also in a `flatMap` over a thousand files.

To test, for either: `take`, `head`, `flatMap`, `append`, an abort in a stage and in the consumer, a failing release, and
the same trace with and without `--no-fusion`.

## Concurrency

Two things with different rules (`spec/effects.md` Rule E4.7):

- **Same result, more cores.** [Lanes without chunks](#lanes-without-chunks): the row gets no new effect, and the function may
  perform no effect that a lane refuses (`spec/quantities.md` Rule Q5.13).
- **A result that depends on timing.** `merge`, `race`, a queue between two streams, `debounce`. These perform
  `Concurrent`, which is specified in outline and comes with async I/O. What is open there is open here: at which points a
  cancelled side looks, and who releases what it had open.

To decide, once `Concurrent` has operations:

- whether a queue has a bound. Without one a fast producer fills the memory, so the proposal is a bound that the program
  has to give;
- what a failure on one side does to the other. The proposal is that of `race`: it is cancelled, and its resources are
  released before the failure goes on;
- that a handler which runs one side at a time gives a result the program may have, so tests can repeat (Rule E4.7, item 3).

Fusion stops at a queue: each side of it is a loop of its own.
