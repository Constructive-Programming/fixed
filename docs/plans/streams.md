# Streams: lanes, resources and concurrency

**Notes for later · owner's request of 2026-12-31 · nothing here is built · decided: no chunks (2027-01-01)**

`std.stream` (`spec/stdlib.md` §4.19, [P14](../decisions/P14-codata.md)) gives one element at a time. These notes say what
three additions need, what the compiler does with them today, and what to decide first. The proposals are the author's.

## Order of work

| Step | What | Waits for |
|---|---|---|
| 1 | ~~Chunks, as stages over `Stream of (E, Array of A)`~~ | decided against |
| 2 | A known pipeline in lanes, without chunks | the owner's agreement to the proposal below |
| 3 | A resource held around a whole stream | nothing: it works today |
| 4 | A resource opened and released by a stage | step 3, owning closures ([item 52](resource-ownership.md)) |
| 5 | `merge`, `race`, queues, time | async I/O, `Concurrent`, cancelled lanes ([lanes](parallel-lanes.md)) |

## Chunks

**Decided against** (owner, 2027-01-01). `std.stream` gets no `chunks`, `unchunk` or `mapChunks`, and `Step` keeps one element.
A program can still have arrays as elements: `range(0, n) |> map((i) -> chunk(i)) |> fold(…)`, where `chunk` is an
`Updating.tabulate`, compiles and runs. A stage chosen at run time stays at 3.1 times C
([baseline](../baselines/streams-2026-12-31.md)).

## Lanes without chunks

**Proposal, not agreed yet (2027-01-01).** Do not cut the stream: cut the loop that it becomes. A known pipeline over `range`
fuses to a loop that counts, and a loop that counts and only combines by an associative operation is a fork site already
(`spec/quantities.md` Rule Q5.13.a, site 3). Nothing is read ahead and no buffer is made.

**Today no stream gets lanes**, although the fused loop has the right form. Three things stand in the way:

1. Fusion gives the bound of `range` twice, as two parameters, one of which changes in the first round. So the bound does not
   look fixed.
2. The index goes on with `wrappingAdd`, and the pass looks for the addition that is known not to wrap. Below the bound they
   are the same. A loop written by hand with `wrappingAdd` gets no lanes for this reason either.
3. `fold` has `Diverge` in its row, which a lane refuses. But a loop that counts to a bound ends, and a function that does not
   come back to itself ends if those it calls do, each of which is looked at anyway.

**Measured** with a prototype of about 20 lines, not committed: 1,000,000 elements of 400 rounds of work each (half of them
behind the `filter` that comes first, 3 times 130 for the stream in a stream), least of 3 runs, 20 cores under other load,
equal results.

| Pipeline over `range(0, n)` | 1 thread | 16 threads |
|---|---|---|
| `map`, sum | 377 ms | 48 ms |
| `filter`, `map`, sum | 190 ms | 89 ms |
| `map`, `filter`, sum | 436 ms | 52 ms |
| `map`, sum with a checked `+` | 430 ms | 71 ms |
| `map`, the highest | 499 ms | 51 ms |
| `filter`, count | 400 ms | 152 ms |
| `map` to the `fold` of a stream of its own, sum | 280 ms | 32 ms |
| with `take(n)`, `zipWith`, `flatMap`, or `iterate` as the source | | no lanes |

A `map` that prints, one that calls a function which may not end, and a `fold` whose operation is not associative stayed in
order, each with its reason in `--explain-memory`. Two tests of `CodataSuite` failed with the prototype: the code of the first
obstacle made one more copy of a loop where the bound is a constant.

**Order of work.**

| Step | What |
|---|---|
| a | The three obstacles. For the first, a pass after fusion that makes one of two parameters which every call gives the same value, in place of the prototype's way |
| b | `parFoldMap` on a stream: the contract of Rule Q5.13.e, `E113` with the reason where the pipeline cannot fork |
| c | More than one counter: `take`, `drop`, `zipWith`, `iterate` by a constant step. Each counter is computed from one index, and the number of rounds is the least of their bounds |
| d | `flatMap`: until then, `map` to the `fold` of the inner stream, as in the table |

**What cannot have lanes this way.** `repeatEval` and a general `iterate` have no positions; `takeWhile` ends where an element
says, which waits for cancelled lanes as the first match does ([lanes](parallel-lanes.md)); `scan` needs the state before; a
stage chosen at run time, or one of another package before the link, is no loop that the compiler sees. Nor does a `map` in
lanes with an effect after it in order: that needs elements read ahead, which is a chunk by another name.

To decide:

- whether b is a function of `std.stream` now, or waits for the capability of streams ([D6](standard-library.md));
- whether c is worth it before a program asks for it.

Not measured: a stream over the elements of an array, `range(0, size)` and a read at each position.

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
