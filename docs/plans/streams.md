# Streams: chunks, resources and concurrency

**Notes for later · owner's request of 2026-12-31 · nothing here is built or decided**

`std.stream` (`spec/stdlib.md` §4.19, [P14](../decisions/P14-codata.md)) gives one element at a time. These notes say what
three additions need, what the compiler does with them today, and what to decide first. The proposals are the author's.

## Order of work

| Step | What | Waits for |
|---|---|---|
| 1 | Chunks, as stages over `Stream of (E, Array of A)` | the decisions below |
| 2 | Work on a chunk in lanes | step 1 |
| 3 | A resource held around a whole stream | the gap in `E085` below |
| 4 | A resource opened and released by a stage | step 3, owning closures ([item 52](resource-ownership.md)) |
| 5 | `merge`, `race`, queues, time | async I/O, `Concurrent`, cancelled lanes ([lanes](parallel-lanes.md)) |

## Chunks

**What they are for.** A known pipeline is already the loop that C has, so chunks do not make it faster. They pay where an
element at a time costs something: reads and writes of files, a stage chosen at run time (3.1 times C,
[baseline](../baselines/streams-2026-12-31.md)), a stage of another package, and work in lanes.

**Today.** A program can write them by hand: `range(0, n) |> map((i) -> chunk(i)) |> fold(…)`, where `chunk` is an
`Updating.tabulate`, compiles and runs.

**Proposal.** Leave `Step` as it is. A chunk is an element that is an `Array of A`, and the library gets the stages between
the two forms: `chunks(s, n)`, `unchunk(s)`, `mapChunks(s, f)`. The other way, that of fs2, is a `Step` whose `Emit` holds a
chunk. Every stage then has a loop inside its step, and a stream of single elements pays for it too.

To decide:

- the names, and whether the last chunk may be shorter (it has to be, unless `chunks` drops elements);
- whether `chunks` reads ahead: it performs the effects of `n` elements before it gives the first, which changes what
  Rule S4.19.b says of a `take` after it;
- what a chunk of resources is. An array holds none (Rule S4.16.c), so `chunks` would refuse them.

To measure: that `chunks` then `unchunk` fuses, and the size of a chunk at which a stage chosen at run time comes near C.

## Resources

**Today**, for a type `H` that satisfies `Resource of Console`:

| Program | Result |
|---|---|
| `H` is an element, `map((i) -> H.H(i))`, and `foreach` reads it | each one is released after its use |
| `H` is a local of the function that consumes the stream, and a stage reads it | released once, after the stream, also where `take` ends it early |
| `H` is in the seed of an `unfold` | refused: `E072`, as a step may run more than once, and `E080` |
| A function makes `H`, and returns a stream with a stage that reads it | **accepted, and wrong**: `H` is released when the function returns, and the stream reads it afterwards |

**The gap comes first.** The last row is not about streams: a function that returns `(n) -> n.wrappingAdd(h.n)` with its own
`h` does the same. `E085` looks only at captured parameters (`OwnershipWalk.lambda`), not at owners made in the function.
Rule Q7.6 forbids both.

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

- **Same result, more cores.** A chunk is an array, so a stage can map it in lanes. The elements keep their order, and the
  row gets no new effect. The rules of lanes apply (`spec/quantities.md` Rule Q5.13), so the function may perform no
  effect that a lane refuses. This needs chunks and nothing else.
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
