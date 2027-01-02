# Parallel lanes

**Owner's decisions of 2026-12-25 · built: the Lean model, `tabulate`, independent calls and `par` on the CPU**

The rules are `spec/quantities.md` Rule Q5.13, `spec/memory_management.md` §17, `spec/stdlib.md` §4.18
and `spec/effects.md` Rule E4.7. This plan has the reasons, the order of work and what is left to explore.

## Starting point (2026-12-25, `f5a477ea`)

`--explain-memory` finds **no fork site in the 29 programs** of `bench/runtime` and `bench/imaging`:
`+` has the effect `Overflow` and the rule asked for empty rows, and `tabulate`, where the imaging
kernels spend their time, was no site.

What lanes could give, from the C twins of the benchmarks with OpenMP: 16 cores under other load,
best of 9, equal checksums. These are not Fixed programs.

| Program | Sequential | Best | Equal split, 16 threads |
|---|---|---|---|
| `median_filter` (`tabulate`) | 112.7 ms | 14.8 ms, 16 threads | 40.0 ms |
| `sirt` (`tabulate`) | 442.6 ms | 63.7 ms, 8 threads | 142.2 ms |
| `bintrees` (tree) | 42.9 ms | 27.9 ms, 4 threads | not measured |

## Decisions

1. `tabulate` of the built-in array is a fork site, and the first one built.
2. A lane may abort; the lowest abort in sequential order is the result. The join runs that element
   again on the parent, so no abort state crosses threads.
3. Forking is on by default; `--no-parallel` turns it off.
4. **Lanes only borrow.** A lane changes only the counts of cells it made, so counts stay non-atomic.
   The rule before let each lane consume a child of an exclusively owned node. The Lean model showed
   the fault: in `Node(t, t)` both lanes own `t`.
5. `cap Parallel` (`parMap`, `parFoldMap`) and `par` before a call ask for lanes and fail to compile where there can be
   none. No `fork` / `join` handles, and no copy of cats' `Parallel`, which relates a monad to an
   applicative because effects are values there.
6. `race` is no part of it. A result that depends on timing has the effect `Concurrent`.
7. **Fork sites are found by shape**, in the code after fusion and specialisation: counted loops, and
   functions that call themselves twice or more on independent parts. That adds the `map` of a tree and the
   program's own two-way recursions to the derived folds and builders.

## Floats and associative operations

A float sum is not associative, so a fold with `+` over `f32` or `f64` stays sequential. No *set of float
values* can be marked as the associative part of `+`: whether a sum rounds depends on the operands met on
the way, and a set closed under `+` would be only the integers up to 2^53 and their scaled copies, with a
bound on the number of terms. A *type* can say it, since a type chooses its operation:

- `min` and `max` are associative on ordered floats. `Ordered of F` (`spec/stdlib.md`) has no NaN, so a
  `Monoid` over it can have its props proved.
- A sum that accumulates exactly and rounds once at the end is associative whatever the grouping. That needs
  a type of its own (`ExactSum of F`) with a wide accumulator. It gives another, more accurate, result
  than the sequential float sum, so the program has to ask for it.

`cap Monoid` is built (2026-12-27, `spec/stdlib.md` §4.18); neither of the two types is.

## Taken from Bend 2 (`paper/BendRT.pdf`), and not

- Taken: two versions of a fork, parallel near the root and today's sequential code in the leaves; split
  only until every core has work; children write into holes of the parent's cell; free lists per lane.
- Not taken: forks that must split work into equal parts (chunks on demand were 2.7 times as fast for
  `median_filter` above), and marks in the source as the only way to get lanes.

## Order of work

1. **Done.** Lean model: `Fixed/Parallel.lean` (the result), `Fixed/Memory/Runtime/Local.lean` and
   `Lanes.lean` (the heap), `Fixed/Concurrent.lean`.
2. **Done.** The check, `backend/Lanes.scala`: which loops that fill an array may fork, and for the others
   the effect or the lent value that forbids it, in the memory report. It runs on the reference-counted code,
   where the callback is compiled into its loop and every count operation is visible. Every `tabulate` of the
   ten programs in `bench/imaging` may fork.
3. **Done.** Runtime (`fx_lanes` in `fixed_rt.c`): free lists, heap chunk, `pending`, both frame stacks and the
   abort state per thread; a pool of threads that start at the first fork; parts from one atomic counter, each
   lane sizing its next part by the time its last one took. The parent runs the loop itself until it has
   measured that the rest is worth a fork. A `tabulate` inside a lane stays sequential, and so do WebAssembly
   and the GPU.
4. **Done.** `tabulate` on the CPU, `--no-parallel`, `FIXED_RT_LANES`, and measurements
   (`docs/baselines/lanes-2026-12-25.md`).
5. **Done.** Independent calls (`backend/Forks.scala`, `fx_fork` in `fixed_rt.c`): a tree's `fold`, and any
   function with two to eight calls of itself that do not need each other's results. Each has a second version that
   offers those calls to other threads; the version before is the sequential code in the leaves. What a thread
   takes is the oldest offer of another, so the largest. Generic code forks as well: a witness is static data, and its
   `kind`, read before the fork, tells whether a lane would change a count. Left: calls through a capability table,
   which need the row the capability declares.
6. **Done:** `par f(a(x), b(y), …)`, on the same runtime call (below). `cap Monoid`: done. `cap Parallel`: done
   ("`cap Parallel`" below). Sums: done (step 9).
7. **Done.** Builders into frames: the `unfold` and the `map` of a tree. Their result goes into the caller's area, one
   stack, which two lanes cannot both push on. A side that another thread runs builds in an area of its own, whose
   chunks the parent links into its area at the join (`area_link`; `formal/Fixed/Memory/Runtime/Splice.lean`).
8. GPU, `tabulate` first: one work item an element.
9. **Done** (2026-12-30; owner's decisions of 2026-12-29). Sums over ranges and arrays (`backend/Reductions.scala`,
   `docs/baselines/sums-2026-12-30.md`): see "Sums" below.

## Sums (owner's decisions of 2026-12-29)

1. **A failure in any run throws the runs away, and the whole loop runs again in order.** So the failure is always the
   loop's, whatever failed. Only a program that fails pays for it.
2. **A signed checked `+` stays in order for now.** To cut it, each run would also return the least and the greatest sum
   it came to.
3. **The rule is about laws, not about types.** Any `Monoid` counts, since its laws are proved or assumed.

The pass works on the reference-counted code, before the forks. It takes a counted loop whose step passes the value so
far through associative operations only, in the functions it calls too. It gives the loop three companions: one for
the halves of a range, whose calls of itself are the sides of an ordinary fork; one that tests the length, put in place at
the call, so that a short loop inside another costs what it did; and one that combines the runs. A `Monoid` counts only if it is
`Substitutive`: its laws are equations by `==`, and with a coarser `==` the result would depend on the timing of the lanes.
`foldMap` over a range now fuses, or there would be a list and no loop.
A loop whose call of itself is proved safe by what its round found stays in order (`Needs.Of.next`, 2026-12-30): a run that
starts in the middle would read where no round before it has tested.

Fixed on 2026-12-30: a step that used the value so far again after adding to it, `(a + f(i)) + a`, was taken for a sum and
gave a wrong number. The pass looked only for uses of the newest value; now a use of an older one is refused.

Left: signed checked sums; a list that was built, which has no middle to start from; a value so far that is an element of
the array ("Borrowed results" below, step 4); the shared version of generic code, where `combine` is called through a table.

## Borrowed results (owner's decisions of 2026-12-30)

`ws.fold(0, (a, s) -> …)` over an array of strings stayed in order, and the reason was not the string. The library reads an
element with `$element(a, i)`, and the result of a function was always owned: it duplicated the string, and the step dropped
it. The same loop over positions, with `ws.at(i)`, counted nothing and ran in lanes. `map` of such an array stayed in order
for the same reason, and `parMap` and `parFoldMap` were `E113` there, also for `(w) -> w.concat("!")`, which
`spec/stdlib.md` Rule S4.18 allows. Of 100 searches through a million strings, on a busy machine: `fold` 484 ms with one lane
and 469 with 16; `at` 405 and 186.

1. **A function lends its result** where each path that returns gives a part of what it borrows, or a constant. Its caller
   makes a reference only if it keeps the result. A field that code reads itself is treated so already (Rule PR5.4.b); this
   says the same of calls, and of the result of a branch. It is a rule for every function, not for `$element`: its body in
   the place of the call does not help, since the result of an `if` is owned too.
2. **The value so far may be borrowed too**, as a second step: the longest string, the first match. A run returns one of the
   elements, and the parent makes one reference at the join.
3. **A step that keeps many elements stays in order**: a filter, a grouping. The parent cannot know how many references to
   make; that is Rule MM17.3.

Order of work:

1. **Done** (2026-12-30). Lean model, `Memory/Runtime/Results.lean`, on top of `Borrow.lean`, which is about borrowed arguments and
   has plain values as results.
2. **Done** (2026-12-30). The set of functions that lend (`Results.scala`): the greatest one that agrees with itself, on the
   code before counts. `Rc` for calls, branches and values of several words, and the count checker (`formal/Counting`). The
   rule is `spec/memory_management.md` Rule PR8.5.
3. **Done** (2026-12-30). `fold`, `map`, `parMap` and `parFoldMap` of an array of strings and of records with strings, in lanes.
4. A borrowed value so far. **Done** (2026-12-30) for the first of the highest by a key; the first match waits for lanes that
   can be cancelled. See "A borrowed value so far" below.

What the work showed:

- **A fork must know which results are lent.** Where one side fails, the runtime frees the results of the others. A lent one is
  not the side's to free: it was freed under its owner until the test `modes/lent_aborts` was written.
- **A text that may grow** was owned by every function that ends in a `concat` of it. So `(w) -> w.concat("!")` took a reference
  to each element. It is owned now only where some call gives the text for the last time (Rule PR8.2.b).
- **The checker had a hole**, found by its random programs: a part of a cell on a frame counted as owned after a fill. Fixed.

Measured on an array of a million elements, best of 15 runs, in ms, making the array included (33 with one lane, 17 with 16).
The machine was in use, and the times with 16 lanes say little beyond the order of size.

| Program | before, 1 lane | before, 16 | now, 1 | now, 16 |
|---|---|---|---|---|
| 100 × `ws.fold`, strings | 289 | 295 | 223 | 94 |
| 100 × `ps.fold`, records with a string | 309 | 307 | 248 | 121 |
| 50 × `ws.map((w) -> one(w == "777"))` | 171 | 166 | 147 | 63 |
| 10 × `ws.map((w) -> w.concat("!"))` | 166 | 157 | 156 | 145 |
| 10 × `ws.parMap((w) -> w.concat("!"))` | `E113` | `E113` | 155 | 144 |

The benchmarks of `bench/` execute the same number of instructions as before, and the time to compile did not change.
The last two rows gained nothing with 16 lanes, and their memory grew; the next section is about both.

## A borrowed value so far

Step 4 above: the longest string, the highest by a key, the first match. The model has all of them
(`formal/Fixed/Reduce.lean`), the compiler all but the first match (`backend/Choice.scala`, `backend/Reductions.scala`).

What these loops have in common is a step that either keeps the value so far or takes another one, and never makes one of
both. So the result is one of the values that the loop came by, and it is lent if they are. The rule is about that shape. It
is not about strings, and it holds for numbers: the greatest of `f(i)` is such a loop, and stayed in order before.

1. **The highest by a key**: `if key(new) > key(best): new else best`, with the same `key` on both sides. There is no
   identity, and none is needed: each run starts with what the loop starts with (`call_pick`). The key is any function of
   the value that performs no effect but an abort, on integers (`order_key`). Not on floats, where NaN breaks the order.
2. **Only where ties keep the first.** With `>=`, a run that finds nothing gives back the start, and that would take the
   place of an equal value found before (`last_differs`). Such a loop stays in order.
3. **The first match**: `match found: Some(_) => found, None => find(new)`. `None` is the identity (`call_first`).

The loops of fused streams are counted loops as well, since 2027-01-01 ([streams](streams.md#lanes-without-chunks)).

**Built** (2026-12-30; `spec/quantities.md` Rule Q5.13.a, site 3):

1. The loop in order keeps its code. For the runs the compiler makes copies of the loop, and of the functions of its step, that
   borrow the value so far and lend their result. Which functions lend is computed again with the copies (`Results.scala`).
2. The operation that joins two runs is made of the step's own test, with the values of both runs in it. So the key must be
   the same code on both sides, be it in a branch, behind `&&` or in a function of its own.
3. The parent makes one reference at the join, if it keeps the result (`Results.join_take`). Rule PR8.5 gave this already.
4. The key may fail. If a run fails, the loop runs again in order, as a checked sum does.

What stays in order, beside the last of the highest: a step whose branch does work of its own that can fail, since a run may
take a branch that the loop does not; and the shared version of generic code, where a value is one word of unknown kind.

Checked with random steps, half of them near misses (another key on one side, `>=`, a value changed on the way), 16 lanes
against `--no-parallel`: no difference. The same programs find the wrong sum above in the compiler of the day before.

Measured on an array of a million records: 100 searches for the highest by a key, and 30 for the greatest string. Best of
25 runs in ms. The machine was in use, less so than for the tables above.

| | 1 lane | 4 | 8 | 16 |
|---|---|---|---|---|
| before | 450 | | | 451 |
| now | 251 | 97 | 89 | 92 |

One lane gains too: a run borrows the elements it takes, where the loop in order counted each. The program made 131 million
references before and makes 1 million now. Why more than 4 lanes gain little was not looked into. The benchmarks of
`bench/` execute the same number of instructions as before, and the time to compile did not change.
**The first match waits for lanes that can be cancelled** (owner's decision of 2026-12-30). In order, `find` is not called
after the first match. A run that starts later does not know of one, so a match near the start would cost a whole run where it
cost next to nothing. A run that finds a match has to stop the runs after it. Stretches that double in length would only bound
the waste, and were not chosen. The TODO is under "To explore" below; until then such a loop stays in order.

## Memory that lanes share (owner's decision of 2026-12-30)

**The problem.** A freed block went to the lists of the thread that freed it. The caller frees what lanes made, and the
lanes of the next loop took new memory: 60 rounds of `ws.map((w) -> w.concat("!"))` needed 80 MB with one lane and
1.6 GB with 16. `tabulate` of strings did the same before borrowed results.

**Built** (2026-12-30; `spec/memory_management.md` Rules PR7.3.b and MM17.2.a):

1. Free blocks go back to their chunk, and a chunk that has all its blocks is contiguous memory again, for any thread and
   any size.
2. The elements of a large array are released in lanes, once the program has started some; `--no-parallel` still means one
   thread. A lane frees only what nothing else holds. Model first: `Memory/Runtime/Ends.lean`.

**What did not work.** The first version gave blocks on in lists of 256, as they were freed. Memory was right, but 16 lanes
took 1.9 s where they had taken 0.7 s. The lock cost nothing: the misses did. Each block was in the cache of the thread that
freed it, and after some rounds the blocks of a list were all over memory, so no access could be foreseen. New memory
is contiguous, which is why it had been faster. Release in lanes alone made that 0.5 s, whole chunks 0.3 s.

Measured with an array of a million elements, and for the tree a complete one of depth 18: least time of 7 runs, and most
memory. The machine was in use.

| Program | before, 1 lane | before, 16 | now, 1 | now, 16 |
|---|---|---|---|---|
| 60 × `ws.map((w) -> w.concat("!"))` | 755 ms, 78 MB | 655 ms, 1660 MB | 593 ms, 80 MB | 335 ms, 84 MB |
| 60 × `tabulate(n, (i) -> i.show())` | 1299 ms, 40 MB | 676 ms, 1673 MB | 1143 ms, 41 MB | 333 ms, 44 MB |
| 60 × a tree on the heap, folded twice | 313 ms, 18 MB | 393 ms, 258 MB | 289 ms, 18 MB | 479 ms, 22 MB |

With one lane, a release is faster because it frees each element when it finds it, where it used to go through the array
first and then through the dead elements.

**The price.** The tree takes about 20% longer with 16 lanes, though 12 times less memory: its caller frees it alone, and
the lanes then write to memory that is in the caller's cache. Freeing a large tree in lanes would help; an array says how
long it is, and a tree does not. Not planned until a program needs it. The benchmarks of `bench/` execute up to 2% more
instructions with one lane where they free much (`rbset`, `strings`, `fail_chain`), and as many as before elsewhere. The
cycles of `strings` moved between 2% fewer and 9% more with the alignment of its code alone. With 16 lanes the seven
imaging programs that were timed show no difference beyond that of two runs, except perhaps `octree_cast`
(27.2 and 30.7 ms at best, 35.5 and 37.6 in the middle).

## What a lane needs of the code before it (owner's decision of 2026-12-30)

A proof takes a check away, and may hold only because earlier code returned. No operand shows this, so a lane that starts
early could read outside an array. The compiler first kept a list of such proofs beside the code, by place in the source,
and the fork pass matched places with what was left after inlining, fusion and copying. Each pass that moved code was a new
way to get this wrong.

Now the need is in the code. Lowering puts a note before the check's place, `Rhs.Needs` (`backend/Needs.scala`), which
names the `let`s that the proof reads. A note is not an operand: it keeps no dead code alive, costs nothing at run time and
emits nothing. A pass that renames `let`s renames them in the notes, a pass that copies code copies its notes, and a pass
that matches two `let`s in a row looks past them (`Needs.Past`). A name that is gone counts as code that has not returned,
so a pass that forgets the notes costs a lane and never a check. The prover is asked for the exact need only where a lane
depends on it, since asking for all of them doubled the time to compile the imaging kernels.

What had to be right, each found by a program that lost a fork or read outside an array:

- An abort test takes in what follows it under a new name (`Aborts.tested`).
- Code that becomes a function of its own leaves its needs with its caller (`Needs.without`, `Needs.own`).
- A value that is built and taken apart again is code that another pass may replace.
- A check in a `handle` has no code of its own where the `handle` stands. The call of the handled code has its place.
- A proof that reads only code which cannot stop still gets a note: in a loop, a test of the round before may be behind it.
- A proof about the code that a call runs, that it ends or an entry of its table, orders the sides of a fork. For the next
  round of a loop it says nothing, or no sum with a checked `+` would be cut.
- Where a function's code takes the place of its call, a note that names the call names that code instead
  (`Needs.instead`). Without this a value made before both sides kept them in order.
- What a function states of its own result is proved at the call that it returns. That call needs nothing for it.
- A pass that goes through a few `let`s it knows and stops at any other must know a note (`DirectEvidence`), or an
  optimisation is lost.

One cost is left. A function whose callers cannot all prove what a read in it needs has a second version, with the test
(`spec/stdlib.md` Rule S4.16.g). The note of the read is in that version too, though its test is still there, so a loop of
that version can stay in order. Of 1,291 random programs one loses the lanes of a loop this way and ten get more lanes. None
of the 1,612 programs of the tests, the examples and the benchmarks changes by more than numbers and the order of operands.

## `par` (owner's decision of 2026-12-26)

The plan had `both(() -> f(x), () -> g(y))`. The owner asked for a better name and for any number of sides. A function
cannot give that: a tuple has two elements (`spec/type_system.md` Rule 5.12, OQ-T7), so three results would have no
type. `par` stands before a call instead, and the callee says how many arguments there are. It is Multilisp's `pcall`.
Without the word it is the same program, there is no closure for a side, and a lambda that is called names the results.

Refused: `together(…, …, (a, b) -> …)`, which needs a typing rule of its own and a closure a side; `par let a = …, b = …`,
a larger change of the grammar. `par` is reserved: `par (a, b)` would call a function of that name.

Order of work:

1. **Done.** Lean model: arguments of different types (`par_same`), any number of sides (`Concurrent.lean`), and sides that
   build for different areas (`Splice.lean`).
2. **Done.** Parser (`parsing/Lanes.scala`, `P020`) and typer (`Effects.lanes`, `E113`). A lane is a mark on the argument
   (`Trees.Lane`), in the place of an ascription, so every pass that does not care reads through it.
3. **Done.** Lowering makes each lane a function of its own, `par.<offset>.<n>`; `Forks.scala` finds the lanes of a `par` as it
   finds the calls a function makes of itself, and `Lanes.Check` judges them. Its reasons are errors (`E113`), once the
   clones exist: a lane of generic code is judged for the types it is called with.
4. **Done.** Runtime: `fx_fork` gets a destination for each side. The compiled code places and frees the results (since 2026-12-27, when a result can have several words; before, a flag said which results are counted references).

What building it showed:

- **A lane borrows its parameters whatever its caller could give away.** `par` is often the last use of a value. As a
  function that owns it, the lane would take it apart, and be refused for that.
- **Lanes that do not lead back need other threads at once.** A recursion wakes them at a later fork, once the call at the
  root has run for 10 µs. A `par` in a loop has no later fork before its first lane ends, so it gained nothing at first.
- **What the borrow rule refuses.** Of 18 pairs of lanes as a program might have them, 9 were refused at first. Five only
  read strings: the functions of the runtime took their arguments over, so a lane could not even compare a shared string
  with a literal. Four keep a shared value in their result: a record with a shared name, an insertion into a shared tree,
  a longer list on a shared tail, a filter that keeps shared strings. Two of the four
  now run in lanes: since 2026-12-27 the parent makes the reference that a lane passes on whole before the fork (Rule MM17.1.a), as for the
  record and the longer list. The other two take the shared tree or list apart and stay refused (Rule MM17.3).
- **The five had one cause, not five.** Who frees an argument has to follow from what the callee does with it, for every
  callee. The runtime was an exception: a table said for each of its functions "borrows all" or "drops all". Now each has a
  signature, one answer per argument (`spec/memory_management.md` Rule PR8.2.b), and reference counting, demands, frames
  and lanes ask the same question of a runtime call as of any other. One of the five needed the same for the function that
  `map` calls with each element. Closures and capability tables are what is left (below). On one thread `strings` of
  `bench/runtime` does 2.0 million count operations where it did 8.0, runs 4 % fewer instructions, and takes the same time;
  no other program of `bench/runtime` changes its counts.

## What independent calls showed

- **Folds had to borrow.** A fold on the last use of its tree owned it and freed each node on the way, so the lanes
  would have changed shared counts, and most folds are such. Now a function with sides borrows what it only
  reads. The note that this costs 18 % on `bintrees` was older than frames: the tree is in the caller's frame,
  and freeing it is a reset. `bintrees` takes 8 % less time on one thread, `scratch_tree` 14 % less. A fold
  of a tree on the heap runs 1.3 % more instructions in the same time.
- **Forks end at a depth.** A node cannot know the size of what hangs below it. A tree that is one long path
  with small side trees uses up the depth on that path. The sequential version would need a way back into the
  forking one, for example a test of whether any thread waits for work.
- **Building was what was left.** `bintrees` and `tree_twice` spent most of their time in the `unfold`; with step 7 they
  take 0.5 and 0.7 times as long on 8 threads as with only folds in lanes. On one thread `scratch_tree` takes 5 % longer.

## What builders showed

- **Waking threads can cost more than it saves.** A tree of 2^14 nodes takes about 100 µs to build. In a loop of such
  builds the threads were woken at each step, and 16 of them made the program take twice as long; so did the folds
  before. The runtime now times a site's calls below 1 ms with and without other threads, and keeps what is faster.
- **A pool of chunks did not pay.** A join frees the chunks its area had kept. Handing them to the next lane instead saves
  their page faults, but peak memory of a loop of builds went from 43 MB to 438 MB and most times got worse.
- **Limit.** Calls of 1 to 2 ms that build and drop a tree in a loop gain up to 4 threads and nothing on 16.

## Measured: closures and table entries with a signature

The second half of "who frees an argument follows from what the callee does with it". A call through a closure or a
capability table shows no callee, so today it takes every argument over. The caller cannot know the function, but it knows
the type of the closure, or the member of the capability. Either could say which arguments are borrowed.

- **What it would give.** Lanes that call an unknown function on a shared value: today that is refused twice, for the count
  and because the function is not known. Generic code that compares elements through `Eq` or `Ord` counts each element up and
  down for nothing.
- **What it may cost.** Borrowing everywhere loses reuse in place: `xs.map(f)` with an `f` that rebuilds its argument needs
  to own it. A member such as `eq` never gains from owning; `combine` of a `Monoid` does.
- **Measured** (2026-12-26, `6b7a8497`; probes in the generated code; the 19 programs of `bench/runtime`, the 8 of
  `bench/imaging` that ran, and the 4 of `examples` that built with `ship`). `lodopab_fbp` and `walnut_fdk` stopped before
  the end, as their input was not given.

  | Part of the call | Count operations | Where |
  |---|---|---|
  | Arguments of a table's member | 0 | no program calls through a table; without specialisation `generic_sum` does so 8.0 million times and still counts no argument |
  | Arguments of a closure | 0 | no program passes a counted argument to one and keeps it |
  | The closure itself | 6.4 million of 6.4 million | `closures`; without specialisation also 16 million of 32 million of `generic_sum` |

  A prototype whose calls borrow the closure takes `closures` from 6,400,035 count operations to 35, with 42 % fewer
  instructions and 12 % less time (10.9 to 9.5 ms, best of 20). It was run on that program only. A zero
  above means that these programs do not do it: none of them keeps strings or records and compares them through a table.
- **Lanes.** Of the fork sites in the reports of `bench`, `examples` and the modes corpus, 22 are refused for a count and 3
  for an unknown function. At least 7 of the 22 count a closure (type `A -> B` or `A -> u64`), all in generic code; borrowing
  it removes that reason, and the call of an unknown function then remains.
- **So**: what counts is the closure itself, and borrowing it by a rule of its own is not the way (next section).
- **Seen on the way, and built**: the 25 million count operations of `inversions` were not of this kind. The derived `fold`
  owned the list it walks, as each call is the last use of its argument, while `para` still held every cell of it: two
  operations a cell. Now a part of a value that outlasts it is borrowed (`spec/memory_management.md` Rule PR5.4.b), and `para`
  ends a frame of its stack after the callback, not before: 15,000 count operations are left.

## Next: a closure is a cell, and its call a `match` (2026-12-26)

**Why not a rule for closures.** If every call borrowed its closure, the caller would free it after the call, and a call in
tail position whose closure ends there would be no jump. A machine whose next state is a closure in a cell runs 2,000,000
steps today; in the prototype that borrows it runs 200,000 and overflows the stack at 300,000. Rule PR7.3.a guarantees no
such jump, but programs have it. The other way out, a second entry of each closure's code that takes the closure over, is a
second convention to maintain.

**The design.** A closure cell says which code it holds. A call tests for the closures the compiler knows; where one
matches, the captures are fields read from a cell of known shape, and the code is called directly with them
(`code@explicit`, which exists):

```
f(v)   if f holds lambda.17: read its captures, call lambda.17@explicit
       if f holds lambda.23: read its captures, call lambda.23@explicit
       otherwise:            call through the pointer, as today
```

The closure is then a value that is matched, and the rules for every other cell say who frees it, what is borrowed, what is
reused, and that a scope closes before a tail call. This is defunctionalisation (Reynolds); the owner pointed to ParLang
0.5.0, whose Core machine is derived that way (its ADR 0008) and whose check for GPU kernels refuses unknown functions (its
ADR 0010).

**Measured** on programs that write the closures as `data` by hand, built by the compiler as it is:

| Program | Closures today | Borrowed (prototype) | As `data` |
|---|---|---|---|
| `closures`, instructions | 151.6 M | 87.6 M | 69.8 M |
| `closures`, median time | 11.6 ms | 10.3 ms | 9.7 ms |
| the machine above, 2,000,000 steps | runs | stack overflow | runs |

**Order of work.**

1. **Done.** Lean model: a condition "this closure holds that code" (`Rhs.holds` in `formal/Fixed/Counting/Code.lean`), in the
   checker, the interpreter and the random programs of `CountingRuns.lean`. No other rule was needed. `Examples.lean` has a
   call of a closure it borrows, with no count operation where the code is known, and of one it owns, with nothing left to do
   after the call.
2. **Done.** The compiler (`backend/Dispatch.scala`, `spec/memory_management.md` Rule PR5.6.a), simpler than planned: a
   closure is a constructor of its captures and its call a call of a function that switches on the tag, so Core needed no
   condition, no code is called through a pointer in a program, and there is no fallback. The condition of the Lean model is
   not used by the compiler; step 5 may need it, as a table has no tag. The checker accepts the counted code of the whole
   corpus as it is.
3. **Done.** The application link gives the closures of packages their tags and writes the dispatch functions
   (`backend/ClosureLink.scala`, Rule CM8.8.a). No closure holds a code pointer. A package's demands and lanes are decided
   before the link, so its calls hand everything over, and a lane in a package may still not call a closure. That needs
   either the check at the link, or clones there (Rule CM8.7).
4. **Done.** Lanes: the dispatch function is judged as any function is (`modes/closure_lanes`).
5. The same for a capability table, which is static data: a test of which table it is.
6. **Done, for a program compiled from its source.** A call branches between the closures that can reach it, not between all
   of its kinds (`backend/Reaching.scala`, Rule PR5.6.a), and `E113` names the closure it refuses. The link of packages still
   goes by the kinds.

**Found while building.** A dispatch function is shared by all calls of one kind. One caller that keeps its closure made it
borrow the closure for all, and a machine whose states are closures then had something to free after each jump: a stack
overflow after some 100,000 steps. The rule that a loop borrows only what each jump passes on borrowed covered a function that
calls itself; it now covers functions that call each other (Rule PR8.2). The same could happen without closures.

**Found while building the link step.** A branch on the tag costs more than a load of a code pointer where nothing can be
inlined. Two packages that call each other's closures 60,000,000 times ran 16 % more instructions with the packages compiled
one by one, as the link did. The link then compiled the packages and the runtime as one module, as a program is (since
2027-01-01 a release link compiles them in units, which costs less still,
[step 7 of incremental compilation](incremental-compilation.md#step-7-a-release-link-that-uses-its-work-again)):

| Two packages | Code pointers | Tags, modules apart | Tags, one module |
|---|---|---|---|
| Instructions | 2,900 M | 3,360 M | 2,400 M |
| Best time of 5 | 202 ms | 219 ms | 146 ms |

Of the 189 test programs in `modes`, 172 give the right output when compiled as a package and linked. One is the `par` over a
closure above. The other 16 stop at `E060`, a choice point of a package with no candidate, as they did before.

**How the closures that reach a call are found.** Each cell is followed from where it is built, through variables, fields,
parameters and results, until nothing new arrives anywhere. A cell is known by the place that builds it, so a list of
functions made in one place does not mix with one made in another. If the analysis lost a closure, the call would run another
one, with no error. So it was tried with a compiler that ends the program where a closure of the right kinds arrives that the
analysis left out: none did in the 190 test programs of `modes`, and one did after the analysis was broken on purpose.
`modes/closure_flow` sends closures of equal kinds through a list, a cell, a handler, a capability and other closures.

**The limits, and what clears each.**

- *Closures of another package.* The set of closures of a function type is known when an application is linked, not when a
  package is compiled. The link step already is to assign tags that are unique in the program and to write the type table
  (Rule CM8.8, `docs/plans/implementation-plan.md` item 8). Closures take their tags there, and the dispatch functions are
  written there, so an executable has no unknown closure (step 3).
- *Lanes.* Without a fallback, a call of a closure is a call of known functions. Tried by hand with `par` over a list of
  functions: with closures `E113` (it changes a count), with `data` accepted, also where a capture is a string that is only
  read. A closure that keeps a shared capture is refused, as such a function is today (Rule MM17.3). One such closure would
  refuse every site that calls its type, wherever it is in the program. It did at first: `modes/closure_data` and
  `modes/closure_lanes` could not be one program. Now a site takes the closures that can reach it (step 6). What is left:
  all calls of one function count as one, so a function that a lane and other code call with different closures is judged
  for all of them. The way out would be a copy of the function for the lane, or a test before the fork of which code the
  closure holds, as generic code tests a witness's `kind`; that needs the closure at the fork, so not one still inside a list.
- *Size.* None found up to 128 closures of one type. The arms are in one function for each type, so the code grows with the
  closures and not with closures times calls. A list of 128 functions applied to 50,000 values:

  | Closures of the type | Instructions, closures / `data` | Median time | Binary |
  |---|---|---|---|
  | 2 | 296 M / 132 M | 25.3 / 23.8 ms | 20 / 20 KB |
  | 8 | 299 M / 160 M | 26.4 / 25.2 ms | 21 / 20 KB |
  | 32 | 299 M / 162 M | 26.4 / 26.6 ms | 30 / 28 KB |
  | 128 | 299 M / 163 M | 29.0 / 26.3 ms | 57 / 40 KB |

  This needs a tag that a jump table can use, a small number in place of the two code pointers; a chain of comparisons of
  pointers would grow with the number of closures.

## `cap Parallel` (built 2026-12-29)

`parMap` and `parFoldMap` are prelude code over `par` (`spec/stdlib.md` Rule S4.18.c). The runtime did not change. The compiler
got one form, `par` before a `tabulate` (`spec/quantities.md` Rule Q5.13.e.2), and puts `E113` at the program's call.

- **A type of the program is cut by its shape** (owner, 2026-12-29; `spec/type_system.md` Rule 7.4.m). `Tree satisfies Parallel`
  is all it writes, and each field that holds elements is a lane.
- **An array is cut by position**, with no copy: `parFoldMap` halves the range down to one element. A site times its own
  short calls, so the leaves run in order.
- **A list does not satisfy it** (owner, 2026-12-29). Lanes that skip along one list each keep a counted rest of it, which is
  refused. A first version built a balanced tree of the parts: a sum of squares over two million elements took 71 ms on
  eight lanes against 9.8 ms for `foldMap`. A cost of that size has to be visible in the program.
- **A text that grows was not lent.** A callback such as `(x) -> x.concat("!")` was `E113`, since a parameter in which a text
  grows was taken to be only read, and so got no copy that borrows it (`Kept.settled`, `Consume.growing`).
- **Shared code lost the lanes with no word.** With `--no-specialise`, or a spent `--budget`, a `par` that needs a clone ran in
  order. Two causes. `fx_w_data`, which finds the layout of a type at run time, was not on the list of what a lane may call,
  though each thread has records of its own. And shared code counts each value it hands to a callback. The clones that lanes
  need are now mandatory (`spec/compilation_model.md` Rule CM5.5, item 5), and a test builds every program with a `par` so and
  finds no lane refused.
- **A nested function shared its closure between lanes.** The halving of `parFoldMap` is a `rec fn` in its body, and its lanes
  read the callback out of its closure, which counts it. In a package that was `E113`. A recursive nested function that is only
  called now takes its captures as parameters (`backend/Lifted.scala`), which removes the closure for all such functions.
- **A member that calls itself, through a bound.** A `parFoldMap` that a program writes with `M.zero` and a call of itself was
  `B005` where it was called through `is Parallel`: the direct call built the shared body at a type without a table.

Measured, 4,000 elements with work of about 4 µs each, an array: 52 ms on one lane, 11 ms on eight, in the default build,
with `--no-specialise` and with `--budget 0`. Two million elements, sum of squares: `foldMap` 3.1 ms, `parFoldMap` 5.8 ms on one
lane and 3.9 ms on eight. So the members are for an `f` that costs more than a few instructions.

### Ways to share out a value, compared

Before Rule 7.4.m a type wrote both members. Three ways to write less were tried on a tree, a list and an array: a default body
that turns the value into an array; a member `sections(n)` that gives n parts to fold, with a count that the caller or the type
suggests; and the shape of the data. Median times in ms on one lane and on eight, 65,535 elements with an `f` of about 0.3 µs:

| Value | `foldMap` | By shape, no count | A count of 64 | A count of 8 | By position, 32 sections |
|---|---|---|---|---|---|
| Tree | 22.8 / 23.0 | 22.0 / 4.3 | 23.0 / 4.6 | 22.0 / 9.7 | |
| List | 22.5 / 21.7 | 21.8 / 22.3 | | | 22.8 / 6.7 |
| Array | | | | | 21.2 / 4.2 (halved to one element) |

- **A count gains nothing.** The runtime times the calls of a site and forks only where they are long enough, so the shape
  without a count is as fast as the best count, and a count that is too small is half as fast.
- **With an `f` of a few instructions** the tree of a million elements took 8.2 / 6.9 ms by `foldMap` and 7.6 / 4.9 ms by shape. A
  list of a million took 6.9 / 5.5 ms by `foldMap` and 18.1 / 8.7 ms in sections: finding the sections costs more than it gives.
- **So the members have no default body and no count.** The type says what its lanes are by its fields. A list has no two lanes,
  and `List satisfies Parallel` stays refused.

What the first programs with such members showed, all repaired:

- A callback that takes a tuple, a `Maybe` or a record was never copied into its loop, since the words of the parameter were
  joined before the captures were loaded. In a lane that was `E113`; elsewhere the loop was slow, with no word.
- In a linked program the `fold` that the compiler makes for a type of a library called the program's own entry for the type, which
  called the library's again, without end.
- A program with seven such types took four minutes to compile: the check of recursion walked every body of a member's name for each
  call, and now walks that of the receiver's type.
- A generic type's member that calls itself on a field was not found to be recursive (`spec/type_system.md` Rule 7.4.h.2).

A package can export `pub Tree satisfies Parallel` since members take `Cleanup of T` for their own type parameters (2026-12-29).

## Proposal: a lane keeps what it is lent (2026-12-30, agreed, waits for the design of `race`)

**Not to be built yet** (owner, 2026-12-30): the owner agrees with it once the design of `race` and of cancelled lanes is
settled. The end of this section has the answers and the other open work on lanes and concurrency that it touches. Until then
Rules MM17.1.a, MM17.2 and MM17.3 of `spec/memory_management.md` stand as they are.

**The problem.** A lane changes no count of a value it is lent (decision 4). So it cannot put such a value into its result,
except where the parent can make the reference before the fork (Rule MM17.1.a): the value is whole, a `par` passes it on, and
every path uses it equally often. What that gives (2026-12-30; `ws` an array of strings, `ps` one of records with a `name`):

| Program | Today | With the proposal |
|---|---|---|
| `par two(Row.Row(1, label), Row.Row(2, label))` | runs in lanes | the same |
| `ws.parMap((w) -> Row.Row(1, w))` | `E113` | runs in lanes |
| `ws.parMap((w) -> Row.Row(2, label))`, `label` from outside | `E113` | runs in lanes |
| `ps.parMap((p) -> p.name)`, and with `Row.Row(p.age, p.name)` | `E113` | runs in lanes |
| `ws.parMap((w) -> if short(w): w.concat("0") else: w)` | `E113` | runs in lanes |
| `Updating.tabulate(n, (i) -> Row.Row(i, label))` | in order | runs in lanes |
| `ws.parMap((w) -> w.bytes().size())` | `E113` | runs in lanes if a lane may give a reference back (point 4 below) |

**The rule.** A lane may put a value it was lent, or a part of one, into its result, on any path and any number of times. The
one condition is on what holds the value, a cell or the result of a call: the lane hands it on. It does not drop it, take it
apart or test its count. Point 4 of the answers below lifts the first of these three.

**Why it is sound.** What a lane does depends on the counts of its own cells only, so no lane reads the count that changes,
and the lender keeps the value alive until the lanes have ended. It follows that a reference can be made at any moment of the
fork and by anybody, and the heap at the end is the same. This is proved in `formal/Fixed/Memory/Runtime/Keeps.lean`:
`Fork.Ok.keep` (making one leaves the fork in order), `Fork.Ok.keep_step` (it changes places with any step of any lane) and
`Fork.run_join` (every run ends as if the parent had made all the references at the join). What needs an atomic operation is
only the addition itself, since two lanes may add to one count.

Not proved: a lent value that a lane writes into a slot of the array itself, as `ps.parMap((p) -> p.name)` does. The model
has the reference in a cell of the lane. Not modelled: how the machine orders atomic operations, a lane that is stopped from
outside, and a side that outlives its parent.

**How a lane counts.** One atomic addition for a part, such as `p.name`: lanes seldom meet at one part. For a value that a
loop captures, such as `label`, all lanes add to one count, so each lane adds up its references and adds the sum once, when
it ends. Code outside lanes keeps its plain counts.

Measured with a model in C, not with Fixed programs: two million elements, best of 9 runs, in ns per element, on 16 cores
that were in light use. "In order" is a plain count, as today.

| What each element keeps | In order | 1 lane | 4 lanes | 16 lanes |
|---|---|---|---|---|
| the captured value, an atomic addition each | 1.39 | 4.32 | 6.16 | 8.86 |
| **the captured value, one sum a lane** | 1.39 | 1.21 | 0.57 | 0.22 |
| **a part of its own, an atomic addition** | 2.16 | 4.41 | 1.32 | 0.77 |
| a part, made by the parent before the fork | | 2.62 | 1.87 | 1.54 |
| a part, noted by the lane for the parent (Rule MM17.3) | | 3.23 | 2.04 | 1.85 |
| parts in random order, an atomic addition | 13.62 | 13.99 | 3.84 | 1.18 |
| parts in random order, noted for the parent | | 5.56 | 4.54 | 4.06 |

With 100 steps of work for each element and 16 lanes the ways are within 17% of each other, but for the first row, which
takes nearly twice as long.

**What it replaces.** Rule MM17.1.a and its code in `backend/Forks.scala` and `backend/Lanes.scala`: the count of references
for each path, the versions of a lane that get theirs, the notes and the release after a lane that failed. Rule MM17.3, which
was a hypothesis: `run_join` proves that its log gives the same heap, and the log is slower. Rule MM17.2 changes from
"non-atomic everywhere" to "non-atomic but for what a lane keeps".

**What it costs.** Code that runs beside other lanes needs the atomic form, also the code in the leaves of a tree, which
today is the code of the sequential program. The column "1 lane" above shows it: about 2 ns more for each part that is kept.
A function that is called in a lane and keeps its argument needs a version for lanes.

**Who gains.** Of 282 programs (`bench`, `examples` and the modes corpus) 1,436 places fork and 1,372 do not, those in
library code counted for each program. 43 of these, in 17 programs, are refused for a count. The only one in `bench` is in
shared code that a clone replaces, so no benchmark would be faster. Some of the 43 take a value apart, which the proposal
does not allow either. So the gain is in programs that get `E113` today, or run in order without a word, and in a simpler
rule.

**What it does not do.** A value that a lane keeps for a while and gives up again (`w.bytes().size()`), one that it takes
apart to rebuild it (a tree with one more element), and reuse in place inside lanes. For the first there are two ways: the
compiler sees that the cell ends in the lane and makes no reference for it, or a lane may give a reference back. The model
allows the second at any moment (`release_gain`), and the owner agrees with it (point 4 below).

### To review with it

| Open work | Where it is | What the two have to do with each other |
|---|---|---|
| Cancel a lane that runs | TODO under "To explore" | A lane that is stopped may have a cell in hand that keeps a lent value, which it may not drop. It could look only between two elements, where it has none; or hand the cell to the parent; or give the reference back. And a lane that adds up its references must add the sum before it stops, or the value is freed while it is in use |
| The first match, `parFind` | wait for cancelled lanes | Little: a run lends the element it finds, and the parent makes one reference (`Results.join_take`). What the later runs kept is released by the parent |
| `race`, `Concurrent`, async I/O | outline, `spec/effects.md` Rule E4.7 | The proposal needs a lender that holds the value until the lanes have ended. If `race` goes on while the side that lost still runs, that is not so, and `spec/memory_management.md` §17.4 applies: atomic counts for all that the side reaches, or marks as in Lean 4. If `race` waits until that side has stopped, the proposal covers it |
| Release of a large array in lanes | built, Rule PR7.3.b | A lane frees only what nothing else holds. An array of rows that all keep `label` would be built in lanes and released by one thread. Giving references back in lanes would change that too |
| Results with a duty to release, before a lane that can abort | refused, `docs/plans/resource-ownership.md` | The same question as for a cancelled lane: who releases what a lane has made when the fork does not end well |
| A filter or a grouping in lanes | in order ("Borrowed results", item 3) | The counts would no longer stand in the way. How two runs are joined stays open |
| Numbered refusals | not started | L1 would mean less than it does now. A number never changes its meaning, so this decision comes first |
| Lanes that call closures or members of a package | gap 16 of `docs/feature-matrix.md` | A version for lanes of a function that keeps its argument has the same obstacle |
| `tabulate` on the GPU | step 8 of the order of work | One work item an element has no lane to add up in, so a captured value would cost what the first row of the table shows |

**The owner's answers** (2026-12-30). Nothing of this is built before the design of point 1 is settled.

1. **`race` cancels the other side.** It is not enough that it waits until that side ends by itself.
2. **How a lane sees that it is cancelled is left for later**, with the design of cancelled lanes. The first proposal is that
   it is observed as an effect, an interruption.
3. **A lane may change a count with an atomic addition**, once point 1 is settled.
4. **A lane may give a reference back**, once point 1 is settled. So the condition on what holds the value falls away for a
   lane that drops it, and `ws.parMap((w) -> w.bytes().size())` can run in lanes. Taking it apart to reuse its cell stays
   refused.

What follows for the design (author's notes, not decided and not modelled):

- **An interruption that is an abortive effect needs little that is new.** Such effects may enter a lane already (Rule
  Q5.13.a.1), and a lane that aborts drops what it owns. With point 4 that includes the references it made to lent values, so
  a cancelled lane may have such a cell in hand.
- **A lane still runs between the moment it is cancelled and the moment it sees that.** Until then it reads what it was lent.
  So either the program goes on after `race` only when the cancelled side has stopped, or what the side was lent has to live
  without its lender, with the counts of `spec/memory_management.md` §17.4. This is what is left to settle of point 1.
- **A drop in a lane may need no test for a lent cell.** While a lane holds a reference it made, the count is 2 or more: its
  own and that of the lender. So a count of 1 says that the cell is the lane's alone, and it may be freed; any other is
  lowered by an atomic subtraction. This does not hold for a captured value whose additions the lane has still to add, so the
  two ways of counting need a design that fits both.

## Numbered refusals

Asked for by the owner (2026-12-26), after the rule numbers of ParLang's `kernel-check`. The memory report and `E113` say in
words why a call stays sequential. Each reason gets a number that never changes and is never given to another reason, so
that a test, a script or a page of the documentation can name it. To number, as they are in `backend/Lanes.scala` and
`backend/Forks.scala`:

| Number | Reason |
|---|---|
| L1 | changes the count of a value the lanes would share |
| L2 | calls a function that is not known here |
| L3 | may diverge |
| L4 | calls a runtime function, or has an effect, that is not for lanes |
| L5 | builds a capability table |
| L6 | its result goes to the caller's frame, or into a cell of its caller |
| L7 | its calls of itself build cells without a count word |
| L8 | something must run between the lanes, such as the release of a resource |
| L9 | fills one element at most |

The report's `reason` starts with the number, and `spec/quantities.md` Rule Q5.13 gets the table. The GPU, step 8 of the
order of work, continues it for what only a kernel refuses. Independent of the closures; small.

## To explore

Points the owner asked to keep in view (2026-12-25). None blocks the order above.

- **Done. A callee that wants to own what it only reads** (found by `bench/programs/arrays/registration`, 2026-12-26). In
  `fn moved(p: Pose, d: f64) -> Pose = Pose.Pose(p.x + d, p.y, p.angle)` nothing of `p` is kept, but `moved` takes `p`
  as its own, to build the result in its cell. A lane that calls it with a `p` from outside counted `p`, so
  `par f(work(moved(p, 1.0)), work(moved(p, 2.0)))` was `E113`, and a `tabulate` whose steps do the same ran in order,
  with no word but in the report. Now what lanes share is lent to a copy of `moved` that borrows it and builds a new
  cell (`spec/memory_management.md` Rule PR8.2.a, `Kept.lendableIn`): from a lane of a `par`, from the steps of an array and
  from a function whose calls of itself fork. The copies are those the compiler already made for a value that its caller
  keeps; new is only for whom. Still refused: a callee that copies the value or keeps a counted part of it (Rule MM17.3), and a
  function that takes apart the tree it recurses on while it forks.
- **Done. A tree that is only read, with leaves that are taken apart** (found by `bench/programs/arrays/mri_sense`, 2026-12-27).
  `gathered(coils)` reads a tree of coils in a `par` and gives the wave in each leaf to a function that would reuse its
  cell. `gathered` borrows the tree in any case, so it got no copy, and the count of the wave changed in a lane: `E113`.
  Now a parameter that is only read has a copy for lanes too, unless everything it reaches only reads it
  (`Kept.settled`).
- **Results that keep a lent value.** A `par` has this for whole values (Rule MM17.1.a). For the rest see "Proposal: a lane keeps
  what it is lent" above (2026-12-30, agreed, waits for the design of `race`).
- **Reuse in place inside lanes.** Decision 4 loses it for the input of a parallel tree fold: the new tree
  is built before the old one is dropped. It needs a fact that a whole tree has no sharing, not only its
  root: from types (an affine capability), from how the tree was built (the result of an `unfold` whose
  seeds hold no counted value), or a count test on the way down that forks only below cells held once.
- **The last rest that `para` gives out** (2026-12-26). `para` ends a frame of its stack after the callback, so the frame
  holds the cell and the callback borrows the rest (Rule PR5.4.b). At the last step nothing else would hold that rest if
  the list is on its last use, and a callback that rebuilds it could reuse its cells; now it copies them, at most one
  list length of cells a walk. `para` could test for the last frame and end it before the callback there: a test a step
  and a second copy of the callback's code. Only for a program that rebuilds the rest at the first element and nowhere
  else; none is known.
- **Steps per node as a first guess** (2026-12-26). The runtime times a site's short calls with and without other
  threads. Inferred costs (`spec/cost.md` Rule CT6.1, deferred to a future release) cannot replace that: the size is erased
  (Rule CT5.1), so nobody knows how large a tree an `unfold` will build; a step is no unit of time, and `O(n)` hides
  the constant that decides here; and neither shows what memory and waking threads cost. Once steps are inferred, the
  steps *of one node* can spare trials: fork at once where they are many, never where the whole call is constant, estimate a
  loop from its count, and offer the larger of two sides first. A profile with measured cycles, which Rule Q5.13.d allows,
  would serve better still. Neither is worth building for forks alone: a trial is eight calls a site, and a site tries again
  after 255 calls.
- **Atomic counts** only for values that are shared by lanes, marked before the fork as Lean 4 does. The marking walks the
  value. The proposal above needs no marks where all lanes end before their parent goes on.
- [ ] **TODO: cancel a lane that runs** (owner's decision of 2026-12-30). To be designed with `Concurrent` and `race`, as
  one mechanism for all that need it:
  - the first match, where a run that finds one cancels the runs after it and never one before it. So its result is still
    that of the loop in order, and it needs no `Concurrent`;
  - `parFind`, for the same reason;
  - `race`, which cancels the side that lost.

  The first proposal for how a lane sees it is an effect, an interruption (owner, 2026-12-30). To settle: at which
  points a lane looks, and what that costs a tight loop; what a cancelled lane releases, and in which order. In the
  runtime today a lane skips work that has not started after a failure at a lower position (Rule Q5.13.c), but nothing
  stops a step that runs. What it has to do with values that a lane keeps is in "To review with it" above.
- **`Concurrent`**: its operations with async I/O; how the side that lost a `race` is stopped, at which
  points it looks, and when its resources are released (`docs/plans/resource-ownership.md`). In the model
  a lane can drop what it owns at any point (`Fork.stop_ok`); payloads with obligations are not modelled.
- **`parFind`**, the ordered form of a race: the lowest match wins. `same_result` should carry over. It waits for
  the TODO above.
