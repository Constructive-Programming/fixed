# Results in the caller's area

**Status: in progress (started 2026-12-22).** The runtime and the Lean model of the memory have two frame areas and the pointer parameter (`2ed959e0`). Part 1 is built: direct calls pass the parameter, and the `#frame` clones are gone. Part 2 is built: lists and trees built from their first cell on lie on the frame of a caller that only reads them. Part 3 is built in part (Results).

Read first: `spec/memory_management.md` Rules MM3.1, MM4.1, MM4.2, MM6.2, MM7.1 and MM7.3; `docs/decisions/P6-resolution-round-2026-11-20.md`, "2026-12-22: results and temporaries on two stacks"; `formal/README.md`.

## Why

In a throwaway build, results built in the caller's frame, holes and fresh copies together changed the running time against today by −30 % (`points`), −23 % (`pairs`), −12 % (`shared_map`), 0 % (`inversions`), +1 % (`bintrees`), +5 % (`scratch_tree`) and +10 % (`tree_twice`). These numbers are a reason to try, not a target. A part that does not pay is reported and left out.

## The contract between the parts

1. **No change to Core.** `Frames` says where each allocation and each call's result goes: on the function's own area, in its destination, or (when it says nothing) on the heap. It also says which functions take the hidden parameter.
2. **The parameter** is the last one, a pointer to the area to build in, null for the heap. A caller passes null, its own area (`fx_frame_own` of its destination; `@fx_frame_a` when it has no parameter) or its own destination. A call of a function to itself in tail position never gives the function's own area, which ends before the next step begins.
3. **A destination cell may be a heap cell**, so the callee counts it as today. On a frame, the immortal marker makes `dup` and `drop` do nothing. `Rc` skips a variable only if it surely holds a cell of the function's own area.
4. **What a destination cell may hold:** static cells, cells of the same destination, and results of calls given the same destination for which rule 5 holds. A counted heap value in a frame cell would leak, since a reset drops nothing. A heap cell never holds a destination cell.
5. **What a caller may treat as a frame value:** the result of a call given an area, only if *every* value the callee can return is a static cell or a cell of that destination. A returned argument counts as such a cell where every call passes a cell of the destination it gives: the loop that builds a list returns its first cell. In what a `fip fn` reaches nothing is assumed of an argument, as a caller elsewhere would change its verdict. Any other result is counted.
6. **Calls through closures, tables and `handle`** pass no destination: those build on the heap. Closures, tables and runtime functions that take over their arguments are given no cell that may be on a frame, and `fx_reuse_excl` none that may be a destination cell.
7. The option `--no-frames` still puts every cell on the heap.

## Part 1: direct calls

`Frames`, `EmitLLVM`, and what depends on the clone names (`MemoryReport`, `FipHeap`, `CountedCore`, the suites). Replace the `#frame` clones by the parameter, for constructors and direct calls, without holes. Recursive functions pass their destination on.

- A function called both directly and through a closure must keep what its `#frame` clone gives today.
- `#frame` clones of cells without a reference have no count word today. A destination cell needs one, as it may be on the heap. Measure the loss before choosing whether such clones stay.
- A function that did not need a mark and a tail call that was one must stay so: check deep recursion.
- The export of counted code states destinations, so that part 2's checker sees them. Until part 2 is merged, the export may write them as heap cells, which is what the callee must assume anyway.

## Part 2: holes on a frame

First the Lean checker of counted code (`formal/Fixed/Counting`), which refuses a frame cell with a hole: state the rule, change the checker and the interpreter, and make the random programs (`CountingRuns`) build such cells. The checker must also learn destinations: a cell that may be on the heap or on a frame, a call with a destination, and rules 4 and 5 above. Then `Memory.scala`: a value put in a hole lives as long as the cell with the hole; one put in a hole *parameter* goes where the callers' cells go. Then, on top of part 1, `Frames` follows `Hole` and `Fill`, so that a list built from its first cell on lands in the caller's frame.

## Part 3: fresh copies

A `map` over a list that its caller still uses copies it: today it takes a count for every cell, tests every cell for reuse, fails, and drops. First, on the heap and alone: a version that borrows its source, like the `F#lend` copies of `fip fn`s (`Lending.scala`), with no count on the source and no reuse test. Then, on top of parts 1 and 2: with a destination that is not null, `Reuse` gives its old cell back and builds a new one there. With null it reuses as today.

## Order

The parts start together. Merges go 1, 2, 3; the later parts rebase after each merge and do their last step then.

## Checks for every part

- Every program of `bench/runtime` has the expected output and frees what it allocates.
- The counted-code checks (`formal/README.md`, "Counted code") accept every exported program, and refuse the mistakes the part makes possible. A rule nobody has seen refuse anything is not checked.
- The full Scala suite, `sbt check`, `lake build` without `sorry`, the model replay where the runtime changes, `sbt docs/tlSite`.
- Instructions and time of `bench/runtime` against the base commit, on a quiet machine.
- Specification, decision record, this plan and the site say what is built.

## Results

Each part writes its measurements here.

### Part 1: direct calls (2026-12-23)

Built as planned, with no `#frame` clones left. What a function takes, and what goes where, is in Rule MM7.1, "As built"; the reasons are in the decision record, "2026-12-22: results and temporaries on two stacks".

**No program of `bench/runtime` gains.** All 19 have the same output, free what they allocate, run the same number of instructions (within 0.5 %) and build the same cells in the same places as at the base commit `6ba6d971`. Their lists and trees are built from the first cell on, with holes, or by reuse, and both stay on the heap until parts 2 and 3. What part 1 gives is that a result with references inside, a result of recursion, and a result handed up through several calls can lie on a frame. So can what a borrowing copy of part 3 builds: in four programs of `modes` 109 more cells are on a frame than at the base commit, and 106 fewer `drop`s run (`ModesSuite`).

**The count word.** A result has one now. Where nothing counts the result, the caller uses it from behind that word on, so no count operation is added; the cell is 8 bytes larger. `temps` without scalar replacement, 2,000,000 such results: 80 MB of frame cells over the run in place of 64, and 80.2 million instructions in place of 78.2, one for each result.

**What the plan did not foresee**, each found as a program that ran at the base commit and failed, or needed far more memory: nested recursion with a result at each level, tail calls between functions with temporaries, functions with six parameters, and exported functions. The decision record says what was chosen for each, and its price.

**The checker of counted code** (part 2) reports nothing on the 788 builds, 26,080 functions, of `modes`, `examples` and `bench`, where 745 calls are given the caller's own frame and 138 its destination.

### Part 2, the checker and the analysis (2026-12-23)

Built: the checker's rules for frame cells with holes and for destinations, the format that states them (`formal/README.md`, "Counted code"), and the lifetime of a value filled into a hole (`spec/memory_management.md` Rule MM5.3). `Frames` did not follow holes yet, so no cell was placed elsewhere: the counted code of the 189 programs of `modes`, `examples` and `bench`, each in four builds, is the same before and after the change of the analysis. The 19 programs of `bench/runtime` are byte for byte the same.

- Before part 1, the export wrote a `#frame` clone as a function with a destination, called with the caller's own frame. The checker reports nothing on 3,532 builds with 75,636 functions: the corpora and every program the backend suites compile.
- Random programs, seeds 1 to 5: 75,000 with right counts, of which the checker rejects none, and 675,000 suspect ones, of which it accepts none that a run stops. Of the 323,990 accepted ones that ran to an end, 204,272 give a call an area, 24,060 their caller's destination, and 124,128 have a frame cell with a hole.
- Of 76 ways to weaken the checker, a rule or an assumption each, 6,000 random programs notice 46. The other 30 each fail an example of `Counting/Examples.lean`. For each rule about where a value may lie there is a refused program there that a run stops too. Three rules are about the format only (a destination given to or used by a function without one) and have no such run.
- The checker is tested against the interpreter, not proved. Reviewers' programs found eight faults in it that the random programs of the time had missed. Since then three of each nine suspect programs are right examples with faults put in, which found two more.

What the checker showed about the contract is in rules 2 and 4 to 6 above.

### Part 2, last step: lists and trees in the caller's area (2026-12-23)

`Frames` follows holes and fills. The rules are in Rule MM7.1, "As built", the reasons in the decision record, "Lists and trees follow".

**Against part 1** (`082f14d3`; instructions and cells are exact, times the best of 12). These are the numbers with the change of the runtime below. The other 12 programs of `bench/runtime` run in the same time within 2 %, and the same instructions within 0.5 % but for `inversions` (−4 %).

| Program | Instructions | Time | Heap cells |
|---|---:|---:|---:|
| `points` | −31 % | −43 % | 1,005,003 → 3 |
| `pairs` | −27 % | −35 % | 1,005,003 → 3 |
| `shared_map` | −27 % | −21 % | 2,010,003 → 3 |
| `scratch_tree` | −14 % | −11 % | 1,260,003 → 3 |
| `bintrees` | −26 % | −14 % | 1,048,580 → 5 |
| `generic_sum` | −2 % | −1 % | 20,009 → 9 |
| `tree_twice` | −31 % | −13 % | 2,000,005 → 5 |

- *The change of the runtime.* `tree_twice` was the one program that got slower, by 5 %, and `bintrees` gained only 5 %. A fold that uses up a tree of 1,000,000 nodes read the count word of both children at each node, only to find that a frame cell has nothing to count, and often missed the cache there. `fx_drop_moved` no longer reads them where the cell taken apart is a static or a frame cell: such a cell refers only to such cells (Rule MM4.2, as built).
- `inversions` allocates as before (the runtime saves it 4 % of its instructions): its list goes to `para`, which stores the rest of the list, so it stays on the heap.
- Peak memory of these programs is the same within 2 %.

**Memory.** Peaks against the same program built with `--no-frames`:

| Program | On frames | On the heap | Time |
|---|---:|---:|---:|
| ten lists of 1,000,000 elements, built and folded in turn | 33 MB | 33 MB | −30 % |
| a loop that does so with ten short lists at each step | 2.1 MB | 2.0 MB | −46 % |
| ten lists, each mapped from the one before and read again after that | 93 MB (before the limit: 346 MB) | 64 MB | −15 % (+5 %) |
| 900 steps, each aborts in a list of 10,000 | 2.4 MB | 2.3 MB | −65 % |

The third row is the price of areas: cells whose lives overlap are freed together. It takes lives that overlap in pairs, so that the area is never empty. Where each list is dead when the next is built from it, the peak is 33 MB with frames and without, as `map` then rebuilds the list in its own cells.

*The limit (built 2026-12-23, `Frames.pile`).* The owner accepted 346 MB for a while and asked for a limit on the large results that pile up. A result that a recursion builds goes to the heap where another one in the area is dead but the area is not empty. So of the ten lists every third is on the heap, and the area is reset after it. A fixed limit of two results was measured too. It gives the same 93 MB here, but it also takes lists off the frame that are all in use at once, where nothing is gained: with six such lists it needs 506 million instructions instead of 300 million. No program of `bench/runtime` changes. A result whose callees pass the destination on, but to no recursion, no longer counts as large: its size is bounded by the program's text.

**All parts together, against `main` before them** (`a7ccca06`; best of 12 on a busy machine; the other 13 programs are at most 1 % slower):

| Program | Instructions | Time | Heap cells |
|---|---:|---:|---:|
| `pairs` | −54 % | −39 % | 1,005,003 → 3 |
| `points` | −47 % | −48 % | 1,005,003 → 3 |
| `shared_map` | −46 % | −25 % | 2,010,003 → 3 |
| `tree_twice` | −37 % | −24 % | 2,000,005 → 5 |
| `bintrees` | −26 % | −13 % | 1,048,580 → 5 |
| `scratch_tree` | −14 % | −12 % | 1,260,003 → 3 |

**The checker of counted code** reports nothing on 800 builds, 27,192 functions. 739 cells are built in a destination, 206 of them with a hole (none at part 1); 948 calls are given the caller's own area and 484 its destination.

**Among what stays on the heap:** a list whose rest `para` hands to its step; what is built by reuse, or under a `handle`; a list that a function reached by a `fip fn` builds from its first cell on; a list whose elements are cells that the step of an `unfold` builds; what a loop with six parameters or more builds; what a loop that takes a closure builds, without specialisation; a list built and used up in a function before it calls itself.

### Part 3, first step: a source its caller keeps (built, on the heap)

`Kept.scala`, `spec/memory_management.md` Rule PR8.2.a. Extending which functions have an `F#lend` copy was not enough: `Lending` starts from the refusals of `fip fn` calls and keeps only copies that allocate nothing. What is shared is how `Rc` treats a borrowed parameter.

**Where the counts came from** (each runtime call counted by the function that makes it):

| Program | Function | Cells | `dup`s | `drop`s | Failed tests |
|---|---|---:|---:|---:|---:|
| `shared_map` | `List.mapLoop` over the kept list | 1,999,800 | 1,999,600 | 1,999,800 | 1,999,800 |
| `points` | `List.mapLoop` over the kept list | 999,800 | 999,600 | 999,800 | 999,800 |
| `pairs` | `List.mapLoop` over the kept list | 999,800 | 999,600 | 999,800 | 999,800 |
| `pairs` | the second fold, over the same kept list | 0 | 999,800 | 1,000,000 | 0 |

The rest is about 200 a function, one for each round, and freeing the list at the end. So a mapped cell cost a `dup` of the tail, a `drop` of the cell and a test. No element was counted: they are numbers and immediates.

**After** (against main at `b6fa9f98`; instructions and counts are exact, times are from a machine in use):

| Program | Instructions | `dup`s + `drop`s | Failed tests |
|---|---:|---:|---:|
| `pairs` | −36 % | 4,005,003 → 5,003 | 1,000,000 → 0 |
| `shared_map` | −26 % | 4,000,005 → 5 | 2,000,000 → 0 |
| `points` | −23 % | 2,005,003 → 5,003 | 1,000,000 → 0 |
| `tree_twice` | −8 % | 2,000,005 → 5 | 1,000,000 → 0 |

The other 15 programs have the same code as before. In four runs on a busy machine the time changed by −10 to −11 % (`pairs`), −6 to −9 % (`points`), −5 to +1 % (`shared_map`) and −10 to −12 % (`tree_twice`): in the first three less than the instructions, since what is left is writing and reading the new cells.

**Size** (text of the machine code, lines of IR):

| Programs | Copies | Text, bytes | IR, lines |
|---|---:|---:|---:|
| `bench` and `examples` (27, 5 of them with copies) | 21 | 241,078 → 240,942 | 23,911 → 24,416 |
| the 20 programs of `modes` with copies | 110 | 257,891 → 252,387 | 28,420 → 30,947 |

`clang` drops a function that nothing calls any more, so the text does not grow with the IR. The most one of these programs grows is 7 % (`04_json`); generated programs of functions that call each other grew by up to 74 %.

**Mistakes made on the way**, each now caught by a test:

- A cell named by a later `Reuse` was taken as still in use, so a part moved out of it looked kept: `rbset` copied its paths, 26 % more cells and a third slower. An argument that the callee never reads was a use in the same way.
- A copy that passed its list to a function that only reads made that function borrow it for every caller. Their lists were freed in a second walk, two functions that called each other last overflowed the stack, and a function between a copy and a `fip fn` was refused.
- Two copies of one function called each other in tail position, one dropping a list after the call: a loop became a recursion.
- One copy for each set of kept parameters: a program whose one function rebuilds ten lists had 4,083 copies of that function and its clones. Now each version has three at most.
- A function and its copy each decided what they borrow besides the source. One owned what the other borrowed, so two functions that called each other last overflowed the stack, and a list that is only read was counted at each step.

**What it can cost.** Where a function passes on a part of a value that it owns and still uses, the part is counted when it is read, copy or not. A copy that then returns that part whole counts it once more. One of about 90 generated programs has 1 % more `dup`s and `drop`s for this reason; no program of `bench`, `examples` or `modes` has more.

Not built: a copy for a function that takes one cell apart and does not recurse, and a source that is dead but known to be shared or static. With a destination, `Reuse` waits for parts 1 and 2.
