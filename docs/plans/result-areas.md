# Results in the caller's area

**Status: in progress (started 2026-12-22).** The runtime and the Lean model of the memory have two frame areas and the pointer parameter (`2ed959e0`). The compiler still uses the first area only, through `#frame` clones. This plan makes it use both.

Read first: `spec/memory_management.md` Rules MM3.1, MM4.1, MM4.2, MM6.2, MM7.1 and MM7.3; `docs/decisions/P6-resolution-round-2026-11-20.md`, "2026-12-22: results and temporaries on two stacks"; `formal/README.md`.

## Why

In a throwaway build, results built in the caller's frame, holes and fresh copies together changed the running time against today by −30 % (`points`), −23 % (`pairs`), −12 % (`shared_map`), 0 % (`inversions`), +1 % (`bintrees`), +5 % (`scratch_tree`) and +10 % (`tree_twice`). These numbers are a reason to try, not a target. A part that does not pay is reported and left out.

## The contract between the parts

1. **No change to Core.** `Frames` says where each allocation and each call's result goes: on the function's own area, in its destination, or (when it says nothing) on the heap. It also says which functions take the hidden parameter.
2. **The parameter** is the last one, a pointer to the area to build in, null for the heap. A caller passes null, its own area (`fx_frame_own` of its destination; `@fx_frame_a` when it has no parameter) or its own destination.
3. **A destination cell may be a heap cell**, so the callee counts it as today. On a frame, the immortal marker makes `dup` and `drop` do nothing. `Rc` skips a variable only if it surely holds a cell of the function's own area.
4. **What a destination cell may hold:** static cells, cells of the same destination, and results of calls given the same destination. A counted heap value in a frame cell would leak, since a reset drops nothing.
5. **What a caller may treat as a frame value:** the result of a call given an area, only if *every* value the callee can return is a static cell or a cell of that destination. A result that may be an argument, or a heap cell, is counted.
6. **Calls through closures, tables and `handle`** pass no destination: those build on the heap.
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

A `map` over a list that its caller still uses copies it: today it takes a count on every element, tests every cell for reuse, fails, and drops. First, on the heap and alone: a version that borrows its source, like the `F#lend` copies of `fip fn`s (`Lending.scala`), with no count on the source and no reuse test. Then, on top of parts 1 and 2: with a destination that is not null, `Reuse` gives its old cell back and builds a new one there. With null it reuses as today.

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

### Part 2, the checker and the analysis (2026-12-23)

Built: the checker's rules for frame cells with holes and for destinations, the format that states them (`formal/README.md`, "Counted code"), and the lifetime of a value filled into a hole (`spec/memory_management.md` Rule MM5.3). Not built: `Frames` following holes. No cell is placed elsewhere: the counted code of the 189 programs of `modes`, `examples` and `bench`, each in four builds, is the same before and after the change of the analysis. The 19 programs of `bench/runtime` are byte for byte the same.

- The export writes a `#frame` clone as a function with a destination, called with the caller's own frame. The checker reports nothing on 3,532 builds with 75,636 functions: the corpora and every program the backend suites compile.
- Random programs, seeds 1 to 5: 75,000 with right counts, of which the checker rejects none, and 675,000 suspect ones, of which it accepts none that a run stops. Of the 323,990 accepted ones that ran to an end, 204,272 give a call an area, 24,060 their caller's destination, and 124,128 have a frame cell with a hole.
- Of 76 ways to weaken the checker, a rule or an assumption each, 6,000 random programs notice 46. The other 30 each fail an example of `Counting/Examples.lean`. For each rule about where a value may lie there is a refused program there that a run stops too. Three rules are about the format only (a destination given to or used by a function without one) and have no such run.
- The checker is tested against the interpreter, not proved. Reviewers' programs found eight faults in it that the random programs of the time had missed. Since then three of each nine suspect programs are right examples with faults put in, which found two more.

What the checker showed about the contract:

- *Rule 4.* "Results of calls given the same destination" holds only where rule 5 holds of the callee. Otherwise such a result may be a heap cell, which a destination cell would leak.
- *Rule 5.* "A result that may be an argument is counted" is stricter than needed. The loop that builds a list returns the first cell, which is its argument. Where every call passes a cell of the destination it gives, that result is a cell of the destination too; without this no list built by a loop is a frame value.
- *A call of a function to itself in tail position* must not be given the function's own area: its frame ends before the next step begins. It may be given null or the function's destination.
- *Reuse without a test* (`fx_reuse_excl`) must not take a cell that may lie in a destination.
- *Code called through a closure or a table, and a runtime function that takes over its arguments,* must not be given a cell that may lie on a frame.
