# Fixed Memory Management

> Part of the [Fixed specification guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/specification.md) · [documentation guide](https://github.com/Constructive-Programming/fixed/blob/main/docs/README.md).

**Status:** Draft v0.5.105
**Specifies:** how the compiler places, frees and reference-counts runtime values for Fixed v0.4.4 source: lifetime classes, immediates, data-stack regions, counted regions, the Perceus heap, destinations, value witnesses, reuse (FBIP), borrowing, effect-handler memory, structured parallelism, the `fip` contract and the memory report.
**Last revised:** 2027-01-02

**Changes from v0.5.104.** Rule MM5.1, "As built": a path that built nothing in the scope does not reset it.

**Changes from v0.5.103.** Rule MM4.2: a cell that borrows may go to a call in tail position, unless calls in tail position alone lead back to the function; and a text read through `bytes` is the text itself, and has not left. No program changes its result. Such a call keeps its caller's frame, in a recursion that kept one for each round before.

**Changes from v0.5.102.** Rule MM16.4: the GPU has no file system, so a program that performs `FileSystem` is refused there (`B004`).

**Changes from v0.5.101.** Rule PR5.6.a: a closure is followed out of a flat value of one word that code for all types built and that code for a known type takes apart. Before, where only one of the two functions had a clone, the call of such a closure could have no branch for it, and gave a wrong result.

**Changes from v0.5.100.** Rule MM4.2: in a program that is compiled whole, a cell on a frame may borrow a heap reference (case 1). New Rule PR8.2.d: a function borrows a parameter that is in the way of that, where every call gives a value that outlives it. Rules MM13.3 and PR6.1.a follow. No program changes its result. A cell that borrows is never rebuilt in place.

**Changes from v0.5.99.** Rules PR6.3.b and MM11.4: a function that only takes the cells of a parameter apart and rebuilds them in place may be given cells of the caller's frame (F3). Rule PR6.3: the count word of a reused cell is left as it is. No program changes its result.

**Changes from v0.5.98.** Rule PR8.2.b: `s.concat(x.show())` for a `u32` `x` writes the digits at the end of the text it makes, and makes no text for `x.show()` alone. Rule MM14.3: a handler whose whole continuation is known makes no continuation cell. Rule MM3.4: a list that the same function writes out and folds may not be built. Rules MM5.4, MM5.5, MM6.1 to MM6.4, MM16.1, MM16.2, MM18.5 and PR7.3.a say what of them is not built. No program changes its result.

**Changes from v0.5.97.** The memory report lists codata that is built, under `unfused` (`spec/type_system.md` Rule 7.7.d).

**Changes from v0.5.96.** §14.3: what a snapshot of the handlers keeps ends at the border of the handler that resumes (`spec/effects.md` Rule E7.8, item 5), and each entry of a border owns one level cell.

**Changes from v0.5.95.** Rule MM14.2: a failure that owns nothing is not made on the heap. Rule MM14.3: a yield saves fewer continuation cells, as calls between an operation and its handler are merged. No program changes its result.

**Changes from v0.5.94.** Rule PR5.6.a: a closure is followed through `resume` too, in both directions. Before, a call of a closure that a handler had given to or taken from a continuation could have no branch for it, and gave a wrong result.

**Changes from v0.5.93.** Rule PR8.5: a loop whose value so far is itself an element, such as the longest string of an array, borrows it and lends its result, and may run in lanes (`spec/quantities.md` Rule Q5.13.a, site 3).

**Changes from v0.5.92.** New Rule PR7.3.b: what a large array holds is freed in lanes, where each lane frees only what nothing else holds. New Rule MM17.2.a: blocks that one thread freed are memory for all threads, so a program whose lanes make what their caller frees no longer grows with each loop.

**Changes from v0.5.91.** New Rule PR8.5 (§13.5; owner's decisions of 2026-12-30): a function lends its result where every path that returns gives a part of what it borrows, or a constant, and so does a branch. The caller makes a reference only if it keeps the result. A lane may therefore give back a part of a value it shares (Rules MM17.1 and MM17.1.a), so `fold`, `map`, `parMap` and `parFoldMap` read an array of strings, or of records with strings, in lanes. Rule PR8.2.a: a copy lends a parameter that the function returns a part of, and a loop that counts and a function whose calls of itself are sides of a fork call such copies too. Rule PR8.2.b: a text that may grow is owned only where some call gives it for the last time.

**Changes from v0.5.90.** New Rule PR8.2.c (owner's request of 2026-12-29): a function borrows a parameter that it only reads where every call gives it a value on a frame, so a sequential walk of such a tree, such as a checked count that hands its total on from one subtree to the next, tests no counts.

**Changes from v0.5.89.** §13.4 and Rule MM18.1.a follow `spec/compilation_model.md` Rule CM4.3: a recursive nested function that is only called has no closure.

**Changes from v0.5.88.** Rule MM6.5: a WebAssembly module exports `fixed_stack_overflow`, which its host calls where the engine's stack ended.

**Changes from v0.5.87.** §16 and OQ-MM7 agree with `spec/compilation_model.md` Rule CM3.4 (owner's decision of 2026-12-29): a clone may lay out a private value as it likes.

**Changes from v0.5.86.** Rule MM7.1, "Trees": an `unfold` or `map` whose callback may capture a continuation builds each node after its children, with no hole. The compiler already did so for a derived member; it now does so where `Fusion` inlines the step. No result changes; before, a program could leak cells and share a half-filled one.

**Changes from v0.5.85.** Rule MM16.3: a flat container whose elements hold references describes one element in its header. This decides OQ-MM6 for `drop` and `copy`.

**Changes from v0.5.84.** §5.3, §14.3, §14.4, §14.7 and §19: continuation frames are ordinary counted `Heap` cells unless the capturing handler is local (`HandlerKind.CapturingLocal`), whole-program, has `escaping(subject) ⊆ {S}` and only scalar live values, in which case `Yields` places them in the thread-local LIFO `fx_kframe` area, marked on entry and reset at every return (including escaping aborts) and on lane abort; evidence cells are persistent 6-slot `fx_header` cells with O(1) counted snapshots and no prompt field; lanes may install and handle their own local capturing/multi-shot handlers; Rule PR9.4 barrier 5 updated; §19 names unproved `Overflow`/`DivideByZero` sites.

**Changes from v0.5.83.** §14: capturing handlers use lazy yield-bubbling into standard Perceus continuation cells (`fx_header` with `refs` bitmasks, prompt-indexed nested handlers, `fx_prompt_next`, `fx_yield_*`, `fx.resume`, lazy `fx_ev_snapshot`/`fx_ev_restore`, zero overhead in non-yielding functions, target-portable across Native, WASI and AMD GPU) instead of fiber stacks. Rules MM14.1, MM14.3 and PR9.1–PR9.3 state exact ownership, O(1) `dup` on the head cell, zero-copy unique final shot, shared resumption and unresumed drop, backed by `formal/Fixed/Memory/Runtime/Continuation.lean`. New Rule PR9.4 lists the five memory barriers at multi-shot yield points: exclusivity downgrade, `Heap` promotion, `Rhs.Hole`/`Rhs.Fill` fallback, `fip` forbidding yields (`E110`), and unaffected parallel lanes. OQ-Q1 and OQ-E1 are closed.

**Changes from v0.5.82.** Rule MM6.5: which calls take no stack, whatever the level of optimisation.

**Changes from v0.5.81.** Rule PR3.2.b: an array in a constant is static data.

**Changes from v0.5.80.** Rule PR8.2: a loop of several functions borrows a value that each of them passes on. §19: the report lists each `para` that builds functions.

**Changes from v0.5.79.** Rules PR8.2 and PR8.2.b (owner's request of 2026-12-28): a parameter whose text ends in a `concat` is owned, also where the function only reads it. A text that grows holds at most a quarter more than it needs, not twice as much. On a GPU a long text grows in place too.

**Changes from v0.5.78.** Rule PR8.2.b (owner's request of 2026-12-28): a `concat` whose first text ends there adds to it in place where no one else holds it.

**Changes from v0.5.77.** Rule MM7.3 (owner's decision of 2026-12-28): a value witness has no operation `copy`, which nothing used (`spec/compilation_model.md` Rule CM4.1).

**Changes from v0.5.76.** Rule MM16.4: what the host's and the device's runtime do alike is one source that both include, and the evidence of handlers no longer has a limit of 4,096 entries on the device. No program changes its result.

**Changes from v0.5.75.** Rule MM14.2 says what a failure is in memory: one cell (`docs/plans/runtime-into-fixed.md`, step 7). Rule MM18.1: that cell is not counted. No program changes its result.

**Changes from v0.5.74.** Rule MM16.4: the text of floats, too, is the prelude's code on both targets (`docs/plans/runtime-into-fixed.md`, step 6).

**Changes from v0.5.73.** Rule MM16.4: the `show` of the integers, `bool` and `char` is the prelude's code on both targets (`docs/plans/runtime-into-fixed.md`, step 5). Rule MM18.1: what the check finds in the prelude's code is one error, at the program's call.

**Changes from v0.5.72.** Rule MM16.4: `trim`, the parsing of integers and the decimals are the prelude's code on both targets (`docs/plans/runtime-into-fixed.md`, steps 3 and 4).

**Changes from v0.5.71.** Rule PR6.3: a write to an array that the code owns needs no test. Rule PR6.3.a: a call site requests an exclusive version for a `Heap` value too, as the compiler has always built it. The rule said otherwise, provisionally, because the test had measured as free; in a loop over an array it is not.

**Changes from v0.5.70.** New Rule MM6.5 (owner's decision of 2026-12-28): a program on the host runs on a native stack of 16 MiB, which `FIXED_RT_STACK` changes, and a recursion that outgrows it ends with a message and status 102. Rule MM16.4 compares the GPU with that.

**Changes from v0.5.69.** OQ-PR5: the members of `Folding` that linear data gets run in bounded native stack.

**Changes from v0.5.68.** Flat values are built and are the default (`spec/compilation_model.md` Rule CM3.9). Rule PR3.1: how many words of a field are in the cell. Rule PR6.1.a: where a field moved out of a cell lies after one of unknown size, a run finds its place. Rule MM5.5.a: a `clone` of a flat value builds no cell. Rule PR6.2 says what the comparison of word counts is.

**Changes from v0.5.67.** Rule PR8.2.a: a parameter that a function only reads is lent through a copy also where a round of the function's loop gives it a value of its own. A lane that shared such a parameter was `E113`.

**Changes from v0.5.66.** Rule MM16.4: the value witnesses and the sizes of types are one source for both runtimes.

**Changes from v0.5.65.** §13 and §14.1 (owner's decision of 2026-12-27, `docs/decisions/P12-effect-rows.md`): a closure captures no handler's evidence, so the extent of a handler is no region that a closure could leave.

**Changes from v0.5.64.** The derived `unfold` of `spec/type_system.md` Rule 7.4.b: a step may skip a level or end in a finished value inside the loop of a list, and §19 lists each `unfold` that takes one call for each level.

**Changes from v0.5.63.** Rules MM3.1, MM7.3, PR3.1 and PR6.2 say what flat values change (`spec/compilation_model.md` Rule CM3.9; owner's decision of 2026-12-27, not built): data of up to eight words that does not contain itself has no cell and is never copied out to one, a cell's payload is the words of its fields, and a cell is reused for one with the same number of words.

**Changes from v0.5.62.** Rule PR8.2.a: a parameter that a function only reads, but whose part it gives to a function that owns it, is lent through a copy too, so that a `par` over a tree may take the values in its leaves apart. It was `E113`.

**Changes from v0.5.61.** New Rule MM17.1.a: a lane of a `par` may pass a value made outside it on into its result. The parent makes the references before the fork, so the lane changes no count. Rule MM17.3 stays open for the results that this does not cover.

**Changes from v0.5.60.** Rule PR8.2.a: a function that takes a value apart to build another in its cell (`moved(p, d)`) has a copy that borrows the value also for the lanes that share it: a lane of a `par`, a step of an array, and a call of itself that is a side of a fork. So `par f(g(moved(p, 1)), g(moved(p, 2)))` is no longer `E113`, and an array whose steps call such a function is filled in lanes. These copies are built in every mode, so that no build option decides whether a program is accepted. No program changes its result.

**Changes from v0.5.59.** New Rule PR3.2.b (owner's decision of 2026-12-26): the value of a constant is static data. Rule MM5.3, case 2, is built for constants.

**Changes from v0.5.58.** Rule PR5.6.a: a call of a closure branches between the closures that can reach it, and no longer between all closures of its kinds. So a closure in another part of the program does not make `E113` of a `par` that cannot call it, and `E113` names the closure it refuses.

**Changes from v0.5.57.** Rules PR5.6, PR5.6.a and PR3.1, as built: no closure holds a code pointer. A package builds the same cell as a program, and the application link gives it its tag and writes the calls (`spec/compilation_model.md` Rule CM8.8.a). A closure may have 32 captures that are references, not 30.

**Changes from v0.5.56.** New Rule PR5.6.a (the owner's decision of 2026-12-26): where every closure of a program is known, a closure is a cell of its captures whose tag says which code it has, and a call of one is a `match` on the tag and a direct call. Who frees it, what is borrowed and which call is a jump follow from the rules for data and for functions. Built for a program compiled from its source; a package keeps the two code pointers of Rule PR5.6 until the application link writes its calls (`spec/compilation_model.md` Rule CM8.8.a). Rule PR8.2: functions that call each other in tail position are one loop, which borrows a parameter only where each jump passes a borrowed value back. No program changes its result; one that jumped between functions that borrow now runs in bounded stack.

**Changes from v0.5.55.** New Rule PR5.4.b: a part read out of a value needs no count of its own where the value is still used after the part's last use. Rule PR8.2: a function that such a part is passed to borrows the parameter if it only reads it and keeps no part of it. The stack of the derived `para` holds each cell until its callback returns (`spec/type_system.md` Rule 7.4.g), so a callback that folds the rest of a list counts none of its cells. A `fip fn` whose pattern names a field that it does not use, while it goes on using the value, is no longer refused for it (Rule MM18.1(2)). No program changes its result.

**Changes from v0.5.54.** New Rule PR8.2.b: the functions of the runtime borrow their arguments, unless the result may be the argument or its memory is reused. So a lane may compare, join, order, print and parse strings that it shares (Rule MM17.1), and a function that only does such things with a parameter borrows it. Rule PR8.2.a: the function that a copy such as `map` calls with each element borrows the element if it only reads it. Rule MM18.1(1) says who drops the operands of these functions.

**Changes from v0.5.53.** Rule MM17.1: `par` is built, and with it sides that build for different areas. A lane of a `par` borrows each of its parameters.

**Changes from v0.5.52.** Rule MM17.1: the sides of a fork may build for different areas (a `par`, `spec/quantities.md` Rule Q5.13.e.1; not built).

**Changes from v0.5.51.** Rule MM17.1: a side of a call that builds its result in an area, where another thread runs it, builds in an area of its own; the join links its chunks into the area of the result.

**Changes from v0.5.50.** Rule MM17.1: in baseline code a value of a parameter's type has a count only if its witness is `ref`, so a site whose lanes would count one forks where the witness is an immediate's.

**Changes from v0.5.49.** §17: lanes are built for independent calls too, such as a tree's `fold`. Rule PR8.2: a function whose calls of itself may run in lanes borrows every parameter it only reads, also where every call is the last use of its argument. Rule MM17.1 says who frees the results of sides after a failure. No program changes its result.

**Changes from v0.5.48.** §17: lanes are built for the `tabulate` of the built-in array on the CPU. Rule MM17.1: the array is not counted while lanes fill it. Rule MM17.2 lists what each thread has of its own. Rule MM16.4: the GPU target still runs one lane.

**Changes from v0.5.47.** §17 (owner's decision of 2026-12-25, `docs/plans/parallel-lanes.md`; no lane is built): Rule MM17.1 says that a lane changes only the counts of cells it made; Rule MM17.2 rests on that, no longer on ownership transfer, which let two lanes own one cell. A place where a lane would change another count does not fork; Rule MM17.3, which would lift that, is not part of the first version.

**Changes from v0.5.46.** Rule MM3.4: a `match` on a value that every branch of an `if` or a `match` before it builds moves into those branches, so the value is not built. No program changes its result.

**Changes from v0.5.45.** Rule MM14.2 says where the way out of an abort is taken without a test: a branch that ends in an abort leaves the function itself. No program changes its result.

**Changes from v0.5.44.** Rule MM5.1, "As built": a result of unbounded size is built on the heap where another one in the same scope is dead already but cannot be freed yet. A chain of lists that each read the one before no longer keeps all of them to its end. No program computes another result, and no `fip fn` that was accepted is refused.

**Changes from v0.5.43.** Rule MM11.5.a: what is shared in a cell stays shared where the compiler reads it without knowing the cell's type, or at a type with another effect row. It took such cells for exclusively owned, so some programs printed wrong results. The result of a call that may abort is reused only after the test for the abort; before, such a program could end in a segmentation fault. No other program changes.

**Changes from v0.5.42.** Rule MM7.1, "As built": a cell with a hole, and what is filled into one, may go to the destination or on the function's own frame, so lists and trees that are built from their first cell on lie where the caller asks. An argument may count as a cell of the destination. Rule MM5.1: a scope is also reset between two results of unbounded size when nothing uses its cells there. No program computes another result, and no `fip fn` that was accepted is refused.

**Changes from v0.5.41.** Rule MM5.1: one rule for every call in tail position, whether the callee is known or not (owner's decision, 2026-12-23, which replaces the second half of F5). The call closes the caller's scope before the callee runs, unless one of its arguments lives there. A tail call through a closure or a capability table therefore closes it always. The compiler does this already; no program changes. New Rule MM11.5.a: a reused cell ends after everything that holds it. The compiler took cells that were still in use, so some programs printed wrong results, and it stopped on some valid programs; both are repaired.

**Changes from v0.5.40.** Rule MM7.1, "As built": direct calls pass the hidden destination parameter, and the `#frame` versions of functions are gone. Rule MM6.2: the compiler uses both scratch stacks. Rule MM5.1: a scope closes as soon as nothing that follows uses its cells. Rule MM18.1(1) names the caller's scratch stack where it named the `#frame` version. No program computes another result. A `fip fn` that keeps the result of a function with six parameters on its frame is now refused (`E110`). A recursion of tail calls between functions with temporaries now runs in constant stack.

**Changes from v0.5.39.** New Rule PR8.2.a: a function that walks a value and rebuilds it has a copy `F#kept[<parameters>]` that borrows the value, for the calls whose caller keeps it; such a walk counts and tests none of the cells it walks. §19: the memory report lists these copies. No program changes its meaning.

**Changes from v0.5.38.** Rules MM5.3 and MM20.1: a value filled into a hole of a parameter has the escape `filled(p)` and the class `Dest(p)`; it was long-lived. A value filled into a hole of a cell of the function escapes where that cell does. The memory report shows both. No cell is placed elsewhere.

**Changes from v0.5.37.** Rule MM7.1: the hidden destination parameter is a pointer to the area the result is built in, null for the heap. The runtime has the two scratch stacks of Rule MM6.2; the compiler uses the first. No program changes.

**Changes from v0.5.36.** Rules MM6.2 and MM7.1: two scratch stacks instead of one. A function builds its result on one and keeps its own cells on the other, and the roles swap at each call; with one stack a result lies on top of the temporaries of the function that builds it, which cannot be reset before the caller's scope ends. The compiler has one stack still. No program changes.

**Changes from v0.5.35.** Rule MM7.1, "Frames": a cell with a hole may be a frame cell where each value that fills it could be a field of that cell under Rule MM4.1 and owes the frame no drop. It was forbidden outright, against the same rule's destination holes. The compiler still places every such cell on the heap. No program changes.

**Changes from v0.5.34.** Rule PR5.4.a: a binding still live after a branch is never the cell of a `Reuse` in it, so only a field the branch reads can be one. No program changes.

**Changes from v0.5.33.** Rule MM7.1, "The marker left out": the proof that a function cannot abort holds where it is entered with no failure pending, which the compiler ensures and a checked build tests. Rule MM4.2 says which of its cases are built. No program changes.

**Changes from v0.5.32.** Section 10.6 explains how the compiler checks carried values and fork sites after callback specialisation.

**Changes from v0.5.31.** The spec pass of item 62 (S6), Rule MM18.3: a nested `fip fn` has no borrowing copy, so a call of it that keeps its argument is refused, as built. The repeated sentence on a parameter whose demand is exclusive, at the end of §18.3, is removed. No other rule changes.

**Changes from v0.5.30.** §19 (the owner's ruling 62-5: B): the memory report lists each function's copies the build made for `fip` code, region copies and borrowing copies, with what they borrow and the regions that run them.

**Changes from v0.5.29.** The coordinator's queue, item 72c, Rule MM18.3: a function given a part of a value alone may pass the value whole to a function that gives the field to a `fip fn`.

**Changes from v0.5.28.** Item 62, S3 (Rule MM18.1.a): one analysis for the verdict and the default build. In a program with a `fip fn`, a nested `fip fn` is a `fip fn` to versioning in the code built too, and every nested function's parameters are typed in the code built, not for the check alone; a second analysis is made only for unreached `fip fn`s or a build under a flag. A `fip fn` reaching a nested helper that is not `fip` gets one verdict under every flag. Rule MM18.3: a nested `fip fn` that reuses an argument, used as a value, is refused.

**Changes from v0.5.27.** The coordinator's queue, item 72b, Rule MM18.3: a function given a part of a value alone may give that field to a `fip fn` that reuses it.

**Changes from v0.5.26.** The coordinator's queue, item 72, Rule MM18.3: a closure that gives its parameter to a `fip fn` that reuses it is refused, and builds or copies the value itself; the refusals name a value by its type.

**Changes from v0.5.25.** The owner's ruling on 62-5 (item 62, the borrowing copy), Rule MM18.3: a `fip fn` that only reads a parameter has a borrowing copy, judged as a `fip fn`, which the calls that keep their argument go to with no `dup`; where the copy would count, there is none and such a call is refused.

**Changes from v0.5.24.** The owner's ruling on question 70-1 (item 71), Rule MM18.3: a `fip fn` has no shared entry; a call that cannot give it exclusively the value it reuses is refused at the call, and a program that keeps the value makes its own copy.

**Changes from v0.5.23.** The owner's decision "compositional fip: A" (item 62, the region step), Rule MM18.1.b: a `fip fn` and what it reaches are compiled for it alone, a function of its region copied where the rest of the program would borrow differently, so that no function outside it changes its verdict. Rule MM18.3 quotes the "only borrows" wording of the call refusal beside the "still holds" one.

**Changes from v0.5.22.** The owner's ruling on item 62-2 (the coordinator's queue, item 70), Rule MM18.3: a caller no longer duplicates a value to hand it to a `fip fn`; where it would have to (the value is used again, borrowed, or a field of a cell that stays), the program is refused at the call. This replaces v0.5.17's "a caller that keeps the value duplicates it before the call" (Rules MM18.1, PR8.2).

**Changes from v0.5.21.** The coordinator's queue, item 67: in a `handle` inside a `fip fn`, the result of a subject that aborted is not dropped where the dispatch found the abort (Rule MM18.1); a clause's own values count as anywhere, named as the clause names them.

**Changes from v0.5.20.** The coordinator's queue, item 68: Rule MM18.1(1) counts the values the runtime builds (strings) as fresh `Heap` cells, and Rule MM18.1(2) the operations of the runtime that drop their operands (`==` and the order of strings, `printLine`, `parse`, `concat`, `trim`); a runtime function not classified counts as both.

**Changes from v0.5.19.** The coordinator's queue, item 63: Rule MM18.1(1) is judged on the placed code. A `Frame` cell left on the heap, a `Dest(result)` cell of which only a part leaves its function, and a destination cell that a call hands back on the heap (not through the callee's `#frame` version) are fresh `Heap` cells; the `fip fn`'s own destination cell is still its caller's.

**Changes from v0.5.18.** Item 62, third step ("compositional fip: A", Q3): Rule MM18.1 holds on every path that returns; what a path that aborts to a handler releases on its way out is not counted, so a `handle` elsewhere in the program (of `Overflow`, or of any abortive effect) no longer refuses a `fip fn`.

**Changes from v0.5.17.** Item 62, second step ("compositional fip: A"): the clones that a function a `fip fn` reaches requests are mandatory (`spec/compilation_model.md` Rule CM5.5), so a call from outside what a `fip fn` reaches no longer changes its verdict by taking a callee's clone budget (Rule MM18.1).

**Changes from v0.5.16.** The owner's decision of 2026-12-16 ("compositional fip: A", Q2; the coordinator's queue, item 62, first step): a `fip fn` owns its parameters in the code built too, not only in the code judged: it never borrows one (Rule PR8.2), and a caller that keeps the value duplicates it before the call (Rule MM18.3, one body). A nested `fip fn`'s direct copy owns its parameters alike (Rule MM18.1.a). A caller of a `fip fn` no longer changes its verdict through the borrowing of its parameters.

**Changes from v0.5.15.** The coordinator's ruling of 2026-12-16 (item 66), Rule PR6.1.a and §18.1: fields move out of a cell at every level of a nested pattern, which `match` decides as a tree that takes each cell apart once and reads no tag through a counted reference; a nested pattern that uses each counted value once is `fip`; a `match` past the lowering's budget of leaves is counted as lowered row by row.

**Changes from v0.5.14.** The coordinator's ruling of 2026-12-16 (item 64), Rule MM18.1: what the check counts in a `match` is what its arms that can run do; the arms a nested pattern's test excludes, and the fall-through after the last case of an exhaustive `match`, hold no code (a test build stops there), so a nested variant pattern that moves every counted field is `fip`.

**Changes from v0.5.13.** The owner's decision of 2026-12-16 ("1c: A"; the coordinator's queue, item 53c), Rule MM18.1.a: a nested `fip fn` calls itself directly (`spec/compilation_model.md` §4.3), and for the check it is a `fip fn` to versioning, with one body, so a self-recursive one gets the verdict of its top-level twin; the closure of one that captures something is an RC operation where it is released.

**Changes from v0.5.12.** The owner's decisions of 2026-12-16 ("point 1: A", "1a: A", "1b: A"; the coordinator's queue, item 53): Rule MM18.1 is checked for every `fip fn` of the program, whether `main` reaches it or not, and for a nested `fip fn` wherever its enclosing function is lowered; a capture of a nested one reads as one in the message. A `fip fn` the check cannot lower (generic with no instance, refused by lowering for a reason that is not the contract, nested in a function nothing calls, generic and nested) is `W114`, not checked. §18.5: `fip` on members is not built (`P014`, `P016`).

**Changes from v0.5.11.** The coordinator's queue, item 52: Rule MM18.1(1) does not count a cell built unconditionally in the memory of a consumed one as an allocation, so an accumulator rebuilt in the cells it consumes through a tail call is `fip`; the verdict of a `fip fn`, both halves, is that of the default mode's analysis whatever flags the build has (Rule MM18.1); a read-only parameter is borrowed for a field only where the value the field was read from is lent at the call (Rule PR8.2).

**Changes from v0.5.10.** The second step of the owner's decision "E17. A" (the coordinator's queue, item 48): Rule MM18.1(2) is enforced at every type. A `dup` or `drop` of a counted value left in a `fip fn`, or in a function it reaches, is `E110`, and so is the end of a cell a `match` took apart where it releases a counted field it did not move; the free of that cell is allowed. Rule PR3.2.a adds the closure that code without captures receives, which is always static. Rule PR5.4.a: a binding live after a branch is borrowed inside it, with the fields the branch reads from it, so a guard counts nothing of its own; a read-only parameter is borrowed where the value its argument was read from stays live (Rule PR8.2). The verdict of a `fip fn` does not depend on the build's flags for frame placement.

**Changes from v0.5.9.** The first step of the owner's decision "E17. A" (2026-12-08; the coordinator's queue, item 47): Rule PR6.1.a, a cell a `match` takes apart and then reuses or frees moves its fields out where it is uniquely held at run time, and duplicates them only where it is shared; Rule PR3.2.a, a static value takes no count operation. Both hold in every function. The check that refuses the count operations left in a `fip fn` (Rule MM18.1(2) at every type) is the second step, not yet built.

**Changes from v0.5.8.** Applies decision P8 (`docs/decisions/P8-pbt-repositioning.md`) as the owner amended it on 2026-11-25: §20.3 has two core builds (package compile, application link) and the falsifier build of `fixed falsify`; the runners `fixed test` and `fixed bench` fill the profile file; the status `tested` is retired.

## 1. Scope

This document specifies:

- The lifetime classes, the ownership × class matrix and immediates (§3).
- The region-containment invariant that keeps every pointer valid (§4).
- How the compiler assigns a class to every allocation, including the definition of "long-lived" and evacuation (§5).
- The region runtime: chunked data stacks, counted regions, the number of stacks (§6).
- Destinations, calling convention and value witnesses (§7).
- The Perceus heap: header, `dup` / `drop`, last use (§8), demand-driven simplification (§9), RC insertion (§10), reuse (§11), drop specialization (§12), borrowing (§13).
- Effect-handler memory: handler kinds, abort, continuation cells, lazy handler snapshots and yield-point barriers (§14).
- Mutually recursive data (§15) and packed aggregates (§16).
- Structured parallelism (§17).
- The `fip` contract (§18) and the memory report (§19).
- What quantity inference (M10) records, and phase placement (§20).

The older rules, most of them about reference counting and heap cells, have identifiers `PR` (Perceus). They keep them so that existing citations stay valid. Newer rules have identifiers `MM`.

It does **not** specify:

- LLVM IR emission details — see the implementation plan's Phase 4 deliverables.
- The system allocator behind heap cells and region chunks — implementation-defined.
- Unstructured concurrency. Atomic reference counting returns only if it is introduced (§17.4).
- Unified-memory backends, and parallel lanes on a GPU. §16 and §6 keep them possible (position-independent links, no address-space reservations); the sequential GPU target is Rule MM16.4, and §17 fixes the lane model that a parallel GPU target must implement.

## 2. Dependencies and theoretical basis

- `spec/syntax_grammar.ebnf` v0.4.10 (`FipModifier` on functions, method requirements and `satisfies` methods).
- `spec/type_system.md` v0.4.1 — §6.5 (representation selection), §6.6 (built-in candidates), §7.5 (mutual recursion / SCC).
- `spec/quantities.md` v0.6 — demands and exclusive ownership (§4.1), Rule Q6.1 (erasure soundness), Rule Q7.2 (FBIP), Rule Q9.3 (shared and exclusive versions), Rule Q5.13 (parallel composition, §17).
- `spec/compilation_model.md` — the baseline version, the travel and rest forms and immediates (Rules CM3.3, CM3.5, CM3.6), witnesses, clones, the package ABI and the application link (§8, Rule CM8.8 for the type table). §7 and §20.2 of this document are its memory side.
- `spec/cost.md` v0.1 — cost contracts, of which `fip` is the zero case (§18).
- `spec/effects.md` v0.3 — §6 handler semantics, §7 evidence passing, Rule E3.5 (linear effects), Rule E7.8 (handlers of a function value).
- `spec/pattern_matching.md` v0.2 — §8 match compilation.
- `spec/properties.md` — Rule P7.7 (statuses) and Rule P7.8 (the facts lane: only `proved` and `assumed` props inform reuse and bounds-check elision).
- `spec/diagnostics.md` — `inspect` and `trace` read the type table of Rule PR3.1.

Theoretical basis and prior art (facts checked against the sources in November 2026):

- Reinking, Xie, de Moura, Leijen, *Perceus: Garbage Free Reference Counting with Reuse*, PLDI 2021 — the heap algorithm (§8–§13).
- Lorenzen, Leijen, *Reference Counting with Frame-Limited Reuse*, ICFP 2022 — reuse can break garbage-freedom; drop-guided reuse bounds the extra retention per call (§11.5).
- Lorenzen, Leijen, Swierstra, *FP²: Fully in-Place Functional Programming*, ICFP 2023 — `fip` means no (de)allocation and constant stack; `fbip` relaxes stack and deallocation; Koka checks uniqueness at runtime (§18).
- Ullrich, de Moura, *Counting Immutable Beans*, IFL 2019 — borrow inference, reset/reuse, persistent objects with no RC, multi-threaded marking (§3, §13, §17).
- Tofte, Talpin and the MLKit retrospective (Tofte, Birkedal, Elsman, Hallenberg, HOSC 2004); Hallenberg, Elsman, Tofte, *Combining Region Inference and Garbage Collection*, PLDI 2002 — the region leak in tail-recursive loops that Rule MM5.2(b) is designed to avoid, and the case for a collector behind regions.
- van Oortmerssen, Goose ([specification](https://aardappel.github.io/goose/docs/goose_spec.html), v4 draft) — data stacks, roots, destination construction, one growable on top, `return … from`.
- Vollmer et al., Gibbon (ECOOP 2017) and LoCal (PLDI 2019); Koparkar et al., parallel Gibbon (arXiv 2107.00522) — location calculus, chunked regions that double, per-region reference counts with outsets, indirections for sharing (§6, §16).
- vekatze, Neut — types compiled to closed resource functions `exp(selector, v)`; the model for value witnesses (§7.3).
- Jane Street OxCaml locality — separate locals stack, regions per function and loop body, `exclave_`, a tail call closes the region (§5.1).
- van Oortmerssen, Lobster — compile-time ownership with borrows, ownership specialization with a single fallback for large functions (§7.4).
- Westrick, Yadav, Fluet, Acar, *Disentanglement in Nested-Parallel Programs*, POPL 2020 — per-task heaps; Fixed is disentangled by construction (§17).
- Shaikhha et al., *Destination-Passing Style for Efficient Memory Management*, FHPC 2017; Bour, Clément, Scherer, *Tail Modulo Cons* — destinations (§7.1).

## 3. Two axes: quantity and lifetime class

### 3.1 Lifetime classes (Rule MM3.1)

Every runtime allocation is assigned exactly one **lifetime class**:

| Class | Where it lives | Header | Freed by |
|---|---|---|---|
| `Erased` | nowhere (quantity 0, Rule Q6.1) | — | — |
| `Inline` | inside its parent value, or in registers / native stack slots | no | its parent, or the native frame |
| `Static` | static data | descriptor and a count word holding the immortal sentinel | never (persistent; Lean's "persistent objects") |
| `Frame(s)` | the scratch data stack, region of scope `s` | descriptor, no count | bump reset at the end of `s` |
| `Dest(p)` | the destination supplied for result or parameter `p` | that of the destination's class | the destination's owner |
| `Region(r)` | counted region `r` | descriptor; one count per region, not per value | region count reaching zero (§6.4) |
| `Heap` | Perceus heap | descriptor and count (Rule PR3.1) | Perceus |

`Dest(p)` is resolved at each call site to one of `Frame`, `Region` or `Heap` of the caller (§7.1). The **descriptor** is the tag and reference map that every cell carries (Rule PR3.1). The **header** is the descriptor plus the count word, where a cell has one: a `Heap` cell has a count, and a `Static` cell a count word that holds the immortal sentinel. An immediate (§3.3) is always `Inline`. For any other value, `Inline` is decided by representation selection (`spec/type_system.md` §6.5); M11 may demote any class to `Inline` but never promotes.

An `Inline` value that is not an immediate is a **flat value** (`spec/compilation_model.md` Rule CM3.9; owner's decision of 2026-12-27). It has no descriptor where it lives. Code that does not know its type gets its number of words and which of them are references from the witness, so the value is not copied out to a cell to reach such code. Earlier drafts had such a copy; it put back the cell that `Inline` had saved wherever a record met generic code. A record in a cell or in another record is part of its parent, and is freed with it.

### 3.2 Ownership × class (Rule MM3.2)

Ownership (`spec/quantities.md` §4.1) decides reference-count traffic and reuse; class decides placement. The two are independent: an exclusively owned value can still escape (be returned), and a shared value can still die with its scope.

| | `Frame` / `Dest` on a stack | `Region` | `Heap` | `Static` |
|---|---|---|---|---|
| **erased (demand `0`)** | erased | erased | erased | erased |
| **exclusively owned** | no RC; freed by reset; reused unconditionally | no RC; the single owner releases one region reference when it is consumed | no RC ops; freed or reused at its last use without a test | no RC |
| **shared** | no RC; freed by reset; no reuse | region-count `dup` / `drop`; no reuse | Perceus `dup` / `drop`; reuse after `rc == 1` | no RC |

A `read` demand adds nothing to any cell: the callee borrows (§13).

An immediate (§3.3) has no row in this matrix: it is copied with its slot, has no count, is never reused and is never a member of a region.

**Consequence (the goal of this model).** Per-value reference-count operations exist only for values that are both shared and `Heap`. Counts exist only on `Heap` cells and once per `Region`; the count word of a `Static` cell holds a sentinel that never changes.

### 3.3 Immediates (Rule MM3.3)

A data type instance that holds no reference and fits in 64 bits is an **immediate** (`spec/compilation_model.md` Rule CM3.5, which fixes the condition and the bit layout). It travels inside its slot (Rule CM3.3) and is stored inside a flat container at its width (Rule CM3.6, Rule MM16.3). It has no cell, no header and no count. The rule holds for every data type, parameterised or not; for a parameterised type it is a function of the witnesses of the arguments, so baseline code and clones agree on which instances are immediates. A type with a field that is always a reference, which includes every recursive type, is statically a cell.

Consequences in this document:

- An immediate is not an allocation. Class assignment (§5) does not see it, Rule MM4.1 does not constrain it, and it is never a member of a `Frame`, `Region` or cohesive group.
- `dup`, `drop`, `consume`, `reuse_test` and evacuation of an immediate are nothing; its value witness is `imm1`, `imm2`, `imm4` or `imm8` (Rule MM7.3).
- An immediate never yields a reuse token (§11) and never needs one. A `fip fn` that builds immediates allocates nothing (Rule MM18.1(1)).
- Where generic code holds a value of a parameterised type that may be an immediate, every operation that depends on a cell (field access, reuse, the reference map entry) takes the cell path only when the instance's witness is `ref`. Field access goes through the type's accessors (`spec/compilation_model.md` Rule CM3.7). Such code takes a reuse token from the instance only where its witness says it is a cell, and a null token otherwise, from which a constructor allocates (Rule CM3.7).

The reason is cost: a small value without references gains nothing from a cell and pays an allocation, a header and a count for it.

### 3.4 Values only read are not built (Rule MM3.4)

A value built by a constructor is **not materialised** when, in the function that builds it, each of its uses is a read of one of its fields or a `match` on it: it has no cell, on the heap or on a frame, and no header. Each field read takes the value the constructor was given, and each `match` takes the branch of the variant built; a reference field is an ordinary variable, counted as any other. Any other use keeps the cell: a return (also through a branch), a capture by a closure, a field of another value, an argument of a call, an abort's payload, a hole into one of its fields (§7.1), a `clone` (Rule MM5.5.a: its result is a heap cell, also where it is only read). A name for the same value is not a use of its own: a `match` pattern that binds the whole value names the value, so its uses are the value's uses. Before the rule is applied, a call of a **reader** is inlined where that makes the value only read: a reader is a function that calls no other function (a runtime operation, such as `show` of a number, is not a call here), builds no closure, takes no witness, table or value of parameter type, and is neither `fip` nor a baseline version (Rule CM3.1), so that its parameters and result have the types of the call's; its call is inlined where it is passed a value its caller builds and both only read it, or where it returns a value it builds and the caller only reads the result. A value placed in another that is not materialised is then only read too, so a record of records only read is not materialised at all. Where every branch of an `if` or a `match` builds the value, and the one use of the result is a `match` right after it, that `match` moves into the branches first, each of which then takes the case of the variant it builds; it does not where two branches would take the same case, whose code would be there twice. So `let o = if c: Maybe.Just(x) else: Maybe.Nothing` and then a `match` on `o` builds nothing. The cells of a list that the function writes out and that only derived `fold`s read are not built either, where the `fold` is compiled as the calls of its callbacks (`spec/compilation_model.md` Rule CM5.5, `backend/Spines.scala`). The rule is applied after fusion (`spec/type_system.md` Rule 7.4.b.1), before classes are assigned (§5), so a value that is kept is classed and placed as before. An immediate (§3.3) has no cell anyway; the rule does not see it. A constructor of an instance whose layout its arguments' witnesses decide (`spec/compilation_model.md` Rule CM3.7) is taken by the rule as a cell is: whether it would be a cell or an immediate, a value only read needs neither.

The reason is cost: a record that lives in one loop step costs a cell and, if it holds references, their counts; its fields cost registers.

## 4. The region-containment invariant

### 4.1 Rule MM4.1

A pointer stored in a value of region A may target a value of region B only if lifetime(B) ⊇ lifetime(A). "Region" here covers every class: each `Frame(s)` scope, each counted region, the heap (unbounded lifetime) and static data (unbounded).

- Within one `Frame` region, allocation order does not matter. All values in it die together, so a cell may point to a younger cell of the same region. The invariant is about region lifetimes, not about age.
- `Heap` values point only to `Heap`, `Static`, or into a `Region` through a counted edge (§6.4).
- `Region` values point into their own region, `Static`, `Heap` (owned, counted on the heap object), or into another region through a counted outset edge.
- `Frame` values point to the same or an outer `Frame` region, `Region`, `Heap` or `Static`.

Fixed values are immutable and are written once at construction, so the invariant is checked once, where a pointer is written: at constructor application and at reuse (§11.4). There is no later mutation that could break it.

### 4.2 Frame values that own heap references (Rule MM4.2)

A bump reset cannot run `drop`. A `Frame` value that holds a reference to a `Heap` or `Region` value must therefore hold it in one of two ways:

1. **Borrowed.** Some owner provably outlives the frame (§13). No RC operation, nothing to do at reset. This is the expected case.
2. **Owned, registered.** Otherwise the frame keeps a **drop list**: the owned heap and region references registered by values of this frame. The reset walks the drop list before restoring the stack mark. Cost is per registered reference, not per value.

A drop list is reported (§19) and disqualifies `fip` (§18).

As built, case 1 occurs and case 2 does not: a value that would own a heap reference is placed on the heap, so a reset owes nothing in any case. A frame cell refers to frame and static cells, and to heap cells only as follows.

**Cells that borrow (`backend/Loans.scala`).** A cell that lives no longer than its function (Rule MM5.3), and is on the heap only because it is given a heap reference, goes to the function's own frame and borrows the reference. The cells of a function that hold one another do so together or not at all. It takes all of this:

- *The owner outlives it.* On every path, the function uses the reference again after each use of the cell and of all that is read from it; or the function borrows the reference itself. So lending keeps nothing alive for longer than before. One path without such a use is enough to refuse, and a path that ends in a panic is one.
- *Nothing keeps it.* The cell, the references it borrows and their parts are only read, matched, or passed to a parameter that the callee borrows and treats the same way. They are not returned, not rebuilt in place (Rule PR6.3.b), not captured by a closure, not stored in a cell on the heap, and not passed to code that the call does not name. A function that only gives back a reference it gets, such as `bytes` of a `String`, is no such exit: its result is that reference.
- *No loop waits for it.* The cell is not passed to a call in tail position from which calls in tail position alone lead back to the function: the frame would have to outlive the call, and a recursion that runs in constant stack would not any more. Where a call on the way back is not in tail position, each round keeps a frame anyway, and the cell may be passed on.
- *The whole program is in sight.* A source program that `fixed ship` or `fixed link` compiles is. A package is not: it is compiled for callers it cannot see, so its `package.ll` holds no such cell, and is right without. A release link may compile the packages of a program again from the Core they ship (`spec/compilation_model.md` Rule CM8.7), and the whole program is then in sight. A link that joins their code as it is, and a development build (`--dev`) of a program or of packages, have no such cell.
- *Not in parallel or `fip` code.* The code of a lane of a `par` neither builds such a cell nor gets one. A function that it calls may build its own, on that lane's frame stack, and the function that starts the lanes may have one before, during and after them. A loop cut into runs (`spec/quantities.md` Rule Q5.13.a) builds the cells of its runs on the heap. A `fip fn` and what it reaches neither build nor get one.

Such a cell looks like any other frame cell: the count word is -1, and no test at run time tells it apart. The compiler makes no count operation on it, on what it borrows or on their parts while they are reached through it. So where a static or a frame cell is taken apart, `fx_drop_moved` still counts none of the fields moved out of it, and a checked build still stops there if one of them has a count: no cell that borrows gets there.

Proved for the model, in `formal/Fixed/Memory/Runtime/Lent.lean`: no legal call of the runtime looks at a loan (`step_shown`), what is lent is live for as long as its owner keeps its reference (`loan_live`), also after lanes that ran in between (`loan_join`), and a lane cannot take it over (`lane_refuses`). That the compiler keeps to this is checked on the counted code of every test program, not proved: the checker in `formal/Fixed/Counting` accepts such a cell only while each owner lives, and refuses an owner that is dropped too early and a cell or a loan that escapes.

## 5. Class assignment

### 5.1 Scopes (Rule MM5.1)

These constructs open a `Frame` scope:

- A function body.
- Each step of a `fold` or `unfold` (the generated step function). Per-step temporaries reset at the end of every step.
- The subject of a `handle` whose clauses may capture a continuation (values live across a yield are captured in continuation cells or promoted, §14.3).
- Each lane of a parallel composition (§17).

A call in tail position closes the caller's scope before the callee runs, unless an argument of the call lives in that scope. The rule is the same for a known function, a closure and a capability table. It is OxCaml's rule with one exception: where an argument lives in the scope, the scope stays open until the call returns.

An argument of a tail call, or a value reachable from one, may live in the caller's scope only where the compiler knows that the callee does not keep it and that the call cannot lead back to the caller. Otherwise it is placed in the nearest enclosing scope that outlives the call, or on the heap. The type of a closure or of a capability member does not say whether it keeps an argument, so no value of a scope is given to one, and a tail call through one always closes the caller's scope:

```fixed
fn step(n: u64, f: u64 -> u64) -> u64 with Overflow =
    let p = P.P(n, n + 1)   // in step's scope
    let s = p.a + p.b       // the last use of p
    f(s)                    // the scope of step closes before f runs
```

*As built:* a function's scope closes as soon as nothing that follows on the way to its result uses a cell of the scope, so before a tail call that is given none. A path on which nothing was built in the scope before that point closes it with no reset. It stays open to the end of a branch whose value is used afterwards. A cell of the scope is never given to a tail call that may lead back to the function: a cell given so is in the destination (Rule MM7.1), or on the heap. Given to any other tail call, it keeps the scope open until that call returns, so the stack it holds is bounded by the program's text. A result whose callee may pass its destination on to another call, as recursion does, has a size that no function's text bounds. It is not placed in the scope of a function to which a call not in tail position may lead back, as each level would hold its own until the last one returns: it is on the heap. A closure that another package made may call any function this package exports. Where a result that a recursion built is in the scope and nothing that follows uses a cell of the scope, it is reset at once, also where the function goes on to build more there: ten lists used one after another take the room of the largest. Results whose lives overlap stay until none is used any more. So that they do not pile up, such a result is built on the heap where another one in the scope is not used any more but the scope cannot be reset yet: when a recursion's result is built in a scope, all those already there are still in use. Functions that a `fip fn` reaches are exempt, so that this cannot change a verdict.

### 5.2 Long-lived values (Rule MM5.2)

A value is **long-lived** iff at least one of these holds:

**(a) Unbounded escape.** No scope the analysis can name contains all of its uses. The causes are:

- stored into a `Heap` value;
- captured by a closure that escapes the scope the closure was created in;
- reachable from a continuation that escapes its `handle` (§14.3);
- passed to an exported version of a function of another package whose interface records escape `unbounded` for that parameter (§20.2). A call of a **floor entry** does not make the argument long-lived: there the callee evacuates what it stores (`spec/compilation_model.md` Rule CM6.3);
- shared with a lane and outliving the fork (§17).

**(b) Non-garbage-free churn.** It is the carried value of a `fold` or `unfold` (the accumulator or the seed) and the step is not **garbage-free** for it.

A step that turns old carried value `c` into new carried value `c'` is garbage-free for `c` iff every cell of `c` that becomes unreachable at the end of the step is reused by a constructor building `c'` (§11). Cells of `c` that stay reachable from `c'` cost nothing (sharing, append, cons onto it). Cells allocated in the step and reachable from `c'` are growth, which is allowed. Cells allocated in the step and not reachable from `c'` are per-step temporaries and get `Frame(step)`.

If the step leaves garbage, putting the carried value on a data stack would keep every dead version alive until the loop ends. That is the MLKit tail-recursion leak. Such a carried value is long-lived and goes to `Heap`, so Perceus frees dead versions as they die.

The garbage-free check runs at constructor and variant level, the way FP² checks `fip` at source level. It does not need representation sizes; M11 only refines the reuse fingerprints (§11.2).

In a baseline version the check cannot see inside a value of parameter type, so a carried value of parameter type is long-lived there, unless the requirement that rebuilds it is declared `fip` (`spec/cost.md` Rule CT4.3), which is checked on the code of every satisfaction. A cost prop on it (`constructs − releases ≤ 0`) does not count: what code does is never decided from a cost prop (`spec/cost.md` Rule CT6.5). A clone for a known type repeats the check on the type. *(Author's ruling, minor 8 of the consistency review: the earlier text took an in-place contract as enough.)*

Duration is never a criterion. Totality guarantees termination, not short running time.

### 5.3 Class choice (Rule MM5.3)

For each allocation, in order (an immediate is not an allocation, §3.3):

1. Quantity 0: `Erased`.
2. A compile-time constant with no free runtime variables: `Static`. *As built,* the values of the constants a program declares (Rule PR3.2.b), nullary variants, strings, and closures with no captures; a list of literals inside a function is still built at each run.
3. Not long-lived, and every use lies within a scope `s`: `Frame(s)` for the innermost such `s`. If the only escape is into the enclosing function's result: `Dest(result)`; if it is into the hole that parameter `p` is (§7.1): `Dest(p)`, as the cell with the hole is a caller's. A value filled into a hole of a cell of this function escapes where that cell does, as a field does. *As built,* the class says how long a value may live, not where it is: a cell of class `Dest(p)`, or one that a loop carries (`Heap`), is still built in the function's destination where Rule MM7.1 ("As built") allows it. A value that goes both into the result and into such a hole, or into two of them, is `Heap`: the two destinations may differ.
4. Long-lived and a member of a **cohesive group** (§5.4): `Region(r)`.
5. Otherwise: `Heap`.

Representation selection may later demote the value to `Inline`.

`Frame(f)` promises that nothing reaches the value once the activation of `f` ends: when `f` returns, or when it jumps to its own start by a self call in tail position. The owner's answers to the design points of frame allocation are in `docs/decisions/P6-resolution-round-2026-11-20.md`, "Frame allocation: design points (2026-11-23)": the hidden destination parameter (F1, Rule MM7.1), a frame cell that holds a borrowed heap reference (F2, Rule MM4.2 case 1), frame cells reused in place (F3), bounded evacuation of a flat cell (F4, Rule MM5.5), the tail call and the caller's frame (F5, replaced for closures and tables on 2026-12-23 by one rule for all calls, §5.1) and the order in which derived `map` and `unfold` build a list (F6, built with holes, Rule MM7.1).

**Continuation frames in class assignment.** A continuation frame of a capturing handler is ordinarily a counted `Heap` cell (§14.3). It is placed in the thread-local LIFO `fx_kframe` bump area instead when the handler is `HandlerKind.CapturingLocal`, the program is whole-program (not package mode), its subject's yields stay within the site (`escaping(subject) ⊆ {S}`), the site owns all its continuation frames, and no live value across the yield is a counted `Heap` reference (only scalars, witnesses and the inner continuation splice). A `fx_kframe` frame holds no counted reference, so a reset owes no drop (Rule MM4.2). `EmitLLVM` marks the area on entry (`fx_kframe_mark`) and resets it before every return (`fx_kframe_reset`), covering escaping abort paths. A continuation that holds a counted heap reference must stay `Heap` (`kframe_heap_ref_requires_heap`).

State of the implementation: `docs/plans/implementation-plan.md`, Phase status, row 4 (Code generation), and the Phase 4 deliverable "Region lowering".

### 5.4 Cohesive groups and `Region` (Rule MM5.4)

A set G of long-lived allocations is a **cohesive group** iff:

1. All of G is built within one dynamic extent: one call tree, or one `unfold` / `fold` run.
2. G has a single root value `r`, and every member of G is reachable from `r`.
3. No member of G except `r` is extracted to outlive `r`, unless it is copied out (§16.2).
4. The carried values inside G satisfy Rule MM5.2(b). Churn inside a region would leak in the same way as on a data stack.

A cohesive group is allocated in a fresh counted region `r` (§6.4). Typical case: a syntax tree built by an `unfold`, returned up several frames, kept for a long time and then dropped as a whole. Without `Region`, each of its cells would be a separate `Heap` object with its own header.

*Not built:* the compiler finds such groups and the memory report names the class `Region`, but there are no counted regions (§6.4) yet, so their cells are on the heap, each with its own count.

### 5.5 Evacuation (Rule MM5.5)

Values are immutable and have no identity, so the compiler may **copy** a value from one class to another without changing the meaning of the program. This is **evacuation**. The compiler inserts it where a value's assigned class turns out too short for a use that the analysis could not foresee at the allocation point, for example:

- a `Frame` value passed to a parameter whose interface escape is `unbounded`;
- a value of parameter type that a baseline version stores into a longer-lived value: the callee evacuates it through the value witness (§7.3). This is also how a floor entry treats every owned parameter;
- a subtree extracted from a packed blob to outlive it (§16.2).

Evacuation makes analysis imprecision a performance cost, never a soundness hole. It is reported per site (§19).

*Not built:* the compiler inserts no evacuation. Where one of these uses is possible, the value is placed on the heap when it is made. The only evacuation is the one a program asks for (Rule MM5.5.a).

**Rule MM5.5.a (`clone` is evacuation asked for by the program).** A call of `clone` (`spec/stdlib.md` §4.11) yields a value of class `Heap`. Where the receiver is in another class, this is an evacuation to the heap at the place the program wrote; where the receiver is built by the expression `clone` is called on, class assignment (§5.3) gives that value the class `Heap` and nothing is copied. The program uses it for a value it knows to be long-lived where the analysis would choose a shorter class and evacuate later, perhaps more than once. The report lists these sites with the evacuations the compiler inserted (§19). (Owner's decision, fourth round of P6.)

`clone` is honoured as written (owner's decision of 2026-11-25): the result is a heap cell also where it is only read, and where scalar replacement (Rule MM3.4) or a frame (§5.3) could do without the cell. A program that wants the other case names the value: `let q = p`. A `clone` is therefore a use of its receiver that keeps it: the receiver escapes without bound (§5.2, reason `cloned`), so a receiver built in the function, read from a field of a value built there, or passed in as a parameter is placed on the heap where it is built, and the `clone` shares that cell. Neither name then owns the cell exclusively while the other is live (§11). A static cell is shared too: it outlives every class. Scalars, `()`, `String`, immediates and flat values (`spec/compilation_model.md` Rule CM3.9) have no cell and are returned as they are: a `clone` of a flat value is another use of its words, and shares the cells they refer to.

**Warning W111 (`clone` not needed).** Where the result of a derived `clone` (one that returns its receiver) is only read in the function that makes it, by a field read or by a `match` none of whose cases binds the whole value, and is not used in a lambda or a nested `fn`, the compiler gives a notice with the span of the `clone` and what to write instead:

```text
warning[W111]: `clone` not needed: `q` is only read in this function
  hint: write `let q = p`: `clone` always makes a heap cell, and nothing here needs one
```

A read of the result itself, as in `p.clone().x`, gives the message `its result is only read`, and the hint says to write the receiver, `p`, in place of the `clone`. The cell is still made: the notice does not change the program. State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 12.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 12.

A `fip fn` has no shared entry that copies (§18.3): a call that cannot give it exclusively the value it reuses is refused, and a program that must keep the value makes its own copy, with a function that is not `fip`.

**Warning W110 (evacuation in hot code).** The compiler warns when it inserts an evacuation in hot code. Without profile data, hot means inside a `fold` / `unfold` step, or inside a handler clause that runs inside one. With profile data (Phase 6), the profile decides.

```text
warning[W110]: value copied to the heap inside a fold step
  --> src/index.fixed:42:17
   |
42 |         let entry = makeEntry(key, line)
   |                     ^^^^^^^^^^^^^^^^^^^^^ evacuated: `entry` is stored into `index` (Heap)
   = note: `index` is Heap because its fold step is not garbage-free (Rule MM5.2(b))
   = help: run `fixed compile --explain-memory` for the full reason chain
```

The example shows the specified form. *Not built:* since the compiler inserts no evacuation, it never gives this warning (`spec/reports.md`).

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 12.

## 6. Region runtime

### 6.1 Chunked regions (Rule MM6.1)

All regions — data stacks, lane stacks and counted regions — use one mechanism, after Gibbon:

- A region is a linked list of chunks. The first chunk is small (implementation-defined, for example 4 KiB). Each new chunk is twice the size of the previous one.
- Each chunk is aligned to its own size, so masking any interior pointer finds the chunk header, and through it the region descriptor.
- Allocation is a bump of the region's top pointer within the current chunk. When the chunk is full, allocation continues in a new chunk.

No large address-space reservation is required, so the same runtime works on 32-bit, embedded, GPU and unified-memory targets. Lanes (§17) are cheap because their first chunk is small, and continuation cells (§14.3) need no stack of their own.

*As built:* the two scratch stacks of each thread and lane work so, except that chunks are not aligned to their size, since nothing looks for a chunk by a pointer yet.

### 6.2 Data stacks (Rule MM6.2)

Each thread and lane has two **scratch stacks** and zero or more **growable stacks**:

- The scratch stacks hold `Frame` values. A function keeps the cells of its own scope on one of them, on the one its destination (Rule MM7.1) does not use: the other stack where the result goes to a scratch stack, the first where it goes to the heap or a region, or where there is no destination. A mark is `(chunk, offset)` on that stack. Leaving the scope restores the mark and returns or caches the chunks above it; the other stack is not touched.
- So the two stacks swap roles from caller to callee. A callee whose result is only used in its caller's scope builds it on the caller's own stack and keeps its temporaries on the other one, above the caller's unfinished result, and takes them back when it returns. After a call, one stack is as it was, and the other has gained cells of the result only. Two stacks are enough at any depth of calls, because a function has one destination: `k` destinations would need `k + 1`. Proved for a model in `formal/Fixed/Memory/Runtime/Stacks.lean`.
- A growable stack holds one value under construction whose layout must stay contiguous: a contiguous array, or a packed blob (§16). Linked representations build cell by cell in any region and need no growable stack.

Per-step temporaries go on a scratch stack and the growing carried value on a growable stack, so step scratch never sits above the value that has to grow. A linked value that grows cell by cell has the same problem in another form: on the same stack as the temporaries of its steps, each temporary would stay below the next cell until the caller's scope ends. The two scratch stacks keep them apart.

*As built:* the scratch stacks are `fx_frame_a` and `fx_frame_b`, and `fx_frame_own` gives the one for a function's own cells from its destination. A function without the destination parameter (Rule MM7.1, "As built") keeps its own cells on the first. *Not built:* growable stacks.

### 6.3 Growth and relocation (Rule MM6.3)

A value under construction is not observable until it is finished: data is immutable, and an `unfold` returns its result only when done. Relocating it while it grows is therefore safe:

- When a contiguous value under construction reaches the end of its chunk, it is copied into a chunk at least twice as large. Amortized cost O(1) per element.
- Two growables may share one growable stack. If the lower one must grow, it moves above the other and leaves a hole. Holes total at most the final size, so waste is bounded by 2×.

**Number of growable stacks (N).** The compiler colours values under construction that are live at the same time, giving each the lowest free index (Goose's walk). Sharing a stack through relocation lets the compiler lower N at the cost of the bounded holes; the trade-off is implementation-defined until measured (§21). M10 records simultaneous growth as a requirement; M11 commits N once it knows which values are contiguous (§20.1).

*Not built:* this section waits for the growable stacks.

### 6.4 Counted regions (Rule MM6.4)

A `Region(r)` has a descriptor holding a count and an **outset**: the set of other counted regions that values in `r` point into.

- The count is the number of references to `r`'s root from outside `r`, plus the number of outset edges from other regions into `r`.
- `dup` / `drop` on a pointer into `r` updates `r`'s count. The region descriptor is found by masking the pointer (§6.1), so a value in `r` needs no count of its own.
- When a value of `r` is constructed with a pointer into region `q`, the edge `r → q` is added to `r`'s outset and `q`'s count is incremented once per edge, not once per pointer. Data is written once, so the outset only grows during construction and never changes afterwards.
- When the count reaches zero, all of `r`'s chunks are freed and every region in the outset is decremented.
- Owned `Heap` references held by values of `r` go on the region's drop list (Rule MM4.2), walked when the count reaches zero.

Retention: one live reference into `r` keeps all of `r` alive. Rule MM5.4(3) and copy-out (§16.2) bound this.

*Not built:* no region has a descriptor, a count or an outset.

### 6.5 The native stack (Rule MM6.5)

*(Owner's decision of 2026-12-28.)* On the host the program runs on a native stack of **16 MiB**, and so does each of its lanes (§17). That is address space: the system gives memory for a page when the program first uses it, so a program that does not recurse deeply takes no more memory than before. A recursion that is not a loop (Rule PR7.3.a; `spec/type_system.md` Rule 7.4.b.3) takes a frame for each level, of 32 bytes or more, so it may go about 500,000 levels deep, or fewer where the frames are larger: about 80,000 in a generic function that is not specialised and holds two values of unknown size.

- **A call in tail position takes no stack**, of a known function or through a closure or a capability table, so functions that call each other last may do so without end. The compiler emits such a call as a jump by itself and does not depend on an optimiser for it, so it holds in a development build too (`fixed ship --dev`). *As built,* some calls in tail position of another function still take a frame, unless the optimiser removes the call: one after which the caller's scope has to be closed (§5.1); one that passes on storage of the caller's own (`spec/compilation_model.md` Rule CM3.9); one whose arguments or result need more registers than the processor's calling convention has for them, which on x86-64 is a result of more than three words; one whose result changes its form before it is returned, such as a `bool` from the closure of another package; and every one in WebAssembly.
- A recursion that is not in tail position is promised no more than its frames. The optimiser may turn one into a loop, as it does with a sum `n.wrappingAdd(f(n - 1))`; a development build does not.
- The environment variable `FIXED_RT_STACK=n` makes each of these stacks `n` MiB, for a program that recurses deeper. With 0 the program stays on the stack that the system gave it, and a lane has one of the same size.
- Where the system refuses the size, for example under a limit of the address space, the runtime asks for half of it, and so on.
- A recursion that outgrows its stack ends the program with `fixed: stack overflow` and **status 102**, in a lane too, as on the GPU (Rule MM16.4). What the program printed before is printed. With `FIXED_RT_STACK=0` that is not so: a signal ends the program.
- In WebAssembly the stack is the engine's, and so is its size. Where it ends the engine stops the module with an error that no code of the module can catch. The module therefore exports `fixed_stack_overflow`, without parameters: a host that catches the error calls it, and it writes what the program printed, then `fixed: stack overflow` on the standard error, and returns the status, 102. `examples/wasi.mjs` is such a host for Node. Under a host that does not call it, the message is the engine's, and what the program printed last may be lost.

The size of the stack is no part of what a program means: it decides only whether a run ends for lack of memory.

## 7. Destinations and calling convention

### 7.1 Destinations (Rule MM7.1)

A function whose result escapes only by being returned takes a hidden **destination** parameter and builds its result there, through any call depth and through the selected branch. This matches Goose and destination-passing style. At the call site the caller supplies its own region:

- `let x = f(…)` where `x` is `Frame(s)`: the caller's own scratch stack, at scope `s`. The callee keeps its own cells on the other one (Rule MM6.2).
- the result flows into the caller's own result: the caller passes its own destination through.
- `x` is `Region(r)` or `Heap`: that region, or the heap.

**The parameter** is a pointer to an **area**, the record of a place where cells are bumped: its top pointer, the end of its current chunk and the chunk. Null is the heap. The scratch stacks are two areas, and each counted region has one, so a callee allocates in any of them with the same code, and a new kind of area changes no calling convention. The callee compares the pointer with the scratch stacks' areas to choose the one for its own cells (Rule MM6.2). (Owner's decision of 2026-12-22.)

Constructors in tail position fill a destination hole (tail modulo constructor), so `map` over a list writes each cell straight into its final place.

A result of parameter type in a baseline version is returned as a slot (`spec/compilation_model.md` Rule CM3.3): an immediate in the slot itself, a reference as a pointer to a value built in the destination.

**As built** (`Frames.scala`; F1, `docs/decisions/P6-resolution-round-2026-11-20.md`). The parameter is the last one. A function takes it if it builds a cell in its result, or passes the destination to a function that does, and some direct call gives it a scratch stack. `main` and a function called through a closure or a capability table do not take it, and build on the heap; a call under a `handle`, and one from another package, give null. Nor does a function with six parameters or more, floats apart: the parameter would go on the native stack, and a tail call to the function could not stay one. This holds whether or not a tail call reaches the function, so that no function outside a `fip fn`'s region changes its verdict (Rule MM18.1.b). The destination is a scratch stack or the heap, never a counted region.

- *What goes there.* A constructor's cell, or the result of a call given the same destination, if it is in the function's result on every path that returns from where it is built, what it holds is static or in the same destination, every cell that holds it is there too, and no use keeps it, but for a callee to which it is a cell of the same destination. A value filled into a hole counts as held by the cell with the hole, from the start. So a call leaves in its caller's area cells of its result only (Rule MM6.2). A cell that is in the result on some paths only is on the heap: one of two results built before the choice between them, or a cell that a loop gives up on the way to its next step.
- *What the callee assumes.* The cell may be on the heap, so it has a count word and is counted; the marker makes that nothing on a scratch stack (Rule MM7.3). An argument counts as a cell of the destination where every direct call passes a static cell or a cell of the place it gives as destination; it may then be returned, or held by a cell there. A parameter that is a hole counts as the hole of such a cell under the same condition, and what is filled into it is in the result if that cell is, at every call. So a loop that takes the hole of the last cell and fills it with the next one builds the whole list where its first cell is. Nothing of this is assumed in a function that a `fip fn` reaches, as a caller outside the region would then change the verdict (Rule MM18.1.b): there, a cell filled into a parameter's hole is on the heap.
- *What the caller assumes.* The result is one of its own frame cells only if every value the callee may return is static or in its destination. If it also holds no reference, the caller may use it from behind its count word on, as a cell without one (Rule MM3.1). Any other result (an argument given back that does not count as a cell of the destination, a part of a parameter that the function borrows, a cell from the heap) is counted, and no frame cell holds it.
- *After an abort.* What a call had built in its caller's area stays there, unreachable, until the caller resets it. A `handle` gives its subject no area, and every function between resets its own as it returns, so a loop that handles an abort at each step does not grow.
- *Not followed yet:* a cell built by reuse is on the heap, and so is a closure with captures in the code of a package. A closure of a program (Rule PR5.6.a) is placed as any cell is.

**Holes (F6; round of 2026-11-24, item 15), as built.** A derived member that allocates a cell before some of its fields are known leaves each such field a **hole** and fills it later, once, before anything reads it. One mechanism serves lists and trees:

- *In Core.* `Rhs.Hole(cell, slot)` is the address of payload slot `slot` of `cell`, of Core type `Hole`: not counted, and it borrows the cell as a field read does. `Rhs.Fill(hole, v)` writes `v` there and consumes `v`. Until it is filled, a reference field holds `fx_hole()`, null, which a drop skips; a field that is not a reference holds a zero.
- *Ownership.* A cell with a hole is exclusively owned by its builder until its last hole is filled: nothing else refers to it, or to the list it ends, and the builder reads none of its holes. The reference map already marks a reference hole, so dropping the cell frees what is filled and skips what is not: a builder that aborts part way (`Fail`, or an arithmetic effect under a handler) drops what it built, from the first cell or the node it holds, and frees no hole.
- *Frames.* A hole is a field written later, and a fill is checked as the write of a field is (Rule MM4.1). So a cell with a hole may be a frame cell where every value that fills its holes is a static cell or a cell of the same frame or of an outer one: its reset owes no drop, whether the holes are filled or an abort left some open. A value of any other class falls under Rule MM4.2, as in a field given at construction: a borrowed heap reference is allowed, an owned one needs a drop list. The value filled in must not reach the cell; a builder's never does, as it is built without the cell. A frame cell has no count that would show it. *As built,* frame placement (`Frames.scala`) follows fills as it does fields ("As built", above). A cell with a hole always has a count word. A value filled in lives as long as the cell with the hole (Rule MM5.3). The checker of counted code (`formal/README.md`, "Counted code") accepts a frame cell with a hole under this rule, but for a borrowed heap reference filled in, which it refuses.
- *Checked build.* With `FX_CHECK_FREE` a hole holds a static sentinel instead of null, whose negative count no drop touches. A `dup` or a reuse of it (a read that keeps the value before the fill) stops the program with `internal error: a hole read before it is filled`, and a fill of a reference field that no longer holds it with `internal error: a hole filled twice` (exit 103). A read that keeps nothing, a `match` on the field, is not caught. A cell made while a failure is pending stops it with `internal error: a cell made while a failure is pending`: the marker left out depends on there being none (below).
- *Lists.* The derived `unfold` and `map` of linear data (`spec/type_system.md` Rule 7.4.b.3) build the cells in order in one loop. The entry builds the first cell with its recursive field a hole; each step builds the next cell with its own hole, fills the hole of the cell before with it, and jumps (a self call in tail position); the last cell, of a variant without a recursive field, fills the last hole, as does a finished value that the step of an `unfold` returns; a level that the step skips fills none, and the loop jumps with the next seed. The loop returns the first cell, which it holds counted from the start. Nothing is reversed and nothing recurses.
- *Trees.* The derived `unfold` and `map` of data that is not linear, the `unfold` whose step `Fusion` inlines, and the copy of Rule Q9.3, build a variant with a recursive field node first: the cell is allocated with a hole at each field they rebuild, then each field is built in field order, a child by recursion, and its hole filled. A node thus lies before its subtrees, in the order a fold reads them; the functions of a `map` still run in field order. Where the effect row of the callback has an operation that may capture a continuation (§14.3), the node is allocated after its children instead: a continuation resumed twice would otherwise hold a cell with an open hole, and each resumption would fill it. A tree still takes one native frame per level.
- *Reuse in place.* Where the cell read is dead and of the right size, the reuse analysis (§11) builds the new cell in its memory, hole included, as for any constructor: without a test where the cell is exclusively owned, after an `rc == 1` test otherwise. The hole is still written and then filled, for a list rebuilt in place with the address it held: an abort between the two must not find the old tail, whose count the reuse token has already released.
- *The marker left out (owner's decision of 2026-11-25).* The marker a reference hole holds is read only by a drop on the way out of an abort (an abortive operation, `spec/effects.md` Rule E3.3: `Fail`, or an arithmetic effect under a handler) that reaches the cell before the hole is filled: until then a cell reused in place still holds the field it had, whose count its reuse token has released, and a fresh cell holds nothing defined. So a function that is proved unable to abort writes no marker and fills its holes with a plain store, for lists and trees, a reused cell or a fresh one. A function is proved when it calls no `fx_abort`, performs no checked operation that aborts to a handler, calls no closure and no table entry (its callee is not known), and calls or handles (a `handle` subject) only functions that are proved themselves, its own recursive calls included (the greatest such set); in a program that aborts nowhere, every function is. A `map` or `unfold` whose step is passed as a closure therefore keeps the marker, unless the loop is copied for that step (§10.6, direct calls of a loop's known closure) and the step's code is proved. The proof is about a function entered with no failure pending: entered while one is, it would leave at its first test, with its holes unfilled. The compiler enters none so: a call that may abort is tested before anything else is called, and a cleanup sets the pending failure aside before it runs (`docs/plans/resource-ownership.md`). Running out of memory and overflowing the native stack end the program without unwinding, so no drop reads a hole there. A checked build cannot verify such a fill against the marker: a hole filled twice, or read before its fill, is caught only where the marker is written.
- *Fusion and immediates.* A fused pipeline (Rule 7.4.b.1) builds no structure and has no hole; an immediate (Rule CM3.5) is no cell and has none.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 16, and the Phase 4 deliverable "Region lowering".

### 7.2 Borrowed parameters are uniform (Rule MM7.2)

A borrowed parameter (§13) needs no RC operation and is never stored beyond the call, so the argument's class does not matter in the callee. Borrowed parameters use one calling convention for every class.

### 7.3 Value witnesses (Rule MM7.3)

A baseline version (`spec/compilation_model.md` §3) receives a hidden **value witness** for each of its non-phantom type parameters, and for each owned parameter whose class its signature facts (§20.2) do not fix (`spec/compilation_model.md` Rule CM4.1). Earlier drafts called it the class witness and passed it only at higher-order and separate-compilation boundaries; it is the default, and it disappears only in a clone (§7.4).

*(Flat values add to this: `spec/compilation_model.md` Rule CM3.9. A witness also gives a number of words and a map. For a type of several words `dup` and `drop` act on each counted word as `ref` does below, and `size` is eight bytes for each word. Such a witness is computed for a type built from parameters.)*

**The family is fixed.** A value witness is one of `imm1`, `imm2`, `imm4`, `imm8` (an immediate of that width, §3.3) or `ref` (a cell). An immediate needs no `dup` or `drop`, so its witness does not depend on its type or class. A `ref` witness does not depend on the type either: what is specific to a type (size, field kinds) is read from the cell's descriptor and the link-time type table (Rule PR3.1, `spec/compilation_model.md` Rule CM8.8). `ref` has one static instance per class that can hold a cell (`Frame` and stack `Dest`, `Region`, `Heap`, `Static`), because `drop` and `reuse_test` differ by class. Generic code picks a witness from this family, for a parameterised instance as a function of the witnesses of its arguments (Rule CM3.5); it never builds a value witness at run time. The reason is that a witness per type instance would have to be built where the instance first appears, which baseline code cannot do without allocating.

```text
witness(op, v, dest)    op ∈ { drop, dup, reuse_test, evacuate, size, width, kind }
```

For `ref`:

| op | `Frame` / stack `Dest` | `Region` | `Heap` | `Static` |
|---|---|---|---|---|
| `drop` | no-op | region decrement | Perceus decrement | no-op |
| `dup` | identity | region increment | Perceus increment | identity |
| `reuse_test` | true iff exclusively owned (static) | true iff exclusively owned (static) | true if exclusively owned (static), else `rc == 1` | false |
| `evacuate(dest)` | copy into `dest` | copy into `dest` unless `dest` is this region | identity if `dest` is the heap, else copy | identity |
| `size` | byte size, from the type table | the same | the same | the same |
| `width` | 8 | 8 | 8 | 8 |
| `kind` | reference | reference | reference | reference |

For `immk` (k ∈ {1, 2, 4, 8}), in every class: `drop` is a no-op; `dup` and `evacuate` return the slot; `reuse_test` is false; `size` and `width` are k; `kind` is immediate.

- A witness is passed per type parameter or per class-polymorphic owned parameter, not per value. A container's witness covers its elements, because Rule MM4.1 lets a `Frame` container hold `Heap` elements but fixes the element class for the whole container.
- `reuse_test` follows Rule PR6.3: exclusively owned cells are reusable in every class except `Static`.
- `evacuate`, where it copies, copies the whole value: a witness cannot know which part a callee demands. It reads the cell's tag, finds the cell's row in the type table (`spec/compilation_model.md` Rule CM8.8, which says what each kind of row gives), and takes the kind of each slot of parameter type from the cell's reference map.
- `width` is the number of bytes an element takes in a flat container (Rule MM16.3).
- `kind` fills the reference map of a cell that a baseline version builds (Rule PR3.1).
- Witnesses replace any address-range test for "is this on a stack". Chunked regions (§6.1) have no fixed address range, so a test would need tag bits; the witness does not.
- Neut copies on every share. Fixed copies only on evacuation and keeps reference counting for `Heap` values.

### 7.4 Specialization (Rule MM7.4)

1. A baseline version always takes its witnesses, and their operations are indirect calls, except that a `dup` or `drop` first tests the witness's `kind` and calls nothing for an immediate (`spec/compilation_model.md` Rule CM4.1).
2. A **clone** (`spec/compilation_model.md` Rule CM5.1) compiled for a known class has no witness for it: `drop` of a `Frame` value is nothing, `drop` of a `Heap` value is the inline Perceus decrement.
3. Which clones exist is decided by the score within the clone budget (Rules CM5.3, CM5.4). With profile data (Phase 6) the measured request counts replace the static weights, and a baseline version may also test for a dominant witness inline, for example `if w == FRAME_W { /* no-op */ } else { w(drop, v) }`.

A function larger than the budget has no clones and keeps its one witness-taking version. This is the rule Lobster applies to large and dynamically dispatched functions, now a consequence of the budget instead of a separate threshold.

## 8. The Perceus heap

### 8.1 Heap-object layout (Rule PR3.1)

Every cell carries a **descriptor**; a `Heap` or `Static` cell also carries a count word in front of it, and the two together are its **header**:

```text
{
    rc: i64,            // refcount in Heap cells; the immortal sentinel in Static cells; absent otherwise
    tag,                // unique in the link unit; indexes the type table
    refs: <map>,        // which payload slots hold counted references
    pad: [N x i8],      // padding to natural alignment
    payload: <variant fields in declaration order, one 64-bit slot each>
}
```

**Tag.** The tag is unique in the link unit, for every variant of every data type, product types included, and for every other kind of cell (closures, strings, flat containers, blobs). It indexes a link-time **type table** with one row for every kind of cell (`spec/compilation_model.md` Rule CM8.8). The link step assigns each type a base; a `match` subtracts the type's base, a link-time constant, and then switches as before. The table gives `copy` and `size` (Rule MM7.3) what a type-independent witness lacks, and gives `inspect` and `trace` the names they print (`spec/diagnostics.md`). The reason the tag is global and not per type: generic baseline code holds cells whose type it does not know.

**Reference map.** `drop` must free a cell without knowing which type instance built it, so the descriptor says which payload slots hold counted references (`spec/compilation_model.md` Rule CM3.4). A slot of a known type has a fixed entry. A slot of parameter type gets its entry from the value witness (`kind`, Rule MM7.3) when a baseline version builds the cell, and a constant in a clone. The widths of `tag` and `refs` and the encoding of the map are implementation-defined. A count of leading reference slots is not enough once a cell has a slot of parameter type, because the order of fields would then depend on the type instance.

**What stays.** Fields stay in declaration order, in 64-bit slots, and each type has one cell layout. A field takes the words of its type, one to eight, and the map has a bit for each word (`spec/compilation_model.md` Rule CM3.9). In a cell of `n` fields, one of more than min(8, 32/n) words is a reference to a cell of its own. So the layout of a type depends on its arguments, and on nothing else. Cells stay self-describing: `drop` needs no type information. A cell can hold references only in its first 32 payload slots; beyond that the compiler reports `B005`. The fields of a closure are its captures; its tag says which code it has (Rule PR5.6.a). A capability table is an array of `ptr` pairs (Rule CM4.2). Narrow fields inside a cell are not packed (accepted as lost in P6 D7; the allocator's rounding absorbs some of it: glibc's to 16 bytes, the runtime's free lists today to 8).

**Every cell is self-describing.** `evacuate` of a cell reached through a `ref` witness, and `inspect` of a value of parameter type, read the descriptor whatever the cell's class. `Frame` cells, stack `Dest` cells and `Region` cells therefore carry the descriptor and no count; the count of a `Region` is in its region descriptor (§6.4). `Inline` values, immediates (§3.3) and `Erased` values have no descriptor; an immediate holds its variant index, not a link-unique tag, in its low byte (Rule CM3.5), and a flat value's words are described by the map of the cell that holds them (Rule MM3.1).

**Counted references and the sentinel.** A `Static` cell carries a count word holding the **immortal sentinel**, a negative value. `dup` and `drop` leave it alone; the runtime's generic drop (Rule PR7.3) tests for it. A `Heap` cell holds counted references only to cells that have a count word (`Heap` and `Static` cells) and into a `Region` through the region's count (§6.4). A cell of a class without a count (`Frame`, stack `Dest`) is never the target of a counted reference from a `Heap` cell: Rule MM4.1 forbids the pointer. The reference map therefore needs no second bit to tell counted children from uncounted ones.

A link-unique tag (Rule CM8.8) held in 16 bits allows 65,536 kinds of cell per link unit.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 8, and Phase 4, "LLVM IR representation mapping" (data cell).

**Measured cost.** The first measurement charged this header with 6–8% on list-heavy programs. A bisection showed that the cost was a call, not the map: the child walk sat in a runtime helper that `clang -O2` did not inline. The runtime was fixed (Rule PR7.3); the header, the layout and the map stayed (`docs/baselines/runtime-2026-11-20-phase-4.1.md`, addendum). An 8-byte header with a 32-bit count, as in Koka and Lean, is a hypothesis (§21), not a decision.

The v0.1 rules that tied stack allocation to quantity 1 and a size budget, and Rule PR3.1.a (SCC stack allocation gated on escape analysis), are superseded by §5. Size alone never sends a value to the heap.

### 8.2 `dup` and `drop` primitives (Rule PR3.2)

- `dup(x)` — increment `x`'s count. No-op unless `x` is shared and `Heap` or `Region`.
- `drop(x)` — decrement `x`'s count; at zero, drop its fields and free the memory (heap) or free the region (§6.4). No-op for `Frame`, stack `Dest`, `Static`, `Inline` and `Erased`. Exclusively owned values use `consume` (Rule PR3.5).

`dup` and `drop` are emitted by the compiler (§10); they are not user-visible. Where the class is unknown they are witness calls (§7.3).

**Rule PR3.2.a (Static values take no count operation).** A value the compiler knows to be a `Static` cell, a nullary variant or a closure with no captures, takes no `dup` and no `drop`: its count never changes. So does the closure that the code of a closure with no captures receives as its first argument: that closure is always static. A value that is static only at run time (a parameter that holds a nullary variant) reaches `dup` and `drop`, which leave the sentinel alone and perform no count operation; the runtime's counters (`FIXED_RT_STATS`) count only operations that change a count.

**Rule PR3.2.b (The value of a constant).** The value the compiler computed for a constant (`spec/type_system.md` Rule 5.13, `spec/compilation_model.md` Rule CM5.9) is a cell of class `Static`, and so is every cell it reaches: read-only data of the executable, with the header and layout of Rule PR3.1 and the immortal sentinel for a count.

- Reading the constant allocates nothing, and nothing frees it. The compiler knows its cell, and each field it reads out of it, to be static, so Rule PR3.2.a applies: no `dup` and no `drop`.
- No code writes to it. Static data is never exclusive (Rule PR6.3), so an update of a value taken from a constant builds a new one, as it does for a value another reader holds.
- Lanes read it without a copy and without a count (`spec/quantities.md` Rule Q5.13.e).
- An array of numbers or truth values is one block of static data, of the layout that an array of the heap has. An update of it copies the block first.
- Cells with the same tag and the same fields are one cell. No program can tell, since a value has no identity.

A number, a truth value or an immediate has no cell: it is an operand where it is used.

### 8.3 Last-use semantics (Rule PR3.3)

For every binding `x` introduced at program point P, the compiler emits exactly the `dup` / `drop` pairs needed to balance count changes between P and the end of `x`'s lifetime. The owning scope is responsible for dropping; passing `x` to an owned parameter transfers the drop obligation.

The last use of a binding is the last program point in IR order where the binding is referenced. The compiler emits `drop` immediately after the last use (or at branch entry, per §10.4).

### 8.4 Shared values (Rule PR3.4)

Shared values of class `Heap` or `Region` carry Perceus RC: `dup` at share points, `drop` at last use, reuse after a runtime test (§11). Shared values of any other class carry no RC; their region frees them.

### 8.5 Exclusive ownership is `consume` (Rule PR3.5)

An exclusively owned value (`spec/quantities.md` Rule Q4.1.b) has no `dup` and no count-aware `drop`. Its last use is a **`consume`**: the value is moved, and the binding is dead afterwards. For `Frame` and stack `Dest` values, `consume` is a no-op. For `Heap` values, `consume` transfers ownership, and the final owner frees without testing a count. For `Region` values, the final owner releases its single region reference.

This is what makes FBIP guaranteed for exclusively owned values: at the consume site, the memory is unique to this code path. Quantity 1 alone does not give this: a binding used once may hold a shared value.

## 9. Demand-driven simplification

| Value | Allocation | RC ops | Reuse |
|---|---|---|---|
| **Erased** (demand `0`) | None | None | N/A — the value does not exist at runtime. |
| **Exclusively owned** | By class (§5). | No `dup`; no count `drop`; `consume` at the last use. | Guaranteed, no test. |
| **Shared** | By class (§5). | `dup` / `drop` only if `Heap` or `Region`. | `Heap`: after `rc == 1`. `Frame`, `Region`: none (§11.3). |

A `read` demand costs nothing at the call (§13). Exclusivity removes RC operations; class removes them for shared values outside the heap. Together they confine per-value RC to shared ∧ `Heap` (Rule MM3.2).

## 10. RC insertion algorithm

The compiler implements the Reinking et al. (2021) algorithm, restricted to bindings of class `Heap` or `Region` and with the demand simplifications above. On a value of parameter type in a baseline version, `dup` and `drop` are calls of the value witness (Rule MM7.3).

### 10.1 Input form (Rule PR5.1)

The pass runs after match desugaring (`spec/pattern_matching.md` §8) and consumes the decision tree plus, per binding, its ownership and class (§20).

Input invariants:

- Every binding is annotated with its ownership (exclusive or shared, per part), and every parameter with its demand.
- Every binding is annotated with its lifetime class.
- Every value has a chosen representation (`spec/type_system.md` §6.5).
- Match expressions are decision trees, not match cases.

### 10.2 A-normal form (Rule PR5.2)

The pass first converts the IR to A-normal form: every non-trivial subexpression is named via `let`, so every argument position is a variable reference.

```fixed
// Before ANF:
g(f(x), h(x))

// After ANF:
let v1 = f(x)
let v2 = h(x)
g(v1, v2)
```

### 10.3 Live-set computation (Rule PR5.3)

For each program point P, the live set is the set of bindings whose values may still be referenced after P. Backward dataflow:

1. At a function's exit point: live set = ∅.
2. At any other point P: live(P) = (live(successor) ∪ uses(P)) − defs(P).
3. At branch joins: live(P) = ⋃ live(successor_i).

A binding leaving the live set after its last use gets `drop`. A binding used in K positions gets K−1 `dup`s.

- Erased bindings: skipped.
- Exclusively owned bindings: no `dup`; `consume` at the last use. A use that keeps the value while the binding stays live makes it shared from there on (`spec/quantities.md` Rule Q4.1.b).
- Shared bindings of class `Heap` or `Region`: the standard algorithm.
- Shared bindings of any other class: skipped; the region frees them.

### 10.4 Branching (Rule PR5.4)

At a branch point, for each RC-tracked binding `x` in the live set: if a branch does not use `x`, insert `drop x` at branch entry; if it does, emit `dup`s within the branch as needed. Every branch exits with the same count budget.

**Rule PR5.4.a (A branch borrows what lives after it).** A binding the branch uses and that is still live after the branch (a `match`'s guard reads the scrutinee that its case then takes apart) is borrowed inside the branch, as a borrowed parameter is (Rule PR8.2), and so are the fields the branch reads from it: no `dup` before the branch and no `drop` in it; a use inside the branch that consumes it, or a field of it, takes a `dup` there. A field whose cell some `Reuse` in the branch names stays owned. The binding itself is never such a cell: it does not end before the branch does (Rule MM11.5), and a compiler pass that makes one is stopped with an internal error. A guard that only reads its pattern's fields therefore counts nothing, and each case then takes the cell apart as an unguarded case does (Rule PR6.1.a).

**Rule PR5.4.b (A value holds its parts).** A field read out of a value that the function owns is borrowed from it where, on every path, the value is used after the last use of the field: no `dup` at the read and no `drop` after the last use. So is a field read out of such a field, if the value outlasts it too, and the lent result of a call (Rule PR8.5), if every value it may be a part of does. A use that consumes the field (a store, a result, an argument its callee owns) takes a `dup` there, as for a part of a borrowed parameter. Where the value ends first on some path, the field is owned: duplicated at the read, or moved out where the value ends there (Rule PR6.1.a). A field whose cell some `Reuse` names stays owned, and the `Reuse` of the value's own cell is not a use of the value. It is sound because whatever an owned reference reaches is alive, and a `dup` and a `drop` of it between leave the heap as it was (`formal/`, `held_live` and `part_lend`).

### 10.5 Function calls (Rule PR5.5)

At a call `g(a, b, …)`, arguments evaluated left to right and moved when the call starts (`spec/quantities.md` Rule Q9.2):

- For a `read` parameter (§13): no `dup` / `drop` transfer.
- For an `own` parameter: at the argument's last use, ownership transfers (no `dup`); otherwise `dup` at this position.
- For an `exclusive` parameter: if the argument is exclusively owned, this is its last use, no other argument or capture of the call reaches it (Rule Q9.4), and the exclusive version of `g` was built (Rule PR6.3.a, `spec/compilation_model.md` Rule CM5.3), it is moved into that version. Otherwise the call goes to `g`'s baseline version, which is the shared one; a `fip` callee has none, and the call is refused (Rule MM18.3). No caller copies.
- For a call through a capability table: the convention derived from the requirement's signature (`spec/compilation_model.md` Rule CM4.6, with its table of examples).
- For a call of a closure in a program that knows its closures: a call of the dispatch function (Rule PR5.6.a), by the rules above.
- For a call of a closure in the code of a package, and for an effect operation (`spec/effects.md` Rule E7.7): every argument is passed under `own`.
- For a `0` parameter: no value is passed; an effectful argument is still evaluated.
- If the callee is an exported version of another package whose interface records escape `unbounded` for the parameter, and the argument is not `Heap`, `Region` or `Static`: evacuate (Rule MM5.5). A floor entry needs nothing from the caller: it evacuates in the callee.

### 10.6 Closures (Rule PR5.6)

A closure capturing a binding `y`:

- At construction: `dup y` per capture if `y` is RC-tracked.
- At invocation: the capture is consumed by the body per the body's quantity rules.
- At closure drop: each RC-tracked capture is dropped.

A closure whose environment does not escape its creation scope is itself `Frame` (no count). An escaping closure is `Heap` and its captures follow Rule MM4.1: a `Frame` capture of an escaping closure is long-lived by Rule MM5.2(a) and is placed accordingly.

An exclusively owned capture stays exclusive only if the closure is called at most once; otherwise it is downgraded to `own` and shared (`spec/quantities.md` Rule Q5.7).

**Two entry points.** The body of a closure whose parameter is `exclusive` may be compiled twice: for exclusive input, and for shared input. Where the compiler knows every closure (a program, Rule PR5.6.a), the calls follow the rules for functions. A package does not know the closures its callers make, so at a call of one whose identity is unknown (a function-typed parameter, a closure taken from a data structure) it chooses statically from what it holds. It may ask for the exclusive entries only when it exclusively owns every argument in every part, because it cannot see which parameters the closure's body reuses; otherwise it asks for the shared ones. There is no runtime test. For each choice the link writes a dispatch function of its own (`spec/compilation_model.md` Rule CM8.8.a), which goes to the entry of that kind of the closure it finds. The **shared** entry is the primary one; the exclusive entry is the same function unless an exclusive version of the body was built (`spec/compilation_model.md` Rule CM5.3). A closure holds no code pointer, so the choice costs nothing in its cell.

Every entry of a capability table also carries two pointers (Rule CM4.2); what each assumes is Rule CM4.6. A closure created in a baseline version captures the witnesses its body uses. It captures no evidence (`spec/effects.md` Rule E7.8).

**Rule PR5.6.a (A closure is data where every closure is known).** An executable has a fixed set of closures. In it a closure is a cell of its captures, like a value of a data type with one variant for each closure body, and calling one is a `match`:

- **The cell.** Its tag is the closure's (`spec/compilation_model.md` Rule CM8.8), its fields are the captures, from slot 0, and it has no code pointer. A closure with no captures is a static cell, as a variant without fields is.
- **The call.** A call `f(a, b)` of a closure that is not known at the call (below: "Direct calls of known closures") is a call of a **dispatch function**, which takes the closure and the arguments, branches on the tag, and calls the code of that closure directly, with the closure as first argument. There is one dispatch function for each number and kinds of arguments, kind of result and set of closures that can reach the call; a slot and a known type are different kinds here, and the branch converts between them (Rule CM3.3). Where one closure is possible there is no branch. Where none is, the call is in code that never runs, and no function is made for it.
- **Which closures a branch has.** Those that can reach the call in code that `main` runs, and have its number of parameters and kinds that agree. A closure is followed from where it is built through variables, fields of cells, captures, parameters and results. All cells that one expression builds count as one, and so do all calls of one function: where two calls of a function pass it different closures, a call of its parameter may be either. What a handler's operation, a runtime function or a member of a capability table is given may come back from any of them. What a clause gives to `resume` may be what the operation gives, and what `resume` gives is what the subject of its `handle` gives. A nested function that is called by its name only reaches no such call. In code that `main` does not run, which is built only to be checked, a branch has every closure whose kinds agree and that is used as a value.
- **What follows.** No later step knows closures. The demands of a dispatch function are the greatest of its branches (§13, `spec/quantities.md` §4), so a closure that its callers keep is borrowed, a call that is the closure's last use hands it over, a capture used for the last time is moved out of the cell, and the cell is reused, placed on a frame, or freed as any cell is. A call in tail position stays a jump (Rules PR7.3.a, PR8.2). A lane of a `par` may call a closure if it may call each function the dispatch function calls (Rule MM17.1).
- **What the set of closures does not decide.** The result of the program, and the verdict on a `fip fn`: a call of a closure that is not known at the call is refused in one whatever the branches are (Rule MM18.1(2)), and a nested `fip fn` that reuses an argument is refused as a value (Rule MM18.3).
- **What it does decide.** Whether a `par` is accepted: each closure that can reach a call in a lane may be the one the lane calls, so one that may diverge, or that keeps what the lanes share, makes `E113` of the site. The message names that closure and its line. A closure that cannot reach the call changes nothing.

*As built:* a program compiled from its source has all of this (`backend/Dispatch.scala`). A package has the cell, and its calls hand over everything (Rule PR5.6), since the link writes the dispatch functions after the package's demands are inferred (`backend/ClosureLink.scala`, Rule CM8.8.a); so a lane in a package may not call a closure yet. A nested helper that a `fip fn` calls may be refused in a package and accepted in a program: its closure is an entry for callers the package does not see. `backend/Reaching.scala` finds which closures reach a call; the application link does not, and a call in a package branches between all closures of its kinds.

**Direct calls of known closures.** Where a function passes a closure it builds, or a statically known function, to a parameter that the callee only calls or hands on, the call goes to a copy of the callee for that code (named `g@k:code,…`, one `k:code` per such parameter). For an auto-derived `fold` (including the prelude `Folding` left fold), `para`, `unfold` or `unfoldN` of a statically known data type this specialisation is mandatory (Rule 7.4.b.2, Rule CM5.5): it is built in every build mode, and also through aliases, forwarded parameters that feed it, concrete clones and non-escaping wrapper lambdas that capture a known closure. A wrapper propagates a captured known closure through its body (which may be nontrivial, not just a call of the capture), and a captured closure's own captures propagate recursively while the nested closure codes stay bounded: a repeated code on the nested path or the finite depth bound (`Steps.maxCaptureDepth`, 8) passes that closure opaquely as a captured value and materialises it where used, so recursive wrapping terminates; a closure that escapes or is reached through a data structure is still an ordinary closure. The copy drops the known closure parameters and takes their captures as explicit parameters; each call of the known callback is a direct call of an ordinary helper (`code@explicit`, or `code@explicit({nested})` when a capture propagates) taking those captures explicitly, or of an inlined known body or named function, whose parameters may be borrowed (§13.4). No closure is allocated at a site that uses only the known callback, and no indirect call is made per step; a closure that escapes or is reached through a data structure is still built where it is used, and its call is that of a closure not known at the call (Rule PR5.6.a). A slot passed where a helper or copy takes a known type is converted first (Rule CM3.3). A `fip fn` is not copied, and a nested `fip fn` used as a value keeps the check of Rule MM18.3. The copies are not charged to the clone budget (`spec/compilation_model.md` Rule CM5.3). The two optional-copy flags (owner's decision, round of 2026-11-24, item 16) bound and turn off the general copies of other known closures: `--max-step-inline-size=N` (an optional copy is made only where its function has at most N Core `let`s; above N the callback stays a closure; the default, 32, is above the largest loop measured: 17 lets in the 18 benchmarks, `Tree.map` built node-first, and 21 in the test programs) and `--no-step-copies` (no optional copy is made); `--no-specialise` keeps the optional copies and all mandatory ones. A recursive nested function that is only called takes its captures as parameters (`spec/compilation_model.md` Rule CM4.3), and is copied like a top-level function. `code@direct` remains the environment-taking copy used for the other nested functions and fallback direct dispatch of code whose environment is still read.

When specialisation removes a callback parameter, the compiler follows the generated loop and its direct calls. For a carried value it checks how the corresponding parameter escapes and whether each step that receives it reuses or returns it (Rule MM5.2). For a tree traversal it checks the purity of the step helpers and of callees exposed by inlining (Rule Q5.13). Removing the closure alone proves neither property.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 37.

## 11. Reuse analysis (FBIP)

### 11.1 Reuse tokens (Rule PR6.1)

When `drop x` (or `consume x`) precedes a constructor of the same heap shape, the compiler generates a reuse token for `x`'s memory and passes it to the constructor.

```fixed
// Original:
match list:
    List.Cons(h, t) => List.Cons(transform(h), recur(t))
    List.Nil => List.Nil

// After Perceus + reuse:
match list:
    List.Cons(h, t):
        let token = drop_to_reuse(list)
        List.Cons.fromToken(token, transform(h), recur(t))
    List.Nil => List.Nil
```

**Rule PR6.1.a (Fields moved out of a cell taken apart).** A field that a `match` reads out of the cell it takes apart, and that is not used before the cell's end (its `drop`, or the reuse token taken from it), is moved, not duplicated, at every level of a nested pattern (the `match` reads every field of a cell that a case still needs before it tests one of them, `spec/pattern_matching.md` §8): the code takes no `dup` of it, and the cell's end names the slots moved. Where a moved field lies after one of unknown size, the code computes its slot from the witnesses of the fields before it. What the end does depends on the cell's count at run time:

- count 1 (uniquely held; for an exclusively owned cell this is proved, Rule PR6.3): the moved references pass to the fields read, the cell's other counted children are released, and the cell is freed, or its memory becomes the reuse token. The free of a cell taken apart is not a count operation.
- any other count (a shared `Heap` cell, a `Static` or a `Frame` cell): each moved reference is duplicated, as without the move, and the cell is released (its count decremented, or left alone where it has none). As built, `fx_drop_moved` leaves both out for a `Static` or `Frame` cell, whose fields have no count either; one that borrows is never taken apart so (Rule MM4.2).

So `match list: List.Cons(h, t) => List.Cons(transform(h), recur(t))` takes no `dup` of `t` and no `drop` of it with the cell where `list` is uniquely held, and the same two operations as before where it is shared. A cell taken apart whose fields are not read (`List.Cons(h, _) => h`) ends the same way with nothing moved. The rule holds in every function, `fip` or not. A field of parameter type, whose `dup` goes through its witness, is not moved.

For an exclusively owned `x`, `drop_to_reuse` returns the memory unconditionally. For a shared `Heap` `x`, it returns the memory if `rc == 1` and otherwise decrements and returns a null token, so the constructor allocates fresh. This dynamic path is Koka's technique; it catches values that were shared but whose other owners have died by the time of the reuse, which no static analysis can see in general.

### 11.2 Reuse fingerprints (Rule PR6.2)

Two shapes match for reuse iff they have the same byte size after padding, the same alignment and the same field kind sequence. Matching is by fingerprint, not nominal type, so variants of different types can reuse each other's memory.

A slot of parameter type is a field kind of its own: it matches only another slot of parameter type. Fingerprints therefore do not depend on the type instance, and a baseline version reuses cells as its clones do. For a parameterised type that may be an immediate, a baseline version takes the reuse path only when the instance's witness is `ref` (§3.3); a clone knows statically.

The size of a cell can depend on a type parameter (`spec/compilation_model.md` Rule CM3.9). The field kinds are then compared as numbers of words: the code compares the word count of the dead cell, which its header records, with that of the new one, once, and allocates where they differ. A program's copies for known types compare constants, at compile time. Equal counts are what the refill of a dead cell needs, and all that it needs (`refill_ok`, `formal/Fixed/Memory/Runtime/Flat.lean`).

### 11.3 Ownership-driven reuse (Rule PR6.3)

Reuse is **hybrid**: static where exclusivity is proved, dynamic for shared heap values.

- Exclusively owned (`spec/quantities.md` Rule Q4.1.b): reuse is unconditional, in any class except `Static` (static data is never written). Exclusivity is proved statically, through `exclusive` demands and the exclusive versions of Rule Q9.3. Quantity 1 alone is not enough. A write to an array the code owns is the same case: it stores the element with no test.
- Shared, `Heap`: reuse is conditional on `rc == 1` at runtime, and so is a write to an array, which copies the array once where the test fails.
- Shared, `Frame` or `Region`: no reuse. Without a count, uniqueness is unknown, and the memory is freed with its region anyway.
- Immediates: no reuse; there is no cell (§3.3).

**Rule PR6.3.a (which ownership clones are requested).** A call site requests an exclusive version of its callee (an ownership clone, `spec/compilation_model.md` Rule CM5.1) for each argument it exclusively owns that the callee demands `exclusive`:

1. from the body of a `fip fn`, and from every clone it requests, the version is mandatory (Rule CM5.5);
2. for an argument that has no per-value count (a `Frame`, stack `Dest` or `Region` value) it is the only version that can reuse at all;
3. for a `Heap` argument it saves the baseline's `rc == 1` test at each cell or write.

The last two are built by score within the clone budget (Rules CM5.3, CM5.4). For a cell the test costs 2 to 3 cycles (§21). For an array that a loop writes it costs more, as it stands between the loop's reads and writes at each element: without it `mri_sense` takes 17 % fewer cycles and `median_filter` 11 % (`docs/plans/flat-values.md`, step 4).

**Rule PR6.3.b (reuse of a frame cell, as built).** A caller may give a parameter `p` of `f` cells of its own frame, though `f` rebuilds them in place, where all of this holds:

1. Every reuse of a cell of `p` in `f` is unconditional. A test would fail on a frame cell, whose count is the sentinel, and the new cell would be on the heap. A cell with a field of a type that `f` does not know does not count either: its size may differ, so the new cell may be a fresh one on the heap.
2. `f` keeps and returns no cell of `p`, before or after it is rebuilt. Each use of one is a read, a `match`, a field of a cell rebuilt in the memory of such a parameter, or an argument for which this rule holds in turn.
3. The fields given to a rebuilt cell are static or come from such parameters. The parameters whose cells `f` may link in this way lie in one area at each call: a caller that has one of them on its frame has all of them there, or static.

A list that is folded once so lies on the frame of the function that made it: the derived `fold` turns it round in place first (`spec/type_system.md` Rule 7.4.b.3). `fx_reuse_excl` and `fx_alloc_at` leave the count word alone, so a rebuilt heap cell still has count 1, and a rebuilt frame cell the sentinel. Not built: a list that the callee returns rebuilt (condition 2), and frame cells in what a `fip fn` reaches or in a lane.

### 11.4 Reuse across regions (Rule MM11.4)

A reuse token carries the class of the cell it reuses. Reuse is legal only if the new fields satisfy Rule MM4.1 for the **reused cell's** region:

- Reusing a `Heap` cell requires every new pointer field to target `Heap`, `Static` or a counted `Region` edge.
- Reusing a `Frame(s)` cell requires every new pointer field to target `Frame(s)`, an outer `Frame` region, `Region`, `Heap` or `Static`. *As built,* `Frame(s)` or `Static` only: the code that reuses the cell knows its area as that of an argument (Rule PR6.3.b), and no outer one.

If the check fails, the token is dropped and the constructor allocates fresh in the class assigned to its result.

### 11.5 Drop-guided reuse (Rule MM11.5)

Reuse can keep memory alive longer than Perceus would without it (Lorenzen and Leijen 2022). The compiler uses their **drop-guided** placement: a reuse token is created only where the original `drop` would have been, and the extra retention per call is bounded by a constant. The naive "any earlier drop of a matching shape" placement is not conformant.

**Rule MM11.5.a (A reused cell ends after what holds it).** A cell read out of another value (`let f = v.a`) may be reused although `v` is used after the last use of `f`, once `v` has ended too:

- the end of a cell that a later constructor reuses waits until no value it was read out of is live, and where both end at one point, the holder ends first. Before that the holder's reference is still there, and a reuse without a test (§11.1) would give away memory in use;
- a constructor does not reuse a cell that one of its own fields holds: that value lives on in the result;
- a cell read twice (two `match`es of one value) has two names and is reused under at most one of them;
- a part that a call may return or store is a second reference to it for the caller, also where the callee reads it from a value of a type with parameters (`fn first(w: O of A, d: A) -> A`, `spec/compilation_model.md` Rule CM3.7);
- a part stored in a value while something else holds it is shared for whoever reads it from that value, also where the reader does not know the value's type (a layer that the step of an `unfold` is compiled to return; a field whose type depends on the variant), and where the value is used at a type with a wider effect row than the one it was built at;
- where a call reads the cell but its callee owns the parameter (Rule PR8.2), the caller keeps one reference more across the call, and the token comes from that reference's end. The same holds across a branch that reads the cell, where the only later use is an argument its callee ignores, which is not passed (demand `0`).
- the result of a call that may abort ends after the test for the abort, not before it: an aborted call returns a zero, which is no cell to reuse.

### 11.6 Cross-case reuse

A match case may reuse the matched value's memory iff its body constructs a value of a matching fingerprint, subject to §11.4. Otherwise the matched value is dropped at case entry. In both cases the fields the case reads are moved out of it (Rule PR6.1.a).

## 12. Drop specialization

### 12.1 Per-type drop functions (Rule PR7.1)

For each `data` type the compiler synthesizes `drop_T(x: T) -> ()`:

- Sum types: switch on the tag minus the type's base (Rule PR3.1), drop each field of the variant, then free.
- Product types: drop each field in declaration order, then free.
- Recursive types: drop the recursive fields with tail calls (§12.3).
- Phantom-only types: no-op.

Drop functions apply to `Heap` values. Fields that are not RC-tracked are skipped. A field of class `Region` releases its region reference.

### 12.2 Inline drops (Rule PR7.2)

When the type is fully known at a `drop` site, the drop sequence is inlined:

```fixed
// drop x where x: List of i64, x is List.Cons:
let h = x.head
let t = x.tail
drop_int(h)         // primitive drop — no-op for i64
drop_T_list(t)      // recursive call (tail call eligible)
free(x)
```

In a baseline version, and wherever else the type or class is not known, the drop goes through the value witness (§7.3).

### 12.3 Drop in bounded native stack (Rule PR7.3)

Dropping a value must run in bounded native stack, whatever the shape of the value. A deep structure must not exhaust the stack when its last reference dies.

A drop function that drops a recursive field last makes it a tail call:

```fixed
rec fn dropList(x: List of A) -> () =
    match x:
        List.Nil => free(x)
        List.Cons(h, t) =>
            let tLocal = x.tail   // hoist the tail before x is freed
            drop(h)
            free(x)
            dropList(tLocal)     // tail call; constant stack
```

The compiler must guarantee tail-call optimization for compiler-emitted drop functions.

**The runtime's generic drop.** A drop through a witness, or of a cell whose type the code does not know, is done by the runtime from the reference map (Rule PR3.1). It is two pieces: `fx_drop` is a short fast path that leaves a count holding the immortal sentinel alone (Rule PR3.1), and otherwise decrements the count and returns; a count that reaches zero calls one out-of-line `free_cell`, which drops the marked children, frees the cell and continues on the highest marked child instead of recursing. A list, whose tail is its highest reference slot, is therefore freed in a loop. The fast path is kept short so that it is inlined at every drop site; the first implementation lost 6–8% by placing the child walk in a helper that was not inlined (Rule PR3.1, "Measured cost").

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4, deliverable "Perceus inserter".

`free_cell` does not recurse: a marked child other than the highest whose count reaches zero waits on a work list linked through its count field, which nothing reads once the count is zero, so drop uses constant native stack for every shape.


**Rule PR7.3.a (Tail calls in the program's code).** A call of a function to itself in tail position is a jump: it takes no native frame, in every version of the function (baseline and clone) and in every build. This is a guarantee of the language, so a loop written as recursion under `Diverge` (`spec/type_system.md` Rule 7.4.h) runs in bounded native stack:

```fixed
rec fn serve(state: State) -> ! with Console + Diverge =
    let next = step(state)
    serve(next)
```

A call is in **tail position** when its result is the result of the function body with nothing left to do after it: it is the last expression of the body, or of a branch of an `if` or a `match` that is itself in tail position, and it is not inside a handler's body, whose handler must still be removed after it. Releases of owned values do not disturb the position: the compiler performs them before the call (§4). A call whose result is an argument of something else (`1 + f(n)`, `Cons(x, f(t))`) is not in tail position.

Any other tail call carries no guarantee: the compiler may turn it into a jump and need not. Where a tail call goes round a cycle of functions (`a` calls `b` in tail position, `b` calls `a`) and the compiler does not turn it into a jump, it gives `warning[W087]: tail call to <b> in the cycle <a>, <b> takes a stack frame`, at the call. (Owner's decision, fourth round of P6: self tail calls guaranteed, plus a warning; a guarantee for every tail call stays possible later and would break no program.) *Not built:* the compiler does not give `W087` (`spec/reports.md`).

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 44.

**Rule PR7.3.b (The end of an array in lanes).** When the last reference to an array dies whose elements hold references, and the program has started lanes, the runtime may release the elements in lanes (§17), under the test of cost that decides for any loop (`spec/quantities.md` Rule Q5.13). A program cannot tell. A lane takes a reference out of a dead cell only if the cell it names has count 1. Nothing else refers to that cell, so no other thread reads or writes its count, and the cell is now dead and the lane's. A lane frees a dead cell once it has no reference left. A cell with a higher count, and the reference to it, stay as they are; the dead cell that has the reference waits for the caller, which goes on as `free_cell` does once the lanes have ended. So the counts stay non-atomic (Rule MM17.2), and native stack stays constant. Inside a lane, while a failure is pending, on WebAssembly and on the GPU, one thread frees all, and so it does in a program built with `--no-parallel`, which has no lanes.

Proved for the model, in `formal/Fixed/Memory/Runtime/Ends.lean`: every step of any lane keeps the counts exact (`EndStep.ok`), only one slot refers to a cell that a lane takes (`once`), and whatever the lanes left, in whatever order they worked, the caller frees it and every count is right (`ends_ok`).

## 13. Borrowing (inferred)

### 13.1 Borrow analysis (Rule PR8.1)

A function parameter `p` is **borrowed** iff its demand is `read` (`spec/quantities.md` Rule Q4.1): the body never stores `p` in a constructed value, never returns `p` (or a value containing `p`), and never passes `p` to an `own` or `exclusive` parameter. A copy for a source its callers keep borrows it whatever its demand (Rule PR8.2.a). The analysis is a fixed point over the call graph, the same fixed point that infers every demand.

Lean's heuristic also applies: a parameter that is the subject of a reuse token is owned, because borrowing it would block the reuse.

### 13.2 Borrow ABI (Rule PR8.2)

A `read` parameter of a function called directly (not `main`, the code of a closure in a package, a table entry or a `fip fn`, whose one body owns its parameters and whose callers may not duplicate for it, Rule MM18.3) is borrowed where some caller keeps its argument live after the call, or where the argument is lent at the call: a part of a borrowed parameter, or, inside a branch, a variable live after the branch or a field the branch reads from one (Rule PR5.4.a: a guard's call on a field of the scrutinee its case reads again); and, where the function keeps no part of the parameter either, where the argument is a part of a value that outlasts it (Rule PR5.4.b); in a loop, only where each jump passes a borrowed value back: a value owned at the jump would be freed after the call, which would then be no jump. A loop is a function that calls itself in tail position, or several that lead back to one another by calls in tail position. For several, what a jump passes counts as borrowed if they can all borrow it together: a value that each of them only passes on is borrowed by all. Two kinds of functions borrow every parameter they only read, whatever their callers do: the loop that fills an array, and a function whose calls of itself are sides of a fork (`spec/quantities.md` Rule Q5.13.a), since a side that owned a part of the value would change counts that another side may share (Rule MM17.1). The caller then frees the value after the call: for a value in its frame that is a reset, and for one on the heap a second walk. The copy of such a function that a `fip fn` runs (Rule MM18.1.b) owns its parameters. A parameter whose text may grow in place (Rule PR8.2.b) is owned where some call gives it a text for the last time, but in those two kinds of functions.

- At the call site: no `dup`.
- In the callee: no `drop` at exit.
- The calling convention is the same for every class (Rule MM7.2).

**Rule PR8.2.a (A source its caller keeps).** A function that walks a value and builds its result in the cells it takes apart (`map`, the insertion into a tree) owns the value, because of the reuse (Rule PR8.1). Where the caller keeps the value, no cell can be reused: each one would be tested for nothing, released, and its children duplicated. Such a call goes to a copy of the function, `F#kept[<parameters>]`, that borrows the parameters named, whatever their demand:

- the copy walks the value with no `dup`, no `drop` and no reuse test, and builds each cell anew. A part of the value that it stores in its result, or gives to a function or a closure that owns it, is duplicated, one `dup` for each reference;
- the caller keeps the argument if it uses it after the call, if it is such a copy and borrows it, or if it read it out of a value for which one of these holds. An argument that is erased (demand `0`) is no use, and neither is the `Reuse` of a cell: a part moved out of a cell that is reused later is not kept;
- a call on the argument's last use goes to `F` itself, which reuses the cells in place;
- a parameter has such a copy only where it is walked by a recursion (a call on the last use of a part of the value leads back to the same parameter), or where it, or a part of it, is passed on, on its last use, to such a parameter. Elsewhere the copy would save a fixed number of tests a call. A parameter that `F` only reads (Rule PR8.2) has one only for the calls of another copy, and there whether a recursion walks it or not: the function that the copy of `map` calls with each element then counts nothing;
- a copy also borrows what `F` borrows by Rule PR8.2, which is decided from the calls of `F` and of its copies together;
- a copy does not change what other functions borrow: where it passes on a value it borrows to a function without a copy that owns it, it duplicates it, as `F` did;
- a call of a copy to itself in tail position stays in the copy, a jump (Rule PR7.3.a). A parameter that such a call gives an owned value is not borrowed;
- a copy borrows at most two parameters for these reasons, the first two of `F` that can have one, a walked one before one that is only read;
- lanes may change no count of a value they share (Rule MM17.1), so what shares one lends it wherever that spares every count, also where it saves no work. A parameter can be lent so if `F` stores and captures neither it nor a counted part of it, returns one only if it lends its result out of this parameter alone (Rule PR8.5), and gives them only to parameters that can be lent so and to functions of the runtime that borrow them (Rule PR8.2.b). The copy builds a new cell where `F` would reuse that of the parameter. This holds for a parameter that `F` only reads (Rule PR8.2) as well, unless `F` itself changes no count of it: unless every function that gets it or a part of it, from `F` on, only reads it, and no call that a loop of theirs makes in tail position gives an owned value for it. Such a parameter is lent by a lane of a `par` (`spec/quantities.md` Rule Q5.13.e.1), by a loop that fills an array or that may be cut into runs, by a function whose calls of itself are sides of a fork, and by every copy, since a lane may have called it. It is lent to such a loop, and to a function whose calls of itself are sides of a fork, by every caller, for each parameter that the function hands on to itself unchanged and returns no part of: it holds the value until it ends, so it could never reuse it. There is no limit on the number of these parameters;
- where a copy calls its function in tail position with a value of its own for a parameter it borrows (`again(moved(p, d), rest)`), the call goes to the version that owns that parameter: the first round borrows the shared value, the others own theirs;
- no function that a `fip fn` reaches has a copy or calls one, and no function that calls a `fip fn` has one: a value it moves into the `fip fn` would be a duplicate in the copy (Rule MM18.3). So where a `fip fn` reaches `F` itself, and not an exclusive clone of it, no caller of `F` has the copy.

Clones built for other reasons (`spec/compilation_model.md` §5) have copies as any function has. Which build modes make them: `spec/compilation_model.md` Rules CM5.5 and CM5.7. Not built: a copy for a value that is dead after the call but known to be shared; and the call of an ordinary function that borrows a value by Rule PR8.2 and passes on a part of it on the part's last use, which duplicates the part, as before.

**Rule PR8.2.b (Functions of the runtime).** Who frees an argument follows from what the callee does with it, for the functions of the runtime as for those of the program. A function of the runtime borrows each argument: it neither keeps nor drops it, and the caller drops it after its last use. It owns an argument only for one of two reasons:

- the result may be that argument, or holds it: `trim` where there is nothing to trim, `fromUtf8`, `clone`, the payload of an abort;
- the memory of the argument is reused: the `set` of an array, a reuse token.

`concat` borrows both texts. Where the first one ends right after it, held by the function that calls, the compiler gives it to the call instead (owner's request of 2026-12-28). If no one else holds that text then, a test of its count at run time, the second is added in its cell; else it is copied and dropped. A text too long for a free list gets a block of at most a quarter more than it needs each time it outgrows one. So a loop that adds to the end of one text, `dots(n - 1, s.concat("."))`, takes time linear in the length and not quadratic. A parameter that ends as the first text of a `concat`, in the function itself or in one that it hands the text to, is owned for that reason where some call gives it a text for the last time, though the function only reads it: `fn dotted(s: String) -> String = s.concat(".")` adds to the text of a caller that does not use it again. A text that is only borrowed is copied: in a lane, one made outside it, whose count a lane must not change. On a GPU the block of a long text doubles instead, because its arena takes no such block back before the program ends.

Where the second text is the prelude's `show` of a `u32`, made right before the `concat` and read by nothing else, the call takes the number and writes its digits there (`backend/Digits.scala`), so that text gets no cell. The first text is borrowed or taken over as above. A `show` that the program gives to `u32` (`spec/stdlib.md` §5) and a text that is read again are called and made as written.

`==` and the order of strings, `printLine`, `parse`, the size, the first byte and the rest of a `Bytes`, the comparison of decimals, and the reads of an array borrow. The compiler has one table of these signatures (`backend/RuntimeCalls.scala`); a function that is not in it owns all it is given. A closure and an entry of a capability table still own every argument, since the call does not show which function runs.

**Rule PR8.2.c (A value on a frame).** A parameter that a function only reads is borrowed, whatever its callers do with the argument afterwards, where every call surely gives it a cell of a frame or a static one. The frame frees such a value, so an owner would only test counts that say nothing. What is read out of a value on a frame is on one too (Rule MM4.2, "As built"), so a function that calls itself on parts of the parameter keeps the condition. An operation that may abort between those calls does not matter, and they run in order: to borrow is no leave to fork (`spec/quantities.md` Rule Q5.13). A function whose calls of itself are sides of a fork borrows what it only reads by Rule Q5.13, wherever the value lies; this rule is for the others, such as `v + f(r, f(l, n))`.

- This is a rule about cost, not about safety: to borrow what is only read is sound wherever it lies. A value on the heap stays with the function that reads it last, which frees each cell as it goes: borrowed, the value would live until the call ends and take a second walk to free.
- A cell in a destination may be on the heap, so it does not count as one on a frame. One call that may give a cell of the heap is enough for the function to own the parameter.
- Not in a function that code outside the program's direct calls may call (`main`, the code of a closure, a table entry, an exported function), nor in one that a `fip fn` reaches or that calls a `fip fn` (Rule MM18.3). Not where a jump of a loop would have to drop the argument after the call (Rule PR8.2).
- *Order.* Which cells are on a frame does not depend on what is borrowed, only on how values are used. So the compiler decides Rule PR8.2, places the cells (Rule MM7.1), adds the parameters of this rule, and then inserts the counts.

Proved for the model, in `formal/Fixed/Memory/Runtime/Borrow.lean`: the borrowing walk ends as the owning one does (`same_end`), touches no freed cell and leaves the same heap (`lent_safe`, `same_heap`), wherever the value lies, and on a frame the owning walk frees nothing (`frame_free`). In `Framed.lean`: given where each argument comes from, the parameters found are the most that every call surely gives a value on a frame or a static one (`framed_lands`, `framed_most`). In `Spare.lean`: a parameter that the inferred demands say is only read is never stored, returned or written in place (`hits_need`, `spare_reads`). That this holds of the copies the compiler makes of a function is checked on each test program (`CopyNeeds.scala`), not proved.

*Checked build.* With `FX_CHECK_FRAME`, a function stops where a parameter that every call surely gives a value on a frame or a static one gets a cell of the heap, or of a frame already reset (`fx_framed`). A slot is tested once its witness is known. The test is in the code of builds whose functions are not internal (`fixed ship --stats` and the tests), and does nothing without `FX_CHECK_FRAME`.

**Rule PR8.2.d (A value that a frame cell borrows).** A parameter that only the cells of Rule MM4.2, case 1, hold, or that gets such a cell, is borrowed where every call, a `handle`'s included, passes a value that outlives the call: one that the caller borrows or uses again on every path, a cell on a frame, or a static one. So the caller frees it no later than before. One call that gives its value away is enough for the function to own the parameter, and the cell then stays on the heap. The exceptions of Rule PR8.2.c hold here too. The compiler asks this last, after it has placed the other cells, and only in a program with a cell that could borrow.

### 13.3 Borrows and regions (Rule MM13.3)

A borrowed reference may cross region boundaries in any direction for the duration of the call, because the callee cannot store it. This is the mechanism that lets a `Frame` value read a `Heap` value without registering it on a drop list (Rule MM4.2(1)). As built, a cell of a frame may also hold a borrowed `Heap` reference after the call that borrowed it, for as long as Rule MM4.2 allows.

### 13.4 Borrow inference is an optimization

There is no surface syntax for `borrow` (OQ-PR1). When borrowing cannot be proven, the parameter is owned.

State of the implementation: `docs/plans/implementation-plan.md`, Phase status, row 4 (Code generation), and the Phase 4 deliverable "Perceus inserter".

### 13.5 Borrowed results (Rule PR8.5)

**A function lends its result** where every path that returns gives a part of what the function borrows, or a constant (owner's decisions of 2026-12-30). It returns the value and no reference to it. `ws.at(i)`, the name of a person and the last cell of a list are such results.

- **A part** is a borrowed parameter itself, a field or an element read out of a part, the lent result of a call that gets a part, or what a branch gives whose every path gives a part or a constant. A constant is a static value or an immediate; a path that aborts gives nothing. The compiler takes the greatest set of functions that agrees with itself, so a recursive function that returns the result of its own call may be in it. A function that gives only constants is not in it, for want of a parameter.
- **The caller** treats the result as a field read out of each argument that it may be a part of (Rule PR5.4.b). Where all of them outlast its last use, it counts nothing. Where it keeps the result (it stores it, returns it as its own, or gives it to a parameter that is owned), or one of them ends first, it makes a reference, one `dup`, before it gives up the argument.
- **The result of a branch** follows the same rule within a function: `if c: a.name else: b.name`, read while `a` and `b` are alive, counts nothing.
- **Several words** that travel together (`spec/compilation_model.md` Rule CM3.9) are lent as one. Each is a part, a constant or no reference. A caller that keeps the value makes a reference for each word that is one.
- **Which functions own their result:** those whose callers do not all know them, which are `main`, the code of a closure, a table entry, an exported function and one that a handler runs; a `fip fn` and what its region runs; and one that builds its result in its caller's area (Rule MM7.1). So does a function that returns a parameter it owns: whether a parameter is borrowed is decided first (Rule PR8.2), and to return it whole is no `read` demand.
- **Copies** (Rule PR8.2.a) borrow more parameters than the function they are made of, so a copy may lend its result where the function does not.

What is lent out of a value lives as long as that value, so a caller may hold a large value longer than it would have: until the last use of the part, and not until the call returns.

Proved for the model, in `formal/Fixed/Memory/Runtime/Results.lean`: the result is a part of an argument or a constant and is alive while they are (`run_fine`, `result_live`); a caller that only reads it needs no count (`read_same`), and one that keeps it makes the reference first (`take_ok`, `take_drop`); a lane may make such a call at any moment and the parent makes the reference at the join (`lane_same`, `join_take`). The code built is checked by `formal/Fixed/Counting`, on each test program.

A loop whose value so far is itself an element, such as the longest string of an array, borrows that value and lends its result. Lanes run it where `spec/quantities.md` Rule Q5.13.a, site 3, allows: each run lends the element it found, and the parent makes one reference if it keeps the last one. A step that keeps many elements stays in order (Rule MM17.3).

## 14. Effect-handler memory

### 14.1 Handler kinds (Rule MM14.1)

At each `handle` install site, the compiler classifies the handler from the shapes of its clauses:

| Kind | Clause shape | Treatment |
|---|---|---|
| tail-resumptive | every resuming clause is a verified direct tail resume (`spec/effects.md` Rule E3.5.c), or is abortive | none: runs in place on the current stacks, no continuation cell or snapshot (Rule PR9.3) |
| abortive | the operation returns `!`; the clause never resumes | reset to the handler's marks (§14.2) |
| capturing, local | some clause resumes non-tail or captures the continuation, and the continuation does not escape the `handle` expression | continuation cells captured by lazy yield-bubbling (§14.3); affine or multishot operation |
| capturing, escaping | some clause stores the continuation (for example, in a closure) in a value that outlives the `handle` expression | as above, plus promotion of reachable live values to `Heap` and lazy handler snapshots (§14.3) |

An escaping continuation is an error for an `affine` or unmarked operation unless the compiler establishes at most one invocation (Rule Q5.11.a, `E072`), and for a `linear` operation (`E083`, Rule E3.5.a). A `multishot` operation permits repeated and escaping captures (Rule Q5.11). The kind remains local to the install site; effect-polymorphic code that performs the operation does not need to know it.

### 14.2 Abortive operations (Rule MM14.2)

Installing a handler records a mark on every data stack in use. When an abortive clause completes, control returns to the handler, and every frame between the operation and the handler is left.

- Each frame left runs its epilogue on the way out: owned `Heap` and `Region` references are dropped and drop lists are walked. Frames check a hidden per-frame discriminant, as Goose does for `return … from` and as Koka does with yield bubbling. There is no separate unwinder.
- *No test where the abort is certain.* A branch of an `if` or a `match` whose last step is an abortive operation leaves its function directly, after its drops. Where every other branch but one does so, what follows the `if` or `match` runs in that one branch, and nothing tests for an abort after it: in `let a = if i < n: xs else: OutOfBounds.outOfBounds()`, the rest of the function follows `xs`. After a call that may abort the test stays.
- *The failure is one cell.* The operation makes it on the heap: the payload in one slot, a value of more words in a cell of its own, the effect's id, and a link to the failures suppressed on it (`spec/effects.md` Rule E3.3.a), the last first. The program holds one pending failure at most, a reference. A cleanup that runs while one is pending takes that reference and gives it back after; where the cleanup failed too, the later failure is linked to the first, which writes three links. The clause that catches the failure takes the payload and what is suppressed out of the cell and frees it before its body runs. An entry of `Fail.suppressed()` is such a cell, shared, so an entry that outlives its clause keeps those before it. A failure that owns nothing, one whose payload is no counted reference, as that of an operation without arguments, takes a static cell of its thread instead, if no other failure has it; before it is linked to another, it moves to the heap. So giving up allocates nothing in a search that does it often.
- Every data stack is reset to the handler's mark. Partial results built by the frames left are abandoned.
- The clause's value is built in the handler's destination.
- **Abort across a yield.** An abort in a resumed shot unwinds without building any continuation cell (`formal/Fixed/Continuation.lean`, `abort_interacts_cleanly`): it passes each frame's epilogue, leaves `prompt` frames of inner reinstalled handlers in place, and is caught by the nearest reinstalled or enclosing handler of its instance. The pending yield state is cleared on that path; a handler that ends the abort restores the handler chain exactly as the abort path requires.

### 14.3 Capturing handlers and continuation cells (Rule MM14.3)

Capturing a continuation uses **lazy yield-bubbling** into ordinary Perceus heap cells (or the local LIFO `fx_kframe` area for a local site, §5.3); no fiber stacks are switched or copied (`spec/effects.md` Rule E7.4).

- Each `handle` install with a capturing clause takes a unique nonzero prompt id from `fx_prompt_next`; the capturing clause closure captures that prompt id (evidence entries carry no prompt field). Nested handlers have distinct prompt ids.
- At a resumable operation whose clause is not a verified direct tail resume, the performer starts a yield with `fx_yield_start_op(prompt, op, arg)` for a 0/1-argument scalar operation (direct scalar dispatch, no heap allocation and no runner closure) or `fx_yield_start(prompt, runner)` for a general payload. Each intervening frame, as it unwinds, builds its part of the continuation: it takes the chain with `fx_yield_take`, allocates a standard `fx_header` cell with reference count 1 and a `refs` bitmask covering the live references of the yield point (slot 0 is the inner continuation cell or a word placeholder when the chain ends), moves those owned references into the cell, and installs it as the new head with `fx_yield_put`. An inner handler of another prompt wraps a `prompt` frame instead of catching. The matching handler clears the yield with `fx_yield_catch(prompt)` and takes its clause with `fx_yield_clause` (or `fx_yield_op`/`fx_yield_arg` for a direct scalar operation); `resume` dispatches through the per-site monomorphic `fx.resume.<site>` (whole-program) or a link-tagged closure (`ClosureLink`, package mode), not a closure allocated per capture, and reinstalls the chain to run another shot.
- **Merged frames.** In whole-program code, the code that follows a yielding call or branch, its rest, moves to where the callee returns, so that one cell holds what each level would save by itself (`backend/YieldRests.scala`). A callee that is not recursive is inlined; one that is a loop is copied, with the rest at its exits and the variables the rest reads as further parameters; the rest of a branch goes into its cases. The order of evaluation does not change. One function grows by at most 256 `let`s. What stays apart: a callee or a rest of more than 48 `let`s, a `fip fn`, code that installs a handler, values with an ownership obligation, generic code that is not specialised, and a loop whose rest leads back to its caller, which keeps the stack of nested loops constant. So a choice in the step of a `fold`, in a function that goes on after it, saves one cell and not three.
- **No frames.** Where merging leaves nothing between an operation and its handler that the compiler does not see, and the clauses only call `resume`, what follows the operation is a function and `resume` a call of it, so no cell is made (`spec/compilation_model.md` Rule CM5.5). The values that it reads are its parameters, counted as those of any call: one that several shots read is shared by them, and the last use may take it. The depth of the native stack is that of the `resume`s that have not returned, as with cells.
- **Prompt-indexed nested handlers.** Because the chain records the prompt of every crossed handler, resuming reinstalls an inner handler under its own prompt and reaches the same matching prompt for an outer operation; a matching prompt never catches an inner handler's yield.
- **Lazy handler snapshots.** The current handler chain at a yield point is preserved for Rule E7.8 with `fx_ev_snapshot`, an O(1) `fx_dup` of the head of the persistent 6-slot `fx_header` evidence list, called only when a yield actually reaches a frame whose call installed evidence entries, and restored with `fx_ev_restore`, which reinstalls the exact head (including narrowed links) via `fx_ev_enter`. Nothing is copied or reallocated. Unused evidence plumbing of a whole program is stripped (`stripUnusedEvidence`).
- **Levels of a border.** A handler whose clause may resume under other handlers is a border (`spec/effects.md` Rule E7.8, item 5). Each entry of it, the first one and each `resume`, allocates one *level*: an ordinary counted `fx_header` cell that owns the register outside, the handlers of the row variable there, the clauses passed by name and the level below. `fx_ev_back` releases it. A snapshot inside refers to the level by the prompt of the border and holds no reference to it, so a continuation keeps no handler alive that is outside of its `handle`, and the chain has no cycle. The cell of the clauses passed by name is owned by the level, so it is not placed in a `Frame` area of the function that enters. A call that does not yield allocates no snapshot and has no yield check: **zero overhead in non-yielding functions**.
- **Target portability.** The yield state (`fx_prompt_next`, `fx_yield_start_op`, `fx_yield_start`, `fx_yield_take`, `fx_yield_put`, `fx_yield_catch`, `fx_yield_clause`, `fx_yield_op`, `fx_yield_arg`), the prompt sequence, handler snapshots and the `fx_kframe` area (`fx_kframe_mark`, `fx_kframe_alloc`, `fx_kframe_reset`) are thread-local or work-item-local and use only ordinary heap cells and pointer slots. The same model runs on Native, WASI and AMD GPU targets (`fixed_rt.c` and `fixed_rt_gpu.cpp`); no stack segment is frozen, moved or switched.
- **Local LIFO `fx_kframe` area.** When the handler is `HandlerKind.CapturingLocal`, the program is whole-program, `escaping(subject) ⊆ {S}`, every frame of the site belongs to it, and its live values are scalars only (no counted heap references), `Yields` tags continuation frames into the thread-local LIFO `fx_kframe` bump area. `EmitLLVM` marks the area on entry and resets it before every return, covering escaping abort paths, and `lane_try` resets it on lane abort. `fx_kframe` frames are uncounted and a reset owes no drop (Rule MM4.2); `local_kframe_reset_ok` proves reset safety and `kframe_heap_ref_requires_heap` shows a counted heap reference in a frame requires `Heap`.
- **Local capture.** An `affine` continuation that does not escape and lies inside every outer `Frame` scope may keep borrowing outer `Frame` values during its shots. If a value live across a yield is in a `Frame` scope that can end before the continuation's last shot, it is promoted to `Heap` (Rule MM5.2(a), barrier 2 of Rule PR9.4).
- **Escaping capture.** A `Frame` value reachable from an escaping continuation becomes long-lived by Rule MM5.2(a). A `multishot` continuation may escape; that of an `affine` operation is refused unless at most one invocation is established (`E072`, Rule Q5.11.a) and that of a `linear` operation is refused (`E083`). An escaping continuation that captures a borrowed resource is `E085` (Rule Q7.6).
- The subject's result and values flowing to the handler's result are built in the handler's destination or evacuated there when the handler returns.

Only expressions whose enclosing function has an instantiated row with a resuming operation that can yield receive yield checks; pure, abortive-only and verified tail-resumptive paths carry none. Example: the scheduler in `examples/08_effects_handlers.fixed` stores `() -> resume(())` in a `Step` queue that outlives the fold step. For an `affine` or unmarked operation Rule Q5.11.a rejects it (`E072`); `multishot effect Async` allows that handler, and its continuation lives in counted cells on the heap.

### 14.4 Continuation memory (Rule PR9.1)

A continuation chain consists of standard Perceus `fx_header` cells with `refs` bitmasks (`spec/effects.md` Rule E7.4), except continuation frames placed in the local LIFO `fx_kframe` area (§14.3), which are uncounted bump cells reset by mark. Exact counts, no dangling reference, no cycle and no unwritten field are preserved (`formal/Fixed/Memory/Runtime/Continuation.lean`, the `Ok` invariant):

- **Capture.** `capture_ok`: allocating a continuation cell moves the inner cell and all live references of the yield point into a fresh counted cell (count 1, `refs` mask). No reference is duplicated or leaked.
- **Preparing another shot.** `dup_shot_ok`: an additional shot does one O(1) `fx_dup` of the head cell only; every other cell is untouched. A shared continuation has count greater than 1.
- **Resuming a unique final shot.** `resume_unique_ok`: when the head cell has `rc == 1`, `fx_drop_moved` with the mask that selects every reference slot takes the cell apart zero-copy: moved children (including the inner cell) become owned by the resumer, and the head cell is freed (or reused). No `dup` occurs. When the chain finishes, no counted cell leaks.
- **Resuming a shared shot.** `resume_shared_ok`: when the head cell has `rc > 1`, `fx_drop_moved` lazily `fx_dup`s each moved child (including the inner cell), decrements the head count by one, and leaves the cell live for the remaining shots. The remaining chain is unchanged, so the next shot may copy the same way and the final shot takes the unique path.
- **Dropping an unresumed continuation.** `drop_unresumed_ok`: `fx_drop` frees the head cell, releases unshared continuation frames recursively, decrements a shared outer cell, and leaves no counted cell once the program owns nothing.
- **Local LIFO kframe frames.** `local_kframe_reset_ok`: two-shot LIFO execution keeps a `fx_kframe` continuation valid across deeper scope resets and frees it at the outer reset with no counted leak. `kframe_heap_ref_requires_heap`: a frame cell holding a counted heap reference makes a scope reset invalid and loses validity, while counted `Heap` promotion preserves `Ok` and legal reset.

For a single-shot (`affine`) continuation the head count stays 1, so the final path is the only one taken. For `multishot` the chain is immutable across shots (`spec/effects.md` Rule E7.4; `formal/Fixed/Continuation.lean`, `multishot_equiv`).

### 14.5 Linear effect handlers (Rule PR9.2)

For a declared or inferred linear operation, or any operation whose clause is a verified direct tail resume (`spec/effects.md` Rule E3.5), the clause computes the operation result and returns it directly to the call site. Do not allocate, save, restore or reference-count a continuation cell, take a handler snapshot, switch stacks or dispatch through general resumption machinery for this operation. A call through unknown linear evidence may use an ordinary indirect call. Other operations in the same handler retain their own requirements. Preserve evidence lifetimes and run the normal return clause only when the subject completes.

**Exclusive captures across linear clause bodies (Rule PR9.2.a).** Apply Rule Q7.4. A clause can run repeatedly, so its captures require the ordinary ownership analysis. A direct return eliminates continuation traffic only. It does not eliminate ownership costs of arguments, results or captured data.

### 14.6 Tail-resume (Rule PR9.3)

When a clause's `resume(expr)` is a verified direct tail resume (`spec/effects.md` §7.5), for any resumption contract, no continuation cell is allocated, no handler snapshot is taken, the stacks are preserved, the clause runs in place of the operation call, and there is no RC traffic on a continuation. This is the common case for I/O handlers and for the locally inferred direct tail resumes of affine or multishot operations.

### 14.7 Memory barriers at multi-shot yield points (Rule PR9.4)

A computation that yields may replay a frame's code any number of times from the same continuation cells. The following static barriers keep Perceus ownership sound at those points; each is required only where a frame lies on a path whose instantiated row can yield, so non-yielding fast paths keep their existing optimization:

1. **Exclusivity across a yield.** A variable live across a yield loses static exclusivity in resumed frames: a resumed frame runs again from the same cell, so its value may have another live reference (`rc > 1`). Such variables are downgraded to guarded reuse (`fx_reuse`, which tests `rc == 1`) rather than unconditional `fx_reuse_excl`. Non-yielding fast paths and code strictly between yields keep `fx_reuse_excl`. Backed by `excl_reuse_unsound` (a live-across-yield variable with `rc == 2` rejects exclusive reuse) and `guarded_reuse_ok` (guarded `fx_reuse` copies on shot 1, then reuses in place on the unique shot 2, with `Ok` preserved).
2. **Allocation class across a yield.** An allocation that is live across a yield is promoted to `Heap`; temporaries strictly before or after a yield remain on `Own`/`#bare` stacks. A `Frame` cell live across a yield can outlive a reset of its scope and dangle (`frame_across_yield_unsound`); promoting it to a counted `Heap` cell makes the scope reset legal and keeps `Ok`, with the cell alive in the continuation chain. No stack evacuation is needed. A continuation frame that holds a counted heap reference must stay a counted `Heap` cell and cannot be placed in `fx_kframe` (`kframe_heap_ref_requires_heap`).
3. **Top-down builder loops.** The `Rhs.Hole`/`Rhs.Fill` top-down loop construction is disabled for callbacks whose row can yield (falling back to bottom-up recursive construction). A suspended callback cannot keep an open hole in a frame that unwinds and replays; bottom-up construction leaves no hole live across a yield.
4. **`fip` functions.** A `fip fn` forbids yielding (`E110`): its contract forbids heap allocation and reference-count operations, while a yield can allocate continuation cells and a snapshot and can replay the frame. A call whose instantiated row can yield inside a `fip` body is refused as violating the `fip` contract.
5. **Lanes and local capturing handlers.** A lane's current handlers, yield state and `fx_kframe` area are thread-local (`LANE`), and `lane_try` resets them on lane abort. A lane may install and handle its own local capturing or multi-shot handlers inside `tabulate` and `par`, so those handled effects are not in the lane row and enter the barriers above; only an unhandled resuming effect escaping a lane is `E113` (Rule Q5.13.a.1). Lane counts remain non-atomic (Rule MM17.2, `formal/Fixed/Memory/Runtime/Lanes.lean`).

The barriers are conservative per function and instantiated row: the compiler need not degrade a function that cannot yield. Continuation-cell safety itself is proved by `capture_ok`, `dup_shot_ok`, `resume_unique_ok`, `resume_shared_ok` and `drop_unresumed_ok`; the two counterexamples (`excl_reuse_unsound`, `frame_across_yield_unsound`) show why barriers 1 and 2 are necessary.

## 15. Mutually recursive data

Mutually recursive data types form an SCC (`spec/type_system.md` §7.5). SCC membership no longer forces heap allocation: each value of an SCC type gets its class by §5 like any other value. When values of an SCC are `Heap`:

### 15.1 Shared header layout (Rule PR10.1)

All members of an SCC share one header layout; their tags, unique in the link unit (Rule PR3.1), already distinguish every variant of every member. Drop functions for SCC members may share fingerprints, which enables reuse across members.

```fixed
data Tree:
    Branch(node: Node)
    Leaf

data Node:
    N(tree: Tree, value: i64)

// Dropping a Tree.Branch and constructing a Node.N of the same fingerprint
// may reuse the Branch's memory.
```

### 15.2 SCC drop ordering (Rule PR10.2)

Drop functions for SCC members are emitted as a mutually recursive group with tail calls across the group (Rule PR7.3), so drop runs in bounded stack.

## 16. Packed aggregates

The compiler never changes the layout of a declared data type, except for private values (`spec/compilation_model.md` Rule CM3.4): each type has one cell layout (Rule PR3.1), and narrow fields inside a cell are not packed. Density comes from selection instead. A packed or dense representation is a satisfier of a capability (a packed array, a packed tree), and the selector picks it at application link when usage favours it (`spec/compilation_model.md` Rule CM8.4). The compiler does not repack the cells of another type.

### 16.1 Blobs (Rule MM16.1)

When the selected satisfier has a packed layout (nested data inline, variable-size variants, narrow relative-offset links), the whole packed value is one **blob**:

- A `Frame` or stack `Dest` blob has one descriptor (Rule PR3.1) and no count.
- A `Heap` blob has one header (count and descriptor) for the whole blob. A `Region` blob uses its region's count.
- References to interior subtrees are borrows bounded by the blob owner's lifetime. They never carry their own count.

Relative-offset links make a blob position-independent: it can be relocated (§6.3), evacuated or copied to another memory pool as plain bytes.

*Not built:* no type has a packed layout with links, so there are no blobs, and nothing to copy out of one (§16.2).

### 16.2 Copy-out (Rule MM16.2)

A subtree that must outlive the blob's owner is **copied out** (evacuated) into the class its use requires. It is never kept as an interior pointer. This prevents a small subtree from keeping a large blob alive.

Representation scoring must account for this. `spec/type_system.md` §6.5.4 "access fit" charges packed candidates for the expected volume of escaping subtree extraction, so the selector does not pick a packed layout for a workload that would copy out constantly.

### 16.3 Flat containers and the rest form (Rule MM16.3)

A value travels in a 64-bit slot (`spec/compilation_model.md` Rule CM3.3). How it is stored inside a **flat container** (an array or any satisfier that lays its elements out contiguously) is its **rest form** (Rule CM3.6): each element takes the `width` of its value witness (Rule MM7.3), 1, 2, 4 or 8 bytes. An immediate is stored at its width; a cell is stored as an 8-byte reference.

- In baseline code the stride comes from the witness; in a clone it is a constant.
- Widening on load and narrowing on store are those of Rule CM3.3.
- An element of several words (`spec/compilation_model.md` Rule CM3.9) takes them all, 8 bytes each.
- A container without references has nothing to drop in it, whatever the element type.
- A container whose elements hold references has a tag of its own, and in the place of the reference map of Rule PR3.1, which covers 32 slots, the number of bytes of one element and the map of its words. Every element has the same map, so `drop` finds each reference without the type (`formal/Fixed/Memory/Runtime/Arrays.lean`, `array_bit`).
- Such a container is cleared when it is made, so an abort may drop it before it is full; `drop` passes over an empty word. A write to a container held alone takes the new value over and drops the old one, after the store. A copy of a shared container `dup`s every reference in it.

The reason: an array of `u8` or of a two-byte enumeration should take one or two bytes per element, and generic code that only moves elements can still do so from the witness alone.

### 16.4 The GPU target (Rule MM16.4)

`fixed ship --target=amdgcn` builds the program and a device runtime (`runtime/fixed_rt_gpu.cpp`) for an AMD GPU and runs them as **one work item**:

- **The language subset is the whole language, but for `FileSystem`** *(author's choice)*. The device runtime defines every other function and global the host runtime (`runtime/fixed_rt.c`) exports to emitted code, with the same contract: allocation, counts, reuse (guarded and by witness), holes, `clone`, frames, witnesses and the accessors of Rules CM3.5 to CM3.7, capability tables built at run time, aborts, the arithmetic panics with their position, and strings. The text of numbers is Fixed code of the prelude, the same on every target (`spec/stdlib.md` §4.10). A program that names a runtime function the device runtime does not define is refused with `B004`. Today these are the two of `std.io.FileSystem`, `readFile` and `writeFile`, as the device has no file system; a test fails when the host runtime exports another function the device runtime lacks. What both runtimes do alike is one source that they include, `runtime/fixed_rt_shared.h`: counts and reuse, value witnesses with the sizes of types (`spec/compilation_model.md` Rule CM3.9), capability tables, failures with the evidence of the handlers, strings and arrays. A build writes it beside the runtime it compiles.
- **Refused builds:** `--stats` and the checked build of the tests (`FX_CHECK_*`): the device runtime keeps no counters and makes no checks. Both are refused with `B004` *(author's choice)*.
- The heap is a 64 MiB arena in device memory. A block of a listed size returns to its free list; a larger block (a long string), a chunk of the data stack the program has left and a table built at run time are never returned. Running out stops the program with status 102, as on the host. There is no system allocator and no address-space reservation, as §6 requires.
- The data stack uses the same chunks as §6, drawn from the arena; a reset rewinds it as on the host, and a chunk kept above the top is used again.
- The native stack of the program is 64 KiB: a non-tail recursion the program writes is bounded by it (a few thousand frames), where the host has 16 MiB (Rule MM6.5). A program function that is still a call after inlining checks the stack at its entry, and a recursion that outgrows it stops the program with `fixed: stack overflow` and status 102. The work item has 8 KiB more, for the frame that crosses the limit and the runtime functions it calls. The build optimises the program and the runtime as one module, so a self tail call runs as a loop, as on the host. The library's builders and folds run as loops (Rule PR7.3) and are not bounded by it.
- Reference counts are non-atomic: one lane runs, so §17.2's rule holds trivially.
- `Console.printLine` and `Console.writeByte` append to a device buffer of 64 MiB that the host writes to standard output after the kernel; `Console.readLine` reads a buffer the host filled from standard input. Writes keep the program's order. A program that prints more stops with status 102.
- **A stop on the device** (an arithmetic panic, an abort that reaches the end of `main`, an internal error, out of memory, a stack overflow) writes its message and status to a buffer the host passed, and ends the wave. The host then writes the output printed so far, then `fixed: <message>` on the standard error, and exits with the status: `fixed: panic: arithmetic overflow at <file>:<line>:<column>` and status 101, as the host runtime does.
- Parallel lanes (§17) are emitted for the CPU only; the GPU target runs the sequential program.

*Note (not a rule):* the device tests of this runtime (`GpuSuite`, enabled by `FIXED_GPU_TESTS=1`) last passed on 2027-01-01 on a `gfx1151`; they are listed in `docs/plans/phase-4.0-backend-slice.md` §4.8. A kernel that does not end cannot be stopped from the host and may hold the GPU until it is reset, so a program is run on the device only after its host build has ended on the same input.

## 17. Structured parallelism

Fork sites and the quantity rule for lanes are `spec/quantities.md` Rule Q5.13. This section fixes the memory side only. Built so far, on the CPU: the `tabulate` of the built-in array, the calls a function makes of itself that do not need each other's results, and the lanes of a `par`.

### 17.1 Lanes (Rule MM17.1)

**A lane changes only the counts of cells it made** (owner's decision of 2026-12-25). Everything that exists at the fork is lent to it. Each lane of a fork-join composition runs on its own scratch and growable stacks (§6.2), with small first chunks.

- **Inputs** are borrowed for the duration of the fork, also those the parent owns alone: a node held once may hold one child twice (`spec/quantities.md` Rule Q5.13.b, item 4). Values are immutable, so lanes perform no RC operation on them; the parent drops them after the join, also where a `par` is their last use. A static or `Frame` value has no count, so a lane may point to one.
- **A lane may return a lent value, or a part of one**, where its function lends its result (Rule PR8.5): it changes no count, and the parent makes a reference at the join if it keeps the value. Such a result is not the lane's, so nothing frees it where another side fails.
- **Where a lane would need such an operation** (it stores a lent `Heap` value in what it builds, returns one on one path and a new value on another, or takes one apart to reuse it), and Rule MM17.1.a does not apply, the site does not fork, and the memory report names the value; for a lane of a `par` it is an error, `E113` (`spec/quantities.md` Rule Q5.13.e.1). In baseline code the value's witness decides at run time: a value of a parameter's type has no count where the witness is an immediate's (Rule CM4.1), and the site forks (`spec/quantities.md` Rule Q5.13.b, item 6). The witness of the results says whether the parent has any to free after a failure.
- **Outputs** are built into disjoint destinations supplied by the parent, in the parent's regions. The elements of a `tabulate` go into slots of the parent's array, each written by one lane. While lanes fill it, the array has the count of a static value, so that writing an element neither tests nor changes the count; the parent restores the count at the join. A lane's result is transferred to the parent at join, never shared during the fork. A side of a call returns its result to the parent through a slot. Cells of a result that goes to an area (Rule MM7.1) cannot be bumped there by two lanes, which would both move its top: a side that another thread runs gets a new, empty area as its destination, and a side that the parent runs the area itself. At the join the parent puts the chunks of the new area above those of its own. No cell moves, a mark taken before the fork still finds its chunk, and the reset that ends the result's scope frees the lanes' cells with the others. Chunks that the parent's area kept above its top are freed then: kept as well, they would add up where a program forks in a loop. The sides need not all build for one area: an argument of a `par` that is in the caller's result goes to another than one the parent only reads, and each new area is linked into its own. Proved for the model: `join_reset`, `link_reset` and `link_chunks` in `formal/Fixed/Memory/Runtime/Splice.lean`. Where a side fails, the parent frees the results of the sides that had ended, those after it included, so that it holds what the sequential code would hold.
- **Lane temporaries** are `Frame` values of the lane, or cells it drops itself, and are freed when the lane ends. A lane that stops early (an abort, `spec/quantities.md` Rule Q5.13.c) drops what it owns, as the way out of any abort does.

**Rule MM17.1.a (references the parent gives).** A lane of a `par` may put a lent value into its result. The parent makes the references that the lane needs before the fork, and the lane only moves them. So `par (List.Cons(1, xs), List.Cons(2, xs))` changes the count of `xs` twice, both times in the parent.

- **Where it applies.** The code of the lane itself uses the value whole: it returns it, stores it in a value it builds, captures it, or passes it to a function that owns the parameter and does one of these with it. It does so the same number of times on every path that returns. What then holds the reference (the new cell, or the result of the call) is in the result of the lane, and the lane changes no count of it, tests none and does not drop it.
- **Where it does not.** A lane that keeps a part of a lent value (`p.name`, the tail of a list) in what it builds, a function called in the lane that copies or drops what it is given, a value that is kept on one path only, and a forked loop, `fold` or call of the function itself. A `let` before the `par` gives a part a name, and the lane may then keep it.
- **Aborts.** A lane that aborts has kept nothing: a path on which it would hold a reference at an abort drops it there, and is refused. So where a lane has no result, the parent drops what it gave that lane, after the join. A lane that has a result has its references in it, and they are freed with it.
- **A value of a parameter's type** in baseline code is counted or not as its witness says, in the parent as anywhere else.
- **On one thread** the parent gives nothing, and the lanes run the code that makes its own references.

Proved for the model, in `formal/Fixed/Memory/Runtime/Gifts.lean`: the parent can give any number of references (`give_ok`), no other lane can tell what a cell holds that a reference was moved into (`Fork.Ok.unseen`), the counts are exact at the join, where they are those from before (`Fork.keep_ok`), and the parent can take back what a lane did not use (`Fork.take_back`). That the compiler refuses every other lane is tested, not proved.

Lanes never observe each other's allocations. Fixed has no mutation, so it is disentangled in the MPL sense by construction.

### 17.2 Non-atomic reference counts (Rule MM17.2)

Under §17.1, each count has one writer: during the fork the lane that made the cell, and before and after it the parent. Reference counts are therefore **non-atomic** in all code produced by structured parallelism. The allocator needs the same care: each lane has its own free lists (Rule PR7.3's work list too), and a block goes to the lists of the thread that frees it, from where other threads get it by Rule MM17.2.a. As built, every thread has its own free lists and heap chunk, work list, both scratch stacks, and state of an abort under way. A lane that stops on a panic leaves without freeing what it holds: the parent meets the same panic, which ends the program. This resolves OQ-PR2 for every program Fixed can currently express. The header bit that v0.1 reserved for an atomic mode is not needed. Proved for the model of the runtime heap (`formal/Fixed/Memory/Runtime/Lanes.lean`): lanes whose calls interleave in any order keep every count exact, and a lane's call does the same whatever the other lanes' cells hold.

**Rule MM17.2.a (Freed memory is for all threads).** The memory a program takes from the system depends on what it has alive, not on which thread frees what. Lanes make values that their caller frees, so memory kept by the thread that freed it would be lost to the next lanes. As built: small blocks come from chunks of 256 KiB, each aligned to its size and used by one thread at a time. Once a program has started lanes, a thread that has 256 free blocks of a size on its list, or more, gives 256 back to the chunks they are from, at every 256th free of that size. A chunk that has all its blocks back is whole, and any thread may use it again, for blocks of any size. A thread whose chunk is full takes a whole one, else the blocks of its size that some chunk has, else memory from the system. The chunks are under one lock, which a thread takes at most once for 256 frees or for a full chunk. A program without lanes takes none, and its blocks stay on its lists. The model does not have this: there a new cell has a new name, whatever memory it gets.

### 17.3 Deferred dups (Rule MM17.3)

A lane output may need to point into a shared `Heap` input whose owner does not provably outlive the output, where the parent cannot make the reference before the fork (Rule MM17.1.a): a part of the input in a value the lane builds, or a number of references that only the lane knows. Incrementing the input's count from several lanes would race. Instead, each lane counts such increments locally, and the parent adds them to the objects' counts at join. This rule is a hypothesis to validate (§21), and no part of the first version, which does not fork there. Its hard part is the drop: a lane that drops a cell of its own, which points to a lent one, must log that decrement too, so the runtime's drop has to tell a lent cell from its own (`docs/plans/parallel-lanes.md`, "To explore").

### 17.4 Unstructured concurrency

If unstructured concurrency is ever added, values that cross between threads need atomic counts or Lean-style marking, where every object reachable from a value is tagged multi-threaded before the value is sent. That is out of scope here.

## 18. The `fip` contract

### 18.1 `fip fn` (Rule MM18.1)

A function declared `fip fn` is rejected unless inference shows that the function and everything it calls, on every path that returns:

1. perform no `Heap` or `Region` allocation. A flat value (`spec/compilation_model.md` Rule CM3.9) is no cell, so to build one allocates nothing, and what follows here, with its `P`, is about data that is a cell. A cell built unconditionally in the memory of a consumed, exclusively owned one (§11) allocates nothing, whatever the value then does (a tail call may carry it). The check reads the placed code (§5.3): a `Frame` cell that frame placement leaves on the heap (one a callee reuses, say) is a fresh `Heap` cell. A `Dest(result)` cell is written into its caller's destination only if the cell itself is returned or stored in what is returned; one of which only a field, or nothing, leaves is a fresh cell (`P.P(a, b).a` builds one per call). So is a cell filled into a hole of a caller's cell (`Dest(p)`): in what a `fip fn` reaches it is on the heap (Rule MM7.1, "As built"). The `fip fn`'s own destination cell is its caller's (`fip fn mk2(x: u64) -> P = P.P(x, x)` passes); a call, inside the `fip fn` or what it reaches, of a function that hands back such a cell allocates it on the heap unless the call gives the caller's own scratch stack as its destination (Rule MM7.1), which it does where the caller keeps the result there (`sumP(mk2(x))` passes; `swap(mk2(x))`, a callee that reuses the cell, and returning `mk2(x)` do not; nor does a function that takes no destination, such as one with six parameters). The message names the constructor, the function that builds it and the call: `` `g` calls `mk`, which builds the constructor `P.P` on the heap for it``. A value the runtime builds (the string of `show`, `concat`, `trim` or `readLine`) is a fresh `Heap` cell too, also where the `fip fn` returns it, since the runtime never writes one into a caller's frame or a consumed cell: `` `g` builds a string with `show` ``. A `fip fn` may pass a string on, store it, or move it into a cell; it may also compare it (`==` and the order of strings), print it, parse it or concatenate it, since those operations of the runtime only borrow it (Rule PR8.2.b), but where that is its last use, the function drops it after the call, a count operation (item 2): `` `g` drops a string with `show` after `==` on strings, its last use``. A string literal, static, takes none: `(if c: "a" else: "b") == "a"` passes. A runtime function the compiler has not classified counts as both where its call can (it returns or receives a counted value). A tested reuse (`reuse_test`) is not exempt: it allocates where its cell is shared, and it is itself an RC operation (item 2);
2. perform no RC operation (`dup`, `drop`, `reuse_test`, region count update), at any type. Each reference among the words of a flat value counts for itself, and a message names it by its field (``the field `l` of `b` ``). A `dup` or `drop` of a counted value (a reference, or a value of parameter type through its witness, `spec/compilation_model.md` Rule CM4.7) counts as one. The end of a cell a `match` took apart, its free or its reuse, counts as one for each counted field of the variant taken that it releases rather than moves (Rule PR6.1.a): a `head` that returns the first field of a list cell and lets the cell go drops the tail. A static value takes none (Rule PR3.2.a);
3. insert no evacuation;
4. register nothing on a drop list;
5. use **bounded** data-stack space: the number of bytes bumped per call has a static upper bound. Bumps inside a `fold` / `unfold` step count once, because they reset per step (Rule MM5.1).

Allowed: the free of the one cell a `match` took apart when it moves every counted field of the variant taken, or that variant has none (bounded work, no count changed); a branch may so return one field of a cell whose other fields are not counted. Not allowed: the drop of a value that was not taken apart (an argument the body does not use, directly or through what it calls, which its caller drops; a `fip fn` owns its arguments, whatever its callers keep, in the code built as in the code judged (a caller that would have to duplicate a value to hand it over is refused at the call, Rule MM18.3), and is checked on the default mode's analysis with its frames placed, whatever the build's flags say (`--no-specialise`, `--budget`, `--no-ownership-clones`, `--no-fusion`, `--no-scalar`, `--no-step-copies`, `--max-step-inline-size`, `--no-frames`, `--no-flat-values`), for both halves of the check, with the clones its reach requests built whatever the budget (`spec/compilation_model.md` Rule CM5.5): the contract is the source's; the binary of such a build may count what the default build does not, and the build fails if the default analysis does), a value used twice, and a counted field a pattern ignores with `_`. A guard adds nothing (Rule PR5.4.a): one whose call consumes a field duplicates it, which is refused. Only what the source does counts: a nested variant pattern (`Bx.Bx(Inner.A(x), l) => L.C(x, l)`) takes each cell apart once and binds a field where its test succeeds, so it reads no tag through a counted reference and moves what it uses; a `match` whose tree would have more leaves than the lowering's budget (64) is counted as lowered row by row, each case's nested variants tested before it is bound, and may be refused where its tree would pass; a path no case covers, like the fall-through after the last case of an exhaustive `match` (a guarded case not counting), holds no code: lowering marks it unreachable, reference counting places nothing there, and a test build's runtime stops with an internal error if one is ever entered. The contract is about the function's own operations given uniquely held arguments: where an argument is shared at run time, the end of a cell the function took apart duplicates the fields it moves and releases the cell instead of freeing it (Rule PR6.1.a), and that work is the sharing of the caller; a caller that holds a shared value it can see is refused at the call (Rule MM18.3). Not counted either: in a `handle` inside the function, the result of a subject that aborted, which is the zero an aborted call returns, so neither a clause that caught the abort nor the way out of one it did not catch drops it (the code built drops nothing there); a clause's own values count as anywhere (`Fail.fail(p) => L.E` drops `p`). Not counted: what a path that aborts to a handler (an abortive operation, or a failed arithmetic check under a `handle` of `Overflow` or `DivideByZero`) releases on its way out, as a failed check without a handler, which ends the program, releases nothing, and the cell of the failure (Rule MM14.2), which the path makes and the clause that catches it frees; so no `handle` anywhere in the program changes the verdict. Also allowed: writing into destinations supplied by the caller, `Frame` temporaries within the bound, and unconditional reuse of exclusively owned cells. Native stack use is bounded by the fold structure (a `fold` over a tree uses depth proportional to the tree's depth).

What the check finds in the prelude's code is one error, at the call that the program makes of it: `` `g` calls the prelude's `show`, which allocates or counts references ``. Code that the program passes to the prelude is the program's.

**Which functions are checked (Rule MM18.1.a).** Every `fip fn` of the program is checked, whether `main` reaches it or not, by the same check and with the same messages: one `main` does not reach is lowered as an extra root of the default mode's analysis that judges the contract, and nothing of it reaches the program built; the default build judges the analysis it builds, and a second analysis, of the default mode, is made only for such roots or for a build under a flag that shapes the analysis (a program whose `fip fn`s are all reached builds exactly what it built before this rule). A nested `fip fn` is checked as its own function wherever its enclosing function is lowered, reached or as an extra root, and named by its source name; in a program with a `fip fn` it is a `fip fn` to versioning in the code built as in the code judged, with one body (Rule MM18.3), and its parameters, like those of every nested function there, `fip` or not, are typed as a top-level function's (so a nested helper may rebuild in the cell it takes apart; a message names a nested function by its source name, `` `go` calls `go` ``); a program with no `fip fn` is compiled as before; the direct copy of a nested `fip fn` (`spec/compilation_model.md` §4.3) owns its parameters, as a `fip fn` does; it calls itself by name directly (`spec/compilation_model.md` §4.3), so a self-recursive one gets the verdict of its top-level twin (`go(t, L.C(h, acc))` reuses the cell it took apart); a closure with no captures is static and takes no count operation; it receives its closure, so it owns it: a capture it duplicates reads as `` `ys`, a value of type `L`, captured from its enclosing function``, and a closure it lets go with what it captures is `` `inc` drops its closure, which holds what it captures``. A `fip fn` that the check has no code to read is not checked, and is `warning[W114]: `f` is `fip` and was not checked: <why>` at its declaration (`spec/reports.md` Rule RP5.5), never an error:

- a generic one (with a type parameter or an anonymously bounded parameter) that nothing instantiates: "the program has no instance of it"; one that is instantiated is checked through its instances;
- an unreached one whose lowering refuses a construct for a reason that is not the contract (a `B005` reached code would get): the reason for the lowering failure; the other unreached ones are still checked, and once the function is called the `B005` is reported as for any reached code;
- a nested one inside a function that is not lowered: "nothing calls `outer`"; or that is lowered only at its type parameters, in a generic function's baseline version, whose closure would capture witnesses (it is checked in each clone at known types): "`outer` is lowered only at its type parameters";
- a generic nested one: "a generic nested function has no instance of its own".

**A `fip fn` is judged on its region (Rule MM18.1.b; the owner's decision "compositional fip: A").** The region of a `fip fn` is the function and the functions it reaches by direct calls, up to another `fip fn`, whose own code a call of it runs (that callee owns its arguments, Rule MM18.3). What the compiler decides for a function from all its callers, which of its parameters it borrows (Rule PR8.2), is decided for each region from the region's calls alone: each function of the region is compiled for it, a copy named `h#b[<borrowed parameters>]` where the copy differs from the function the rest of the program calls, and merged with it, or with another region's copy, where it does not. So no function outside what a `fip fn` reaches changes its verdict or the code it runs: a helper `sz` that one caller elsewhere keeps borrowing is called by the region of `fip fn g(xs: L) -> u64 = sz(xs)` in a copy that owns. A closure's code and a table entry are not copied: their convention is fixed. The copies are not clones: they are built in every build mode and charged nothing (`spec/compilation_model.md` §5).

### 18.2 `fip(strict) fn` (Rule MM18.2)

The FP² meaning. In addition to Rule MM18.1:

1. no data-stack bump at all: every constructed value either reuses a consumed cell, is an immediate (§3.3) or is `Inline`;
2. constant native stack: every fold the function performs compiles to a loop (list-shaped folds, tail modulo constructor).

### 18.3 Arguments of `fip` functions (Rule MM18.3)

A parameter that a `fip` function reuses must be `exclusive` in its signature (`spec/quantities.md` §4.1), so reuse is unconditional and needs no count test. Koka checks uniqueness at runtime and falls back to allocating; for `fip` functions Fixed proves it statically.

A `fip fn` has **one body**: the version in which every part it reuses is exclusively owned. It has no shared body and no shared entry (the owner's ruling on question 70-1): a call that cannot give it exclusively every part it reuses, because the caller still holds the value, only borrows it, or does not hold it alone, is refused at the call: `` error[E110]: fip contract of `bump` violated: shared value at a call (Rule MM18.3): `twice` still holds `xs`, a value of type `L`, after it gives it to `bump`, which reuses it in place; a `fip fn` takes no copy: give it a value nothing else holds``. A program that keeps the value gives the `fip fn` a copy it makes itself, with a function that is not `fip` (`bump(cp(xs))`, whose fresh result is exclusive). As built, the measurement flag `--no-scalar` keeps cells that the default mode, which is what the check reads, removes. Where such a build has a call that cannot give a `fip fn` a value exclusively, its `fip fn`s test counts before they reuse, as any other function does.

**No duplicate for a `fip fn` (the owner's ruling on item 62-2).** A `fip fn` owns its parameters in the code built, and no caller duplicates a value to hand it one: where the caller, `fip` or not, `main` included, would need a `dup` to pass an argument (it uses the value again after the call, borrows it, or read it out of a cell that stays), the program is refused at the call: `` error[E110]: fip contract of `g` violated: duplication at a call (Rule MM18.3): `twice` still holds `l`, a value of type `L`, after it gives it to `g`, which owns it; a `fip fn` takes no duplicate: give it a value used here for the last time``. Where the caller only borrows the value (a parameter its own caller keeps, or a part of one), the message says why: `` `h` only borrows `l`, a value of type `L` (a caller of `h` keeps it), so it cannot give it to `g`, which owns it``. Where the compiler can avoid the `dup`, it does (the owner's ruling on 62-5): a `fip fn` that only reads a parameter (its demand reads it; it neither reuses it nor gives it away) has a **borrowing copy** `F#lend`, which borrows every such parameter, and a call that keeps its argument goes to it with no `dup` at all, while a call on its last use goes to the owning body (`g(l) + g(l)` runs the first call borrowing, the second owning, and counts nothing). The copy is judged as a `fip fn` on its region, and exists only where some call goes to it and it counts nothing, allocates nothing and refuses no call; where it would (the `fip fn` returns a part of the parameter, `match xs: L.C(_, t) => t`, or gives it to another `fip fn` that owns it), there is none, and a call that keeps its argument is refused as above. A nested `fip fn` has no borrowing copy: `g(l) + g(l)` on a nested `fip fn g` is refused at the first call (`` `outer` still holds `l` ``). A function given a part of a value alone (its caller holds the whole value alone and gives the function the part its demand asks for) may give that field to a `fip fn` that reuses it, or pass the value whole to a function that does (`fn tl(xs: L) -> L = match xs: L.C(_, t) => bump(t)` called on a value held alone compiles, and so does `fn tl2(xs: L) -> L = tl(xs)`); the same call on a value its caller keeps is refused as above. A nested `fip fn` that reuses an argument in place is called by its name; used as a value (passed, stored, returned), a call through it cannot give it its arguments alone, and the use is refused: `` `outer` uses `bm` as a value, and a call through it cannot give it its arguments alone; call it by its name``. A closure's code takes its parameters as given (its primary entry is shared, Rule PR5.6), so a closure that gives its parameter to a `fip fn` that reuses it is refused at that call; the way out is for the closure to build or copy the value itself. A value already shared before the caller got it, and moved in, takes no `dup` at the call and is not refused: the `fip fn` then counts on the runtime's shared path, the caller's sharing (§18.1).

### 18.4 Diagnostics (Rule MM18.4)

A violation is `error[E110]: fip contract violated`. The error names the rule item violated and prints the reason chain (§19) of the offending allocation or RC operation.

The compiler prints one line per violation, with the reasons of an allocation after the rule item. For this program, `fixed compile apply.fixed -o apply.ll` prints the error and exits with status 14:

```fixed
use std.io.Console

fip fn apply(f: u64 -> u64, x: u64) -> u64 = f(x)

fn main() -> () with Console =
    Console.printLine(apply((y) -> y, 3).show())
```

```text
apply.fixed:3:46: error[E110]: fip contract of `apply` violated: reference-count operation (Rule MM18.1(2)): `apply` calls a closure the compiler cannot see
apply.fixed: parsed 3 top-level items
```

An RC operation at a concrete type names the value, and the operation and why: `` `twin` duplicates `xs`, a value of type `L`: it is used more than once``, `` `forget` drops `xs`, a value of type `L`: it is not used``, `` `head` drops the field `t` of `xs`, a value of type `L`, which it took apart without using it``. In a function the `fip fn` reaches, the message names the path: `` `outer` reaches `pass`, which duplicates `xs`, …``. The hint is `use the value exactly once, take it apart with `match`, or drop `fip``.

### 18.5 Polymorphic `fip`, `fip(n)` and `fip` on members (Rule MM18.5)

- **Polymorphic.** `fip` is checked on the function's one body, with every witness operation on a value of parameter type counted as an RC operation (Rule MM18.1(2)). A `fip fn` is therefore in place for every instantiation: it may move values of parameter type and may not duplicate or discard them. A call through a capability table is allowed only if the requirement is itself `fip`. Clones inherit the result.
- **`fip(n) fn`.** As `fip fn`, except that item 1 of Rule MM18.1 allows at most `n` fresh `Heap` or `Region` cells per call, for a literal `n`. This is FP²'s `fip(n)`. *Not built:* the parser takes `fip` and `fip(strict)` alone, and `fip(1) fn` is a syntax error (`P001`).
- **On members.** The modifiers may be written on a capability method requirement, where they oblige every satisfying type, and on a `satisfies` method. *Not built:* the parser refuses `fip` in a capability body (`P014`) and in a `satisfies` block (`P016`).

`fip` is the zero case of the allocation contract of `spec/cost.md` (Rule CT4.3), which also states bounds that depend on sizes. This resolves OQ-MM1.

## 19. The memory report

`fixed compile --explain-memory` prints, per binding and per allocation site:

- quantity, lifetime class, and whether RC operations are emitted;
- a **reason chain** for every class other than `Frame` and `Inline`, for example: "`Heap`: reachable from a continuation that escapes `handle` at 08:187 via `remaining.push`";
- evacuation sites, drop lists, counted regions and their roots;
- per function: the signature facts of §20.2 and the verified `fip` level;
- per function: the size of its baseline version, every clone built with its key, score and charge, and every candidate not built with the reason (`spec/compilation_model.md` Rule CM5.8);
- per function: its **copies** (`copies`), each a version of it with other borrowed parameters, with those parameters and the `fip fn`s whose regions run it: a region copy `h#b[<borrowed>]` (Rule MM18.1.b), the borrowing copy `F#lend` of a `fip fn` (Rule MM18.3) and the copy `F#kept[<parameters>]` for a value its callers keep (Rule PR8.2.a), which no region runs and which is also listed as a function, the parameters it borrows with demand `read`; they are not clones, take no budget and have no candidates;
- per function: the inferred `steps`, `constructs` and `releases`, and the status of each cost prop (`spec/cost.md` Rule CT6.4);
- per data type lowered: its layout (`imm1` to `imm8`, `cell`, or `witness` where its arguments' witnesses decide it) and why (`spec/compilation_model.md` Rule CM3.5); a built-in `Array of A` is a `cell`, with its header (16 bytes), `len` at 16, and its elements packed from offset 24 at the width of the element type;
- per `fold` / `unfold`: whether it is a fork site and, when it is not, the reason (`spec/quantities.md` Rule Q5.13.d);
- per function: each fold left unfused whose structure a call builds for it (a derived fold, or a call of a function that folds on its spine, whose argument is the result of a call used once), at the fold or the call, with the reason (`spec/type_system.md` Rule 7.4.b.1): a step or `map` function with an effect in its row or that may reach a language panic (condition 4, nothing is promised); when the blocking effect is `Overflow` or `DivideByZero`, each unproved arithmetic site is reported as `unproved Overflow at line:col` or `unproved DivideByZero at line:col` from the final typer state; a consumer that is a baseline version whose type arguments are not known there (nothing is promised in a baseline version, Rule 7.4.b.1); a producer that is not an `unfold`, a builder or a transformer fusion inlines, or a structure on the way that is used again (condition 2); a consumer that fusion does not inline; or no fused form built for the shape. The last two name where the compiler falls short of the rule, when the site meets its conditions. With `--no-fusion` nothing is listed;
- per function: each value of codata that it builds, also under `unfused`, where the value is made, with what needs it as a value (`spec/type_system.md` Rule 7.7.d);
- per `unfold` and `unfoldN` whose step has another form than the first three of `spec/type_system.md` Rule 7.4.b: that it takes one native frame for each level, and the part of the step that is the reason (`unfolds` in the report);
- per call of `para` that builds a function for each recursive field (`spec/type_system.md` Rule 7.4.g): the callback that is not known at the call, or that a callback does more with such a function than call it (`paras` in the report).

`--format json` gives the same data machine-readably (implementation plan, "Agent-Friendly CLI"). An AI agent reads the reason chains directly instead of reverse-engineering placement from generated code.

The key of a clone or candidate of a copy for a known closure (§10.6) names its known parameters, after the type key and before the ownership mask: `@2:lambda.77 3:cell` for the copy of a loop whose parameter 2 is the code `lambda.77` (several known parameters joined by `,`: `@2:lambda.109,3:lambda.118`; a known closure propagated through a nested capture adds its structure, `@2:lambda.77({lambda.5})`), `@direct 1:cell` for the direct copy of a code still taking its environment, and `@explicit 0:cell` (or `@explicit({lambda.5}) 0:cell` when a capture propagates) for the explicit-capture helper, so that the keys of one function are unique (owner's decision, round of 2026-11-24, item 17). The ranking of Rule CM5.4 breaks ties by the key without its step.

State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 38, and "The CLI" (flag `--explain-memory`).

## 20. What M10 records, and phase placement

### 20.1 Per binding and per construct (Rule MM20.1)

M10 (`docs/plans/phase-3.4-qtt.md`) computes, in one walk over Core after lowering, together with demands:

- **Per binding:** quantity; ownership (exclusive or shared, per part); **escape set** ⊆ {`result`, `field(b)`, `closure(c, escapes?)`, `continuation(h, escapes?)`, `carried(loop)`, `filled(p)` (into the hole that parameter `p` is), `lane-shared(fork)`, `unbounded`}; lifetime class (§5.3), with `Inline` left to M11; the reason chain (§19).
- **Per scope:** the allocations reset at its end; drop-list registrations.
- **Per `fold` / `unfold`:** whether the step is garbage-free for the carried value (Rule MM5.2(b)).
- **Per cohesive group:** its root and members (Rule MM5.4).
- **Per handler install:** its kind (Rule MM14.1).
- **Per function:** the signature facts below, and the verified `fip` level.
- **Requirements for M11:** values under construction that grow at the same time (for N, Rule MM6.3), and packed-subtree extractions that would need copy-out (Rule MM16.2). M11 resolves both when it commits representations.

Escape facts are data flow and do not depend on representation, so all of the above except the two M11 requirements is final after M10.

### 20.2 Signature facts (Rule MM20.2)

These facts appear in every function signature. For a public function they are stated for its floor entry and for each exported version, and they are the core of the package's interface tier (`spec/compilation_model.md` Rules CM6.3, CM6.4, CM7.1):

- **Per parameter:** demand per part (`0`, `read`, `own`, `exclusive`; `spec/quantities.md` Rule Q4.1.a), which replaces the separate quantity and borrowed/owned mode; escape ∈ {`none`, `into-result`, `unbounded`}; class-polymorphic or fixed (decides whether a witness is passed, §7.3).
- **Versions:** the clones built, each with its key (`spec/compilation_model.md` Rule CM5.1); for a public function, the exported versions and whether each is a body, an alias or an adapter (Rule CM6.4).
- **Witnesses:** the hidden parameters and their order (Rule CM4.3).
- **Result:** destination-polymorphic or a fixed class. Who picks its representation follows from the signature (Rule CM4.5): for `-> R is C` the caller passes `R`'s witness; for `-> is C` the result is a choice point owned by the function, or by the requirement, and no witness travels: the link step binds it by symbol.
- **Stack demand:** the maximum number of growable stacks in use at once, and the static bound on scratch bumps if one exists.
- **Contracts:** the `fip` level (none, `fip(n)`, `fip` or `fip(strict)`) and the cost props with their statuses (`spec/cost.md`).

Lean ships borrow annotations in its interface files in the same way.

### 20.3 Phase placement

The work is split over two core builds and the falsifier build (P8 as the owner amended it, amending P6 D6). Property verification is two compile-time passes, each placed where its input exists: the static prover (with finite enumeration) and the cost checker; property-based testing is the falsifier, which runs code and gives no status.

**Package compile**, in order:

| Step | Provides |
|---|---|
| Typer | Typed tree |
| Static prover (`spec/properties.md` Rule P7.1), on the typed tree | `proved` props other than cost props, finite enumeration included (`spec/properties.md` Rule P7.3); the rest stay open |
| Quantity inference (`spec/quantities.md` §4), on the typed tree | Occurrence quantities; `E072` (`resume` and the multi-shot resource barrier), `E083` (linear resumption contract and declaration conflicts), `W021` |
| Lowering to Core, carrying source spans; match desugaring (`spec/pattern_matching.md` §8) | Polymorphic ANF with decision trees: one baseline version per function, witnesses explicit, every allocation and generated member visible |
| Demand and memory inference, M10, on Core | Demands, ownership, escape sets, lifetime classes, signature facts (§20), for each baseline version; `E071` (`fip` parameter, `spec/quantities.md` Rule Q7.1), `E110` (Rule MM18.4) |
| Cost checker (`spec/cost.md`), on Core | Statuses of cost props |
| Representation selection, M11 (`spec/type_system.md` §6.5), for choice points whose values do not leave the package | Representations at origination sites and their witnesses, `Inline` demotions, N, copy-out sites, fingerprints. Decided on the facts of baseline versions; never repeated for a clone |
| Code generation | Baseline code, interface tier, body tier, summaries (`spec/compilation_model.md` §6, §8) |

**Application link** (`spec/compilation_model.md` §8): selection of the remaining choice points (Rule CM8.4), binding (Rule CM8.2), accessors (Rule CM3.7), the type table and link-unique tags (Rule CM8.8, Rule PR3.1), and in a release build the clones (Rule CM8.7), on each of which M10 runs again.

**Falsifier build** (`fixed falsify`, `spec/properties.md` §8): property-based testing of the props the package compile left open, with derived and composed generators. It gives no status, and its results never enter the facts lane (`spec/properties.md` Rule P7.8.c). **Runners** (`fixed bench`, `fixed test`, instrumented production runs) populate the profile file (`spec/properties.md` Rule P7.9).

**What may justify reuse.** A reuse, a bounds-check elision or any other decision that is wrong if a claim is false is in the **facts lane** (`spec/properties.md` Rule P7.8): it takes only `proved` and `assumed` props, never an open prop. Choices among alternatives that are all correct (clone weights, the budget, selection) are in the measurement lane and may use anything measured.

| Runs before | Consumes |
|---|---|
| Code generation (LLVM IR emission) | IR with `dup`, `drop`, `consume`, reuse tokens, destinations, region marks and resets, witnesses and evacuations |

M10 is a pass over Core. It does not change types or values.

## 21. Hypotheses to measure

Every performance statement in this document is a hypothesis until measured; the first measurements are in `docs/baselines/runtime-2026-11-20-phase-4.1.md`. In particular:

- Overall speed and memory relative to pure Perceus and to Goose-style placement. Goose's own claim of about 1.13–1.19× over safe Rust is unverified and says nothing about Fixed.
- Witness call overhead at polymorphic boundaries, before and after PGO specialization (§7.4).
- How often evacuation fires on real programs (a performance cliff risk), and how often W110 fires.
- Whether Rule MM5.2(b) sends too many carried values to the heap, and whether the garbage-free check stays simple. MLKit's equivalent analysis was described by its authors as "unpleasantly complex".
- Continuation-cell cost per capturing handler install and yield (§14.3).
- Relocation-on-growth waste versus a larger N (§6.3).
- Retention by counted regions and blobs, and the copy-out volume (§6.4, §16.2).
- Deferred dups in lanes (§17.3).
- Baseline overhead: run time and reference-count traffic with `--no-specialise` against the default build, per benchmark (`spec/compilation_model.md` Rule CM5.7). First measurement, `docs/baselines/runtime-2026-11-20-phase-4.1.md`: up to 23% on the five runtime benchmarks, all of it witness calls; allocations, reuses and counted `dup` / `drop` are identical in both modes.
- Whether unconditional reuse beats the runtime `rc == 1` test. First measurement: no measurable difference on the five benchmarks. The owner suspected a compiler fault behind that measurement. Second measurement (`docs/baselines/runtime-2026-11-23-debts.md` §1, IR, machine code and instruction counts): no fault; the exclusive clones run, the test runs, and the two paths differ by exactly 4 instructions per reuse (load, compare, branch, and a jump from block layout). The test costs about 2 to 3 cycles per reuse in the shipped build, up to about 4% of the run time of a benchmark (`list_pipeline`), below the old wall-time noise; with the runtime's fast paths inlined into the program it costs 3 to 5.5 instructions and at most about 2 cycles per reuse.
- How much of that overhead the score recovers under the reference budget `B = 512` and weight base `W = 8`, how many clones a function gets, how often a function exceeds `B`, and the code-size cost (OQ-CM3).
- The convention of calls through capability tables (Rule CM4.6): before it is frozen, a benchmark with capability-bounded parameters measures it against passing every argument `own`.
- The header (Rule PR3.1): an 8-byte header with a 32-bit count, as in Koka and Lean, against the present count plus descriptor. A hypothesis, not a decision.
- The descriptor on `Frame` and `Region` cells (OQ-MM7): memory and time against headerless placement.
- About 4% on `list_pipeline` and `records` against the monomorphising backend remained unexplained after the runtime fix of Rule PR7.3. Measured again at `d646b53` (`docs/baselines/runtime-2026-11-23-debts.md` §2): it does not reproduce; both take 8% and 6% fewer cycles than `5a0eedd` while executing 14% and 4% more instructions. More than half of their instructions and cycles go to allocating and freeing cells, mostly in glibc `malloc` and `free`; inlining the separately compiled runtime removes 14% to 24% of instructions and 25% to 44% of cycles on the eleven benchmarks.
- How often the dynamic `rc == 1` path (§11.1) reuses a cell that static exclusivity missed. If it is rare, the shared version could drop the test.

## 22. Worked examples

### 22.1 Simple let-binding (quantity ω, `Frame`)

```fixed
fn countPairs(x: i64, y: i64) -> i64 with Overflow =
    let pair = makePair(x, y)        // built in this function's Frame region (Dest at makePair)
    pair.first + pair.second           // two borrowed reads
```

`pair` holds two 64-bit fields, so it is too wide to be an immediate (§3.3). It is quantity ω (read twice) and `Frame`: a descriptor but no count, no `dup`, no `drop`. Both reads are `read` demands, so `pair` stays exclusively owned throughout. The region frees it at return. Under v0.1, this would have been a heap allocation with a `dup` / `drop` pair that borrow analysis then removed.

### 22.2 Match with reuse (FBIP)

```fixed
rec fn map(list: List of A, f: A -> B) -> List of B =
    match list:
        List.Cons(h, t) => List.Cons(f(h), map(t, f))
        List.Nil => List.Nil
```

The code above computes what the auto-derived `map` of `List` computes (`spec/type_system.md` §7.4), written out by hand to show the cells; a user writes `list.map(f)`. It compiles as structural recursion (`spec/type_system.md` Rule 7.4.h), and takes a native frame per cell, since its recursive call is not in tail position; the derived `map` runs in a loop (Rule 7.4.b.3).

`map` demands `exclusive` on the list cells and `own` on the elements. For a `Heap` list that the caller keeps, the call goes to the copy that borrows it (Rule PR8.2.a). For a list that the caller owns exclusively, it requests the exclusive version (Rule PR6.3.a); where the clone budget built it (`spec/compilation_model.md` Rule CM5.3), each cell is reused unconditionally, provided the new fields satisfy Rule MM11.4. Any other `Heap` list goes to the baseline version, where each `Cons` cell is reused after the run-time `rc == 1` test. For any other `Frame` or `Region` list, which has no count to test, the result is built in the destination and the old cells die with their region.

### 22.3 Fold with per-step temporaries

```fixed
fn totalLen(words: List of String) -> u64 with Overflow =
    words.fold(0, (acc, w) -> acc + w.trim().size())
```

`w.trim()` is a per-step temporary: `Frame(step)`, reset after every step (where nothing is trimmed it is `w` itself and allocates nothing, `spec/stdlib.md` Rule S3.7.b). `acc` is a `u64`, an immediate (§3.3). The loop allocates nothing that survives a step. (`String.trim` is decided: `docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-24, item 12, and `spec/stdlib.md` Rule S3.7.b. State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 35.)

### 22.4 Churn sent to the heap

```fixed
// TreeMap is an example concrete type providing empty and insert.
fn index(lines: List of String) -> TreeMap of (String, u64) =
    lines.fold(TreeMap.empty, (m, line) -> m.insert(keyOf(line), line.size()))
```

If `m` is exclusively owned and `insert` reuses the path it rebuilds, the step is garbage-free (Rule MM5.2(b)). `m` then lives in the caller's destination and is updated in place. If the old map version is shared elsewhere, the replaced path nodes become garbage each step, so `m` is long-lived and goes to `Heap`. The report states which.

### 22.5 Linear effect handler

In Rule E3.5's `run`, the same `Tick` handler serves both operations. Each `resume(())` returns the unit value directly. The handler remains available through the second call. Neither call allocates a continuation.

## 23. Open questions

- **OQ-PR1 — Borrow surface syntax.** Borrowing is inferred (§13.4). Defer a `borrow` keyword until inference proves insufficient.
- **OQ-PR2 — Atomic vs non-atomic counts.** Resolved for structured parallelism by Rule MM17.2. Reopens only if unstructured concurrency is added (§17.4).
- **OQ-PR3 — Cyclic data.** Fixed data cannot form cycles. Deferred until mutability is in scope (it is not planned).
- **OQ-PR4 — Borrow leakage through closures.** A borrowed parameter captured by a closure must not outlive the borrow. Rule MM5.2(a) and Rule PR5.6 cover escaping closures; the details belong to the borrow analyzer.
- **OQ-PR5 — Tail-call guarantees.** Rule PR7.3 requires TCO for drop functions, and `fip(strict)` needs loops for list-shaped folds. Derived `fold`, `unfold` and `map` of linear data run in bounded native stack (`spec/type_system.md` Rule 7.4.b.3), and so do the members of `Folding` that it gets (Rule 7.4.l). State of the implementation: `docs/plans/implementation-plan.md`, Phase 4.2, item 16. For the program's own code the owner decided (fourth round of P6): a self tail call is a jump, and a tail call round a cycle that takes a frame is warned (Rule PR7.3.a). Open: a guarantee for every tail call.
- **OQ-PR6 — Reuse fingerprint algorithm.** Implementation-defined until a second compiler exists.
- ~~**OQ-MM1 — Grammar for `fip`.**~~ Resolved in v0.4. `fip`, `fip(n)` and `fip(strict)` are in `spec/syntax_grammar.ebnf` v0.4.10 (`FipModifier`), on function declarations, capability method requirements and `satisfies` methods (Rule MM18.5).
- **OQ-MM2 — Chunk sizes and pools.** First-chunk size, the growth factor and lane pool policy are implementation-defined until measured.
- **OQ-MM3 — N versus relocation.** Whether the compiler should prefer more growable stacks or relocation with holes (§6.3).
- **OQ-MM4 — Cohesive-group detection.** Rule MM5.4 states the conditions; how far M10 searches for groups (one function, one call tree, across modules) is open.
- **OQ-MM5 — Region and witness facts across packages.** What the interface carries is settled (`spec/compilation_model.md` Rule CM7.1). Its on-disk encoding is open there (OQ-CM2).
- **OQ-MM6 — Descriptors of flat containers (decided for `drop` and `copy`, 2026-12-29).** The descriptor describes one element, and the length is in the cell (Rule MM16.3). A flag "every element is a reference" would not do, since an element may have several words of which some are references. Open: `inspect` of a container without references, whose descriptor does not say how wide an element is; the type table's row will.
- **OQ-MM7 — Descriptors outside the heap (the rule is decided; an optimisation is open).** Rule PR3.1 puts a descriptor on every cell, including `Frame` and `Region` cells, because a type-independent `ref` witness must read it. That is a word per cell that the Goose-style regions of v0.2 did not pay; the owner accepted it. A clone may omit it for a private cell, one that provably never reaches code that does not know its layout (`spec/compilation_model.md` Rule CM3.4, as changed 2026-12-29). What stays open is whether that pays. It needs an escape-like fact per allocation site and a measured cost (§21) before it is designed. **Status (2026-11-23).** The descriptor: still open; every cell has one. The count word, which Rule MM3.1 leaves out of a `Frame` cell: left out only for a frame cell that only code compiled for its layout reaches; any other frame cell keeps a count word holding the sentinel, because code that does not know its class tests it, so Rule MM3.1 is met as written only for the first kind (condition and measurement: `docs/baselines/runtime-2026-11-23-frames.md`, third round).

## 24. Cross-references

| Document | Relationship |
|---|---|
| [`spec/syntax_grammar.ebnf`](syntax_grammar.ebnf) | `FipModifier` on functions, method requirements and `satisfies` methods; otherwise this pass runs on lowered IR |
| [`spec/compilation_model.md`](compilation_model.md) | The baseline version and its witnesses (§7.3), clones (§7.4), `fip` entries (§18), the interface tier built on §20.2 |
| [`spec/cost.md`](cost.md) | `fip` is the zero case of the allocation contract; §19 carries the cost report |
| [`spec/type_system.md`](type_system.md) | §6.5 consumes quantity and escape facts and decides `Inline`; §6.5.4 scoring uses class eligibility and copy-out volume; §7.5 SCCs (§15) |
| [`spec/quantities.md`](quantities.md) | Demands and exclusive ownership (§4.1) drive §9–§11; shared and exclusive versions (Rule Q9.3); evaluation order (Rule Q9.2); the multi-shot barrier is Rule Q7.6.d; M10 also computes the facts in §20; the parallel composition rule underlies §17 |
| [`spec/effects.md`](effects.md) | §6 and §7 drive §14; Rules E3.5 and E7.4 drive §14.3–§14.6; §7.5 drives §14.6 |
| [`spec/pattern_matching.md`](pattern_matching.md) | §8 decision trees are the input to §10 |
| [`spec/properties.md`](properties.md) | The facts lane (Rule P7.8): `proved` and `assumed` props inform reuse and bounds-check elision; external measurement (`fixed bench`, `fixed test`, PGO; Rule P7.9) feeds only the measurement lane |
| [`spec/diagnostics.md`](diagnostics.md) | `inspect` and `trace` read the cell tag and the type table (Rule PR3.1) |
| [`spec/stdlib.md`](stdlib.md) | `.clone()` is the explicit copy; borrow inference (§13) is the implicit mechanism |
| [`docs/plans/implementation-plan.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md) | Phase 4 deliverables (`perceus/PerceusInserter.scala`, region and witness emission); Phase 6 PGO witness specialization |
| [`docs/plans/phase-3-typer.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/phase-3-typer.md) | M10 (§5.7) computes §20 |
