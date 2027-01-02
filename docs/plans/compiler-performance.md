# Compiler performance

[Plans](README.md) · [Measurements](../baselines/README.md)

Work on the compiler and its runtime alone: no syntax, rule, public contract, benchmark program or required answer
changes. Each candidate has a gate, set before it was built. One that misses its gate is not kept, and its measurements
stay here so that it is not tried again without a new reason.

The measurements compare with `54946628`, the commit that this work started from. They were made before `6073fd21`, with
codata, was merged in, unless a section names another commit. The machine is an AMD Ryzen Threadripper PRO 3955WX with
Linux 6.18, clang 23.1.6 and Java 25; other work ran on it. Programs are built by `fixed ship` without options, for the
portable target, and run with `FIXED_RT_LANES=1`. Inputs are those next to the programs, or are named.

Every run's output is compared. Counters come from `fixed ship --stats`, instructions from `perf stat`. Times are
medians of interleaved runs after a warm-up round. A section that keeps or refuses a candidate by the time of one build
has at least 21 rounds. Means of placements have 5 to 21 rounds for each placement. The comparison of all programs has 9
rounds of CPU time, and that of build times 21 rounds after 6 warm-up rounds in one process for each compiler.

Where a program's code lies in memory can change its time as much as a pass does. The code of `queens` in
`bench/languages/search.fixed` was the same to the last instruction in two builds and took 94 and 104 ms, because a
change elsewhere in the program had moved it by 96 bytes. "Mean of n placements" is therefore the mean, over n builds of
the same LLVM code, of the median time of each. The first build is as `fixed ship` makes it, and in each other one the
program's code starts 16 bytes later than in the one before (`.skip` at the start of its text). This averages over one
cause of noise, the alignment of the code, and not over others, such as the order of functions.

## Outcomes

| Candidate | Gate | Result |
|---|---|---|
| [Digits at the end of a text](#digits-at-the-end-of-a-text) | half the allocations of the decimal loop, at least 10% faster | kept: 4,000,002 to 2,000,002 allocations, 18.3% faster |
| [A bounded copy from a frame to the heap (F4)](#a-census-for-the-bounded-copy) | one real program with a cell that it would save | not built: no such cell in `bench` or `examples` |
| [First round apart](#first-round-apart) | checksum loop at least 10% faster, no failure moved | kept: about 30% faster |
| [Conditional increment by a choice of 0 or 1](#conditional-increment) | `inversions` at least 10% faster | refused: 2.4% |
| [Helpers that rebuild a cell](#helpers-that-rebuild-a-cell) | about one allocation for each key inserted in `rbset`, text and build time within 5% and 10% | kept: 3,607,321 to 200,002 allocations, 16.5% faster |
| [Handlers with no saved continuation](#handlers-with-no-saved-continuation) | the subset sum with effects at least twice as fast, and a second program that gains | kept: 7.8 times as fast, 12,579,999 to 2 allocations; the second 3.5 times as fast |
| [A `fold` of a list written out beside it](#folds-of-a-list-in-sight) | one allocation or none for each round of the two probes with `fold`, no program of `bench` larger or slower | kept: 4,000,001 to 1 and 4,000,002 to 2 allocations, 7.5 and 8.7 times as fast |
| [A loop variable for each field of a one-word record](#fields-of-a-one-word-record) | a second program besides GCD clearly faster, or a loop that can now use SIMD | refused: the second gains 2.7%, no loop uses SIMD |
| [Bounds for the counts of `registration` and the sum of `temps`](#checks-that-stay) | any gain from their checks at all | refused: no gain seen with the checks taken out |
| [Other vector settings](#vector-settings) | a setting that no kernel loses by | refused: each setting costs some kernel 3% to 12% |
| [One store of proofs per compile](#one-store-of-proofs-per-compile) | a check after an edit at least 20% faster, a first check no slower | kept: 31.8% faster on `mri_sense` |
| [One visit of each function for its depth](#one-visit-of-each-function-for-its-depth) | the two packages that did not finish compile, no other code changes | kept: over 600 s to 15 s, and over 45 s to 20 s |
| [Proofs kept between compiles](#one-store-of-proofs-per-compile) | the same | not built: no process lives longer than a compile |
| [Work on the prelude done once](#work-on-the-prelude-done-once) | build time in a warm process within 3% of `d8ae99c0` on average, none above 10%, LLVM code unchanged | kept: 14.4% to 2.0% above on `main` at `fbca6f18`, or 5.8% without `mri_sense`, which became a third faster; two programs are still above 10%, by 26.0% and 16.2% |
| [Recursion through a partner](#recursion-through-a-partner) | one subset sum at least 15% faster with fewer instructions, a second program that gains or stays, text and build time within 5% and 3% on average | kept: 56.9% and 56.4% faster, 41% fewer instructions; `fork` of the continuations 23% faster |

## Digits at the end of a text

`s.concat(x.show())` made a text for `x`, copied it and freed it. In reference-counted code, `Digits` finds the `show` of
a `u32` right before a `concat` whose drop of that text follows at once, and gives the number to the runtime instead
(`spec/memory_management.md` Rule PR8.2.b). The pass runs after reference counting, because the drop is the proof that
nothing else reads the text, and because the passes that place and lend values then need to know nothing new. The
runtime writes the digits on the C stack and calls the same `concat` or `append` as before, so the size of the result,
growth in place and the failure of an allocation are unchanged.

The pass recognises `show` by its body. A program may replace the `show` of `u32`, and the function keeps its name then.

| `bench/comparison/scale`, decimal, 2,000,000 numbers | before | after |
|---|---:|---:|
| Allocations | 4,000,002 | 2,000,002 |
| Instructions, millions | 1,040.2 | 743.8 |
| Wall time, ms | 61.79 | 50.48 |
| Program text, bytes | 18,611 | 18,531 |

Not done: other integer types, though `bench/programs/scalar/strings` shows a `u64` before a `concat`, and a text that is not made
right before the `concat`.

## First round apart

`(acc * 31 + 7) % 1000003` checked its product in each round, though the remainder that each round hands to the next is
below 1000003, and 31 times that fits. The sum had no check: the largest product that fits, plus 7, fits too. The start
may be any `u64`: 595,056,260,442,243,600 passes and one more fails. `FirstStep` compiles the later rounds as a function
of their own, and leaves out there the checks that the ranges after one round show to pass (`spec/compilation_model.md`
Rule CM5.5). The ranges are computed once, from any values at all, so they hold after every round.
`formal/Fixed/FirstStep.lean` proves that the split loop gives the result or the failure of the loop, that each range
holds, and the boundary above.

LLVM unrolls a loop without checks, and the copies of a chain of remainders wait for each other: `nat_loop` was then 19%
faster with 7% more text. The later rounds carry `llvm.loop.unroll.disable` (`LoopHints`), which is faster and smaller.

| `bench/runtime` | Instructions, millions | Wall time, ms | Program text, bytes |
|---|---:|---:|---:|
| `nat_loop` | 32.2 to 20.2 | 9.60 to 6.65 (-30.7%) | 23,343 to 23,839 |
| `list_pipeline` | 36.2 to 34.2 | 9.35 to 8.42 (-9.9%) | 22,703 to 22,799 |
| `fresh_map` | 40.3 to 38.3 | 9.55 to 8.78 (-8.0%) | 25,143 to 25,735 |
| `generic_chain` | 60.2 to 54.2 | 9.45 to 8.82 (-6.7%) | 24,287 to 24,751 |

It splits one loop in each of these four, and none in the other programs that the tests export. The largest loop split
has 13 bindings. A loop of more than 48 is left whole, so that one check does not double a long body.

It does not apply where a sum has no bound: `temps`, the direct subset sum and the decimal loop, whose summand is any
`u32`, keep every check.

## Conditional increment

`if y < h: c + 1 else: c` was compiled as `c` plus 0 or 1, with the same check at the same place, so that no branch
depends on the data. On `bench/programs/placement/inversions` LLVM already chooses without a branch: 131,000 mispredicted branches in
12.5 million rounds. Instructions stayed at 76.2 million, wall time went from 17.70 to 17.27 ms. Below the gate, so it
was removed.

## Helpers that rebuild a cell

An insertion into the red-black tree of `bench/programs/recursion/rbset` takes each node of its path apart in one function and
rebuilds it in another, `balL` or `balR`. A cell that dies in one function cannot be reused in another, so each node
was freed and allocated. `Rebuilds` puts the body of the helper in place of its call, only on the path that rebuilds, and
only for a helper that makes more cells than it takes apart (`spec/compilation_model.md` Rule CM5.5). The passes
that decide about reuse and counts are unchanged. `helper_equiv` in `formal/Fixed/RecursiveInline.lean` proves that the
body gives what the call gives.

| `bench/programs/recursion/rbset`, 200,000 keys | before | prototype | as built |
|---|---:|---:|---:|
| Allocations | 3,607,321 | 200,002 | 200,002 |
| Instructions, millions | 529.5 | 384.3 | 387.5 |
| LLVM text, bytes | 45,929 | 87,631 | 48,008 |
| Program text, bytes | 22,401 | 24,865 | 22,433 |
| Time against before, one build of each | | -24.6% | -23.7% |
| Time against before, mean of 8 placements | | | -16.5% |

The prototype was refused for its size: it had two more clones of the insertion for trees that nobody else holds, which
only saved tests. A function that holds a helper therefore gets no such clones.

The other programs of `bench/runtime` keep their code, but for the changes of the sections above. Two tests with
counters guard this: an insertion makes one cell for each new key, and an older version of a tree stays as it was.

## Handlers with no saved continuation

A choice that is resumed twice saved its continuation in cells, unwound to the handler, and ran the cells again for each
shot. The plan's control, the subset sum with its effects expanded by hand, took an eighth of the time. `YieldRests`
already puts all that follows an operation in one place. `LocalClauses` makes a function of it, and calls the clause at
the operation, with a call of that function for each `resume` (`spec/compilation_model.md` Rule CM5.5 lists what is
left out). `local_clause_equiv` in `formal/Fixed/LocalClause.lean`, proved before the pass was written, says that both
do the same for any number of resumptions and for failures on either side.

| Program | Cells | Time, mean of 6 placements | LLVM text, bytes |
|---|---:|---:|---:|
| `comparison/subset-sum/effects`, 24 weights | 12,579,999 to 2 | 319.8 to 41.2 ms (-87.1%) | 36,270 to 25,466 |
| `comparison/continuations/effects`, mode 3, `fork` | 8,190,000 in frames to 0 | 90.9 to 25.9 ms (-71.5%) | 61,795 to 46,211 |
| the same, mode 4, `pruned` | 1,540,541 in frames to 0 | 28.3 to 8.4 ms (-70.3%) | |

Modes 1, 2 and 5 of the second program keep their code: mode 1 never yields, and in modes 2 and 5 a recursion goes on
after the call that performs the operation, so what follows is not known in one place.

The copies and what follows each operation have at most 256 bindings for one handler. They are counted before each is
made, so a long chain of operations or of calls stops early and keeps its continuations.

`bench/comparison/continuations/borders`, which came with `main`, puts a handler around `resume`. The pass leaves such a
`handle` as it is, since the resumed code finds other handlers than the operation had.

`local_clause_equiv` is about the machine of `formal/Fixed/Continuation.lean`. That the pass finds such a `handle`, and
that no called function needs its handlers, is checked in `LocalClauses` and by tests, and not proved.

The pass does not remove a check that a handler is there. It leaves any handler alone for which a failure or a lookup in
a called function would need it.

## Folds of a list in sight

`bench/comparison/placement` builds a list of two cells and reads it twice, a million times. With two recursive readers
the integer list was on a frame. With two `fold`s it was on the heap and so was a copy of it. The derived `fold` of
linear data reverses the list and then folds from its end, so that the native stack stays bounded (`spec/type_system.md`
Rule 7.4.b.3). The first `fold` must not change the list, so it copies it; the second reverses the original in place.
Cells reused in place were never on a frame then, so all four allocations of a round were on the heap. Since
2027-01-01 they may be (see "Frame cells reused in place").

Where the list is written out in the function that folds it, `Spines` runs the two loops while compiling
(`spec/compilation_model.md` Rule CM5.5). It takes the branch of each cell in sight, puts the fields it was built with
in place of the reads, and leaves the calls of the callbacks, from the last cell to the first. Then nothing reads the
cells or their reversed copies. The pass starts from the loops that `Generated` records, and gives up on a call that
would keep a loop or one of the cells. It puts at most 256 bindings in one function, so a list of 300 cells stays in the
loops.

`formal/Fixed/Spines.lean` proves for a small Core that what such an evaluation leaves does the same operations in the
same order, with the same failure or value (`read_eval`), and that for the two loops and any list in sight it leaves the
callbacks alone and gives the `fold` of Rule 7.4.a (`fold_unfolds`, `fold_correct`). That the Scala pass is this
evaluation, and reference counts, are left to the tests (`SpinesSuite`).

Medians of the CPU time of 21 pairs of runs in random order after 2 warm-ups, on one processor of a shared machine,
with the merge with `main` (`6073fd21`) as the baseline:

| `bench/comparison/placement` | Heap | Frame | Duplications | CPU time, ms |
|---|---:|---:|---:|---:|
| `pint`: `fold`, `u64` | 4,000,001 to 1 | 0 | 0 | 24.27 to 3.23 |
| `pstr`: `fold`, `String` | 4,000,002 to 2 | 0 | 4,000,000 to 0 | 26.80 to 3.07 |
| `rint`: recursion, `u64` | 1 | 2,000,000 | 0 | 7.51 to 7.49 |
| `rstr`: recursion, `String` | 2,000,002 | 0 | 2,000,000 | 15.77 to 15.86 |

`rstr` has changed [since](#borrowed-fields-in-a-whole-program).

The same holds for lists of 1 to 5 cells read 1 to 3 times. Before, each of these 15 programs took one allocation for
each cell and each read.

With this pass alone switched off and on, the LLVM code of the 341 programs of `bench`, `examples` and the mode tests that
build as one file is the same but for eleven: `pint` and `pstr` (8.7% and 9.1% less text) and nine mode tests (6.3% less to
1.6% more). So it gives nothing to the other benchmarks, which do not fold lists that they write out.

The pass costs no build time that could be told from noise. `rbset`, `nat_loop` and `scale` took 0.8% less in the mean of
31 rounds in warm processes with it than without, one compiler against itself differed by up to 2.3% for one program, and
an earlier run of 15 rounds had 1.4% more for seven programs. The build allocates at most 0.5% more.

A wider form, which also put any small function that matches on a cell in place of its call, was refused. It changed what
35 tests check: readers that the reader rule (`spec/memory_management.md` Rule MM3.4) leaves alone on purpose, copies for
kept values, and `fip` refusals.

### What stays on the heap

The memory report of `6073fd21` for the programs of `bench` and `examples` (70 of 77; seven examples give none) lists 443
allocation sites:

| Class | Sites | On a frame or in a destination | On the heap |
|---|---:|---:|---:|
| `Region` | 36 | 0 | 36 |
| `Frame` | 60 | 20 | 40 |
| `Dest` | 221 | 36 | 185 |
| `Heap` | 126 | 1 | 125 |

These count places in the programs, not allocations. None of the following was changed. Each needs a design of its own:

- Frame cells that the callee rebuilds and returns (the rest of F3 in `docs/decisions/P6-resolution-round-2026-11-20.md`).
  A frame cell that holds a borrowed heap reference (F2) is now [built](#borrowed-fields-in-a-whole-program), and so are
  [frame cells reused in place](#frame-cells-reused-in-place) (F3).
- A bounded copy to the heap at the end of a scope (F4), and with it `W110`. A [census](#a-census-for-the-bounded-copy)
  found no program here that it would help.
- A value that a loop carries is always long-lived (`spec/memory_management.md` Rules MM5.1 and MM5.2), also where each
  round lets go of the one before.
- Counted regions, which the class `Region` is for.

`spec/memory_management.md` now says of each of these and of growable stacks, blobs, `fip(n)` and `W087` that it is not
built.

### Why the first borrowed fields experiment stayed out

A second experiment based on `3a2af4a1` let a frame cell borrow a heap reference until its last use. The owner
had to remain in scope. To limit retention, the prototype asked whether *some* caller kept the owner or *some*
path used it later. The measurements below are local. The prototype was never part of a hosted run.

| Check | `3a2af4a1` | Prototype | Decision |
|---|---:|---:|---|
| `rstr`, heap cells / frame cells / duplicates | 2,000,002 / 0 / 2,000,000 | 2 / 2,000,000 / 0 | Meets the target |
| `rint`, `pint`, `pstr` | 1, 1, 2 heap cells | Same | No extra frames or duplicates |
| `retain`, instructions / median peak KiB | 525.43 M / 8,212 | 525.43 M / 8,272 | No clear gain or loss |
| `points`, instructions | 43.44 M | 48.44 M | +11.5% |
| `shared_map`, instructions | 88.64 M | 98.64 M | +11.3% |
| Warm build time, geometric mean | 1.00× | 0.983× | Within the 3% limit |
| Counted checker, 20 program and mode combinations | 0 problems | 3 problems | Reject |

The checks used nine pairs for the probes, three for each Fixed entry in the hosted suite replayed locally
and for the two extra scans, and 51 for peak RSS on `retain`. The latter made 8,000,042 heap allocations
in both builds. Warm builds used six warm-ups and 31 alternating pairs for `rbset`, `nat_loop` and `scale`.
The largest increase in JVM allocation on these three was 2.5%. All 45 rows and the two scans gave the expected answers.
A repeat with two identical controls and the prototype in random order gave 8,212 KiB for all three medians
on `retain` over 81 rounds.

Two failures matter independently of the model.

- With the same `points` LLVM IR and only the runtime bitcode changed, instructions rose from 43.44 M
  to 48.44 M. The change to `fx_drop_moved` makes ordinary frame cells pay for the possibility of a counted
  child. Any further experiment should preserve the existing path for cells proved to have none.
- `retain` builds two lists of 100,000 strings, reads them through a wrapper and builds another list after
  reading each. It does this 20 times. Two variations use the original lists again only on another branch,
  or only at another call site. On the input `hello`, which takes neither extra read, the prototype saved
  40 heap cells but doubled reference duplications to 16 million. Instructions rose from 525 M to 696 M
  and peak RSS from about 8 to 11 MiB. The stricter trial kept the benefit on `rstr` and restored both variations
  to 525 M instructions and about 8 MiB. For a future trial require that **every** caller already keeps the
  argument through the call or that the owner has a later use on **every** path after the holder’s last use.

The checker rejected `rstr` in the default, plain and cells configurations. It needs a proof that every
owner outlives each use of the loan, including a test that it rejects a premature drop. The existing
checker stays in force. The prototype failed three tests in `FrameSuite`, two for the placement of a result
and one for a checked parameter. Both `fip` suites passed (48 tests). Address, undefined-behavior and leak checks
passed on `rstr`, `pstr`, `retain` and `points` with a separate allocation per cell.

In-place reuse on frames (F3) was deferred here at first. It is built since; "Frame cells reused in place" below
has the numbers.

### A census for the bounded copy

F4 in `docs/decisions/P6-resolution-round-2026-11-20.md` lets a cell with no child cell be built on a frame although one
path lets it leave, and copies it to the heap on that path. It gains only where a cell leaves on some paths and not on
others. Before any design, a census at `d8ae99c0` looked for such cells. **It found none in `bench` or `examples`.** The
owner decided (2027-01-01) that F4 is potentially replaced by flat values, and is kept in case anything else changes.

A pass for this purpose alone, not kept, ran after placement. From each cell that placement had left on the heap, and
from each call that returns one, it followed every path to the end of the function. Two paths count as different also
where the choice is made in a function that the cell is passed to. A cell leaves where it is returned, stored in a cell
on the heap, captured, given to a closure, a table or a continuation, or passed to a tail call that may lead back to the
function. A path that ends in a panic or an abort in the function itself is neither kind. The paths are those of the
code, some of which may never run, so the counts are upper bounds.

The 341 programs are those that build as one file: 70 of `bench`, 4 of `examples` and 267 mode tests. Seven examples do
not build. Sites in `#bare` clones are not counted twice.

| Sites on the heap | `bench` and `examples` | Mode tests |
|---|---:|---:|
| Constructors and closures that leave on some paths only | 10 | 129 |
| of these, with no child cell | **0** | 27 |
| Results of calls that leave on some paths only | 125 | 645 |
| of these, with no child cell | **0** | 12 |

`bench` and `examples` have 366 constructors, closures and rebuilt cells on the heap, as many as the memory report lists.
Of these, 313 leave on every path that returns, 43 never leave (the cases of F2 and F3), and 10 are in the table. Every
constructor with no child cell that never leaves is on a frame already. The 35 that are still on the heap leave on every
path, where a copy would only add work.

- **How often each path runs.** With no site there is nothing to count: F4 would save no allocation of these programs and
  add no copy. In the mode tests, 32 of the 39 sites are in `main`, which runs once.
- **The results of calls that have a child cell or a size that the program's text does not bound.** 98 of the 125 are
  arrays of numbers, 90 of them in the library's conversion of a float to text. Arrays are never on a frame, and the cost
  of copying one grows with its length, which the decision rules out. The others are lists, trees and records that hold
  one, which wait for profile data.
- **Flat values took the cases that F4 was decided for.** With `--no-flat-values`, which brings back the cells of
  2026-11-23, the same census finds 48 sites with no child cell in 13 programs of `bench` and `examples`, among them
  `queens`, `search` and `octree_cast`. Since data of up to eight words has no cell
  (`spec/compilation_model.md` Rule CM3.9), none is left.

As a control, a program with one record of ten words that is returned on one path, one that is stored in a list on one
path, a closure kept on one path and a tree node of two leaves kept on one path gave exactly these four sites.

The census does not see constructors in baseline versions whose layout a witness decides, as their cells are not known to
have no child, nor paths that end because a called function aborts. It says nothing about programs outside this
repository. A reason to look again would be a measured program with a record of more than eight words, a closure, or a
node of a recursive type with no child cell that is built often and seldom leaves.

## Frame cells reused in place

Built on 2027-01-01 (`spec/memory_management.md` Rules PR6.3.b and MM11.4, decision F3). A function that takes the cells
of a parameter apart and rebuilds each in its own memory with no test does not keep them, so a caller may have them on
its frame. The common case is a list that is folded once: the derived `fold` turns it round in place first.
`Frames.inPlace` finds these parameters, and for each the others whose cells may be linked to it, which have to lie in
the same area at each call. Only reuse that is unconditional counts.

| Program | Heap cells before | after | Instructions | Cycles | Peak memory |
|---|---|---|---|---|---|
| a list of 7 cells made and folded, 1,000,000 times | 3,500,001 | 1 | -17.6% | -19% | 3.8 to 1.7 MB |
| `modes/kept_loops` | 15,000,042 | 11,000,044 | -6.9% | -32% | 100 to 164 MB |
| `bench/programs/recursion/rbset` | 200,002 | 200,002 | -1.7% | -1.5% | same |

Medians of five runs on a shared machine; the instruction counts are steady, the cycles less so. Every other program of
`bench/runtime` and `bench/imaging` has the same output, the same number of cells and instructions within 0.01%: none of
them folds a list once that a call made. `rbset` gains from a store that is gone: `fx_alloc_at` no longer writes a count
that is right already. Compiling lists of 50, 200 and 400 cells written out, and three larger programs, takes between
1.6% fewer and 1.6% more instructions.

`kept_loops` needs more memory as it has lists of a million cells both on the heap and, one after another, on the frame.
Memory freed on the heap is not used for frames, nor the other way round. This is so of every frame cell; the area is
still reset between two lists, so it holds the largest only.

Not covered: a list that the callee rebuilds and returns (`onto(xs, acc)` in `modes/frame_reuse`), and code that reuses
after a test. Both stay on the heap.

### Borrowed fields in a whole program

The second attempt (2027-01-01) is in the compiler ([`backend/Loans.scala`](../../compiler/src/main/scala/fixed/backend/Loans.scala)).
It differs from the first in what it asks for and where it runs:

- **Every caller and every path.** The owner has a later use on each path after the last use of the cell, or is itself
  borrowed by the function. One path without such a use is enough to refuse.
- **Only a whole program.** `fixed ship` and `fixed link` of a source do it, and a release link of packages where their
  shipped bodies suffice (`spec/compilation_model.md` Rule CM8.7). A package compiled alone and a `--dev` build do not.
- **Nothing new at run time.** A lending cell is an ordinary frame cell, and the compiler emits no count for what it
  borrows. The runtime is unchanged, so the other frame cells pay nothing.
- **A proof and a checker first.** `formal/Fixed/Memory/Runtime/Lent.lean` proves for the model that what is lent lives as
  long as its owner. The checker of counted code accepts such a cell only while each owner lives, and refuses an owner
  that is dropped early and a loan that escapes.

Over the 56 programs of `bench` the code of two changes: `rstr` and, by one cell of 1,164, `mri_sense`. In no other
program, and in none of the scans but that one, does a frame cell meet a heap reference that its owner outlives. The
gain is therefore real for the pattern and absent from the programs of that day. Since then `bench/runtime` has
[programs that contain it](#programs-with-borrowed-fields).

| `rstr` | Before | After |
|---|---:|---:|
| Heap / frame cells | 2,000,002 / 0 | 2 / 2,000,000 |
| Duplications | 2,000,000 | 0 |
| Instructions | 200.4 M | 115.4 M (-42%) |
| Time, ms | 15.8 | 8.1 |

**Packages.** A cell of a library's function borrows from its callers in other packages too, since a release link compiles
the packages as one program ([below](#fusion-across-packages)).

### Fusion across packages

A package that exports stages over codata, and a client that puts them together, were linked as they were compiled: each
element went through a closure and a cell for each stage. A release link now compiles a program from the Core of its
packages before fusion, whether they have codata or not ([`backend/Early.scala`](../../compiler/src/main/scala/fixed/backend/Early.scala),
[`backend/Instances.scala`](../../compiler/src/main/scala/fixed/backend/Instances.scala)). That Core is generic and has
no types, so the packages also ship what the later passes ask of a type, by its name.

`std.stream`, compiled once as a package of its own, with three clients (`fixed link` in release mode, 2027-01-01):

| Client | Linked as compiled | Fused | One source |
|---|---:|---:|---:|
| `numbers`: cells | 3,500,263 | 3 | 3 |
| `numbers`: instructions | 543.8 M | 4.226 M | 4.226 M |
| `records`: cells | 7,250,056 | 750,002 | 750,002 |
| `records`: instructions | 1,326.8 M | 207.6 M | 207.6 M |
| `series`: cells | 6,000,081 | 3 | 3 |
| `series`: instructions | 1,307.4 M | 9.477 M | 9.477 M |

The cells left in `records` are the strings that the program makes.

Four programs without codata, each with its data and functions in a package and its `main` in another, in instructions:

| Program | Linked as compiled | Compiled as one | One source |
|---|---:|---:|---:|
| `points` | 84.9 M | 43.5 M | 43.5 M |
| `rbset` | 986.9 M | 412.7 M | 381.1 M |
| `rstr` | 115.2 M, by lending alone | 115.2 M | 115.2 M |
| `median_filter` | 739.3 M | 728.0 M | 617.9 M |

Two things kept the third column above the fourth. In `rbset` the list of keys crossed the edge between the packages and
was built there: lists fused only before a package shipped its Core. In `median_filter` the filter has to check positions that
`main` proves in range when it is in the same source.

**Lists.** A release link now fuses these too ([`backend/LinkFusion.scala`](../../compiler/src/main/scala/fixed/backend/LinkFusion.scala),
item 62 of the [implementation plan](implementation-plan.md)). It does not need the Core from before lists fuse: a call of
`unfold`, `map` or `fold` that found no partner in its package is still in the Core that the package ships. What the link
lacked is which functions those are and the shape of their data, and a package now ships that.

Peak memory of a fold over 5,000,000 numbers that crosses two packages, the same output each time:

| Program | Before | Now |
|---|---:|---:|
| `sum(upto(n))`, both of the library | 154 MB | 10 MB |
| `upto(n)` of the library, folded in the application | 154 MB | 9 MB |
| `sum(indices(n))`, `sum` of the library | 154 MB | 9 MB |

**At the importer.** Since 2027-01-02 the compile of a package does the same with `--fuse-imports`
([`backend/ImportFusion.scala`](../../compiler/src/main/scala/fixed/backend/ImportFusion.scala), Rule CM7.3.a of
`spec/compilation_model.md`), for links that do not compile the program as one. The same three programs in a `--dev` link
take 10 MB with the option and 159 MB without it, and print the same. For the third one, a compile of the application
takes 145 ms with the option and 141 ms without it, and its `--dev` link 83 and 81 ms (medians of 28, one warm JVM on four
cores).

**Functions that a link cannot compile.** Since 2027-01-02 they stay as their package compiled them, and the rest is one
program (Rule CM8.7). `sum(upto(5000000))`, both of a library, in a program that also calls a `fip fn` of it:

| Release link | Peak memory | Run | First link, in a new JVM |
|---|---:|---:|---:|
| every package as compiled, as before | 163 MB | 64 ms | 1.6 s |
| all but the `fip fn` as one program | 15 MB | 2 ms | 2.7 s |

The link takes longer because it compiles the program, as for any program that it compiles as one. The code that it compiled
is one unit for `clang` there, not one for each package, so an edit compiles all of it again.

**Checks in a package linked as compiled.** Since 2027-01-02 a failed check of a package aborts, as another package may
handle it (`spec/effects.md` §3.6, "Compilation"). At first its code asked the runtime after each check whether the program
was aborting. Now a failed check branches straight to the way out of its function, and nothing is tested where the check
holds ([`backend/EmitChecks.scala`](../../compiler/src/main/scala/fixed/backend/EmitChecks.scala)). A library that only
sums 3,000,000 numbers of a list and loops 100,000,000 times over a checked sum, in a `--dev` link (25 runs of each in
turn, on a noisy machine):

| Compiler | Median | Fastest |
|---|---|---|
| before failed checks aborted | 303 ms | 214 ms |
| with a test after each check | 580 ms | 424 ms |
| with the branch | 299 ms | 218 ms |

Time to compile and link `numbers` (`bench/packages/times.py`, 10 rounds, median of each step, mean over the steps, on a
busy machine), as a ratio to the compiler before. The control is a second copy of the compiler before:

| Step | Now | Control |
|---|---:|---:|
| Compile of a package | 1.04 | 0.97 |
| Compile of the application | 0.99 | 0.89 |
| Link | 1.02 | 0.93 |

The control is up to 11% from 1, more than any difference of the new compiler, so these times show no cost and exclude
only a large one. The instructions in the table of four programs are not measured again: the machine has no `perf`.
`FusedListsSuite` has a program for each form that fuses, and for each that is still built.

A public function that this cannot compile again stays as its package compiled it: a `fip fn`, one with
a lane, or one that calls such a private function. `PartialLinkSuite` has a program for each form. A program is linked as before where `main` itself is such a function, or where the compiled code that stays captures a
continuation or prints a value by its witness. `FusedLinkSuite` compares each supported form with the same sources in one package, by
output, cells, counts and reuse, and has one program for each refusal. `RelinkSuite` has programs without codata.

`clang` then compiles the program in a part for each package, which inline from each other, so that a later link can use
the parts again ([step 7 of incremental compilation](incremental-compilation.md#step-7-a-release-link-that-uses-its-work-again)).
The tables above are of one module; the numbers of parts are there.

#### Programs with borrowed fields

Four programs of `bench/runtime` (2027-01-01) show what the pass gains and where it stops. `LoansSuite` pins their heap
cells, frame cells, `dup`s and `drop`s, so an optimisation that is lost fails a test. "Off" is the compiler of `3f87ccf6`
with this pass switched off. `d8ae99c0`, the last commit without it, gives the same counts for the three programs that it
can build; it has no `std.stream`.

| Program | Heap cells, off and on | Frame cells | `dup`s, off and on | Instructions | Cycles |
|---|---:|---:|---:|---:|---:|
| `stream_names` | 9,022,503 → 22,503 | 9,000,000 | 9,010,998 → 10,998 | 783.8 M → 297.8 M (-62%) | -70% |
| `folders` | 689,204 → 33,404 | 655,800 | 874,400 → 0 | 297.1 M → 322.5 M (+9%) | -8% |
| `scopes` | 1,200,015, the same | 0 | 6,400,000, the same | 520.8 M, the same | 0% |
| `fields` | 1,900,002, the same | 0 | 0 | 271.7 M, the same | 0% |

Medians of 15 runs in random order, pinned to one core of an AMD Ryzen AI MAX+ 395 that was busy with other work. The
builds by `d8ae99c0` run the same instructions as those with the pass off and differ from them by up to 4.5% in cycles:
that is the noise.

- **`stream_names`** filters a stream of users, each with a list of three names that is read twice. The list is
  `[u.login, u.full, u.mail]` and its readers are folds, as the language asks.
  Since then its 10,998 `dup`s are gone too: two parameters of the fused loop that hold the same value are one
  ([streams](streams.md#lanes-without-chunks)).
- **`folders`** walks a tree and carries the names of the folders above. Nothing is counted any more, yet the program
  runs more instructions: a heap cell comes from the free list in a few, while the walk now saves and restores the frame
  at each entry, for the files too, which build no cell.
  **Gone since (2027-01-02):** a path that built nothing on the frame does not reset it, and the files are such paths. The
  program runs 250.5 M instructions, 22% fewer than in the table and 16% fewer than without the pass, and 16% fewer
  cycles than without it (25 runs in random order). No other program of CI outside imaging changed.
- **`scopes`**, an interpreter, is refused. Its `let` evaluates the body in tail position, and a frame cell would have to
  outlive that call. The bindings of its `sum` are in no tail call, but go to the same parameter of `eval`, which the
  `let` stores in a cell on the heap, so they are refused too.
- **`fields`** splits lines. No one but the list keeps a field, so the cells own the texts, and must.

Twenty-two forms of these and similar programs were tried. What else refused a cell:

- **The derived `fold` of a program's own recursive type.** Read by `trail.fold(…)` rather than by a recursion, the
  trail of `folders` is kept in the cells that the general fold builds. That is refused, and the fold itself makes
  1,541,840 cells more in 20 rounds. A `List` has no such cost.
- **The last use of a table.** A stream that reads a list of users which its caller does not use again frees it on the
  way, so nothing outlives the cells. The same pipeline run in rounds, as here, lends.
- **A stream in a stream.** Requests made by `flatMap` from a list of users and one of paths, each checked against a
  list of texts that is built from the request, lend nothing: the loop owns the texts that it carries, and no later use
  follows the check on every path. Made from the paths alone, without `flatMap`, the same pipeline lends all its cells.

Two more refusals were needless, and are gone since (2027-01-01):

- **A tail call to a function that leads back, though not by tail calls.** With a folder's own block left out, the walk
  ends in `entries.fold(0, …)`, whose step calls the walk again. The recursion never ran in constant stack, as the step
  adds to what the walk returns. The rule asked only whether the call leads back; `Loans.jumps` now asks whether calls in
  tail position alone do.
- **`text.bytes()`.** It returns its argument, so a text read from a cell counted as leaving, even in
  `t.bytes().size()`. One reader that takes the length of a name kept all cells of the program on the heap. `Forwarders`
  now puts the argument in place of a call that only gives back a reference, but not of a
  `fip fn` nor in what one reaches, whose verdict is the source's.

| Form | Heap cells before | after | Instructions |
|---|---:|---:|---:|
| the walk that ends in a fold, 20 rounds | 98,444 | 32,864 | -6.3% |
| three names per user, with the length of each | 909,603 | 9,603 | -43.4% |

Both are counted with `--stats` and one lane. The other 21 programs, `stream_names`, `folders`, `scopes` and `fields` among
them, keep their cells and counts. A walk now keeps its frame while the fold runs, so a deep tree takes more native stack
for each level than before.

## Fields of a one-word record

A pair of two `u32` is one word (`spec/compilation_model.md` Rule CM3.5). A loop that has such a pair as its state joins
the fields at the end of a round and takes them apart in the next. LLVM does not remove this. A prototype gave each field
a parameter, in a function that only reads the record and calls itself with a new one. Of the programs of `examples` and
`bench`, 7 loops in `bench/languages/{kernels,search}.fixed` and `bench/programs/scalar/scale.fixed` have this form.

| Program | Instructions, millions | Time, mean of placements |
|---|---:|---:|
| GCD, 1,000,000 pairs | 124.3 to 97.4 | -7.5% (8) |
| GCD, without the first round apart | | -2.5% (8) |
| Search-tree shapes, 18 keys | 544.0 to 495.4 | -2.7% (16) |
| Search-tree shapes, 17 keys | | -1.3% (16) |
| Integer recurrence | 64.2 to 64.2 | +1.2% (8) |
| Generator | 113.6 to 113.6 | +1.1% (16) |

One build of the shapes was 14.6% faster and another 13.1% slower, from placement alone. GCD is one chain of divisions,
and they take the time. No loop became one that LLVM can vectorize. A pass for one benchmark is not worth its code.

## Checks that stay

The counts of `registration` cannot exceed the number of pixels, but only an invariant over the whole histogram says so:
`ofSize(1024)` bounds its length and not its counts. The sum of `temps` has no bound at all. Before any proof was tried,
the LLVM code of both programs was built with the overflow flag of each checked addition and product replaced by
`false`. That is unsound, and only a probe of what these checks cost here:

| Program | checks removed | Time, mean of placements | Fastest placement |
|---|---:|---:|---:|
| `registration`, 256 | 8 | 142.0 to 142.1 ms, +0.1% (6) | 138.0 to 140.3 ms |
| `temps`, 2,000,000 | 4 | 2.98 to 3.27 ms, +9.8% (8) | 2.97 to 3.24 ms |

A first run gave +5.0% (4) for `registration` and +9.7% (8) for `temps`. So with these inputs, this compiler and this
processor, the programs are not faster without the checks, and `temps` is slower. That is an observation and no bound: a
proof would also change what LLVM knows (`nuw`, ranges), and layout and other optimisations may act together with it.
LLVM's report lists no vectorized loop for `temps`, with or without the checks. It was not reason enough to build the
proofs, so the checks stay.

## Vector settings

LLVM joins equal operations next to each other into vector operations (SLP). The same LLVM code of each kernel was built
with this on, as `fixed ship` does, and off, for the portable target. Times are means of 4 placements, with one lane.

| Kernel | with SLP, ms | without, ms | |
|---|---:|---:|---:|
| `sirt` | 276.8 | 297.7 | +7.5% |
| `phantom_fbp` | 214.9 | 228.1 | +6.1% |
| `phantom_cone` | 283.2 | 292.0 | +3.1% |
| `mri_sense` | 186.3 | 183.7 | -1.4% |
| `filter_grid` | 29.1 | 26.0 | -10.5% |
| `filter_chain` | 28.6 | 25.2 | -12.0% |

The projections gain and the filters lose. LLVM has no setting for this on one function, and `fixed` gets no new
switch, so the setting stays. No order of a sum, no comparison and no handling of NaN or -0 was changed for speed.
`walnut_fdk` and `lodopab_fbp` need data that is not in the repository and were not part of this.

## One store of proofs per compile

A range goal is decided once per compile (`spec/effects.md` Rule E3.6.e). It was not: where the types show that an
`unfold`, a `para` or a tested function needs another form ([`typer/Unfolding.scala`](../../compiler/src/main/scala/fixed/typer/Unfolding.scala)),
`TyperPhase` types the whole unit again, and each time started with an empty store of results. The store now lasts for
the whole compile, as it did for the rounds of one form. A goal is looked up by all that its proof reads, under one
budget and one prover, so the result is that of a proof made again. Its counterexample keeps its values, so the messages
are the same. Nothing is kept between compiles, and `props.lock` holds what it did.

The same change reached `main` on its own as `00ca525c`, with a test that `Prover.prove` gets no goal twice
(`RequirementSuite`). The merge keeps that code and both tests.

Of the 43 programs of `examples`, `bench/imaging` and `bench/runtime`, six are typed again and asked the prover again:

| Program | goals decided | decided again | time to decide them again, s |
|---|---:|---:|---:|
| `mri_sense` | 568 | 706 | 8.0 |
| `walnut_fdk` | 276 | 224 | 2.5 |
| `lodopab_fbp` | 74 | 41 | 0.3 |
| `02_collections` | 20 | 41 | 0.2 |
| `inversions` | 14 | 14 | 0.1 |
| `01_basics` | 6 | 6 | 0.0 |

The time of a check, the median of 5 interleaved runs of each compiler. "Edited" is a changed divisor or size with the lock
of the program before the edit. Messages and locks were equal in every run.

| Program | first check, s | edited, s |
|---|---:|---:|
| `mri_sense` | 32.57 to 26.44 (-18.8%) | 39.42 to 26.90 (-31.8%) |
| `walnut_fdk` | 15.74 to 13.14 (-16.5%) | 10.23 to 9.98 (-2.5%) |
| `lodopab_fbp` | 6.80 to 6.73 (-1.1%) | 6.15 to 6.01 (-2.3%) |

A check with the lock still decides goals that only an early round of typing has, since the lock holds those of the last
round. A store that outlives a compile would answer them, but the compiler has no process that does, and to record them
in `props.lock` would fill a reviewed file with goals of no final program. Neither was built.

## One visit of each function for its depth

The weight of a clone request grows with the number of loops about its caller (`spec/compilation_model.md` Rule CM5.4).
`Versions.depths` found that number by following every path from a function through the closures and the loops in its
code. Where closures share code the number of paths is exponential, so two packages did not finish:

| Package | before | after, s |
|---|---:|---:|
| `modes/std_stream.fixed`, with `std.stream` as a package of its own | stopped after 600 s | 15.1 |
| `modes/bit_set.fixed`, as a package | stopped after 45 s | 20.5 |

Of several paths to a function the last in the code gave its depth. A search that takes the last way first, and each
function once, comes upon that path: what it has visited before cannot lead to the function without what it is now in.
So the depths, and with them the clones, are as before. `DepthsSuite` compares them with the old search on 20,000 small
graphs, with cycles and shared closures.

## All changes together

56 programs of `bench` with 89 inputs were built before and after all changes. Every answer is the same. These builds
are of `54946628` and `d260afcb`. `lodopab_fbp` and `walnut_fdk` stop at once without their scan data, which is not in the
repository, so they are compared for size alone here. `beer_lambert` was run without its input, too.

The three were then run with their input, the scans from a local copy and the counts of `beer_lambert` made by its
generator. Both builds print the same, within 1e-9 of what is expected. Median CPU time of 9 pairs of runs in random order
on one processor, after a warm-up; these are not part of the counts and times below:

| Program | before, ms | after, ms |
|---|---:|---:|
| `beer_lambert` | 41.61 | 41.64 |
| `lodopab_fbp` | 663.84 | 663.32 |
| `walnut_fdk` | 2126.84 | 2125.48 |

| | Result | Budget |
|---|---:|---:|
| Program text, geometric mean | -1.1% | |
| Program text, largest growth (`runtime/fresh_map`) | +2.4% | +5% |
| Peak memory of a program, largest growth (`imaging/octree_cast`) | +2.2% | +5% |
| Time to build in a warm process, geometric mean of 12 programs | -7.0% | +3% |
| The same, slowest against before (`runtime/nat_loop`) | +2.9% | +10% |
| Memory allocated by the build, largest growth (`runtime/rbset`) | +19% | none set |

No run executes more instructions than before by 0.02% or more. These execute at least 5% fewer. The times are medians of
9 rounds of CPU time of one build each, so the table shows direction and size; the sections above have the exact comparisons.

| Program | Instructions | Time |
|---|---:|---:|
| `comparison/subset-sum/effects` | -91.3% | -85.9% |
| `comparison/continuations/effects`, `fork` and `pruned` | -77.3%, -80.1% | -71.2%, -70.6% |
| `comparison/continuations/extended/effects`, workloads 3, 7 and 8 | -80.3%, -67.7%, -32.2% | -59.8%, -67.1%, -5.1% |
| `comparison/bitops/queens/queens_lowbit_handlers_tabulate` | -58.7% | -46.4% |
| `runtime/nat_loop` | -37.2% | -31.4% |
| `languages/kernels` and `comparison/scale`, decimal | -28.7%, -28.4% | -12.5%, -22.0% |
| `runtime/rbset` | -26.8% | -20.1% |
| `runtime/generic_chain`, `runtime/list_pipeline` | -10.0%, -5.5% | -7.4%, -9.6% |

Eight programs looked 3% to 16% slower in that run. Over 8 placements each is within 2% of before, and four of them
have the same code to the last instruction.

Changes that could affect each other were also built with one of them switched off:

- Helpers and recursive inlining, on six tree and pair programs: `rbset` gains only with both, because the copy of the
  insertion is what a helper is put into. The others keep their counters.
- Direct handlers with `--no-ownership-clones`, `--no-frames`, `--no-recursive-inline`, `--no-specialise` and
  `--no-flat-values`, on 23 programs: all answers agree. Without recursive inlining, what follows an operation is not in
  one place, and the large programs keep their continuations.
- Vector kernels, `queens` and `histogram_native` on one and four lanes: no difference above 2%, but for `queens` with
  handlers, which takes 45% and 46% less time.

## Work on the prelude done once

Between `d8ae99c0` and `3f87ccf6` the build of 12 programs in a warm process became about 7% slower. Allocation by the
JVM, which is steady, was compared merge by merge. Two merges account for nearly all of it: #74 (`std.stream`, about 17
MB for each compile) and #77 (`Decimal64` and `Rounding`, 26 to 40 MB for a small program). Neither feature is slow. The
compiler did work in proportion to the whole prelude where once was enough, and typed in more rounds than it needed.

What changed, with no feature removed:

- `Ownership` takes the walks of the prelude's functions from one analysis for each process (`Ownership.prelude`). A
  program in which a data type has a release still walks the prelude, since a release may change what the walks find.
  A bound in the prelude, such as `is Result of (ParseError, N)`, can stand for a type of the program's. The functions in
  which one does, or that call such a function, are walked again (`Analysis.again`).
- `Totality` does not prove again that the prelude's functions that call themselves end. `ProductsSuite` proves it.
- `OwnerReads.erased` builds no new type where a type has no read of an owner.
- When a program is typed again for its anonymous results, the effects removed from rows stay removed. Without that the
  rounds that remove them ran twice. If it gives an error, the program is typed as before.
- A round that removes an effect also takes it from the tables of the next round, which saves a round.
- The functions of `prelude.fixed` stand before their callers. Each level of calls to a later function cost one more
  round over the whole prelude: `Decimal64` had raised these from 3 to 7. A test in `ProductsSuite` names such a call.
- Rounds end when one solves no type that the round before had not, as `spec/effects.md` Rule E3.6.e has it. The compiler
  asked that both solve the same types, and so typed the prelude a third time after a round that solved fewer. It is 2 now.
- A call takes the effect summary table that this round found for its callee, as the same rule has it, and that of the
  round before only where there is none yet (`TyperState.tableOf`). It was the other way round, so what a round learnt
  of a recursive function went up one level of calls in each round. `continuations/extended/effects` took 5 rounds and
  takes 2. A test in `EffectTableSuite` has such a chain.
- A range goal that a later round asks for again is looked up as it is, and not numbered, printed and hashed first.

Medians of 15 rounds in random order (7 for `filter_chain` and `queens`, 3 for `mri_sense`), on four fixed processors of
a shared machine that others used at the time. Base is `main` at `fbca6f18`, and "after" is this work merged with it. The
sources are those of each commit. Changes are the medians of the ratios to `d8ae99c0` in each round.

| Program | Base, time | After, time | `d8ae99c0`, MB | Base, MB | After, MB |
|---|---:|---:|---:|---:|---:|
| `runtime/rbset` | +3.7% | +0.6% | 187 | 236 | 183 |
| `runtime/nat_loop` | +8.2% | +3.7% | 103 | 172 | 120 |
| `runtime/generic_sum` | +16.5% | +5.5% | 186 | 288 | 215 |
| `runtime/strings` | +11.1% | +2.5% | 103 | 168 | 111 |
| `runtime/tree_twice` | +14.4% | +4.9% | 148 | 231 | 163 |
| `languages/kernels` | +14.5% | +8.2% | 118 | 191 | 139 |
| `comparison/subset-sum/effects` | +16.0% | +4.0% | 108 | 184 | 132 |
| `comparison/continuations/effects` | +44.6% | +26.0% | 129 | 235 | 155 |
| `comparison/continuations/extended/effects` | +33.7% | +16.2% | 196 | 351 | 237 |
| `imaging/filter_chain` | +11.6% | -5.7% | 575 | 810 | 578 |
| `queens_lowbit_handlers_tabulate` | -3.2% | +0.6% | 5,264 | 5,279 | 5,408 |
| `imaging/mri_sense` | +9.0% | -31.5% | 14,699 | 16,157 | 8,551 |
| Geometric mean | +14.4% | +2.0% | | | |
| The same without `mri_sense` | | +5.8% | | | |

**What is left.** `continuations/effects` was 5.6% above `d8ae99c0` on `main` at `dc6e774e`, and the mean 0.6%. Then
[recursion through a partner](#recursion-through-a-partner) came, which makes the program faster and its LLVM code 1.8
times as long (1,349 to 2,434 lines), and clang needs 68% more instructions for it. A second run on a busier machine gave
22.3% for it, and 26.2% for `continuations/extended/effects`.

`continuations/extended/effects` was 14.7% above before that. Since #89 (decimal literals) a call that
performs `Overflow` or another arithmetic effect under a condition has an entry in the table of its function, which each
caller tries to prove (`EffectTables.call`). The prover decides each goal once in a compile, and the first time is most
of the cost that is left there.

The LLVM code and the messages of 375 programs of `bench`, `examples` and the test corpus are those of the base, but for
line numbers of the prelude in seven of them. The binaries of the 55 benchmark cases are the same to the byte.

**A first compile** in a new process types the prelude too, unless the compiler is the native image, which has the typed
prelude in it ([step 2](incremental-compilation.md#step-2-the-compiler-as-a-native-image-with-the-typed-prelude-in-it)).
At `580ad190` typing it allocated 1,063 MB, with this work 412, and in `d8ae99c0` 420. Medians of `fixed ship`, 7 runs on
the JVM at `dc6e774e`, and 15 of the native image, which was measured at `580ad190` only:

| Compiler, program | `d8ae99c0`, 10^9 instructions | Base | After | Time, base | Time, after |
|---|---:|---:|---:|---:|---:|
| JVM, `runtime/nat_loop` | 79.1 | +74.9% | +19.7% | +54.7% | +25.2% |
| JVM, `imaging/filter_chain` | 118.1 | +53.2% | +16.5% | +42.4% | +20.9% |
| Native image, `runtime/nat_loop` | 2.1 | +26.7% | +7.7% | +15.7% | +2.3% |
| Native image, `imaging/filter_chain` | 8.3 | +29.9% | +9.3% | +25.6% | +8.4% |

**CI compares allocation** of each build, and of the first one in a JVM, with the commit before the change, and blocks
more than 5% ([the performance gate](../../bench/comparison/README.md#the-performance-gate)).

**Long lists in one function.** Build time in a warm process at `dc6e774e`, ms, for 50, 100, 200 and 400 cells:

| Form | `d8ae99c0` | Base | After |
|---|---|---|---|
| `[0, 1, ...]` | 196, 238, 294, 436 | 223, 262, 310, 473 | 200, 241, 286, 446 |
| constructors written one in another | 207, 252, 361, 805 | 247, 311, 455, 1,009 | 227, 286, 416, 920 |

The second form doubles or more from 200 to 400 cells in all three compilers. At 400 cells it is 25% slower in the base
than in `d8ae99c0`, and 14% after this work; the cause was not looked for.

## Hosted comparison after the merge

The [base run](https://github.com/Constructive-Programming/fixed/actions/runs/53005260249)
used `6073fd21` on an AMD EPYC 9V74. The [PR run](https://github.com/Constructive-Programming/fixed/actions/runs/53045885717)
used `3a2af4a1` on an AMD EPYC 7763. Each native job checked 2,457 samples over 21 rounds. The two
jobs ran on different machines. To compare a row, choose the external implementation with the lowest median
wall time on the PR runner. Within each job divide Fixed’s wall time by that peer’s in each round and take
the median. A ratio below one favors Fixed. The median ratio can differ from the ratio of the two medians.

Fixed’s ratio was below one in 22 of 43 rows with a peer, up from 20 against the same controls. Two more
rows measure `foldSetBits` without a peer. Cases at different lane counts and alternate implementations
are separate rows. There is no single speedup for the suite.

| Case, one lane | Peer | Base ratio | PR ratio | Fixed on PR, ms | Peer on PR, ms |
|---|---|---:|---:|---:|---:|
| Subset sum, effects | Goose | 13.91 | 1.92 | 43.06 | 22.93 |
| Subset sum, direct | Goose | 1.71 | 1.65 | 37.83 | 22.93 |
| `rbset` | C | 1.25 | 1.00 | 86.67 | 84.98 |
| `nat_loop` | C | 1.27 | 1.15 | 10.33 | 8.96 |
| Decimal | Goose | 1.18 | 1.13 | 59.11 | 52.39 |
| `octree_cast` | C | 0.89 | 0.97 | 261.97 | 269.40 |
| `phantom_cone` | C | 1.10 | 1.17 | 349.01 | 298.46 |

The handler version of subset sum dropped from 12,579,999 heap allocations to 2. `rbset` went from
3,607,321 to 200,002 and decimal from 4,000,002 to 2,000,002. The middle half of the `rbset` ratios
on the PR runner spanned 0.98 to 1.04. Treat that as a tie. The two largest increases relative to peers were `octree_cast` (+9.1%) and
`phantom_cone` (+5.9%). Locally both compilers emitted identical LLVM IR after normalizing source paths
for each kernel. Over 21 interleaved pairs on one core, median CPU time changed from 239.61 to 239.59 ms
and from 276.76 to 275.21 ms respectively. The hosted differences did not reproduce here.

On the same local machine, warm compile and link time fell 2.8% in the geometric mean of 12 programs
against `6073fd21`, which already includes proof reuse. The three handler builds took 12.7% to 19.8% less
time. The largest increase was 8.2% on `languages/kernels`, within the 10% limit. A separate 31-pair repeat
of three variable builds measured `kernels` at −1.1%, `strings` at +1.7% and `filter_chain` at −0.6%.
The compiler allocated 156.7 to 186.9 MB while building `rbset` (+19.3%). These are cumulative JVM allocations,
distinct from the runtime counters above.

To repeat the hosted run, dispatch the Benchmarks workflow on each revision with 21 rounds and an empty
filter. The native artifact includes the raw samples, per-program counters and toolchain information.
Both published summaries matched a fresh call to `summarize` in [ci.py](../../bench/comparison/ci.py).
The front-end job measures individual phases. Its timings also vary between runners, even for the scanner
and parser, whose sources are identical in the two revisions.

## Recursion through a partner

Base `6b9cb7c6`, on an AMD Ryzen AI Max+ 395. The figures are in
[recursion-2027-01-01-walks.md](../baselines/recursion-2027-01-01-walks.md).

On the hosted runner Goose won both subset sums. Its C was built here with and without each of two things: the tests for
a leaf that Goose writes before a call of itself, and GCC's recursive inlining. Either one gives the gain. Without both
the program runs 307 million instructions, with one of them 263 or 235. With Goose's tests, GCC inlines no recursion
here. Clang does neither for Rust or for Fixed.

`RecursiveInline` was to do this for Fixed, and skipped both programs for two reasons. Neither calls itself directly: the
closure of the `fold` calls itself through the function that dispatches it, and the code after an operation through the
copy that it is of. And both pass on a part of a list, which the pass refused. Now the body of such a partner first takes
the place of its calls. For such a function, parts of a list or a tree are allowed, and each call left over tests for a
leaf. The pass therefore runs after `LocalClauses`, which makes the second kind of partner, and still before counts.

Tried and refused:

- Expansion without the tests for a leaf: 370 and 386 million instructions, more than the base. How many calls it saves
  depends on the depth modulo the levels expanded.
- Expansion of every walk of a tree, also one that calls itself directly (from `kryptt/inline-tree-walks`). On one lane
  `bintrees` and `scratch_tree` gained 15% and 17%, but `bintrees` lost 36% on four lanes, and the report no longer said
  why two calls run in order (Rule Q5.13.d).
- Forks at all levels of the joined subset sum, without the tests for a leaf: text +28.8%, and slower on one lane.

The direct program had been 15% faster here and 6.8% slower on the hosted runner from `d8ae99c0` to `3f87ccf6`. Its hot
function is the same to the last instruction in both and only starts at another address. Over 8 placements both versions
have the same times, 36 to 39 ms, and 43 to 48 ms where the function starts 32 bytes into a cache line. It was placement.
