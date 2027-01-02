# Flat values

**Status: steps 1 to 3 done 2026-12-27, the ownership of arrays 2026-12-28, arrays of any element (step 4) 2026-12-29.** Every value has the size its type has, in code for one type, in generic code and across packages. This is the default (owner's decision of 2026-12-27); `--no-flat-values` turns it off for measurement. Open: the TODO below.

**Spec:** `spec/compilation_model.md` Rules CM3.8 (every value has a known size) and CM3.9 (flat values); `spec/memory_management.md` Rules MM3.1, MM7.3, PR3.1 and PR6.2. **Decision:** `docs/decisions/P2-baseline-and-clones.md`, "Decision 2 reversed". **Model:** `formal/Fixed/Layout.lean`, `formal/Fixed/Address.lean`, `formal/Fixed/Memory/Runtime/Flat.lean`.

## Why

The compiled code cannot hold a record of more than 64 bits as plain values. Such a record is a cell, and so is every `Maybe` or `Result` of more than 64 bits, also where the compiler has proved that it has one owner, does not leave its loop and keeps its size. LLVM sees a pointer to memory and nothing of those proofs.

Measured on `bench/programs/arrays/mri_sense.fixed`, `n` = 256, one thread, million user cycles. C takes 677. Each row is the program with its LLVM IR edited by hand; the result is the same in all.

| Form of the two butterfly loops | Cycles |
|---|---:|
| Today | 6220 |
| `set` keeps the grid's cell | 3900 |
| and does not write its width and height again | 3430 |
| and the cell of the two grids is kept too | 2830 |
| Records as values, no cell | 2150 |
| and the array is tested once, before the loop, for being held alone | 1740 |
| and no division for each element (a shift, right for this `n` only) | 1010 |

- To remove the tests of positions as well gains nothing more.
- Telling LLVM which memory does not overlap gains nothing.
- The program builds 460 million cells in place in a run. Among the other benchmarks the most is 2 million (`acc_loop`), so most programs will gain less, and some may lose. Step 2 measures them all.

## Rejected

- **A record is a value inside a function and a cell in closures, lists and generic code.** This was the first proposal. It needs a copy at each such border, and generic code can handle a record as its words because the witness says how many there are (owner, 2026-12-27).
- **Keep the cell and write only the fields that changed.** It gives 2830 at best, and flat values make it pointless for records. It may return for data that contains itself, whose cells stay.
- **Only the accumulator of a loop** (D9 of `phase-5.1-numeric-arrays.md`). The same work for one place.

## Steps

1. **Rule and model.** Done 2026-12-27.
2. **Layout and generic code.** Witnesses with a number of words, a map and the spare patterns; the marks; one function that computes a type's size, used for known types and, on witnesses, in generic code; the words of a field in cells, closures, records and variants; storage for values of more than one word in generic code; calls through closures and tables. Tested with `--no-specialise`, where all code is generic. Its parts:
   - **2a. The size of a type.** Done: `Size.scala` for known types and `runtime/fixed_rt_shared.h` for witnesses. `formal/Layouts.lean` prints 703 types with their sizes from the model, and the compiler's tests and both runtimes compute them again.
   - **2b. Known types.** Done: a pass (`FlatValues.scala`) gives each word of a known flat value a variable, so that the later passes see only what they know. `Variants.scala` writes and reads which variant a value is, and `EmitWords.scala` has the IR of words that travel together.
   - **2c. Generic code.** Done: a value of unknown size is a slot or the address of its words (`EmitSlots.scala`), an instance of a data type at a type parameter is built and read by the runtime from its witness (`fx_w_data`, `fx_data_*`), closures and tables get the place for their result, and packages pass such values to each other.
3. **Known types.** Done and measured, below: one variable for each word, for arguments, results and loop variables.
4. **No test for an array that the code owns.** Done 2026-12-28, below. Arrays of records (D8, step 3, of `phase-5.1-numeric-arrays.md`): done 2026-12-29, for every element type but a resource. An element of several words takes 8 bytes for each; one with references is described once, in the array's header (`spec/memory_management.md` Rule MM16.3). `FlatValues` makes one access for each word, so a loop over an `Array of V3` has no record in it, and a `tabulate` of records or strings runs in lanes. Generic code reads and writes through the element's witness. Narrow fields of such an element are not packed: a record of an `f64` and a `u8` takes 16 bytes, and one of three `f32` takes 24 where 12 would do. That could change by a measurement, as a task of its own (owner, 2026-12-29): an element would have a second, stored size beside its size in words, in the size algebra, the Lean layouts, the witnesses and the reads and writes of an element. `cons`, `tail` and copies would keep working, since they move whole elements. Model: `formal/Fixed/Memory/Runtime/Arrays.lean`.

Apart from these: `Grid.tabulate` by rows and columns, with no division for each element. Done 2026-12-28, for every array whose step takes its position apart ("Rows and columns" in `phase-5.1-numeric-arrays.md`): `mri_sense` takes 40 % fewer cycles for it, 1.95 times those of C.

## Measured

2026-12-27, all 31 programs of `bench/runtime` and `bench/imaging`, one thread, million user cycles, the least of two to five runs. The machine had other work, so a difference of 3 % says nothing. Results, and what each program frees, are right in all. The programs that are not in the table differ by 3 % or less.

| Program | Cells (`--no-flat-values`) | Flat (default) | | Instructions |
|---|---:|---:|---:|---:|
| `mri_sense` | 6355 | 2621 | −59 % | −47 % |
| `phantom_cone` | 1162 | 1126 | −3 % | −8 % |
| `strings` | 290 | 281 | −3 % | −1 % |
| `registration` | 555 | 555 | 0 % | −9 % |
| `lodopab_fbp` | 3000 | 2998 | 0 % | +2 % |
| `acc_loop` | 30.7 | 30.4 | −1 % | −23 % |
| `median_filter` | 501 | 530 | +6 % | 0 % |

- `median_filter` runs the same number of instructions, branches and wrong guesses. Its inner loop is the same but for the registers and for where it lies in memory, so the 6 % are not from the values.
- `mri_sense` builds 369 million cells in place where it built 830 million: those of its grids, which the code owns (step 4).
- `walnut_fdk` builds 11 cells on the heap in place of 10,821, `acc_loop` none in place of 2 million rebuilt.
- `mri_sense` with `n` = 128: 631 in place of 1655.

**The limit** (OQ-CM19, closed). With four words `mri_sense` takes 3411, 30 % more than with eight, since its record has six; with sixteen it takes 2618. No other program differs by more than 2 %. So eight stays.

**Arrays that the code owns** (step 4, 2026-12-28; one thread, million user cycles, the least of three to five runs, on a machine with other work, so the first column differs from the tables above):

| Program | Test at each write | No test where owned | | Instructions |
|---|---:|---:|---:|---:|
| `mri_sense` | 2626 | 2176 | −17 % | −30 % |
| `median_filter` | 517 | 461 | −11 % | −15 % |
| `filter_grid` | 110.7 | 110.2 | 0 % | −1 % |
| `filter_chain` | 107.7 | 107.8 | 0 % | −1 % |
| `registration` | 557 | 559 | 0 % | +3 % |
| `components` | 228 | 232 | +2 % | −4 % |

- The plan was one test before each loop. None is needed: the compiler already proved for cells that code owns them, and dropped their test, through calls and loops. A write to an array never entered that analysis. It does now (`spec/quantities.md` Rules Q4.1.b and Q7.2), so no rule speaks of loops, and an array that is not owned keeps its test at each write.
- That alone made `registration` 12 % slower. The result of `tabulate` did not count as owned, since the loop that fills the array hands back its own parameter, so a loop began in the version with the test and changed to the other after its first write. A call's result is now judged by what the call gives and not by the version it reaches.
- That helps cells too: a `map` over a list that `unfold` just built, not fused, reuses its cells without a test (`records` with `--no-fusion`: a million). In the default build of `docs/feature-matrix.md`, cut 4, no reuse is tested any more, and the derived `map` is as good as one written by hand (gap 32, closed).
- `components` gains no time: its test is always guessed right, and earlier work had taken it from 609 to 383 million instructions since the measurement by hand (`phase-5.1-numeric-arrays.md`).
- The compiler spends about 3 % of its own time on the new summaries (`mri_sense`).

**Generic code**, `--no-specialise`, which is what a package runs for a type it does not know:

| Program | Cells | Flat | | Instructions |
|---|---:|---:|---:|---:|
| `mri_sense` | 8868 | 2431 | −73 % | −73 % |
| `registration` | 561 | 554 | −1 % | −8 % |
| `tree_twice` | 260 | 273 | +5 % | +18 % |
| `bintrees` | 49.8 | 55.1 | +11 % | +42 % |
| `scratch_tree` | 50.0 | 58.5 | +17 % | +42 % |
| `generic_sum` | 105 | 167 | +59 % | +69 % |
| `pairs` | 29.2 | 49.0 | +68 % | +84 % |

The others differ by less than 6 %. Such code tests for each value of unknown size whether it is one word, and gives each call a place for its result. `pairs` also asks for the witness of a `Maybe of A` in each call. Specialised code, the default, pays none of this. It is the price of a known size in code that is compiled once, and what is left to win is to test a type once for a whole loop.

The first measurement of this table had `filter_grid` at 35 times its cycles. Two causes, both mended: the type `Raster of A` was held as one of unknown size, though it is two numbers and an array whatever `A` is, and the runtime looked for a witness in a table at each call. So a benchmark of generic code belongs to every change of layout.

The instructions of all 209 test programs that build were then compared, with flat values and with cells. That found two causes of slow code which no benchmark has, in the default build too:

- `growing_tables` calls a function at a larger type 100,000 times. Each type got a witness of its own, found in a list of all others: 5 s in place of 0.006 s. Types with the same layout now share one, and the program takes 0.008 s.
- `param_imm_loop` ran 9 times the instructions. The choice of copies did not count what a copy saves when it builds or reads a value of unknown size, though Rule CM5.4 says so, and one function stayed generic. It runs the same number now. With `--no-specialise` it runs 31 times the instructions, the worst case found: a loop that does nothing but build and match such values.

## What building it showed

- **A record can be of unknown size where every type argument is a plain number.** The pass refused a record given for a type parameter. That was not enough: a generic function on a list of `(T, u64)` took each pair for a cell, while its caller, which knew that `T` is `f64`, had stored two words. The program read garbage or crashed. A closure that is generic in its own type has the same border. Such code now reads the witness.
- **The analyses had to learn that words travel together.** Ownership, escapes, frames and lanes follow counted variables. The words of a result are one variable that is not counted, so what flowed through it was lost, and two fields that were one list were each updated in place. `CType.refs` says what a reference may flow through, and those analyses ask that.
- **A proof can order two calls.** `g(p.i)` may rely on a call whose result is another field of `p`. The record's cell showed that order to the pass that forks calls. Removing the cell removes it, so that pass asks the typer's record of what each proof relies on (`typer/Reliance.scala`, `backend/Proofs.scala`).
- **A side of a fork gives back several words.** The runtime no longer has to know which results are references: the compiled code puts each result in its place and frees it where nobody takes it.
- **A string on its own is lent as a record was.** A loop that only reads its first value and owns those of its later rounds made a lane change a count (`E113`). This was so without the flag too, for a parameter that is a string, and is mended for both (`spec/memory_management.md` Rule PR8.2.a).
- **Whether a field is in its cell must not depend on the fields before it.** The first rule filled a cell from left to right, so generic code would have needed the sizes of all fields to find the form of one. Now a cell of `n` fields has min(8, 32/n) words for each at most (`stored_alone` and `stored_fits`, `formal/Fixed/Layout.lean`).
- **Fields after one of unknown size have no fixed place.** Whatever named a slot by a number had to learn it: the reference map, holes, and the fields that a `match` moves out of a cell. The last was found by a test of counts, 2,997 where there had been none: such fields were counted once more and released again.
- **What generic code builds goes where the instance goes.** The runtime builds such an instance, so the escape analysis saw a call that keeps nothing. A cell could have been put on a frame that its record outlives (`modes/flat_escapes`).
- **A result of unknown size is written where the caller says**, and a function that hands on another's result has to pass that place on. Its own witness may be the wrong one: an adapter between packages does not know the callee's type.
- **More than two values that a call protects are nested pairs**, as a tuple has two elements. One of more was cut to two by the layout.
- **Generic code needs more stack.** Each place for a value of unknown size is eight words in the frame of the function. A generic `foldRight` that is a `match` took 208 bytes for each level, of which two such places are 128, so it ends at 40,000 levels in a stack of 8 MiB. With known types a level took 32 bytes, with cells and with flat values. It showed in the derived `foldRight` of a list type of the program, which relied on LLVM to make a loop of the recursion; LLVM does so only for a step like `+`, and not where the frame has a place. That member is a loop of its own now (`spec/type_system.md` Rule 7.4.l, `modes/part_folds`). A recursion that a program writes itself, and one over a tree, still takes the stack, which is 16 MiB now (`spec/memory_management.md` Rule MM6.5). On a GPU, whose stack is 64 KiB, `copies` of `modes/growing_tables` no longer reached 1000 levels (status 102); the test asks for 200 now.
- **CI has no GPU.** The device runtime lacked `uint32_t` and `uint16_t`, which the shared `fixed_rt_shared.h` uses, and `Gpu.onStack` did not see the new `alloca`s, whose names have dots. So no program built for a GPU until both were mended. `GpuSuite` on a machine with a device belongs to every change of the runtime or of the emitted memory.

## TODO

- [ ] **Bounds written as literals lower the count that layout reads.** `data Age: Age(years: u8 is below(151))` has 151 values, so its byte has 105 patterns to spare and `Maybe of Age` is one byte. The bound is read from the field's declaration alone, never from a verdict of the prover, which can change with a time limit. Only a range from 0 with a literal end counts at first, since the spare patterns have to be the numbers after it. Until then layout ignores refinements (`spec/reports.md` Rule RP4.3).

## Not settled

- **A conversion between types of one structure.** They have one layout (Rule CM3.9), so changing one into the other is no work for one value, as the compiler shows today: some moves between registers. For a container it is a loop: `xs.map((m) -> Feet.Feet(m.n))` rebuilds each cell of a list for the same words. A conversion that the compiler checks for equal structure could give the whole list as it is, as `coerce` of Haskell does. Haskell needed roles for it: a container may depend on what its element *satisfies*, as an ordered tree does on `<`, and then the conversion must be refused. Whether Fixed gets one is the owner's decision. Copies that specialisation makes for two such types could be one as well, but that saves little: of 1,406 copies in the benchmarks and some test programs 108 were alike, 3 % of the lines of IR.
- **Where a field of a variant goes.** The first place that fits, in the order of declaration, is simple and is the same in generic code. Another order of the variants can give fewer words.
- **Two large variants that leave a pattern in the same place** could do without a tag word. Not planned until a program shows the need.
- **A type of more than eight words with a small variant** is a reference to a cell of its large variant, and a mark for the others. So a `Maybe` of a large record adds nothing to it.
- **An abort's payload** of several words goes into a cell for the way to its handler.
- **A record with many references that is shared often** costs one count for each. If a benchmark shows it, the limit could count references more than other words.
- **A record type that is private to its package**, whose size an importer does not need today because it holds a pointer (Rule CM6.7, "any change to a private declaration"). Such a value crosses the border only as a choice point, so its size comes from the choice point's witness at link.
