# Flat values

**Status: started 2026-12-27.** The rule is in the spec and the Lean model is written (step 1). Of step 2, the function that computes a size is built (part 2a), and records at known types are their words behind `--flat-values` (part 2b, first half). The default is unchanged.

**Spec:** `spec/compilation_model.md` Rules CM3.8 (every value has a known size) and CM3.9 (flat values); `spec/memory_management.md` Rules MM3.1, MM7.3, PR3.1 and PR6.2. **Decision:** `docs/decisions/P2-baseline-and-clones.md`, "Decision 2 reversed". **Model:** `formal/Fixed/Layout.lean`, `formal/Fixed/Address.lean`, `formal/Fixed/Memory/Runtime/Flat.lean`.

## Why

The compiled code cannot hold a record of more than 64 bits as plain values. Such a record is a cell, and so is every `Maybe` or `Result` of more than 64 bits, also where the compiler has proved that it has one owner, does not leave its loop and keeps its size. LLVM sees a pointer to memory and nothing of those proofs.

Measured on `bench/imaging/mri_sense.fixed`, `n` = 256, one thread, million user cycles. C takes 677. Each row is the program with its LLVM IR edited by hand; the result is the same in all.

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
2. **Layout and generic code.** Witnesses with a number of words, a map and the spare patterns; the marks; one function that computes a type's size, used for known types and, on witnesses, in generic code; the words of a field in cells, closures, records and variants; storage for values of more than one word in generic code; calls through closures and tables. Tested with `--no-specialise`, where all code is generic. The change is behind a flag until step 3 is measured. Its parts:
   - **2a. The size of a type.** Done 2026-12-27: `Size.scala` for known types and `runtime/fixed_rt_size.h` for witnesses. `formal/Layouts.lean` prints 703 types with their sizes from the model, and the compiler's tests and both runtimes compute them again. A witness has its size.
   - **2b. Known types.** A pass gives each word of a known flat value a variable, so that the later passes see only what they know today. A function gives back several words. It comes before generic code because generic code meets known types wherever a program starts.
     - **Data types with one variant.** Done 2026-12-27, with `--flat-values`: `FlatValues.scala` (the pass), `EmitWords.scala` (the IR of words that travel together). See "What building the records showed".
     - **Data types with several variants.** Next: the tag in the spare patterns, the marks, a tag word.
   - **2c. Generic code.** Storage, copies and positions by witness; then closures and tables.
3. **Known types.** One variable for each word: arguments, results, loop variables. This is where the MRI kernel should reach about 2150. Every benchmark is measured before this is the default.
4. **One test for an array that a loop writes**, before the loop. Then arrays of records (D8, step 3, of `phase-5.1-numeric-arrays.md`).

Apart from these, and small: `Grid.tabulate` by rows and columns, with no division for each element.

## What building the records showed

Measured 2026-12-27 on `bench/imaging/mri_sense.fixed`, one thread, million user cycles, the same result in all:

| `n` | Cells (default) | `--flat-values` |
|---|---:|---:|
| 128 | 1655 | 631 |
| 256 | 6226 | 2618 |

The estimate by hand was 2150 for `n` = 256; what is left of the difference is not explained yet, and is for step 3.

Of the 219 programs of the corpus and of `bench/runtime`, 203 print the same with the flag and free all they build. The other 16 use a record in code that does not know its type, and are `B005` until part 2c. With `--no-specialise` as well, 161 print the same and 58 are `B005`; part 2c is done when none is.

- **A record can be of unknown size where every type argument is a plain number.** The pass refused a record given for a type parameter. That was not enough: a generic function on a list of `(T, u64)` took each pair for a cell, while its caller, which knew that `T` is `f64`, had stored two words. The program read garbage or crashed. A closure that is generic in its own type has the same border. Now code that lays out such a value is refused where it runs (`Immediates.sized`).
- **The analyses had to learn that words travel together.** Ownership, escapes, frames and lanes follow counted variables. The words of a result are one variable that is not counted, so what flowed through it was lost, and two fields that were one list were each updated in place. `CType.refs` says what a reference may flow through, and those analyses ask that.
- **A proof can order two calls.** `g(p.i)` may rely on a call whose result is another field of `p`. The record's cell showed that order to the pass that forks calls. Removing the cell removes it, as removing cells that are only read did before, so the same notes and marks keep it (`Relied.scala`).
- **A side of a fork gives back several words.** The runtime no longer has to know which results are references: the compiled code puts each result in its place and frees it where nobody takes it.
- **A string on its own is lent as a record was.** A loop that only reads its first value and owns those of its later rounds made a lane change a count (`E113`). This was so without the flag too, for a parameter that is a string, and is mended for both (`spec/memory_management.md` Rule PR8.2.a).

## TODO

- [ ] **Bounds written as literals lower the count that layout reads.** `data Age: Age(years: u8 is below(151))` has 151 values, so its byte has 105 patterns to spare and `Maybe of Age` is one byte. The bound is read from the field's declaration alone, never from a verdict of the prover, which can change with a time limit. Only a range from 0 with a literal end counts at first, since the spare patterns have to be the numbers after it. After step 3. Until then layout ignores refinements (`spec/reports.md` Rule RP4.3).

## Not settled

- **The limit of eight words** (OQ-CM19) is a guess.
- **Where a field of a variant goes.** The first place that fits, in the order of declaration, is simple and is the same in generic code. Another order of the variants can give fewer words.
- **Two large variants that leave a pattern in the same place** could do without a tag word. Not planned until a program shows the need.
- **A type of more than eight words with a small variant** is a reference to a cell of its large variant, and a mark for the others. So a `Maybe` of a large record adds nothing to it.
- **An abort's payload** of several words goes into a cell for the way to its handler.
- **`inspect` in generic code** of a record whose type is built from parameters: its computed witness has no printer. Printing its words as numbers is the least that works.
- **A record with many references that is shared often** costs one count for each. If a benchmark shows it, the limit could count references more than other words.
- **A record type that is private to its package**, whose size an importer does not need today because it holds a pointer (Rule CM6.7, "any change to a private declaration"). Such a value crosses the border only as a choice point, so its size comes from the choice point's witness at link. To be tested with two packages.
