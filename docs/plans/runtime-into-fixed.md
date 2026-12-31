# Moving the runtime into Fixed

**Status: accepted 2026-12-28, all seven steps built.** The owner asked for it on that day: the runtime has grown, and more of it has to move out and into Fixed itself. The owner took the order below whole, and decided D1 and D2 at the end.

## What there is

4,991 lines of C and C++: `fixed_rt.c` 2,579 (1,187 on 2026-12-20), `fixed_rt_gpu.cpp` 1,613, `fixed_rt_size.h` 528, `fixed_rt_decimal.h` 271. The prelude is 792 lines of Fixed.

| What | Host | GPU | Shared | Could be Fixed |
|---|---:|---:|---:|---|
| Heap, holes, data stacks, native stacks | 690 | 257 | | no: it is what Fixed's memory is made of |
| Lanes and forks | 531 | | | no |
| Witnesses, sizes, tables | 134 | 89 | 528 | no: generic code calls it for types it does not know |
| Aborts and suppressed failures | 361 | 270 | | not as a library; perhaps as code the compiler emits |
| Decimals | 54 | 87 | 271 | yes |
| Parsing and `trim` | 128 | 167 | | yes |
| `show` of numbers, `bool`, `char` | 62 | 118 | | yes |
| An exact decimal, for floats | | 177 | | yes, last |
| The packed array | 140 | 87 | | its reads and writes as emitted code |
| Members of `Bytes` | 21 | | | yes |
| Console, entry, counters, stops, diagnostics, strings | 345 | 262 | | the text of a diagnostic, perhaps |

The rows marked "yes" are about 1,080 lines, a fifth of the runtime. More than half of them are the same function written twice, once for the host and once for the GPU.

`docs/plans/phase-4.0-backend-slice.md` §4.4 already states the preference: a member is derived, else written in Fixed in the prelude, and a function of the runtime only where Fixed cannot say it. The rows above are where that was not followed.

## Why

- **One text for all targets.** A function in Fixed runs on the host, on a GPU and on a later target. Today the GPU has its own float parser, and a difference between the two is a bug that CI cannot see, since it has no GPU.
- **The compiler sees it.** The prover takes the order of `BigDecimal` as trusted from the runtime (`spec/stdlib.md` Rule S4.15.d), and fusion, copies and ownership stop at a call into C.
- **It is a test of the language.** What the standard library cannot say in Fixed, a program cannot say either.

## Is it fast enough

Measured 2026-12-28: a loop that parses ten million integers of 8 to 10 digits, one thread. The Fixed version reads an array of bytes and gives a `Maybe`; the runtime's reads a `String` and gives a `Result`.

| | Cycles for each | Instructions for each |
|---|---:|---:|
| `u64.parse`, the runtime's | 63 | 251 |
| The same rule written in Fixed | 55 | 184 |

So the move costs no speed there. What it can cost is compile time, as each build reads and checks the prelude. Each step below measures both.

## What blocked it

Both are gone since step 2 (`spec/stdlib.md` Rule S3.7.c).

1. **The bytes of a `String` cannot be read.** No member gives them, so nothing that starts from text can be written in Fixed. (`spec/stdlib.md` §4.15 names this as the reason for `BigDecimal`. Its other reason, that a satisfaction's static members were not compiled, is gone: `Monoid`'s `zero` is one.)
2. **Text cannot be made without a test.** `String.fromUtf8` performs `Decode`, though the digits that a `show` writes are always valid.

The narrow integers are no obstacle: `toU8` and its like exist (`spec/stdlib.md` Rule S4.9.l), and where the prover sees the range they test nothing.

## Steps, in the order recommended

1. **Reads and writes of an array as emitted code.** Done 2026-12-28: 25 functions for each target are gone (`EmitArrays.scala`). The first byte of a `Bytes`, its length and the test of a little-endian read went with them. What is left are the two that take a width from a witness. No benchmark changes by more than its noise, `sirt` with 12 % more instructions in 1 % fewer cycles. With it, an array holds any data type that is an immediate, which D2 needs.
2. **The members that the blockers ask for** (decisions below). Done 2026-12-28: `spec/stdlib.md` Rule S3.7.c.
3. **`trim`, `trimAscii` and the parsing of integers.** Small, and it proves the way: the runtime's versions stay until both give the same result on the texts of the tests, then go. Done 2026-12-28. 10 million calls of `u64.parse` take 3 % fewer cycles than the runtime's. The prelude's new code made a small build take 40 % more processor time, because each round of typing read the whole prelude again. The compiler now types the prelude once for each process (`TyperPhase.prelude`), and such a build took no longer than before. After all seven steps it executes 7 % more instructions than before the first, and one that shows a float 41 % more, since it also compiles the arithmetic of step 6. The owner accepted that and asked for the proofs to be kept: since 2026-12-28 the results of the prelude's range goals come with the compiler (`stdlib/prelude.goals`, in the form of a `props.lock`), and the prover starts only when a goal is asked. The same small build then executes a third fewer instructions than with the seven steps alone (60 G to 40 G; 5.0 s to 3.2 s), and the one that shows a float 28 % fewer. After a change of the prelude, `FIXED_REGEN=1` with `ProductsSuite` writes the file; the same suite fails where the file and the prover differ.
4. **Decimals.** The largest part, 412 lines. Done 2026-12-28: about 170 lines of the prelude, for 412 of C and C++ and 274 of the compiler. A program that reads, shows, converts and compares 60,000 decimals takes half the time. Both versions gave the same text for each of 180,000 generated inputs, 60,000 of them at the limits of `i64`, `u64`, `i32` and the exponent. The invariants of `BigDecimal` are now predicates that the prelude writes and calls (`spec/properties.md` Rule P3.2.c), so no builder is trusted. The laws of its order stay `assumed`: the prover does not read a `compare` that walks an array.
5. **`show` of integers, `bool` and `char`.** This is on the path of all output, so its speed counts most. Done 2026-12-28: 25 lines of the prelude, for 86 of C and C++. 20 million calls take half the cycles of the runtime's, which went through `snprintf`. Both versions gave the same text for 100,000 random numbers and the powers of ten and their neighbours, at each integer type. Two faults came out: the analysis of demands took a type parameter of the prelude for a program's data type of the same name, and the prover searched for 2,796 steps to find that a predicate follows from itself.
6. **Floats: parse and `show`.** The host uses `strtod` and `printf`, the GPU 240 lines of its own. One version in Fixed has to give the same bits for every input. It is the riskiest and can be left. Done 2026-12-28: about 220 lines of the prelude, for 440 of C and C++ and 46 of the compiler. The arithmetic is on natural numbers of any size, held in an array whose size is known before the first step. Both versions gave the same text for 1,060,000 inputs, each read as an `f64` and as an `f32` and shown: random bits, points halfway between two floats and their neighbours in up to 770 digits, subnormals, powers of two, texts of 900 digits, and malformed texts. Reading and showing a number with two decimals takes an eighth of the cycles that it took, one of 17 digits a sixth, and one with a large exponent less than a third. Reading alone is slower than `strtod` where the number is long: 1.5 times the cycles at 80 digits, 11 times at 760, and 2.8 times at 17 digits with the exponent -290. `inspect` keeps its own printer in C, since it may not allocate.

   With that the C runtime uses no `printf`, `snprintf` or `strtod`: messages and counters go to the standard error through `fputs`, `fwrite` and one function of eight lines for a number. A test refuses a new call of that kind in both runtimes and in the GPU launcher (`DiagnosticsRunSuite`).
7. **Aborts.** 631 lines that kept the pending failure and the handlers. Done 2026-12-28, and not by emitting code: most of those lines were a second memory manager. The runtime kept ten global variables for the pending failure and three stacks beside them: the failures set aside during a cleanup, those that running clauses had caught, and the suppressed payloads that a clause owed. A failure is now one counted cell (`spec/memory_management.md` Rule MM14.2), the pending one is a pointer, and the emitted code holds the others as it holds any value, so the counts free them. 292 lines went, 179 on the host and 113 on the GPU, and with them the GPU's limits of 32 nested cleanups and 8 suppressed failures. The Lean model came first: `Failure.attach_holds` shows that the three links written give the order that the specification asks for. Ten million failures that a handler catches take 0.41 G cycles instead of 0.52 G, and half the instructions, though each now makes a cell. The payload now travels as 64 bits. It was a pointer before, which cut a number to 32 bits on WebAssembly, and which refused an `i64` or a float (`B005`). The handlers that a function value looks up (`fx_ev_*`, about 60 lines on each target) stay as they were: they are already one array and an index, and cells would not make them shorter.

What stays in C is the memory, the lanes, the witnesses, the handlers' evidence and the console: 2,971 lines, of the 4,991 at the start. What the host and the GPU do alike is written once, in `fixed_rt_shared.h` (1,273 lines): the review after step 7 found it twice, 550 lines of it. One function came back, `fx_bytes_slice`, in the place of the one for `Bytes.tail`: `trim` copies its result as a block, and byte by byte it took ten times the cycles on 8 KB. Since 2026-12-29 it is `fx_array_part`, for elements of any type: `cons`, `tail` and `empty` of an array are Fixed over it, and `fx_bytes_cons` and `fx_bytes_empty` are gone.

## Decisions of the owner

- **D1. The name and type of the bytes of a `String`.** Decided 2026-12-28 as recommended: `text.bytes() -> Bytes`, which borrows and copies nothing, since both are the same cell in memory.
- **D2. Text from bytes that are known to be valid.** Decided 2026-12-28, first as `String.fromAscii` of an `Array of Ascii`, a data type with an invariant. The owner replaced that on the same day: there is only `String.fromUtf8`, and the prover removes its `Decode` where it shows that each byte is below 128, or where the bytes are those of a `String`. `Array of u8 is ascii()` says so on a parameter or a result (`spec/stdlib.md` Rule S3.7.c, `spec/effects.md` Rule E3.6.e.11). No function takes the caller's word.
