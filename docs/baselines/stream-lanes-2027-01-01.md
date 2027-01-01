# Streams in lanes, 2027-01-01

What cutting the loop of a fused stream into runs gives (`spec/quantities.md` Rule Q5.13.a, site 3, and Rule Q5.13.e.3),
and what the new pass costs on one thread. The plan is [streams](../plans/streams.md).

- Before: commit `580ad190`. After: the same with `backend/StreamLoops.scala`.
- Machine: AMD Ryzen AI 9 PRO 465, 20 threads, Linux 7.2.15, clang 23.1.6.
- Wall time of the whole process in ms. Every program prints the same number with 1 and with 16 lanes.

## In lanes

1,000,000 elements of 400 rounds of work each, half of them where a `filter` comes first, and 3 times 130 rounds where a
stream is read inside another. Least of 3 runs. The numbers at 1 lane vary by about a third from run to run, as this
processor has cores of two speeds.

| Pipeline, then a sum | 1 lane | 16 lanes |
|---|---:|---:|
| `range`, `map` | 312 | 35 |
| `range`, `filter`, `map` | 169 | 18 |
| `range`, `map`, `filter` | 311 | 32 |
| `range`, `map`, `take` | 309 | 33 |
| `range`, `drop`, `map` | 321 | 36 |
| two ranges, `zipWith` | 308 | 33 |
| `iterate` by 1, `take`, `map` | 310 | 33 |
| `iterate` by 3, `take`, `map` | 467 | 35 |
| `repeatEval`, `take`, `map` | 310 | 36 |
| `range`, `append` of a `range`, `map` | 303 | 34 |
| `range`, `flatMap` | 264 | 30 |
| `flatMap` in a `flatMap` | 224 | 29 |
| `flatMap` of an `append` | 397 | 31 |
| `flatMap`, with `takeWhile` and `take` in it | 231 | 22 |
| `range`, `map` to the `fold` of an inner stream | 273 | 29 |
| `range` over the positions of an array, `map` with a read | 311 | 36 |
| `range`, `parFoldMap` | 322 | 40 |
| `range`, `scan`: in order | 453 | 326 |

## On one thread

Cheap steps, where a slower loop would show. `FIXED_RT_LANES=1`, one core (`taskset -c 3`), least of 7 runs, taken twice.

| Program | Before | After |
|---|---:|---:|
| `range`, `filter`, `map`, `fold`: 400,000,001 numbers | 88.7, 89.5 | 89.7, 88.7 |
| `zipWith` and `take`; `drop` and `append`; `flatMap`: 200,000,000 each | 433.3, 428.9 | 430.7, 424.1 |
| `bench/runtime/stream` | 9.8, 9.4 | 9.6, 9.4 |
| `bench/runtime/stream_search` | 9.3, 9.1 | 8.9, 10.1 |

No difference beyond the noise.
