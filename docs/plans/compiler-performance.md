# Compiler performance

[Plans](README.md) · [Measurements](../baselines/README.md)

Work on the compiler and its runtime alone: no syntax, rule, public contract, benchmark program or required answer
changes. Each candidate has a gate, set before it was built. One that misses its gate is not kept, and its measurements
stay here so that it is not tried again without a new reason.

All measurements compare with `54946628` on one machine, with one lane, unless the text says otherwise. Times are medians
of at least 21 interleaved rounds after a warm-up round, and every run's output is compared. Counters come from
`fixed ship --stats`.

## Outcomes

| Candidate | Gate | Result |
|---|---|---|
| [Digits at the end of a text](#digits-at-the-end-of-a-text) | half the allocations of the decimal loop, at least 10% faster | kept: 4,000,002 to 2,000,002 allocations, 18.3% faster |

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

Not done: other integer types, though `bench/runtime/strings` shows a `u64` before a `concat`, and a text that is not made
right before the `concat`.
