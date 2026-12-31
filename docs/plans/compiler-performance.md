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
| [First round apart](#first-round-apart) | checksum loop at least 10% faster, no failure moved | kept: about 30% faster |
| [Conditional increment by a choice of 0 or 1](#conditional-increment) | `inversions` at least 10% faster | refused: 2.4% |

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

## First round apart

`(acc * 31 + 7) % 1000003` checks its product and its sum in each round, though every sum after the first round is below
1000003. The start may be any `u64`: 595,056,260,442,243,600 passes and one more fails. `FirstStep` compiles the later
rounds as a function of their own, and leaves out there the checks that the ranges after one round show to pass
(`spec/compilation_model.md` Rule CM5.5). The ranges are computed once, from any values at all, so they hold after every
round. `formal/Fixed/FirstStep.lean` proves that the split loop gives the result or the failure of the loop, that each
range holds, and the boundary above.

LLVM unrolls a loop without checks, and the copies of a chain of remainders wait for each other: `nat_loop` was then 19%
faster with 7% more text. The later rounds carry `llvm.loop.unroll.disable` (`LoopHints`), which is faster and smaller.

| `bench/runtime` | Instructions, millions | Wall time, ms | Program text, bytes |
|---|---:|---:|---:|
| `nat_loop` | 32.2 to 20.2 | 9.60 to 6.65 (-30.7%) | 23,343 to 23,839 |
| `list_pipeline` | 36.2 to 34.2 | 9.35 to 8.42 (-9.9%) | 22,703 to 22,799 |
| `fresh_map` | 40.3 to 38.3 | 9.55 to 8.78 (-8.0%) | 25,143 to 25,735 |
| `generic_chain` | 60.2 to 54.2 | 9.45 to 8.82 (-6.7%) | 24,287 to 24,751 |

It splits one loop in each of these four, and none in the other programs that the tests export.

It does not apply where a sum has no bound: `temps`, the direct subset sum and the decimal loop, whose summand is any
`u32`, keep every check.

## Conditional increment

`if y < h: c + 1 else: c` was compiled as `c` plus 0 or 1, with the same check at the same place, so that no branch
depends on the data. On `bench/runtime/inversions` LLVM already chooses without a branch: 131,000 mispredicted branches in
12.5 million rounds. Instructions stayed at 76.2 million, wall time went from 17.70 to 17.27 ms. Below the gate, so it
was removed.
