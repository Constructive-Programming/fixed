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
| [Helpers that rebuild a cell](#helpers-that-rebuild-a-cell) | about one allocation for each key inserted in `rbset`, text and build time within 5% and 10% | kept: 3,607,321 to 200,002 allocations, about 24% faster |
| [One store of proofs per compile](#one-store-of-proofs-per-compile) | a check after an edit at least 20% faster, a first check no slower | kept: 31.8% faster on `mri_sense` |
| [Proofs kept between compiles](#one-store-of-proofs-per-compile) | the same | not built: no process lives longer than a compile |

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

## Helpers that rebuild a cell

An insertion into the red-black tree of `bench/runtime/rbset` takes each node of its path apart in one function and
rebuilds it in another, `balL` or `balR`. A cell that dies in one function cannot be reused in another, so each node
was freed and allocated. `Rebuilds` puts the body of the helper in place of its call, only on the path that rebuilds, and
only for a helper that makes more cells than it takes apart (`spec/compilation_model.md` Rule CM5.5). The passes
that decide about reuse and counts are unchanged. `helper_equiv` in `formal/Fixed/RecursiveInline.lean` proves that the
body gives what the call gives.

| `bench/runtime/rbset`, 200,000 keys | before | prototype | as built |
|---|---:|---:|---:|
| Allocations | 3,607,321 | 200,002 | 200,002 |
| Instructions, millions | 529.5 | 384.3 | 387.5 |
| LLVM text, bytes | 45,929 | 87,631 | 48,008 |
| Program text, bytes | 22,401 | 24,865 | 22,433 |
| Time against before | | -24.6% | -23.7% |

The prototype was refused for its size: it had two more clones of the insertion for trees that nobody else holds, which
only saved tests. A function that holds a helper therefore gets no such clones.

The other programs of `bench/runtime` keep their code, but for the changes of the sections above. Two tests with
counters guard this: an insertion makes one cell for each new key, and an older version of a tree stays as it was.

## One store of proofs per compile

A range goal is decided once per compile (`spec/effects.md` Rule E3.6.e). It was not: where the types show that an
`unfold`, a `para` or a tested function needs another form ([`typer/Unfolding.scala`](../../compiler/src/main/scala/fixed/typer/Unfolding.scala)),
`TyperPhase` types the whole unit again, and each time started with an empty store of results. The store now lasts for
the whole compile, as it did for the rounds of one form. A goal is looked up by all that its proof reads, under one
budget and one prover, so the result is that of a proof made again. Its counterexample keeps its values, so the messages
are the same. Nothing is kept between compiles, and `props.lock` holds what it did.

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
