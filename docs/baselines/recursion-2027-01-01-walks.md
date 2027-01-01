# Recursion through a partner, 2027-01-01

What `RecursiveInline` gains from expanding a function that calls itself only through another one, and from testing for
a leaf before each call that is left (`spec/compilation_model.md` Rule CM5.5). The reasons and what was refused are in
[compiler-performance.md](../plans/compiler-performance.md#recursion-through-a-partner).

- Base: `6b9cb7c6`, whose compiler is that of `3f87ccf6`; new: the same with this change
- Machine: AMD Ryzen AI Max+ 395, Linux 7.2.15; other work ran on it (load 30 to 37). A lock kept other measurements away
- `FIXED_RT_LANES=1` on one pinned core, both builds in random order in each of 21 rounds. Times are medians, and the
  change is the median of the ratios of the rounds. Instructions and cycles are `perf stat`, user mode, median of 5

## Programs of the Benchmarks workflow

Of 43 programs, 37 keep their machine code. All answers are correct. Program text grows by 0.2% in the geometric mean and
by 5.5% at most.

| Program | Time, ms | Change | Instructions, millions | Cycles, millions | Text |
|---|---:|---:|---:|---:|---:|
| `subset-sum`, direct | 32.77 to 12.80 | -56.9% | 351.2 to 208.5 (-40.6%) | 130.9 to 56.7 | +5.5% |
| `subset-sum`, effects | 42.80 to 19.14 | -56.4% | 383.5 to 225.1 (-41.3%) | 152.0 to 73.7 | +3.5% |
| `runtime/tree_twice` | 39.53 to 39.81 | +0.3% | 185.3, both | 75.5 to 71.6 | -0.1% |
| `imaging/filter_grid` | 16.78 to 17.63 | +3.5% | 303.9, both | 63.9 to 55.7 | -0.0% |
| `imaging/median_filter` | 104.54 to 99.38 | -4.1% | 617.9, both | 361.8 to 358.3 | -0.1% |
| `bitops/queens-13` | 39.57 to 39.36 | -2.0% | 284.7, both | 141.5 to 141.4 | -0.0% |

The last four run as many instructions as before. An earlier run of 21 rounds gave them +4.3%, +0.8%, +2.0% and +0.8%, so
their times show noise only.

Mean of 8 placements of the code, 16 bytes apart: direct 25.8 to 9.0 ms, effects 45.3 to 11.3 ms.

## Subset sum beside the other languages

Built here, 31 rounds in random order, one core.

| Program | Time, ms | Instructions, millions | Cycles, millions |
|---|---:|---:|---:|
| Goose | 15.49 | 263.1 | 45.3 |
| Goose's C, without recursive inlining in GCC | 15.22 | 263.1 | 61.5 |
| The same without the tests for a leaf | 13.64 | 235.5 | 44.6 |
| The same with neither | 22.48 | 307.5 | 80.1 |
| Goose's C by Clang | 20.01 | 383.7 | 77.4 |
| The same without the tests for a leaf | 21.71 | 334.6 | 75.6 |
| Rust | 21.37 | 334.6 | 85.6 |
| Fixed direct, base | 27.90 | 351.2 | 103.8 |
| Fixed direct, new | 10.42 | 208.5 | 44.7 |
| Fixed effects, base | 34.19 | 383.5 | 118.9 |
| Fixed effects, new | 13.28 | 225.1 | 42.9 |

## Hosted run

The [base run](https://github.com/Constructive-Programming/fixed/actions/runs/53177406511) is `main` at `3f87ccf6` on an
AMD EPYC 7763, the [new run](https://github.com/Constructive-Programming/fixed/actions/runs/53204919594) the branch at
`cbcf71cb`, with `main` merged in, on an AMD EPYC 9V45. Both have 21 rounds and correct answers. The machines differ, so
compare the ratios and not the times. A ratio below one favors Fixed.

| Program | Fixed, ms | Goose, ms | Fixed / Goose | Fixed / Rust |
|---|---:|---:|---:|---:|
| `subset-sum`, direct | 39.00 to 10.30 | 22.19 to 17.93 | 1.76 to 0.58 | 1.01 to 0.33 |
| `subset-sum`, effects | 42.94 to 12.61 | 22.19 to 17.93 | 1.93 to 0.70 | 1.11 to 0.40 |

Other ratios moved in both directions, such as `closures` against C from 0.80 to 1.04 and `decimal` against Goose from
1.13 to 0.95. This change is not the cause: built here from `main` at `580ad190` and from the branch, the other 41
programs have the same instructions in their code and run as many, within 1%. They also run as many as at `3f87ccf6`.

## Continuations

`bench/comparison/continuations/effects.fixed`, half the input of the full run, 9 rounds. Two of its handlers now
have their recursion in one function, which also gives them a fork. Text grows from 22,213 to 30,509 bytes, and that of
`extended/effects.fixed` from 30,005 to 31,621.

| Case | Change, 1 lane | Instructions, millions, 1 lane | Change, 4 lanes | Instructions, millions, 4 lanes |
|---|---:|---:|---:|---:|
| linear | -0.6% | 207, both | +2.4% | 207, both |
| affine | -1.3% | 759, both | -1.0% | 759, both |
| fork | -23.0% | 885 to 626 | -17.3% | 885 to 654 |
| prune | -11.4% | 753 to 662 | -9.7% | 753 to 674 |
| replay | -1.1% | 1,067, both | +0.8% | 1,067, both |

## Time of a build

12 programs, compile and link in a warm JVM, 10 rounds: +1.4% in the geometric mean. The run was stopped before its last
round, and the machine was busy: the middle half of the samples of one program spans 11% to 56% of its median. The
largest increases are `continuations/effects` (283 to 341 ms, +20.5%) and `extended/effects` (+7.3%), which have more
code to compile.
