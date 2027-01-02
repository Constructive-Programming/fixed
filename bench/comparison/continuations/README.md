# Continuation workloads

> This study is finished. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations) is the last with its raw data and all of its scripts. Check it out to run the commands below.

CI times none of these controls, but [a search for subset sums](../../programs/recursion/subset-sum-effects.fixed), where choosing and giving up are the problem itself, with handlers and [without](../../programs/recursion/subset-sum-direct.fixed).

**29 December 2026** · [Combined compiler results across five languages](integrated/README.md)

See the [Goose and Fixed recursion investigation](recursion/README.md) for controlled Fibonacci and BST measurements.

See the [three-way Fixed comparison and language gaps](styles/README.md) for the recursion-free variants.

See the [language-specific implementations and research](idiomatic/README.md) for native parallel N-Queens, early exits and generators.

The [extended suite](extended/README.md) adds Fibonacci, abortive handlers,
generators, varying capture depths, repeated resumption, large arrays, BST
enumeration, serial and parallel N-Queens and nested handlers.

[Borders](borders/README.md) measures a `resume` under a handler that its clause puts around it.

How much does expressing a computation with effects cost compared with writing
the control flow by hand? [Fixed with handlers](effects.fixed) and
[direct Fixed](direct.fixed) are paired for that comparison. See the [combined results](FIXED-RESULTS.md) for both builds and allocation counts.

The [Rust](main.rs), [Bend](main.bend), [Goose](main.goose) and
[Blood](../blood/src/continuations.blood) programs implement the same observable
computations with loops, recursion and pairs. Their results establish the cost
of the algorithms. They do not measure native continuation capture in those languages.

## Single-core results

Median process CPU time in milliseconds at the larger input. Compare across
each row. Rows use different batch counts. [All sizes and peak RSS](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/results.csv)
and [individual trials](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/samples.csv) include wall time as well.

| Workload | Batches | Rust | Bend | Goose | Blood |
|---|---:|---:|---:|---:|---:|
| Linear chain | 200,000 | 151.49 | 152.28 | 152.33 | 151.97 |
| Affine unwind | 300,000 | 159.06 | 159.41 | 166.66 | 130.78 |
| Binary fork | 12,000 | 158.65 | 272.32 | 154.63 | 159.24 |
| Pruned search | 48,000 | 214.97 | 265.27 | 175.11 | 206.74 |
| Deep replay | 150,000 | 132.23 | 161.33 | 191.37 | 151.71 |

The linear controls finish within 0.6% of each other. Blood used the least
CPU on the single unwind, Goose on both searches and Rust on deep replay.
Median peak RSS across the larger runs ranged from 1,684 to 2,188 KiB.
That includes the loader and runtime. Peak RSS cannot tell us how many frames
were allocated, copied or reused.

## What one batch does

1. **Linear chain.** Apply 256 dependent state transitions. Fixed performs
   one linear operation per transition, each with a direct tail resume.
2. **Affine unwind.** Descend 64 levels, saving one word at each level.
   Suspend at the bottom, resume once, and transform the result after the
   continuation returns. Each returning level uses its saved word.
3. **Binary fork.** Explore a depth-12 tree with 4,095 choices and 4,096
   leaves. Fixed resumes each choice twice. The direct programs sum both
   recursive branches modulo 65,521.
4. **Pruned search.** The same tree discards any internal node whose state
   is divisible by seven. A single Fixed handler combines linear advance,
   multi-shot choice and abortive pruning. A discarded branch contributes zero.
5. **Deep replay.** Suspend once after 128 non-tail recursive calls. Resume
   twice with distinct choices. The direct implementations propagate a pair
   up one shared descent. The oracle walks its saved stack twice. Weighting
   the second result by three makes branch order observable.

The replay case stresses live state per capture. The binary fork stresses
the number of captures. Neither guarantees a particular physical stack layout.
Compare effects CPU / direct CPU and the RSS difference
within each workload and size. Inspect generated code and allocation counters
before attributing any gap to a particular representation.

## Reproduce

Use the [comparison toolchains](../README.md#reproduction-and-sources), Linux,
Python 3.13 and GNU time at `/usr/bin/time`. From the repository root:

```sh
python3 -B bench/comparison/continuations.py
(cd bench/comparison && python3 -B -m unittest test_continuations)
```

To include Fixed, run

```sh
python3 -B bench/comparison/continuations.py --with-fixed
```

This rebuilds all six programs and writes `combined-samples.csv` and
`combined-results.csv`, preserving the peer-only files. Use a current compiler
classpath if setting `FIXED_CP`. The Fixed sources use the
operation modifiers and assume the matching handler is reinstated on resume.

The [runner](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations.py) uses a regular file for stdin containing
`10 * batches + mode`, where modes 1–5 follow the list above. The initial
state is 17. Each batch adds its one-based index to its result modulo 65,521
to form the next seed. Each executable prints the final state. The independent
Python oracle uses repeated squaring for the linear transition, an explicit
stack for unwind and replay, and cached subtree sums for search. The runner
checks every output, including warmups at 0, 1, 2, 17, quarter and full size.

Measurements used CPU 0 on a shared AMD Ryzen Threadripper PRO 3955WX,
Rust 1.99.1, Bend 6dda209, Goose 55c1b44 and Blood 0.0.25. Blood warned
that its Clang 23 configuration could not be verified. All builds succeeded.
Set `BENCH_CPU` to choose another allowed CPU. Bend uses one thread with GPU
disabled. The combined run also sets `FIXED_RT_LANES=1`. Each workload has
seven rounds, shuffling languages and both sizes within each round with a
seeded generator. Wall and child CPU times include GNU time, launch, I/O
and shutdown. RSS is GNU time's peak for the measured executable. CPU MAD
is the median absolute deviation across those seven trials.
