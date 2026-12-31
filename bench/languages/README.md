# Fixed and five other languages

Nine small workloads in Fixed, C, Rust, Goose, Blood and Bend 2, and one of them on several threads. The results
are on the site, in [Benchmarks](../../site/docs/benchmarks.md): `run.py` writes its tables and bars.

| File | Workloads |
|---|---|
| `kernels.*` | integer recurrence, Euclid's gcd, format and parse |
| `search.*` | Fibonacci, generator, search-tree shapes, 13 queens, array snapshots |
| `trees.*` | binary trees |
| `queens.*` | 13 queens on several threads |

Blood's programs are in `blood/src`. `measure.c` starts one program and reads its CPU time and its peak memory.

## Running it

```sh
sbt launcher                              # writes target/fixed, which the runner calls
python3 bench/languages/run.py            # build, check, measure: about two minutes
python3 bench/languages/run.py --page     # only write the site's tables from results of an earlier run
python3 bench/languages/run.py --check    # only check that results.csv and the pages agree with samples.csv
```

It needs Linux, `clang` and `rustc` on `PATH`, and the three compilers below. The variables `GOOSE`, `BLOOD` and
`BEND` name them where they are not on `PATH`.

| Language | Version measured | Build |
|---|---|---|
| Fixed | commit `6ea77f76` | `fixed ship` |
| C | clang 23.1.6 | `-O2 -std=c11` |
| Rust | 1.99.1 | `-O`, with overflow checks as in Fixed |
| [Goose](https://github.com/aardappel/goose) | `55c1b44`, over GCC 16.2.1 | `goose build`; `GOOSE_STDLIB` names its `stdlib` |
| [Blood](https://github.com/anomalyco/blood) | 0.0.25 | `blood build --release` |
| [Bend 2](https://github.com/bendlang/bend) | 2.0.41, `6dda209` | `bend file -o out`; `BEND` is a script that runs `bend2/main.ts` with Bun |

## How the numbers are made

- Each trial is a new process. One warm-up round, then nine rounds, each of all programs in a new random order.
- The output of every trial is compared with an answer that `run.py` computes itself: a period of the recurrence,
  closed forms, Catalan numbers.
- One thread runs on one fixed CPU. `n` threads may use the first `n` CPUs, and each language's own variable sets
  the number.
- `samples.csv` has every trial. `results.csv` has the medians, and for CPU time the median distance from it.
- CPU time is user and system time with the start of the process.

## Same work

- A leaf of a tree is a null pointer, `None` or an immediate in each language, so all make the same number of nodes.
  Each tree is read twice: read once, Fixed fuses the `unfold` with the `fold` and makes none.
- The one-thread queens try all 13 squares of a row. The versions on several threads take the free squares of a row
  by bit operations.
- The queens, Fibonacci and the tree shapes in Fixed are an `unfold` and a `fold`, which the compiler fuses into a
  recursive function. The other languages write that function. Fixed does not run the same calls for Fibonacci and the
  tree shapes: the compiler inlines the recursion a few levels and makes identical pure calls once
  (`--no-recursive-inline` turns this off).
- `samples.csv` was measured before 2026-12-30, when Fibonacci and the tree shapes in Fixed were a `rec fn` each. The
  folds run about the same number of instructions.
- Goose, Blood and Bend copy an array before they change it. Rust uses `Arc::make_mut` and Fixed `set`, which copy
  because the array is shared.
