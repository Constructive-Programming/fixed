# The cost of a `resume` under another handler

> This study is finished. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/borders) is the last with its raw data and all of its scripts. Check it out to run the commands below.

A clause may put a handler around its `resume`. The resumed code then finds that handler
([`effects.md`](../../../../spec/effects.md) Rule E6.4.b), so the compiler has to look up at run
time what it otherwise passes along. Below, such a `handle` is called a border.

[borders.fixed](borders.fixed) runs the same computation with that handler and without it. Each
operation resumes inside the one before it, so a run of 10,000 operations goes through 10,000
borders at once. After each of them the program performs an effect that is handled outside of them
all. [plain.fixed](plain.fixed) has the shapes without a border in a program of their own.

| Shape | The outer effect is | Border |
|---:|---|---|
| 0 | known where the `handle` is | no |
| 1 | known where the `handle` is | yes |
| 2 | in a row variable | no |
| 3 | in a row variable | yes |

## Results

Measured on 31 December 2026 at `54946628`, on one lane of an AMD Ryzen Threadripper PRO 3955WX
with other work on it. The values are for one operation, less those of a run without operations.
Four runs of the script gave the same instructions and cells, and times up to a quarter apart.

| Program | Shape | Operations of a run | Instructions | Time | Cells |
|---|---:|---:|---:|---:|---:|
| `plain` | 0 | 1 | 596 | 48.3 ns | 4.00 |
| `plain` | 0 | 100 | 307 | 31.8 ns | 1.03 |
| `plain` | 0 | 10000 | 304 | 31.1 ns | 1.00 |
| `borders` | 0 | 1 | 661 | 59.0 ns | 4.00 |
| `borders` | 0 | 100 | 366 | 29.7 ns | 1.03 |
| `borders` | 0 | 10000 | 363 | 29.6 ns | 1.00 |
| `borders` | 1 | 1 | 1896 | 175.6 ns | 14.00 |
| `borders` | 1 | 100 | 856 | 60.3 ns | 4.10 |
| `borders` | 1 | 10000 | 845 | 60.8 ns | 4.00 |
| `plain` | 2 | 1 | 1109 | 87.6 ns | 7.00 |
| `plain` | 2 | 100 | 310 | 25.1 ns | 1.06 |
| `plain` | 2 | 10000 | 302 | 23.0 ns | 1.00 |
| `borders` | 2 | 1 | 1230 | 105.4 ns | 7.00 |
| `borders` | 2 | 100 | 374 | 29.8 ns | 1.06 |
| `borders` | 2 | 10000 | 365 | 28.0 ns | 1.00 |
| `borders` | 3 | 1 | 2679 | 236.1 ns | 17.00 |
| `borders` | 3 | 100 | 1081 | 89.3 ns | 4.13 |
| `borders` | 3 | 10000 | 1065 | 83.2 ns | 4.00 |

- **The cost does not grow with the number of borders.** A lookup behind 10,000 of them takes as
  many instructions as behind 100.
- **A border costs about 480 to 700 instructions and three cells for each `resume`**, some 30 to
  60 ns here. This includes the handler that the clause puts there, not only the lookup.
- **Code that runs under a border and elsewhere pays a little in both places.** `work` is shared
  in `borders`, so its operations ask each time whether they cross a border: about 60 instructions
  in the shapes without one. A program without borders has no such test.

Not measured: more than one handler around a `resume`, continuations resumed more than once, and
the GPU.

## Reproduce

```sh
bench/comparison/continuations/borders/run.sh
```

It needs clang and `perf`, and takes about a minute after the build. It checks every answer.
