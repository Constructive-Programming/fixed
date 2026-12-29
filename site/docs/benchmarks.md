{%
laika.excludeFromNavigation = true
%}

# Benchmarks

Three suites, all reproducible from the repository:

1. **[Runtime baseline](#runtime-baseline)**: 19 Fixed programs under
   `bench/runtime`, compiled to native code, and the same algorithms
   in C. The report of each run gives, per program, wall time, peak
   RSS, instructions, cycles, and the runtime's allocation, reuse,
   `dup` and `drop` counters. This page summarises the latest one.
2. **[Imaging kernels](#imaging-kernels)**: twelve programs over numeric
   arrays under `bench/imaging`, measured the same way.
3. **[Front-end suite](#front-end-suite)**: JMH over the compiler's
   own scanner, parser, namer and typer, one op = one pass over the
   `examples/` files.

The numbers on this page come from personal machines. A
[GitHub-hosted run](#hosted-runs) gives numbers that anyone can
reproduce.

Absolute numbers vary by hardware. The allocation counts are
deterministic: every run of a program gives the same allocations,
reuses, `dup`s and `drop`s.

## Runtime baseline

This section summarises the run at commit `645863b`, after lists were
built in order and trees node first. Its full tables, and the cache
misses before and after, are in
[`docs/baselines/runtime-2026-11-25-holes.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/runtime-2026-11-25-holes.md).
The machine was loaded during that run: cycles carry some noise.

What is measured:

- 18 programs under `bench/runtime`, and the same algorithms in C
  (`bench/runtime/c`). Both sides are built with `clang -O2`
  (clang 23.1.6) on an AMD RYZEN AI MAX+ 395.
- Each Fixed program is built in two modes. `default` is the normal
  build. `no-specialise` builds only the mandatory versions of each
  function (`spec/compilation_model.md` Rule CM5.7).
- Each program reads its sizes from standard input
  (`<program>.input`).
- Wall time: the best of 5 runs, from the start of `main` to its end.
- Instructions and cycles: user space, the whole process, the least of
  5 runs, by `perf`.
- Peak RSS: the peak resident set of the fastest of those runs.
- Allocations, reuses, `dup`s, `drop`s and witness calls: from a build
  with `--stats`, run once. Since 2026-11-25 a witness call is counted
  only for a reference: an immediate's `dup` and `drop` are not called.
  Since 2026-12-15 a `dup` or `drop` that reaches a static or frame
  cell, whose count it does not change, is not counted, and a cell a
  `match` took apart is freed with its fields moved out of it, which
  counts a free and no `dup` or `drop` (`memory_management.md` Rules
  PR3.2.a, PR6.1.a).

Headline, default mode: the cycles of the Fixed program over the
cycles of the C program.

- Fewer cycles than C in 7 programs: `points` 0.31, `pairs` 0.42,
  `shared_map` 0.44, `scratch_tree` 0.55, `bintrees` 0.61,
  `tree_twice` 0.71, `fail_chain` 0.77.
- About the same as C (0.94 to 1.03) in 4 programs: `acc_loop` 0.94,
  `generic_sum` 0.99, `fresh_map` 1.00, `list_pipeline` 1.03.
- 1.2 to 1.5 times the cycles of C in 4 programs: `closures` 1.21,
  `nat_loop` 1.27, `inversions` 1.35, `strings` 1.43.
- More than 1.5 times in 3 programs: `rbset` 1.73 (1.63 in the run
  before, with the same instructions: most likely load noise), `temps` 2.33,
  `records` 3.64.
- The median ratio is 1.00.

Since that run, a value that its function only reads is no longer
built (`spec/memory_management.md` Rule MM3.4). Two programs change;
every other one keeps its instructions and counters
([`docs/baselines/runtime-2026-11-25-scalar.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/runtime-2026-11-25-scalar.md)):
`records` goes from 3.64 to 0.92 (no `Order` cell, no count traffic on
its string), and `temps` from 2.33 to 1.19 (no `Box3` frame cell; what
is left is mostly checked arithmetic).

Since then, a builder proved unable to abort no longer writes the
marker of a hole it fills later (`spec/memory_management.md` §7.1).
No counter moves; instructions fall by 0.8% to 1.8% in the six
programs that build through holes (`shared_map` the most)
([`docs/baselines/runtime-2026-11-25-hole-markers.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/runtime-2026-11-25-hole-markers.md)).

Since then, a baseline version holds a small value of a parameterised
type (`Maybe of A`) as an immediate too, laid out by the witnesses of
its arguments (`spec/compilation_model.md` Rule CM3.7), instead of
making every such value a heap cell as soon as one baseline version
is reached. The default mode does not move. With `--no-specialise`,
`pairs` runs 40% fewer instructions and allocates 1,010,006 cells
instead of 1,872,006; `generic_sum` runs 9.8% more, because its two
instantiations now pass two different witnesses and `clang` no longer
removes their witness calls
([`docs/baselines/runtime-2026-11-25-width.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/runtime-2026-11-25-width.md)).
A `dup` or `drop` through a witness now tests whether the value is an
immediate and then makes no call: `generic_sum` with `--no-specialise`
comes back to 512.3 M instructions (488.3 M before the width witnesses);
no other program's instructions move, and witness calls, now counted
for references only, fall to 1 or 2 in most programs.

Since then, `generic_chain` has been added: the generic counterpart
of `fresh_map`, a fresh list mapped by a chain of two generic
transformers into a generic consumer, each a separate function. Their
clones are fused with the `unfold` in both modes (Rule 7.4.b.1;
`spec/compilation_model.md` Rule CM5.5): 5 allocations and 60.2 M
instructions in each, against 2,000,205 and 420.4 M by default and
4,000,405 and 540.4 M with `no-specialise` before; C runs 66.2 M.
No other program changed
([`docs/baselines/runtime-2026-11-25-generic-fusion.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/runtime-2026-11-25-generic-fusion.md)).

Where a C program allocates, glibc's `malloc` and `free` dominate its
instructions. So the instruction ratio flatters Fixed. Read the cycle
ratio, as above, and the wall ratio in the full tables.

The C version of `rbset` changed on 2026-11-24: one balance function
now serves the left and the right side. It now runs 299.1 M
instructions in the same cycles, so the cycle ratio it had then,
1.63, still held.

The latest run is round 7 (2026-12-15, commit `5caa42b`, 19 programs:
[`docs/baselines/runtime-2026-12-15-round7.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/runtime-2026-12-15-round7.md)),
after fields were moved out of a cell that a `match` takes apart
(`memory_management.md` Rule PR6.1.a). Against the run before it
(round 6, 2026-11-26), instructions in default mode:

- 7 programs run a fifth to a third fewer: `rbset` −36%,
  `scratch_tree` −26%, `points` −25%, `shared_map`, `bintrees` and
  `tree_twice` −24%, `pairs` −20%. `bintrees`, `rbset` and
  `scratch_tree` are left with no `dup`.
- `inversions` runs 9% more, and `generic_sum` 10% more with
  `--no-specialise`: a walk of a shared list now tests each cell's
  count at its end.
- The other programs keep their instructions (`strings` −2%).

In cycles over C, default mode, that run has 9 programs under C
(`points` 0.26 to `records` 0.93), 4 about the same (0.94 to 1.03) and
6 above (`temps` 1.20 to `inversions` 1.44). The machine was loaded
during the run, so the cycles carry noise. The first run of the round
found two regressions, one from the moved fields and one from a
handler in unused prelude code; the baseline's notes say what they
were and how they were corrected.

Since that run, a closure of a program is a cell of its captures, and
its call a branch on the cell's tag with a direct call behind it
(`memory_management.md` Rule PR5.6.a), where it was a call through a
code pointer. In default mode `closures` runs 69.8 M instructions
instead of 151.6 M (C runs 68.2 M) and changes 35 counts instead of
6,400,035; its time falls by about a fifth. The other programs keep
their instructions (`bintrees` −1%).

## Imaging kernels

Twelve programs over the packed array of numbers, each with a C version
(`bench/imaging/c`), built and measured as the runtime programs are:

- `phantom_fbp`: the Shepp-Logan phantom at 256 × 256, its Radon
  transform, the Ram-Lak filter as a convolution, and back-projection.
- `filter_chain`: a Gaussian 5×5, the Sobel magnitude and histogram
  equalisation on a 1024 × 1024 image of `f32`.
- `filter_grid`: `filter_chain` written over the prelude's `Grid`, with
  `img.at(x, y)` where `filter_chain` indexes a flat array.
- `median_filter`: a 5×5 median against impulse noise on a 512 × 512
  image of `f32`. Each pixel sorts an array of its own, in place.
- `sirt`: ten rounds of an iterative reconstruction (SIRT) of the
  128 × 128 phantom. Each round projects the image and back-projects the
  difference from the measured projections.
- `registration`: the shift and the angle that lay a 256 × 256 image over
  another of the same head whose tissues have other values, as MRI has
  beside CT. A search is given the cost, mutual information, as a closure
  and asks for six of them at a time in one `par`. The result is how far
  a corner is from its true place, 0.38 pixels.
- `mri_sense`: a 256 × 256 image from an MRI scan with eight coils that
  has a quarter of the samples, by conjugate gradients (CG-SENSE). Each of
  ten rounds takes a two-dimensional Fourier transform and its inverse
  for each coil. The coils are a tree, and a `par` runs its halves.
- `beer_lambert`: 4,194,304 raw `u16` detector counts from standard
  input to line integrals.
- `lodopab_fbp`: one measured CT slice of
  [LoDoPaB-CT](https://doi.org/10.5281/zenodo.3384092) (CC-BY-4.0),
  1000 angles × 513 detectors, back to its 362 × 362 image, and the
  signal-to-noise ratio against the ground truth.
- `components`: the connected components of a 2048 × 2048 mask, by a
  union-find over one array that the loop reads and writes.
- `phantom_cone`: a three-dimensional Shepp-Logan phantom of 64³, its
  cone-beam projections from 64 places on a circle, and their
  reconstruction by the method of Feldkamp, Davis and Kress (FDK).
- `walnut_fdk`: one measured cone-beam scan of a
  [walnut](https://doi.org/10.5281/zenodo.2687897) (CC-BY-4.0),
  120 projections of 243 × 192, back to a volume of 100³, and the
  signal-to-noise ratio against the data set's own reconstruction.

Each gives the result of its C version, and none copies an array:
`filter_chain` writes its histogram in place. Over C in default mode, on
a loaded machine (AMD Ryzen Threadripper PRO 3955WX, 2026-12-28,
[`docs/baselines/imaging-2026-12-28-rows.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/imaging-2026-12-28-rows.md)):

| Program | Cycles, ×C | Instructions, ×C | Peak RSS, ×C |
|---|---:|---:|---:|
| `beer_lambert` | 0.99 | 0.99 | 1.00 |
| `components` | 0.80 | 1.10 | 1.03 |
| `filter_chain` | 0.87 | 1.03 | 1.01 |
| `filter_grid` | 0.86 | 0.99 | 0.98 |
| `lodopab_fbp` | 1.00 | 1.13 | 0.96 |
| `median_filter` | 0.98 | 1.04 | 0.95 |
| `mri_sense` | 1.95 | 3.39 | 0.99 |
| `phantom_cone` | 1.04 | 1.21 | 0.95 |
| `phantom_fbp` | 0.93 | 1.07 | 0.93 |
| `registration` | 1.08 | 1.17 | 0.96 |
| `sirt` | 0.92 | 1.12 | 1.07 |
| `walnut_fdk` | 1.08 | 1.15 | 0.96 |

The five reconstructions convert between `u64` and `f64` at each step.
The C versions do so by `int64_t`, one instruction on x86-64, where a
`u64` takes about five. Where the prover shows that a `u64` is below
2^63, as a position in a `tabulate` is, Fixed uses the signed
instruction too; elsewhere it tests the sign first.

An array of an image is flat, so a `tabulate` over it takes each position
apart into a column and a line. The loop that fills the array counts both:
it divides once, where it starts, and what depends on the line alone is
computed once for a row. That holds for `Grid.tabulate` and for a program
that writes `i % n` and `i / n` itself. It took 40 % off the cycles of
`mri_sense`, 27 % off those of `components` and 1 to 13 % off the others
but `beer_lambert`, which has no such loop. The C versions are written the
same way, as one loop over the pixels, and `clang` keeps their divisions:
where a ratio is well below 1, that is why, and C written with two loops
would not divide either.

`mri_sense` is the furthest from C. Its loops carry a record of two
images. That record was a cell, which each round took apart and built
again, and the kernel took 9.2 times the cycles of C. Since 2026-12-27 a
record of up to eight words is its fields, in registers, and has no cell,
and so is a `Maybe` or a `Result` of that size, in generic code too
([the plan for flat values](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/flat-values.md)
has the numbers). A loop that owns the array it writes does not test, for
each element, whether the array has another holder.

These numbers are for one thread, as the C versions have. On several
threads the kernels fill their arrays in parallel, with the same result
(the same day; other numbers of threads are in
[`docs/baselines/lanes-2026-12-25.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/lanes-2026-12-25.md)):

| Program | 1 thread (ms) | 16 threads (ms) |
|---|---:|---:|
| `beer_lambert` | 40.0 | 14.5 |
| `components` | 61.7 | 43.7 |
| `filter_chain` | 28.3 | 8.7 |
| `filter_grid` | 29.2 | 9.0 |
| `lodopab_fbp` | 656.9 | 59.5 |
| `median_filter` | 107.9 | 14.9 |
| `mri_sense` | 333.0 | 191.7 |
| `phantom_cone` | 278.3 | 42.0 |
| `phantom_fbp` | 197.8 | 23.1 |
| `registration` | 132.5 | 58.9 |
| `sirt` | 270.5 | 40.8 |
| `walnut_fdk` | 2272.5 | 237.7 |

The programs that gain least spend their time in what stays sequential:
reading the input, or a loop that writes one array over and over.
`registration` asks for six costs at a time, so six threads are all it uses.

Where the code does not own the array, it tests that the array is held
alone, without a call at each write. That took `components` from 1.5 to 1.3 times the cycles of C, and 3% off
`filter_chain` and `filter_grid`.

The two cone-beam programs read a volume, a type each program declares
over one flat array. Both say in the types of their functions which
positions are in range
([Facts in a signature](cookbook/properties.md#facts-in-a-signature)),
and their projections and reconstructions run without a check. Before it
did, `walnut_fdk` took 1.46 times the cycles of C and 2.32 times the
instructions. `phantom_cone` lost 26% of its instructions and 5% of its
cycles by it. Tables for what its loops computed again at each step, in
both versions, took a third more off its cycles.

The compiler removes the bounds test of an array read where it proves
the index in range, also from what a caller knows. Before it did
([`imaging-2026-12-22-s4.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/imaging-2026-12-22-s4.md)),
the tests took 21% of `filter_chain`'s cycles and 5% of `phantom_fbp`'s,
and `filter_chain` took 1.88 times the cycles of C. The overflow checks
of the index arithmetic go the same way, and a fold over a small constant
range is unrolled: that took `filter_chain` from 1.45 to 1.15.

A read that keeps its test is `at` as the prelude writes it, `get` and
then an abort for an absent value, in the place of the call. No
`Optional` is built, and it runs as fast as the runtime function it
replaced.

A write is never tested: `set` takes a position that the compiler was
shown. In `components` the functions that walk the labels take and return
positions in their types, so the walk reads with no test either, and the
labels keep their size from step to step of the scan, so no step tests
its pixel. The two remove 10% of the kernel's instructions.

A small function that is called from two or three places is compiled in
the place of each call. That removes 18% of the instructions of
`phantom_cone` and 4% of those of `components`.

The two reconstructions compute a pixel position as a float, compare it
with the first and the last position, and truncate it to an index. Those
comparisons prove the truncation, the index and its neighbour in range,
so none of them is checked: that took `phantom_fbp` from 1.07 to 1.00 and
`lodopab_fbp` from 1.07 to 1.04.

LLVM is also told which operations are proved not to overflow, and an
element's address is counted in elements. It then simplifies the indices
of a neighbourhood as it does in C, which took `filter_chain` from 1.15
to 1.00.

`filter_grid` took 1.28 times the cycles of C before two changes: the
prelude's `Grid.tabulate` tests its width once and not for each cell, and
the compiler knows that a position `tabulate` passes is below 2^63, the
limit of an array's size.

`beer_lambert` took 1.09 to 1.15 times the cycles of C. Its little-endian
reads are now proved in range as other reads are, `Console.readAll` reads
into the array it returns, and a new array is not zeroed before
`tabulate` fills it.

## Front-end suite

[`bench/src/main/scala/fixed/bench/FrontEndBench.scala`](https://github.com/Constructive-Programming/fixed/blob/main/bench/src/main/scala/fixed/bench/FrontEndBench.scala)
measures the compiler pipeline over the `examples/` corpus (one op =
all files): `scan`, `parseOnly`, `scanAndParse`, `namer` and `typer`.
JMH 1.37, average time, 2 forks, 5×2 s warmup + 5×2 s measurement,
`-prof gc`. The command is under [Reproducing](#reproducing).

The suite was run on 2026-11-21 at commit `d8e884a` (on the branch that
added this site, before its merge into `main`). The results of that run
are not kept in the repository: its log,
`docs/baselines/frontend-2026-11-21.txt`, holds only the header.

## Memory facts, per function

The compiler records, for every function, its demands, allocations,
fork-site facts, copies and the folds of a fresh structure left
unfused, with why. `fixed compile <file> --explain-memory`
prints this record, and `--format json` gives it as JSON
([`spec/memory_management.md` §19](memory_management.md)). The JSON
record of example 01 is checked in as
`examples/golden/01_basics.memory.json`, and the test suite
(`FipSuite`) compares it on every run, so a change to it shows up as a
test failure.

## Hosted runs

The workflow
[`benchmarks.yml`](https://github.com/Constructive-Programming/fixed/actions/workflows/benchmarks.yml)
runs on a GitHub-hosted machine every Monday, and on demand. It
measures the runtime programs and ten imaging kernels against C;
a search written with effects, binary trees, number kernels and bit
manipulation, with parallel N-Queens, against ports in Rust, Bend, Goose and Blood
where there is one; and the front-end suite. Each native
program runs 21 times in random order after a warm-up, and every
answer is checked. The Fixed program for binary trees uses `unfold` and
`fold`, which the compiler joins, so it builds no tree while the others
build each one.

Each run publishes a summary and, for 90 days, a `results.json` with
the commit, the machine, the toolchain and every sample.

The runners are shared virtual machines, and two runs may get
different CPUs. Read the ratio of Fixed to another language, which is taken
within each round, not the milliseconds. The allocation counts are
exact on any machine. There are no instruction or cycle counts, since
the runners do not offer hardware counters. The
[method and its limits](https://github.com/Constructive-Programming/fixed/blob/main/bench/comparison/README.md#continuous-benchmarks)
are described beside the runner.

## Reproducing

```sh
bench/runtime/run.sh [RUNS]          # runtime baseline (default 5 runs)
SUITE=imaging bench/runtime/run.sh   # imaging kernels
sbt "bench/Jmh/run -prof gc"         # front-end suite
```

`bench/runtime/run.sh` builds every `bench/runtime/<program>.fixed`
with `sbt` twice per mode: plain (`fixed ship`, timed) and with
`--stats` (the runtime's counters). It builds each C version
`bench/runtime/c/<program>.c` with `clang -O2`. It runs each program
on its `.input`, checks the output against its `.expected`, and writes
`target/bench-runtime/runtime-<date>-<name>.md`. `REPORT_DIR` sets
another directory: `REPORT_DIR=docs/baselines` keeps the report as a
milestone baseline. `MODES` lists the build modes (default
`default no-specialise`; a mode is `default`,
`no-specialise` or `no-ownership-clones`), `B` sets the clone budget
(`--budget`), and `NAME` and `NOTE` name and describe the report. `LANES`
is the number of threads a Fixed program may use (default 1).
Instructions and cycles come from `perf stat` when it works; without a
counter those columns are left out. It needs `sbt`, `clang` and `bc` on
`PATH`. A program built with `--stats` and run with `FIXED_RT_STATS=1`
prints its counters as JSON on standard error; a plain build prints
only time and memory. With `WASM=1`, the default when `WASI_SDK_PATH`
names a wasi-sdk, each program is also built with `--stats` for
`wasm32-wasip1` and run once under `node`: its allocations, frees,
reuses, `dup`s, `drop`s, witness calls and frame cells must equal the
native build's, or the run fails naming the program and the counter
(no times on wasm).

`lodopab_fbp` and `walnut_fdk` read measured data that is not in the
repository. Without `/var/tmp/fixed-imaging/<program>.input` (`DATA`
names another directory) the runner says so and leaves the program out.
The plan `docs/plans/phase-5.1-numeric-arrays.md` §6 gives each file's
layout and checksum.
