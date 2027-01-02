{%
laika.excludeFromNavigation = true
%}

# Benchmarks

How fast are programs written in Fixed, and how much memory do they take?
This page compares them with the same programs in five other languages,
then with C on two larger suites. Every number comes from a program in the
repository, and [Reproducing](#reproducing) says how to run it.

The numbers on this page come from personal machines. A
[GitHub-hosted run](#hosted-runs) every week gives numbers that anyone can
reproduce.

## Compared with other languages

Nine small workloads, each written in Fixed, C, Rust,
[Goose](https://github.com/aardappel/goose),
[Blood](https://github.com/anomalyco/blood) and
[Bend 2](https://github.com/bendlang/bend). The bars are CPU time on one
core: shorter is better.

<!-- languages:bars -->

<div class="bench-grid">
<div class="bench"><p class="bench-title">Integer recurrence</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:80.7%"></span></span><span>161 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:80.1%"></span></span><span>160 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:79.8%"></span></span><span>159 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>199 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:80.1%"></span></span><span>160 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:80.2%"></span></span><span>160 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Euclid's gcd</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>134 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:91.8%"></span></span><span>123 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:89.2%"></span></span><span>120 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:95.1%"></span></span><span>128 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:90.2%"></span></span><span>121 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:81.9%"></span></span><span>110 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Format and parse</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:54.9%"></span></span><span>162 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:84.1%"></span></span><span>248 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>295 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:45.8%"></span></span><span>135 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:40.4%"></span></span><span>119 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:49.2%"></span></span><span>145 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Generator</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:77.9%"></span></span><span>142 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:71.3%"></span></span><span>130 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:71.7%"></span></span><span>130 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:72.1%"></span></span><span>131 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:71.8%"></span></span><span>131 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>182 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Array snapshots</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:95.0%"></span></span><span>91 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:96.0%"></span></span><span>92 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:96.3%"></span></span><span>93 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>96 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:92.4%"></span></span><span>89 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:92.3%"></span></span><span>89 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Binary trees</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:34.5%"></span></span><span>111 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:84.7%"></span></span><span>272 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>321 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:11.5%"></span></span><span>37 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:42.4%"></span></span><span>136 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:34.2%"></span></span><span>110 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Fibonacci</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:0.1%"></span></span><span>&lt;1 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:63.2%"></span></span><span>209 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:97.9%"></span></span><span>324 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:15.0%"></span></span><span>50 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:62.0%"></span></span><span>205 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>331 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Search-tree shapes</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:2.3%"></span></span><span>3 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:52.5%"></span></span><span>66 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:82.9%"></span></span><span>104 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:11.5%"></span></span><span>14 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:83.7%"></span></span><span>105 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>126 ms</span></div>
</div>
<div class="bench"><p class="bench-title">13 queens</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:80.3%"></span></span><span>67 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:81.0%"></span></span><span>68 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:80.8%"></span></span><span>68 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:69.9%"></span></span><span>58 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:71.2%"></span></span><span>60 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>84 ms</span></div>
</div>
</div>

<!-- /languages:bars -->

What they show:

- **Loops and arrays run at the speed of C.** The recurrence and the copied
  arrays are within 1% of it (array snapshots are slightly faster than C and
  Rust); gcd and the generator take 9% more. The loops are written as a `fold`
  over a list that is never built.
- **Trees are cheap.** Fixed takes 41% of the time of C with `malloc` (2.5×
  faster) and 35% of Rust with `Box` (2.9× faster). Goose, which frees a whole
  tree at once, is three times as fast again.
- **13 queens beats C and Rust** (67.1 ms vs 67.8 ms in C and 67.6 ms in Rust).
  It is an `unfoldN` and a `fold` over the tree of moves, which the compiler
  joins, so that the tree is never built.
- **Do not read Fibonacci and the tree shapes as a race.** The Fixed
  compiler puts a recursive function into itself a few levels deep and
  makes identical pure calls once. Both programs repeat the same calls all
  the time, so Fixed makes far fewer of them than the others do. With that
  turned off (`--no-recursive-inline`) they take 176 ms and 101 ms: the time
  of C for Fibonacci, and 1.8 times it for the shapes.
- **Goose is the fastest of the others on those two.** It builds through
  GCC, which also expands a recursive function into itself. The C programs
  here are built with `clang`; built with GCC they take about half the time
  or less.

| Workload | What one run does |
|---|---|
| Integer recurrence | 64 million steps of `(x * 25173 + 13849) % 65521`, each from the last |
| Euclid's gcd | 4 million pairs of numbers |
| Format and parse | 8 million numbers to decimal text, a `1` put before it, and back |
| Generator | 400,000 sequences of 128 numbers, produced and summed |
| Array snapshots | an array of 16 MiB; four versions, each with one element changed, read whole |
| Binary trees | 15 million nodes in short-lived trees, each tree read twice |
| Fibonacci | `fib(40)` by the two-way recursion |
| Search-tree shapes | counts the 35 million ordered trees of 16 keys |
| 13 queens | counts the 73,712 solutions, trying each square of a row |

<!-- languages:times -->

| CPU time, ms | Fixed | C | Rust | Goose | Blood | Bend |
|---|---:|---:|---:|---:|---:|---:|
| Integer recurrence | 160.9 | 159.8 | 159.1 | 199.4 | 159.7 | 159.8 |
| Euclid's gcd | 134.3 | 123.4 | 119.8 | 127.7 | 121.2 | 110.0 |
| Format and parse | 161.8 | 248.0 | 294.8 | 135.0 | 119.1 | 144.9 |
| Generator | 141.7 | 129.7 | 130.5 | 131.2 | 130.5 | 181.9 |
| Array snapshots | 91.3 | 92.2 | 92.6 | 96.1 | 88.8 | 88.7 |
| Binary trees | 111.0 | 272.3 | 321.4 | 37.0 | 136.2 | 109.9 |
| Fibonacci | 0.5 | 209.3 | 324.3 | 49.7 | 205.4 | 331.4 |
| Search-tree shapes | 2.9 | 66.2 | 104.5 | 14.5 | 105.5 | 126.0 |
| 13 queens | 67.1 | 67.8 | 67.6 | 58.5 | 59.5 | 83.6 |

<!-- /languages:times -->

### On several threads

13 queens again, split into 256 independent parts, by elapsed time. The
Fixed program is a plain `tabulate`: the compiler finds that its elements
are independent and spreads them. The other five ask for threads in the
source.

<!-- languages:parallel -->

| Elapsed time, ms | 1 thread | 2 threads | 4 threads | 8 threads | 16 threads | Best speedup |
|---|---:|---:|---:|---:|---:|---:|
| Fixed | 22.5 | 12.1 | 8.3 | 6.6 | 5.1 | 4.4× |
| C | 25.7 | 13.2 | 8.3 | 5.7 | 4.1 | 6.2× |
| Rust | 25.1 | 12.8 | 7.6 | 5.4 | 4.6 | 5.5× |
| Goose | 26.0 | 14.6 | 7.9 | 8.4 | 6.1 | 4.3× |
| Blood | 27.1 | 15.6 | 9.4 | 6.5 | 4.9 | 5.5× |
| Bend | 38.9 | 21.5 | 13.0 | 8.8 | 6.7 | 5.8× |

<!-- /languages:parallel -->

On one thread Fixed is the fastest of the six (22.5 ms vs 25.7 ms in C and
25.1 ms in Rust). With 16 threads it reaches 5.1 ms (4.4× speedup, 1.24× the
time of C). These programs jump from one free square to the next with bit
operations, where those of the table above try every square.

### Memory

Peak resident memory of the whole process, its runtime included:

<!-- languages:memory -->

| Peak memory, MiB | Fixed | C | Rust | Goose | Blood | Bend |
|---|---:|---:|---:|---:|---:|---:|
| Integer recurrence | 2.2 | 1.6 | 2.0 | 2.0 | 1.6 | 2.2 |
| Euclid's gcd | 2.2 | 1.7 | 2.0 | 2.0 | 1.8 | 2.2 |
| Format and parse | 2.2 | 1.7 | 2.0 | 2.1 | 1.7 | 2.2 |
| Generator | 2.2 | 1.6 | 2.0 | 2.0 | 1.7 | 2.2 |
| Array snapshots | 34.2 | 33.6 | 34.0 | 34.2 | 33.7 | 34.2 |
| Binary trees | 10.1 | 9.5 | 10.0 | 5.2 | 5.9 | 8.1 |
| Fibonacci | 2.2 | 1.7 | 2.0 | 2.1 | 1.7 | 2.2 |
| Search-tree shapes | 2.2 | 1.7 | 2.0 | 2.2 | 1.7 | 2.2 |
| 13 queens | 2.1 | 1.7 | 2.0 | 2.1 | 1.7 | 2.3 |

<!-- /languages:memory -->

### How to read these numbers

- They are nine small programs. They do not rank languages, and say nothing
  about large programs, compile times or libraries.
- Every program computes the same answer, which the runner compares with
  one it computes itself in another way. The algorithm is the same too,
  written as each language would have it. What a compiler makes of it is
  not: see Fibonacci and the tree shapes above.
- Fixed and Rust stop on integer overflow in these builds, and C, Goose,
  Blood and Bend were built with their release defaults. C uses `snprintf`
  and `strtoul` for the text, which do more than this workload needs.
- Fibonacci and the tree shapes are each an `unfold` and a `fold`, which the
  compiler fuses into a recursive function. The step of the tree shapes adds
  with `wrappingAdd`. A sum that can overflow is an effect, and a step with an
  effect is not fused: the tree of calls would be built, which takes 0.4
  seconds and 2.6 GiB.
- Binary trees are read twice on purpose. Read once, the Fixed version is
  fused and allocates nothing.
- Medians of 9 runs in random order, start of the process included, on an
  AMD Ryzen AI 9 PRO 465 on 2027-01-01. The machine had other light work.
  The runs of one program differ by about 1%, by a few percent for the
  slowest cases. Fixed is at `36dbe1d0`; the versions of the others are in
  [`bench/languages`](https://github.com/Constructive-Programming/fixed/tree/main/bench/languages).

## Runtime baseline

Twenty-seven small programs that each stress one part of the runtime: lists,
trees, closures, records, text, streams and failure. Each has a C version of
the same algorithm. The table has the nineteen that there were when it was
measured. The numbers are Fixed over C, so below 1 is faster than C:

| Program | Cycles, ×C | Instructions, ×C | Time (ms) |
|---|---:|---:|---:|
| `acc_loop` | 0.94 | 1.00 | 6.7 |
| `bintrees` | 0.34 | 0.26 | 8.8 |
| `closures` | 0.98 | 1.02 | 5.8 |
| `fail_chain` | 0.89 | 1.32 | 2.8 |
| `fresh_map` | 1.00 | 1.21 | 6.7 |
| `generic_chain` | 0.90 | 0.91 | 6.7 |
| `generic_sum` | 0.98 | 1.09 | 7.0 |
| `inversions` | 1.04 | 1.18 | 11.1 |
| `list_pipeline` | 1.03 | 1.06 | 6.4 |
| `nat_loop` | 1.27 | 1.39 | 6.6 |
| `pairs` | 0.24 | 0.14 | 2.8 |
| `points` | 0.17 | 0.12 | 2.0 |
| `rbset` | 1.31 | 1.73 | 55.1 |
| `records` | 0.94 | 1.08 | 0.7 |
| `scratch_tree` | 0.41 | 0.30 | 7.5 |
| `shared_map` | 0.41 | 0.13 | 8.4 |
| `strings` | 0.68 | 0.65 | 16.7 |
| `temps` | 1.21 | 1.80 | 1.7 |
| `tree_twice` | 0.25 | 0.22 | 11.8 |

In 14 of the 19, Fixed takes as many cycles as C or fewer (to within 1%).

- **The large wins are structures that are never built.** `points`,
  `pairs`, `bintrees`, `tree_twice` and `scratch_tree` describe a list or
  a tree and then read it. The compiler joins the two steps; the C version
  allocates, as its source says.
- **`rbset` is the furthest behind**, at 1.31. It inserts into a red-black
  tree, updates its nodes in place and pays for the reference counts that
  allow it.
- **`nat_loop` and `temps`** are loops of a few instructions, where each
  extra one shows. `temps` ran for less than 2 ms. It has since been replaced:
  its records became plain values, and the new `temps` needs a cell for each.

The report also counts allocations, reuses and reference-count operations:
[`runtime-2026-12-29-site.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/runtime-2026-12-29-site.md).
This table and the imaging table below are from `5469326e`, a few commits
before the comparison above.

## Imaging kernels

Thirteen programs over the packed array of numbers, each with a C version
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
- `octree_cast`: the image of a 128³ phantom, 256 × 256 rays with a
  sample every half voxel, cast through an octree of the volume's uniform
  parts. The tree is built by an `unfold`, and a closure gives each value
  its colour and opacity. The image is that of the caster that visits
  every sample, to the last bit: a second line of input, `check`, casts
  both and counts the pixels that differ.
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

Each gives the result of its C version, and none copies an array. Fixed
over C, on one thread:

| Program | Cycles, ×C | Instructions, ×C | Time (ms) |
|---|---:|---:|---:|
| `beer_lambert` | 1.00 | 0.99 | 20.5 |
| `components` | 1.03 | 1.09 | 24.8 |
| `filter_chain` | 0.90 | 1.03 | 13.3 |
| `filter_grid` | 0.88 | 0.99 | 12.5 |
| `lodopab_fbp` | 1.01 | 1.13 | 389.4 |
| `median_filter` | 0.91 | 1.04 | 73.1 |
| `mri_sense` | 1.70 | 3.39 | 198.9 |
| `phantom_cone` | 1.00 | 1.21 | 182.9 |
| `phantom_fbp` | 0.97 | 1.07 | 125.8 |
| `registration` | 1.13 | 1.17 | 74.6 |
| `sirt` | 0.96 | 1.12 | 164.6 |

`walnut_fdk` was not part of this run, since its data was not on the
machine. The [run of 2026-12-28](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/imaging-2026-12-28-rows.md),
on an AMD Ryzen Threadripper PRO 3955WX, has it at 1.08 times the cycles
of C.

`octree_cast` is newer than this run. On that Threadripper it takes 0.98
times the cycles of C and 1.24 times the instructions. On 16 threads it
takes 22.5 ms in place of 230.9, since it builds the octree in parallel
too; the C version is sequential. The
[run of 2026-12-30](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/imaging-2026-12-30-octree-parallel.md)
has these numbers, and all thirteen kernels on that machine.

**Why they are close to C.** Most of these checks and cells are in the
source and not in the program:

- The bounds test of a read goes where the prover shows the index in
  range, also from [what a signature says](cookbook/properties.md#facts-in-a-signature).
  The overflow checks of index arithmetic go the same way, and LLVM is
  told which operations cannot overflow.
- An array that nobody else holds is written in place.
- A record of up to eight words is its fields, in registers, and has no
  cell.
- A `tabulate` over an image counts its column and its line, where the C
  versions divide each position by the width. That is part of why
  `filter_chain` and `filter_grid` are below 1. C written with two loops
  would not divide either.

Two programs changed after these measurements. `components` and its C
version have one pass less over the labels, and `mri_sense` proves its
reads, so it runs about a third of the instructions counted here.

**Where they are not.** `mri_sense` takes 1.70 times the cycles of C and
3.39 times the instructions. The rest are within 13%.

On several threads the kernels fill their arrays in parallel, with the
same result and no change to the source:

| Program | 1 thread (ms) | 16 threads (ms) | Speedup |
|---|---:|---:|---:|
| `beer_lambert` | 20.5 | 7.8 | 2.6× |
| `components` | 24.8 | 21.5 | 1.2× |
| `filter_chain` | 13.3 | 5.5 | 2.4× |
| `filter_grid` | 12.5 | 6.3 | 2.0× |
| `lodopab_fbp` | 389.4 | 34.2 | 11.4× |
| `median_filter` | 73.1 | 6.8 | 10.8× |
| `mri_sense` | 198.9 | 89.3 | 2.2× |
| `phantom_cone` | 182.9 | 15.8 | 11.6× |
| `phantom_fbp` | 125.8 | 10.6 | 11.9× |
| `registration` | 74.6 | 24.3 | 3.1× |
| `sirt` | 164.6 | 16.6 | 9.9× |

The programs that gain least spend their time in what stays sequential:
reading the input, or a loop that writes one array over and over.
`registration` asks for six costs at a time, so six threads are all it
uses.

How each number was reached, change by change, is in the dated reports
under [`docs/baselines`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/README.md).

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

To see how often a site allocates, run
`python3 bench/comparison/placement.py` from the repository root.
The [local list probes](https://github.com/Constructive-Programming/fixed/tree/main/bench/comparison/placement)
compare two folds with two recursive readers of the same list. They check
the answers and count heap allocations, frame allocations and reference
duplications over one million iterations. A list that is written out in
the function that folds it is not built: the two folds make no allocation
for each iteration, where they made four.

## The performance gate

Every change to the compiler is compared with the commit before it, on
the same machine. A change that costs a program more than 1% in
instructions or cells, or the compiler more than 5% in memory, is
blocked. So is one that is more than 20% slower, in run time or in build
time, than a baseline that moves every week and with every release. The
author can accept a loss by giving its reason in the commit message. The
[limits and the way to run it](https://github.com/Constructive-Programming/fixed/blob/main/bench/comparison/README.md#the-performance-gate)
are in the repository.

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
python3 bench/languages/run.py       # the six languages
bench/runtime/run.sh [RUNS]          # runtime baseline (default 5 runs)
SUITE=imaging bench/runtime/run.sh   # imaging kernels
sbt "bench/Jmh/run -prof gc"         # front-end suite
```

`bench/languages/run.py` needs the toolchains of the six languages:
[`bench/languages/README.md`](https://github.com/Constructive-Programming/fixed/blob/main/bench/languages/README.md)
lists the versions and the variables that name them. It checks every
result, measures, and writes the tables and bars of this page.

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
