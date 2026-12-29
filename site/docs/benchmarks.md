{%
laika.excludeFromNavigation = true
%}

# Benchmarks

How fast are programs written in Fixed, and how much memory do they take?
This page compares them with the same programs in five other languages,
then with C on two larger suites. Every number comes from a program in the
repository, and [Reproducing](#reproducing) says how to run it.

## Compared with other languages

Nine small workloads, each written in Fixed, C, Rust,
[Goose](https://github.com/aardappel/goose),
[Blood](https://github.com/anomalyco/blood) and
[Bend 2](https://github.com/bendlang/bend). The bars are CPU time on one
core: shorter is better.

<!-- languages:bars -->

<div class="bench-grid">
<div class="bench"><p class="bench-title">Integer recurrence</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:80.2%"></span></span><span>150 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:80.0%"></span></span><span>150 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:80.0%"></span></span><span>150 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>188 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:80.1%"></span></span><span>150 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:80.2%"></span></span><span>150 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Euclid's gcd</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>125 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:92.1%"></span></span><span>115 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:91.1%"></span></span><span>113 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:97.2%"></span></span><span>121 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:91.3%"></span></span><span>114 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:83.8%"></span></span><span>104 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Format and parse</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:67.6%"></span></span><span>168 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:81.8%"></span></span><span>204 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>249 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:50.2%"></span></span><span>125 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:43.3%"></span></span><span>108 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:55.0%"></span></span><span>137 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Generator</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:76.9%"></span></span><span>131 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:71.0%"></span></span><span>121 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:71.2%"></span></span><span>121 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:71.6%"></span></span><span>122 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:71.2%"></span></span><span>122 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>171 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Array snapshots</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:91.1%"></span></span><span>76 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:91.4%"></span></span><span>76 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:91.7%"></span></span><span>76 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>83 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:91.6%"></span></span><span>76 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:92.8%"></span></span><span>77 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Binary trees</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:34.5%"></span></span><span>91 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:96.3%"></span></span><span>254 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>264 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:12.6%"></span></span><span>33 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:40.7%"></span></span><span>107 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:35.3%"></span></span><span>93 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Fibonacci</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:57.7%"></span></span><span>173 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:57.3%"></span></span><span>172 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>300 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:14.9%"></span></span><span>45 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:61.1%"></span></span><span>183 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:96.4%"></span></span><span>289 ms</span></div>
</div>
<div class="bench"><p class="bench-title">Search-tree shapes</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:87.1%"></span></span><span>96 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:50.9%"></span></span><span>56 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:88.1%"></span></span><span>97 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:11.4%"></span></span><span>13 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:88.4%"></span></span><span>97 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>110 ms</span></div>
</div>
<div class="bench"><p class="bench-title">13 queens</p>
<div class="bench-row bench-own"><span>Fixed</span><span class="bench-track"><span class="bench-bar" style="width:100.0%"></span></span><span>299 ms</span></div>
<div class="bench-row"><span>C</span><span class="bench-track"><span class="bench-bar" style="width:17.0%"></span></span><span>51 ms</span></div>
<div class="bench-row"><span>Rust</span><span class="bench-track"><span class="bench-bar" style="width:20.5%"></span></span><span>61 ms</span></div>
<div class="bench-row"><span>Goose</span><span class="bench-track"><span class="bench-bar" style="width:17.8%"></span></span><span>53 ms</span></div>
<div class="bench-row"><span>Blood</span><span class="bench-track"><span class="bench-bar" style="width:17.7%"></span></span><span>53 ms</span></div>
<div class="bench-row"><span>Bend</span><span class="bench-track"><span class="bench-bar" style="width:27.2%"></span></span><span>81 ms</span></div>
</div>
</div>

<!-- /languages:bars -->

What they show:

- **Loops and arrays run at the speed of C.** The recurrence, the copied
  arrays and Fibonacci are within 1% of it; gcd and the generator take 8 to
  9% more. The loops are written as a `fold` over a list that is never
  built.
- **Trees are cheap.** Fixed takes about a third of the time of C with
  `malloc` and of Rust with `Box`. Goose, which frees a whole tree at once,
  is almost three times as fast again.
- **13 queens is the weak spot**, at six times C. Fixed has no bit
  operations yet, so it reads each bit of the board with a division.
- **The search-tree shapes take 1.7 times the time of C**, and the same as
  Rust and Blood.
- **Goose wins the two pure recursions**, Fibonacci and the tree shapes. It
  builds through GCC, which expands a recursive function into itself
  several levels deep. The C programs here are built with `clang`, as Fixed
  builds on LLVM too; built with GCC they take about half the time or less
  on these two.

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
| Integer recurrence | 150.4 | 150.1 | 150.0 | 187.6 | 150.2 | 150.4 |
| Euclid's gcd | 124.6 | 114.7 | 113.5 | 121.1 | 113.8 | 104.5 |
| Format and parse | 168.1 | 203.6 | 248.8 | 124.8 | 107.8 | 136.9 |
| Generator | 131.3 | 121.1 | 121.5 | 122.3 | 121.5 | 170.7 |
| Array snapshots | 75.6 | 75.8 | 76.0 | 83.0 | 76.0 | 77.0 |
| Binary trees | 91.2 | 254.5 | 264.2 | 33.2 | 107.5 | 93.2 |
| Fibonacci | 173.2 | 172.0 | 300.0 | 44.7 | 183.4 | 289.2 |
| Search-tree shapes | 95.6 | 55.9 | 96.7 | 12.5 | 97.0 | 109.8 |
| 13 queens | 299.3 | 50.9 | 61.3 | 53.4 | 53.1 | 81.4 |

<!-- /languages:times -->

### On several threads

13 queens again, split into 256 independent parts, by elapsed time. The
Fixed program is a plain `tabulate`: the compiler finds that its elements
are independent and spreads them. The other five ask for threads in the
source.

<!-- languages:parallel -->

| Elapsed time, ms | 1 thread | 2 threads | 4 threads | 8 threads | 16 threads | Best speedup |
|---|---:|---:|---:|---:|---:|---:|
| Fixed | 288.2 | 149.8 | 81.9 | 46.0 | 36.1 | 8.0× |
| C | 25.2 | 13.9 | 7.2 | 4.3 | 3.5 | 7.2× |
| Rust | 23.9 | 12.8 | 7.0 | 4.4 | 4.3 | 5.6× |
| Goose | 24.5 | 13.5 | 7.6 | 5.0 | 5.8 | 4.9× |
| Blood | 24.8 | 13.7 | 8.1 | 5.8 | 4.9 | 5.1× |
| Bend | 36.6 | 19.8 | 11.2 | 7.0 | 6.3 | 5.8× |

<!-- /languages:parallel -->

Fixed gains as much from more threads as the others do, from a start that
is twelve times slower. These programs jump from one free square to the
next with bit operations, where the Fixed one tries every square, so the
gap here is wider than in the table above.

### Memory

Peak resident memory of the whole process, its runtime included:

<!-- languages:memory -->

| Peak memory, MiB | Fixed | C | Rust | Goose | Blood | Bend |
|---|---:|---:|---:|---:|---:|---:|
| Integer recurrence | 4.3 | 1.6 | 1.9 | 1.9 | 1.9 | 6.3 |
| Euclid's gcd | 4.3 | 1.6 | 1.9 | 1.9 | 1.9 | 6.2 |
| Format and parse | 4.3 | 1.6 | 2.0 | 1.9 | 1.9 | 6.3 |
| Generator | 4.1 | 1.6 | 1.9 | 1.9 | 1.9 | 6.1 |
| Array snapshots | 36.1 | 33.7 | 34.1 | 37.1 | 33.9 | 40.3 |
| Binary trees | 12.3 | 9.6 | 10.0 | 7.1 | 5.7 | 14.1 |
| Fibonacci | 4.1 | 1.6 | 2.0 | 1.9 | 1.9 | 6.3 |
| Search-tree shapes | 4.3 | 1.6 | 2.0 | 2.0 | 1.9 | 6.3 |
| 13 queens | 4.1 | 1.6 | 1.9 | 2.0 | 1.9 | 6.3 |

<!-- /languages:memory -->

### How to read these numbers

- They are nine small programs. They do not rank languages, and say nothing
  about large programs, compile times or libraries.
- Every program computes the same answer, which the runner compares with
  one it computes itself in another way. The algorithm is the same too,
  written as each language would have it.
- Fixed and Rust stop on integer overflow in these builds, and C, Goose,
  Blood and Bend were built with their release defaults. C uses `snprintf`
  and `strtoul` for the text, which do more than this workload needs.
- The Fixed searches (Fibonacci, the tree shapes and the queens) are `rec
  fn`, which the compiler accepts with a warning. Written as an `unfold`
  and a `fold`, the last two are not fused today: the tree of calls is
  built, which takes many times the time and, for the tree shapes, 2.6 GiB.
- Binary trees are read twice on purpose. Read once, the Fixed version is
  fused and allocates nothing.
- Medians of 9 runs in random order, start of the process included, on an
  AMD Ryzen AI MAX+ 395 on 2026-12-29. The machine had other light work.
  The runs of one program differ by about 1%, by a few percent for the
  slowest cases. Fixed is at `5469326e`; the versions of the others are in
  [`bench/languages`](https://github.com/Constructive-Programming/fixed/tree/main/bench/languages).

## Runtime baseline

Nineteen small programs that each stress one part of the runtime: lists,
trees, closures, records, text and failure. Each has a C version of the
same algorithm. The numbers are Fixed over C, so below 1 is faster than C:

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
  extra one shows. `temps` runs for less than 2 ms.

The report also counts allocations, reuses and reference-count operations:
[`runtime-2026-12-29-site.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/runtime-2026-12-29-site.md).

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
