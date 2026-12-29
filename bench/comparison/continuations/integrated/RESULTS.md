# Combined compiler measurements

[Interpretation, sources and method](README.md)

## Single CPU

Median process CPU time in milliseconds. Each row uses its largest input.

| Workload | Fixed plain | Fixed handlers | Rust | Bend | Goose | Blood | Fixed recursive | Recursive handlers |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Fibonacci 37 | 1.66 | 1.43 | 99.64 | 152.66 | 22.35 | 77.49 | 1.20 | 1.27 |
| Linear chain | 153.65 | 153.81 | 153.95 | 153.94 | 153.85 | 153.53 | 153.75 | 153.91 |
| Nested handlers | 77.66 | 77.88 | 77.82 | 78.06 | 106.44 | 77.49 | 77.75 | 77.83 |
| Abortive unwind | 101.01 | 153.15 | 101.34 | 111.33 | 104.61 | 118.88 | 100.53 | 129.68 |
| Generator | 84.09 | 255.20 | 78.03 | 78.33 | 78.03 | 77.67 | 77.91 | 239.48 |
| Affine unwind | 136.91 | 244.00 | 159.92 | 160.32 | 167.60 | 131.55 | 131.38 | 227.41 |
| Suspension at depth 512 | 117.50 | 212.84 | 138.13 | 138.30 | 138.34 | 113.29 | 113.60 | 199.00 |
| Eight resumes | 32.46 | 140.51 | 32.91 | 42.74 | 39.66 | 35.40 | 32.44 | 100.67 |
| Binary fork | 156.18 | 759.64 | 166.10 | 273.43 | 155.46 | 160.04 | 131.91 | 543.93 |
| Pruned search | 211.13 | 762.85 | 215.95 | 265.43 | 176.02 | 209.26 | 183.96 | 685.14 |
| Deep replay | 154.21 | 362.58 | 133.41 | 163.17 | 193.07 | 153.23 | 153.53 | 344.02 |
| Shared 16 MiB | 96.87 | 96.62 | 98.46 | 98.26 | 96.51 | 96.16 | 96.88 | 96.70 |
| Updated 16 MiB | 112.02 | 111.69 | 115.21 | 109.81 | 107.65 | 107.32 | 111.99 | 111.73 |
| BST, 16 keys | 5.38 | 686.78 | 165.03 | 221.25 | 33.14 | 186.47 | 5.45 | 520.91 |
| 13-Queens | 2700.40 | 521.36 | 32.22 | 55.86 | 32.63 | 46.24 | 462.47 | 493.23 |

## Native 13-Queens

Median elapsed milliseconds for 73,712 solutions.

| Implementation | 1 CPU | 2 CPUs | 4 CPUs | 8 CPUs | Speedup at 8× |
|---|---:|---:|---:|---:|---:|
| Fixed plain | 3280.57 | 1551.03 | 967.29 | 603.21 | 5.44 |
| Fixed handlers | 578.31 | 352.41 | 228.24 | 173.08 | 3.34 |
| Rust | 42.42 | 36.60 | 18.86 | 13.21 | 3.21 |
| Bend | 69.54 | 59.12 | 32.77 | 17.76 | 3.92 |
| Goose | 40.81 | 29.67 | 32.20 | 24.62 | 1.66 |
| Blood | 55.62 | 49.91 | 31.30 | 24.28 | 2.29 |
| Fixed recursive | 529.53 | 344.71 | 253.86 | 134.88 | 3.93 |
| Recursive handlers | 597.62 | 353.01 | 338.23 | 168.90 | 3.54 |
| Explicit par, plain | 2714.84 | 1447.67 | 843.77 | 961.52 | 2.82 |
| Explicit par, handlers | 517.55 | 275.45 | 178.24 | 107.75 | 4.80 |
| Explicit par, direct | 489.17 | 273.33 | 152.22 | 118.10 | 4.14 |

### Independent native rerun

Same worker limits and a fresh build. The host was shared during both runs.

| Implementation | 1 CPU | 2 CPUs | 4 CPUs | 8 CPUs |
|---|---:|---:|---:|---:|
| Fixed plain | 2571.13 | 1321.15 | 745.45 | 452.27 |
| Fixed handlers | 538.16 | 274.02 | 169.98 | 101.40 |
| Rust | 33.97 | 20.37 | 14.77 | 7.96 |
| Bend | 60.79 | 30.98 | 20.51 | 13.66 |
| Goose | 34.33 | 22.94 | 16.97 | 12.15 |
| Blood | 47.71 | 37.40 | 25.30 | 20.94 |
| Fixed recursive | 472.62 | 266.31 | 148.49 | 91.78 |
| Recursive handlers | 509.90 | 268.11 | 187.99 | 103.68 |

## Scale

Fitted CPU nanoseconds per input item.

| Kernel | Fixed folds | Fixed recursive | Rust | Bend | Goose | Blood |
|---|---:|---:|---:|---:|---:|---:|
| recurrence | 2.98 | 2.96 | 2.96 | 2.96 | 5.07 | 2.96 |
| gcd | 44.82 | 40.60 | 41.18 | 40.69 | 46.40 | 41.20 |
| decimal | 74.39 | 66.21 | 55.93 | 28.52 | 73.44 | 24.26 |

## Memory

Median process CPU milliseconds and peak resident MiB.

### Recursion-free Fixed

| Program | CPU ms | Peak MiB |
|---|---:|---:|
| fixed_histogram | 301.70 | 17.96 |
| fixed_range | 12.70 | 32.46 |
| fixed_simple | 8.64 | 17.93 |
| fixed_packed | 16.89 | 32.46 |
| fixed_stack | 57.93 | 124.11 |
| fixed_trees | 18.87 | 2.06 |

### Original memory suite

| Program | CPU ms | Peak MiB |
|---|---:|---:|
| bend_hist | 14.05 | 18.12 |
| fixed_histogram | 301.66 | 17.95 |
| fixed_range | 12.25 | 32.46 |
| rust_range | 12.74 | 32.42 |
| bend_simple | 10.39 | 18.16 |
| fixed_simple | 9.61 | 17.95 |
| blood_stack | 13.13 | 32.18 |
| fixed_packed | 17.12 | 32.49 |
| fixed_stack | 57.46 | 124.12 |
| fixed_trees | 116.25 | 10.05 |
| goose_tree | 64.43 | 7.87 |
| rust_arena | 120.49 | 8.09 |
| rust_box | 896.08 | 17.96 |

## Histogram

Elapsed milliseconds by worker limit. The XOR probe uses modified LLVM.

| Keys and implementation | 1 | 2 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|---:|
| 2^22 Fixed | 312.62 | 173.02 | 129.62 | 84.98 | 50.08 |
| 2^22 Bend | 17.37 | 13.85 | 13.27 | 14.31 | 12.48 |
| 2^22 XOR probe | 12.73 | 9.51 | 10.85 | 10.52 | 11.87 |
| 2^24 Fixed | 1268.24 | 727.16 | 407.79 | 255.21 | 173.34 |
| 2^24 Bend | 62.50 | 49.06 | 44.30 | 35.35 | 32.03 |
| 2^24 XOR probe | 47.06 | 39.84 | 34.21 | 35.51 | 32.58 |
