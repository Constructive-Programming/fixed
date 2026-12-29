# Fixed benchmark medians

Each row shows the same input in all three styles. Plain uses folds and unfolds.
The handlers variant adds effect operations where the workload calls for them. The pure
Fibonacci function is identical in both higher-level programs.

## Serial CPU milliseconds

| Workload | Input | Direct | Plain | Handlers | Plain / direct | Handlers / plain |
|---|---:|---:|---:|---:|---:|---:|
| affine | 75000 | 34.37 | 38.23 | 93.00 | 1.11× | 2.43× |
| affine | 300000 | 132.38 | 148.31 | 368.27 | 1.12× | 2.48× |
| fork | 3000 | 38.62 | 68.72 | 1156.75 | 1.78× | 16.83× |
| fork | 12000 | 150.48 | 269.81 | 4631.94 | 1.79× | 17.17× |
| linear | 50000 | 39.61 | 39.80 | 43.34 | 1.00× | 1.09× |
| linear | 200000 | 154.09 | 154.45 | 169.81 | 1.00× | 1.10× |
| prune | 12000 | 54.07 | 75.83 | 1140.73 | 1.40× | 15.04× |
| prune | 48000 | 214.38 | 297.99 | 4556.26 | 1.39× | 15.29× |
| replay | 37500 | 44.65 | 43.07 | 126.75 | 0.96× | 2.94× |
| replay | 150000 | 173.59 | 167.45 | 504.05 | 0.96× | 3.01× |
| abort | 2000000 | 101.53 | 101.87 | 158.68 | 1.00× | 1.56× |
| bst | 16 | 168.09 | 1599.42 | 7252.21 | 9.52× | 4.53× |
| depth | 1 | 2.01 | 1.93 | 4.50 | 0.96× | 2.33× |
| depth | 32 | 9.03 | 9.74 | 21.09 | 1.08× | 2.17× |
| depth | 128 | 29.71 | 33.34 | 70.16 | 1.12× | 2.10× |
| depth | 512 | 114.37 | 127.92 | 268.81 | 1.12× | 2.10× |
| fib | 37 | 61.43 | 90.43 | 82.67 | 1.47× | 0.91× |
| generator | 200000 | 78.38 | 84.52 | 1636.88 | 1.08× | 19.37× |
| immutable | 4 MiB | 25.84 | 25.73 | 25.71 | 1.00× | 1.00× |
| immutable | 16 MiB | 98.85 | 98.86 | 98.65 | 1.00× | 1.00× |
| mutable | 4 MiB | 28.86 | 29.05 | 29.12 | 1.01× | 1.00× |
| mutable | 16 MiB | 112.89 | 114.07 | 113.19 | 1.01× | 0.99× |
| nested | 200000 | 78.55 | 78.64 | 112.69 | 1.00× | 1.43× |
| queens | N=13 | 533.67 | 2806.73 | 1202.67 | 5.26× | 0.43× |
| repeated | 2000000 | 32.98 | 37.73 | 247.85 | 1.14× | 6.57× |

Core inputs are batch counts. Extended inputs are depths, repetitions, Fibonacci
indices, tree sizes, board sizes or array sizes as appropriate.

## Median peak RSS in MiB

| Workload | Input | Direct | Plain | Handlers |
|---|---:|---:|---:|---:|
| bst | 16 | 1.99 | 2606.12 | 2.20 |
| fib | 37 | 2.04 | 2.11 | 2.16 |
| immutable | 4 MiB | 5.96 | 6.09 | 6.18 |
| immutable | 16 MiB | 18.01 | 18.01 | 18.12 |
| mutable | 4 MiB | 10.05 | 10.05 | 10.26 |
| mutable | 16 MiB | 34.06 | 34.07 | 34.20 |
| queens | N=13 | 1.99 | 128.37 | 2.00 |

## N-Queens elapsed milliseconds

These measurements include scheduling delays on a busy machine. Each row
counts 73,712 solutions. An em dash marks a compile failure (E113).

| Method | CPUs | Direct | Plain | Handlers |
|---|---:|---:|---:|---:|
| Tabulate | 1 | 639.94 | 6632.71 | 1538.92 |
| Tabulate | 2 | 596.72 | 3241.41 | 2133.84 |
| Tabulate | 4 | 327.12 | 1576.63 | 1841.66 |
| Tabulate | 8 | 471.62 | 2039.80 | 1780.37 |
| Explicit par | 1 | 921.74 | 5099.07 | — |
| Explicit par | 2 | 326.51 | 2331.08 | — |
| Explicit par | 4 | 346.78 | 2581.40 | — |
| Explicit par | 8 | 306.19 | 2064.50 | — |
| Processes | 1 | 609.41 | 5002.76 | 1994.80 |
| Processes | 2 | 406.86 | 1773.57 | 1049.26 |
| Processes | 4 | 262.47 | 1444.15 | 900.66 |
| Processes | 8 | 439.56 | 1173.18 | 1140.55 |

## BST bound experiment

| Step | CPU ms | Peak RSS MiB |
|---|---:|---:|
| plain | 1605.47 | 2606.14 |
| bounded | 177.28 | 2.11 |

## Allocation counts at the largest serial inputs

Separate instrumented builds, with one lane. Each cell reports runtime
`allocs` / `frame_allocs`. These count events over a run, not live bytes.

| Workload | Direct | Plain | Handlers |
|---|---:|---:|---:|
| abort | 2 / 0 | 2 / 0 | 2 / 2,000,000 |
| affine | 2 / 0 | 2 / 300,000 | 20,700,002 / 0 |
| bst | 2 / 0 | 2 / 195,041,467 | 390,082,933 / 48,760,367 |
| depth | 2 / 0 | 2 / 32,768 | 16,941,058 / 0 |
| fib | 2 / 0 | 2 / 1 | 2 / 1 |
| fork | 2 / 0 | 2 / 12,000 | 196,572,002 / 0 |
| generator | 2 / 0 | 2 / 0 | 102,600,002 / 0 |
| immutable | 3 / 0 | 3 / 0 | 5 / 0 |
| linear | 2 / 0 | 2 / 0 | 2 / 0 |
| mutable | 6 / 0 | 6 / 0 | 8 / 0 |
| nested | 2 / 0 | 2 / 0 | 2 / 0 |
| prune | 2 / 0 | 2 / 48,000 | 184,969,592 / 0 |
| queens | 2 / 0 | 64,490,205 / 64,490,190 | 37,399,049 / 59,815,314 |
| repeated | 2 / 0 | 2 / 0 | 4,000,002 / 0 |
| replay | 2 / 0 | 2 / 150,000 | 20,100,002 / 0 |
