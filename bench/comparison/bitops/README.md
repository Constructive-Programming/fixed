# Fixed Bit-Manipulation Benchmark Report & Five-Language Rerun

> This study is finished. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops) is the last with its raw data and all of its scripts. Check it out to run the commands below.

29 December 2026 · Branch `kryptt/fixed-bit-operations` · Base `29f2b66f` (compiler baseline `14a3e80f`) · New compiler `f234e5de` (commits `48081231`, `e97c5ff7`, `77b58621`, `f234e5de`)

All prior control programs and measurements under [`bench/comparison/continuations/integrated/`](../continuations/integrated/README.md) are preserved unchanged. New scripts, sources, IR dumps, runtime counters, raw CSVs, and the full five-language + runtime/imaging rerun live under `bench/comparison/bitops/`.

## Headline Results

- **Histogram (`2^24` keys, checksum `3619189904`, 1 CPU):** Replacing the arithmetic XOR workaround with native `xor` only (`xor_only`) cut median wall time from **1,291.75 ms** to **52.51 ms** (CPU **44.01 ms**), matching the temporary LLVM XOR probe (**52.68 ms** wall / **44.17 ms** CPU) within 0.4%. The idiomatic recursion-free variant using capability-polymorphic `fn mix(x: N is Bits) -> N` and `.and(255)` (`native`) ran in **41.46 ms** wall (**37.49 ms** CPU) — **31.2× faster** than arithmetic Fixed, **21% faster** than the LLVM XOR probe, and faster than both `clang -O3` C (**47.70 ms** wall / **39.59 ms** CPU) and Bend (**61.86 ms** wall / **57.61 ms** CPU). Specialized `fx_u_mix[u32]` lowers to 6 straight-line `shl`/`lshr`/`xor` instructions (`alwaysinline`), with 3 heap allocations, 0 frame allocations, 0 witness calls, and 4,194,304 exclusive array reuses (`2^22` stats run).
- **N=13 Queens (`73,712` solutions, checked sum preserved):**
  - Moving from arithmetic div/rem to bit masks with the exact same column-by-column search order (`mask_plain`, 64,490,204 nodes) eliminated all producer `Overflow`/`DivideByZero` effects, unlocking complete `Moves.unfoldN` fusion (**64,490,142 → 2 heap allocations**, **0 unfused sites**, **15.75–111.30 MiB → 1.90 MiB RSS**) and cutting 1-CPU wall time from **2,822.57 ms** to **103.95 ms** (**27.2× faster**).
  - Switching to lowest-set-bit enumeration (`lowbit_plain`, 6,391,541 nodes, 1,716,651 choices, max depth 59) cut 1-CPU wall time to **30.51 ms** (CPU **27.95 ms**, 2 heap allocs, 0 frames, 1.90 MiB RSS) — **92.5× faster** than `arith_plain` and **faster than Rust rayon on 1 CPU** (**33.47 ms** wall / **32.11 ms** CPU). At 8 CPUs, `lowbit_foldsetbits` reached **9.79 ms** and `lowbit_plain` reached **10.31 ms** (Rust: **8.85 ms**).
  - Multi-shot handler Queens (`lowbit_handlers`, forced moves skip `Choice.choose()`) dropped from **557.75 ms** (`arith_handlers`) to **59.14 ms** on 1 CPU (**9.4× faster**), and from **112.87 ms** to **16.45 ms** on 8 CPUs (**6.9× faster**), cutting local continuation frames **2.72×** (`4,674,744 → 1,716,520`).
- **Isolated `BitComposition.foldSetBits` (`u64` words, 1 CPU):** Capability-polymorphic `fn foldWord(x: N is BitComposition) -> u64` fused to a register-only SSA loop with **2 heap allocations** (stdin/stdout only), **0 frame allocations**, and **0 witness calls**. On dense words (2M words, 61–63 set bits), `foldSetBits` took **133.72 ms** wall (**120.43 ms** CPU) vs **141.94 ms** (`explicit_direct`) and **179.83 ms** (`explicit_bounded`). On sparse words (20M words, 1–3 set bits), CPU medians were within ~3% (**87.97 ms** vs **86.80 ms** / **84.90 ms**, ~4.4 ns/word).
- **Five-language & runtime/imaging rerun:** Zero regressions on unchanged controls. All 19 `runtime` and 12 `imaging` benchmarks vs C matched prior instruction counts (to 0.0–0.1 M) and every single allocation/reuse/dup/drop/witness counter identically.

---

## 1. Histogram: 4-Way Controlled Comparison

Driver: [`bench_histogram.py`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/bench_histogram.py) · Control `arith`: `git show fb3b7c71:bench/comparison/memory/histogram.fixed` · Sources: [`histogram_xor_only.fixed`](histogram/histogram_xor_only.fixed), [`histogram_native.fixed`](histogram/histogram_native.fixed) · Raw data: [`histogram/samples.csv`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/histogram/samples.csv), [`histogram/results.csv`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/histogram/results.csv), [`histogram/counters.json`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/histogram/counters.json), [`histogram/ir_summary.json`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/histogram/ir_summary.json).

All runs validated against exact checksums (`2^22`: `2193965948`, `2^24`: `3619189904`), 9 randomized rounds + 1 warmup, pinned CPU affinity.

### `2^24` keys (16,777,216 keys) — Median Wall Time (ms) and 1-CPU Metrics

| Program | 1 CPU Wall (ms) | 1 CPU CPU (ms) | 2 CPUs | 4 CPUs | 8 CPUs | 16 CPUs | Peak RSS (MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Fixed `arith` (control) | 1,291.75 | 1,204.49 | 865.70 | 472.92 | 460.70 | 246.26 | 65.74 |
| Fixed `probe` (temp LLVM XOR) | 52.68 | 44.17 | 47.67 | 33.88 | 38.88 | 57.32 | 65.86 |
| Fixed `xor_only` (native `xor`) | 52.51 | 44.01 | 43.27 | 38.66 | 39.58 | 48.64 | 65.74 |
| Fixed `native` (`mix: Bits`, shifts+`and`) | **41.46** | **37.49** | **33.39** | **33.74** | **37.73** | **43.12** | 65.74 |
| Bend (2,048 blocks) | 61.86 | 57.61 | 61.55 | 46.63 | 44.19 | 62.56 | 68.11 |
| Bend `serial` (1 block) | 63.51 | 54.80 | — | — | — | — | 65.92 |
| C (`clang -O3`, 1 CPU) | 47.70 | 39.59 | — | — | — | — | 65.46 |

### `2^22` keys (4,194,304 keys) — Median Wall Time (ms) and Counters

| Program | 1 CPU Wall (ms) | 1 CPU CPU (ms) | 8 CPUs | 16 CPUs | Heap Allocs | Frame Allocs | Excl. Reuses | Witness Ops |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Fixed `arith` | 354.15 | 302.60 | 151.26 | 88.62 | 3 | 0 | 4,194,304 | 0 |
| Fixed `probe` | 13.40 | 11.73 | 14.42 | 14.13 | — | — | — | — |
| Fixed `xor_only` | 18.49 | 11.81 | 12.83 | 14.26 | 3 | 0 | 4,194,304 | 0 |
| Fixed `native` | **12.90** | **10.27** | **9.25** | **12.23** | 3 | 0 | 4,194,304 | 0 |
| Bend (2,048 blocks) | 21.65 | 16.79 | 18.78 | 29.50 | — | — | — | — |
| Bend `serial` | 16.39 | 14.41 | — | — | — | — | — | — |
| C (`clang -O3`) | 10.83 | 9.69 | — | — | — | — | — | — |

**Generated LLVM IR ([`histogram/native22.ll`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/histogram/native22.ll#L452-L463)):** `fn mix(x: N is Bits) -> N` specializes at `u32` with zero table calls (`has_table_call: false`) and constant-folded shift counts (zero dynamic guards):

```llvm
define internal i32 @"fx_u_mix[u32]"(i32 %x.26) alwaysinline {
entry:
  br label %loop
loop:
  %t.153 = shl i32 %x.26, 13
  %t.154 = xor i32 %x.26, %t.153
  %t.185 = lshr i32 %t.154, 17
  %t.186 = xor i32 %t.154, %t.185
  %t.193 = shl i32 %t.186, 5
  %t.194 = xor i32 %t.186, %t.193
  ret i32 %t.194
}
```

Once key generation uses native shifts and XOR, the serial bin-counting pass dominates elapsed time, explaining why both `native` and `probe` flatten above 2–4 workers (matching the prediction in [`docs/plans/benchmark-opportunities.md`](../../../docs/plans/benchmark-opportunities.md#4-automatic-parallelism-and-reductions)).

---

### Read-only histogram inputs

The W119 warning flagged two parameters in both generated programs. The key
array in `count` and the bin array in `digest` only need
`is RandomAccess of (u32, u64)`. The bin accumulator still needs `Updating`.
The native version also drops two unused `Overflow` declarations. Both sources
pass the combined W119 and bit-operations compiler without warnings.

The paired run compares the original sources at `e35ed7c0` with these changes
using the same bit-operations compiler. Medians below are elapsed milliseconds
for 16,777,216 keys. Each cell represents nine randomized trials after warmup.

| Program | 1 CPU before | 1 CPU after | 8 CPUs before | 8 CPUs after |
|---|---:|---:|---:|---:|
| Native shifts | 36.33 | 36.27 | 22.54 | 22.44 |
| XOR only | 41.43 | 41.38 | 29.90 | 28.27 |
| Native shifts, specialization off | 39.84 | 38.40 | 39.39 | 39.84 |
| XOR only, specialization off | 46.77 | 47.02 | 48.95 | 48.88 |

All 720 samples matched their expected checksums at both input sizes. The
instrumented runs at 4,194,304 keys had identical counters before and after
within each mode. All used three heap allocations, zero frame allocations and
zero witness calls. Default builds reused the bin array exclusively. With
specialization disabled, the runtime checked uniqueness on every update.
The default single-CPU differences are smaller than the median absolute
deviations. Compare within this sweep because machine load varied between runs.

Run `python3 bench/comparison/bitops/histogram_specificity.py` from the repository
root with the compiler classpath described below. This writes
[paired samples](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/histogram/specificity/samples.csv),
[medians](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/histogram/specificity/results.csv) and
[counters](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/histogram/specificity/counters.json) separately from the original sweep.

## 2. N=13 Queens: Mask-Only & Lowest-Set-Bit Enumeration

CI runs none of the variants below, but [`queens.fixed`](../../programs/recursion/queens.fixed), which takes a board of any size and is written for the reader, with [`BitSet`](../../../docs/plans/bit-set.md) for its sets of columns and diagonals, on `u64` up to 64 rows and on `BitArray` above: a search tree whose nodes put a queen on the lowest free place or pass it over, with `n * n` squares as the bound of its depth. It has no forced moves and no table of prefixes, and also builds no tree.

Driver: [`bench_queens.py`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/bench_queens.py) · Reference sources: [`queens_mask_plain_tabulate.fixed`](queens/queens_mask_plain_tabulate.fixed), [`queens_lowbit_plain_tabulate.fixed`](queens/queens_lowbit_plain_tabulate.fixed), [`queens_lowbit_handlers_tabulate.fixed`](queens/queens_lowbit_handlers_tabulate.fixed), [`queens_lowbit_foldsetbits_tabulate.fixed`](queens/queens_lowbit_foldsetbits_tabulate.fixed) · Raw data: [`queens/samples.csv`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/queens/samples.csv), [`queens/results.csv`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/queens/results.csv), [`queens/search_metrics.json`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/queens/search_metrics.json), [`queens/counters.json`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/queens/counters.json), [`queens/fusion_summary.json`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/queens/fusion_summary.json).

Small boards (`N = 4..8`: `2, 10, 4, 40, 92`) and `N = 13` (`73,712`) were validated independently before timing. All variants keep the checked answer sum (`a + b` with `Overflow`) intact and never reach fallback depth `171`:

| Strategy (`N = 13`) | Solutions | Search Nodes | Choices | Max Depth |
|---|---:|---:|---:|---:|
| Column-by-column (`arith` / `mask`) | 73,712 | 64,490,204 | 4,674,889 | 103 |
| Lowest-set-bit (`lowbit`, forced moves skip choice) | 73,712 | 6,391,541 | 1,716,651 | 59 |

### Automatic Tabulation (`Updating.tabulate(256, prefix)`) — Median Wall Time (ms), Counters & Fusion

| Variant | 1 CPU Wall | 1 CPU CPU | 2 CPUs | 4 CPUs | 8 CPUs | 8-CPU Speedup | Peak RSS (1/8 CPU MiB) | Heap Allocs | Frame Allocs | Unfused Sites |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `arith_plain` (control) | 2,822.57 | 2,660.90 | 1,617.80 | 908.77 | 433.95 | 6.50× | 15.75 / 111.30 | 64,490,142 | 0 | 1 (`Overflow`) |
| `arith_direct` (control) | 506.62 | 459.01 | 254.16 | 159.45 | 108.99 | 4.65× | 1.87 / 1.92 | 2 | 0 | — |
| `arith_handlers` (control) | 557.75 | 520.46 | 296.52 | 164.85 | 112.87 | 4.94× | 1.88 / 1.87 | 2 | 4,674,744 | — |
| `mask_plain` | 103.95 | 96.56 | 60.12 | 39.33 | 20.38 | 5.10× | 1.90 / 1.86 | **2** | **0** | **0** |
| `mask_direct` | 134.25 | 130.88 | 76.54 | 63.14 | 43.40 | 3.09× | 1.90 / 1.87 | 2 | 0 | — |
| `mask_handlers` | 136.75 | 131.67 | 87.00 | 56.79 | 31.23 | 4.38× | 1.86 / 1.99 | 2 | 4,674,744 | — |
| `lowbit_plain` | **30.51** | **27.95** | **19.71** | **13.53** | 10.31 | 2.96× | 1.90 / 1.86 | **2** | **0** | **0** |
| `lowbit_foldsetbits` | 34.64 | 32.87 | 25.27 | 13.50 | **9.79** | 3.54× | 1.86 / 1.86 | **2** | **0** | **0** |
| `lowbit_direct` | 38.20 | 33.77 | 31.27 | 13.10 | 18.57 | 2.06× | 1.87 / 1.93 | 2 | 0 | — |
| `lowbit_handlers` | 59.14 | 52.75 | 36.51 | 22.31 | 16.45 | 3.60× | 1.87 / 1.98 | 2 | **1,716,520** | **0** |
| Rust (`queens.rs`, rayon) | 33.47 | 32.11 | 22.74 | 15.98 | **8.85** | 3.78× | 2.13 / 1.97 | — | — | — |

### Explicit `par` (`7 + 6` Column Partition) — Median Wall Time (ms) & Counters

| Variant | 1 CPU Wall | 1 CPU CPU | 2 CPUs | 4 CPUs | 8 CPUs | Peak RSS (1/8 CPU MiB) | Heap Allocs | Frame Allocs |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `par_arith_plain` (control) | 2,724.01 | 2,494.77 | 1,399.74 | 847.57 | 953.94 | 128.27 / 1,086.80 | 64,490,204 | 0 |
| `par_arith_handlers` (control) | 523.30 | 495.68 | 308.24 | 155.59 | 96.45 | 1.86 / 1.86 | 1 | 4,674,876 |
| `par_mask_plain` | 108.40 | 95.47 | 55.37 | 38.45 | 27.54 | 1.87 / 1.99 | **1** | **0** |
| `par_lowbit_plain` | **30.06** | **27.76** | **16.41** | **12.74** | 13.49 | 1.88 / 1.87 | **1** | **0** |
| `par_lowbit_foldsetbits` | 35.87 | 33.40 | 40.05 | 19.63 | **12.74** | 1.86 / 2.11 | **1** | **0** |
| `par_lowbit_handlers` | 62.59 | 53.44 | 31.32 | 24.80 | 23.97 | 1.88 / 2.00 | **1** | 1,716,639 |

**Why `mask_plain` and `lowbit_plain` fused cleanly:** `--explain-memory` ([`queens/fusion_summary.json`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/queens/fusion_summary.json)) shows that `arith_plain` failed fusion at condition 4 (`unproved Overflow` in `place`/`skip` arithmetic). With pure bit masks and `s.rows - 1` guarded by `if s.rows == 0`, the producer row is pure (`unfused_sites: []`), eliminating all 64.49M `Moves` heap cells while preserving the checked `a + b` sum in the consumer.

---

## 3. Isolated `BitComposition.foldSetBits` Microbenchmark

Driver: [`bench_fold_bits.py`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/bench_fold_bits.py) · Sources: [`fold_set_bits/foldSetBits.fixed`](../../programs/arrays/set-bits.fixed), [`fold_set_bits/explicit_bounded.fixed`](fold_set_bits/explicit_bounded.fixed), [`fold_set_bits/explicit_direct.fixed`](fold_set_bits/explicit_direct.fixed) · Raw data: [`fold_set_bits/results.csv`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/fold_set_bits/results.csv), [`fold_set_bits/counters.json`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/fold_set_bits/counters.json), [`fold_set_bits/ir_notes.json`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/fold_set_bits/ir_notes.json).

All three variants matched an independent Python bit-vector oracle at `N = 2,000` and produced identical 64-bit digests at full size (9 randomized rounds + 1 warmup, 1 CPU).

| Case | Variant | Words | Wall (ms) | MAD (ms) | CPU (ms) | ns / word | Peak RSS (MiB) | Heap Allocs | Frame Allocs | Witness Ops |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Dense (61–63 bits) | `foldSetBits` (`N is BitComposition`) | 2,000,000 | **133.72** | 7.42 | **120.43** | **66.86** | 1.74 | 2 | 0 | 0 |
| Dense (61–63 bits) | `explicit_direct` (recursive fuel) | 2,000,000 | 141.94 | 10.00 | 127.17 | 70.97 | 1.80 | 2 | 0 | 0 |
| Dense (61–63 bits) | `explicit_bounded` (`List.unfoldN`) | 2,000,000 | 179.83 | 22.22 | 127.32 | 89.92 | 1.73 | 2 | 0 | 0 |
| Sparse (1–3 bits) | `foldSetBits` (`N is BitComposition`) | 20,000,000 | 111.08 | 11.48 | 87.97 | 5.55 | 1.73 | 2 | 0 | 0 |
| Sparse (1–3 bits) | `explicit_direct` (recursive fuel) | 20,000,000 | 105.05 | 9.76 | 86.80 | 5.25 | 1.80 | 2 | 0 | 0 |
| Sparse (1–3 bits) | `explicit_bounded` (`List.unfoldN`) | 20,000,000 | **98.25** | 7.79 | **84.90** | **4.91** | 1.80 | 2 | 0 | 0 |

In [`fold_set_bits/foldSetBits.ll`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/fold_set_bits/foldSetBits.ll#L303-L355), `foldWord[u64]` specializes away the `BitComposition` table (`has_table_call: false`) and fuses `List.$unfoldN(64, ...).fold(...)` into `fx_u_fused.3843@3:lambda.3774`, a register-only SSA loop with `sub`/`and`/`xor` and `@llvm.cttz.i64(..., i1 false)`.

---

## 4. Five-Language Comparison & Runtime/Imaging Rerun (Before vs After)

Full archived raw CSVs and JSONs from the rerun on `f234e5de` live under [`rerun/`](rerun/). Baseline numbers are from [`../continuations/integrated/`](../continuations/integrated/README.md) (`14a3e80f`).

### Core & Extended Fixed Controls (Median CPU ms, 1 CPU)

| Suite / Workload | Style | Before (`14a3e80f`) | After (`f234e5de`) | Ratio |
|---|---|---:|---:|---:|
| Core `linear` (51.2M steps) | plain / handlers | 153.65 / 153.81 | 153.41 / 153.47 | 1.00× / 1.00× |
| Core `affine` | plain / handlers | 136.91 / 244.00 | 136.74 / 244.26 | 1.00× / 1.00× |
| Core `fork` | plain / handlers | 156.18 / 759.64 | 156.06 / 759.84 | 1.00× / 1.00× |
| Core `prune` | plain / handlers | 211.13 / 762.85 | 211.80 / 767.88 | 1.00× / 1.01× |
| Core `replay` | plain / handlers | 154.21 / 362.58 | 153.04 / 363.47 | 0.99× / 1.00× |
| Ext `fib` (37) | plain / handlers | 1.66 / 1.43 | 1.44 / 1.42 | 0.87× / 0.99× |
| Ext `bst` (16, 35.36M trees) | plain / handlers | 5.38 / 686.78 | 5.22 / 676.23 | 0.97× / 0.98× |
| Ext `abort` (2M) | plain / handlers | 101.01 / 153.15 | 99.34 / 150.64 | 0.98× / 0.98× |
| Ext `generator` (200k) | plain / handlers | 84.09 / 255.20 | 81.83 / 250.64 | 0.97× / 0.98× |
| Ext `nested` (200k) | plain / handlers | 77.66 / 77.88 | 75.53 / 75.66 | 0.97× / 0.97× |
| Ext `immutable` / `mutable` (16 MiB) | handlers | 96.62 / 111.69 | 98.28 / 113.23 | 1.02× / 1.01× |

### Native Queens Control (Old Arithmetic Fixed vs Peers, Median Wall ms)

| Language (Queens) | Before (`14a3e80f`, 1 / 8 CPU) | After Sweep 1 (`f234e5de`, 1 / 8 CPU) | After Repeat* (1 / 8 CPU) |
|---|---:|---:|---:|
| Rust (`queens.rs`) | 42.42 / 13.21 | 34.15 / 8.72 | 38.56 / 37.95 |
| Goose (`queens.goose`) | 40.81 / 24.62 | 35.36 / 12.98 | 55.40 / 33.18 |
| Bend (`queens.bend`) | 69.54 / 17.76 | 62.46 / 15.97 | 68.12 / 58.01 |
| Blood (`queens.blood`) | 55.62 / 24.28 | 54.10 / 18.88 | 63.38 / 44.13 |
| Fixed `handlers` (old arith control) | 578.31 / 173.08 | 537.57 / 108.58 | 696.45 / 320.65 |
| Fixed `direct` (old arith control) | 529.53 / 134.88 | 486.08 / 99.54 | 496.01 / 225.45 |
| Fixed `lowbit_plain` (new bitops, §2) | — | **30.51 / 10.31** | — |
| Fixed `lowbit_foldsetbits` (new bitops, §2) | — | **34.64 / 9.79** | — |

*\*Note on repeat:* The independent native repeat ([`rerun/repeat/native-results.csv`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/rerun/repeat/native-results.csv)) experienced transient shared-host contention affecting all five languages proportionally at 8 CPUs (e.g., Rust 8.72 → 37.95 ms, Bend 15.97 → 58.01 ms). Sweep 1 ([`rerun/native-results.csv`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/rerun/native-results.csv)) and the dedicated Queens sweep (§2) ran quietly.

### Scaling, Memory, Fold Ports & Runtime/Imaging vs C

- **Single-core scaling ([`rerun/scale/results.csv`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/rerun/scale/results.csv)):** `recurrence` Fixed **2.944 ns/item** vs Rust 2.949 / Bend 2.947 / Blood 2.942; `gcd` Fixed **40.411 ns/item** vs Rust 40.933 / Bend 40.536 / Blood 41.013; `decimal` Fixed **67.444 ns/item** (unchanged; formatter is a separate backlog item).
- **Memory & fold ports ([`rerun/memory/results.csv`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/rerun/memory/results.csv), [`rerun/folds/memory/results.csv`](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/bitops/rerun/folds/memory/results.csv)):** Fold `trees` **18.92 ms** / **1.88 MiB** (vs Goose 63.27 ms / 7.79 MiB, original Fixed 113.47 ms / 9.78 MiB); `range` Fixed **12.49 ms** / **32.24 MiB** vs Rust **12.61 ms** / **32.45 MiB**; `packed` stack **17.09 ms** / **32.24 MiB** vs Blood **12.96 ms** / **32.18 MiB**.
- **Runtime vs C (19 programs, [`rerun/runtime-2026-12-29-bitops.md`](rerun/runtime-2026-12-29-bitops.md)):** Every program matched baseline instruction counts (within 0.0–0.1 M) and exact allocation/reuse/dup/drop/witness counts (e.g., `bintrees` 0.46× C / 109.3 M insns, `pairs` 0.19× C, `points` 0.16× C, `shared_map` 0.28× C, `tree_twice` 0.46× C).
- **Imaging vs C (12 programs including measured `lodopab_fbp` and `walnut_fdk`, [`rerun/imaging-2026-12-29-bitops.md`](rerun/imaging-2026-12-29-bitops.md)):** Every program matched baseline instruction counts to 0.0 M and exact counters (`beer_lambert` 0.99× C, `filter_chain` 0.95× C, `phantom_fbp` 1.00× C, `sirt` 0.94× C, `lodopab_fbp` 1.10× C, `walnut_fdk` 1.07× C).

---

## 5. Verification, Target Coverage & Known Gaps

- **Lean 4 Proofs (`formal/Fixed/BitOps.lean`, audited in `formal/Fixed/Audit.lean`):** 35 `BitVec w` theorems covering safe-count shift lowering and truncation, mask and logical-shift range bounds, `bitIndex` and zero-defined count bounds, lowest-set-bit partition/descent/strict ordering and `foldSetBits` termination/reconstruction/count, and rotation periodicity/invertibility/popcount invariance. `cd formal && lake build` completed cleanly (**153/153 jobs**, 0 `sorry`, 0 custom axioms, 0 warnings in `BitOps.lean`); `formal/conformance/run.sh` passed all 703 types and 181,290 programs (1,425,239 calls across checked, plain, sanitized, and device modes).
- **Compiler checks & tests:** `sbt check` (scalafmt, scalafix, PMD CPD) and `sbt docs/tlSite` passed with 0 errors. `BitManipulationRunSuite` (9/9) and `BitManipulationLinkRunSuite` (1/1, separate-package compilation and linking) passed across `Default`, `NoSpecialise`, and `--no-recursive-inline`. Full `sbt test`: **2,340/2,341 non-skipped tests passed** (223 skipped for missing WASI sysroot / GPU hardware).
- **Pre-existing base-branch gap (not introduced by bit ops):** `fixed.matrix.RunMatrixSuite.stack: derived fold of a deep tree` (`native 10,000,000`) stack-overflows under default `recursiveInline = true` inherited from base commit `14a3e80f`, and passes (`50000005000000`) under `--no-recursive-inline`. Left unmodified as out of scope.
- **Target coverage distinction:**
  - **Runtime execution verified:** Host Linux `x86_64` (Clang/LLVM 23.1.6).
  - **IR-only lowering verified:** `Gpu.unsupported(ir) == None` and `llc` assembly/object emission succeeded for `wasm32`, `amdgcn` (`gfx1100`), `aarch64`, and `riscv64`. Neither `wasi-sysroot`/`wasmtime` nor ROCm/HIP device runtime (`hipcc`/`rocminfo`) is installed on this host, so WASI and AMD GPU runtime execution were not run here.

## Reproduction

```sh
export BEND=/tmp/cont.ZMauFTtY/bend2
export BLOOD_HOME=/tmp/fxcmp/bhome
export GOOSE_STDLIB=/tmp/fxcmp/goose/stdlib
export PATH="/tmp/fxcmp/gbuild:/tmp/fxcmp/bhome/bin:$HOME/.elan/bin:$PATH"
export FIXED_CP="$(sbt -Dsbt.supershell=false 'export compiler/Compile/fullClasspath' | tail -1)"

# Full bitops + five-language + runtime/imaging suite (preserves prior baselines)
bash bench/comparison/bitops/run_full_rerun.sh
```
