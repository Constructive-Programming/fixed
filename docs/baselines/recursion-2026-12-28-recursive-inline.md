# Bounded Recursive Inlining Baseline — 2026-12-28

Measured on branch `kryptt/recursive-inlining` (`backend/RecursiveInline.scala`, default ON vs `--no-recursive-inline` OFF), using the recursion fixtures (`direct`, fuel-free `nofuel`, and fused `Branches.unfoldN.fold` `plain-bounded`) compiled with `target/fixed ship`.

## Compile time and code size

| Fixture | Mode | Compile (ms) | Binary (B) | `.text` (B) | Key function sizes (`nm -S`) |
|---|---|---:|---:|---:|---|
| `direct` | `--no-parallel --no-recursive-inline` | 3530.5 | 30,576 | 15,849 | `fib=68B`, `trees=110B`, `unwind=133B`, `queens=325B` |
| `direct` | `--no-parallel` (default) | 3516.2 | 30,576 | 16,825 | `fib=126B`, `trees=225B`, `unwind=361B`, `queens=681B` |
| `nofuel` | `--no-parallel --no-recursive-inline` | 3449.8 | 30,576 | 15,817 | `fib=68B`, `trees=92B`, `unwind=133B`, `queens=325B` |
| `nofuel` | `--no-parallel` (default) | 3536.9 | 30,576 | 16,921 | `fib=126B`, `trees=342B`, `unwind=361B`, `queens=681B` |
| `plain-bounded` | `--no-parallel --no-recursive-inline` | 4095.9 | 30,832 | 18,789 | `fused.{830,857,996}=95/179/167B` |
| `plain-bounded` | `--no-parallel` (default) | 4200.1 | 34,928 | 19,525 | `fused.{830,857,996}=363/388/423B` |
| `direct` | parallel (`--no-recursive-inline` -> default) | 3567.6 -> 3781.3 | 44,944 -> 45,024 | 26,716 -> 26,876 | — |
| `nofuel` | parallel (`--no-recursive-inline` -> default) | 3799.3 -> 3743.6 | 44,944 -> 45,104 | 26,572 -> 27,356 | — |
| `plain-bounded` | parallel (`--no-recursive-inline` -> default) | 4695.8 -> 4451.8 | 49,832 -> 50,040 | 32,256 -> 31,168 | — |

## Runtime wall and CPU time (median of 5 runs)

| Fixture | Case | `--no-parallel` wall (ms) | `--no-parallel` CPU (ms) | `par` 4 lanes wall (ms) | `par` 4 lanes CPU (ms) | In-process `wall_ns` (`--stats`) |
|---|---|---:|---:|---:|---:|---:|
| `direct` | `fib 37` | 76.79 -> **0.73** (105.9x) | 76.13 -> **0.61** | 26.31 -> **0.92** (28.7x) | 77.63 -> **0.78** | 67.59 ms -> **0.165 ms** (410x) |
| `direct` | `bst 16` | 154.49 -> **4.97** (31.1x) | 151.63 -> **4.82** | 65.12 -> **2.45** (26.6x) | 172.11 -> **6.05** | 176.16 ms -> **4.517 ms** (39.0x) |
| `direct` | `queens 13` | 509.90 -> **456.69** (1.12x) | 503.11 -> **448.18** | 506.45 -> **453.74** (1.12x) | 501.50 -> **447.98** | 523.20 ms -> **463.40 ms** (1.13x) |
| `direct` | `unwind 64` | 15.78 -> **15.66** (1.01x) | 15.41 -> **15.32** | 16.07 -> **15.77** (1.02x) | 15.50 -> **15.37** | 18.50 ms -> **16.57 ms** (1.12x) |
| `nofuel` | `bst 16` | 182.55 -> **1.05** (173.9x) | 180.85 -> **0.92** | 68.44 -> **1.78** (38.4x) | 183.52 -> **4.40** | 210.84 ms -> **0.375 ms** (562x) |
| `plain-bounded` | `fib 37` | 77.67 -> **1.27** (61.0x) | 75.58 -> **1.04** | 27.27 -> **1.96** (13.9x) | 80.16 -> **3.69** | 91.92 ms -> **0.611 ms** (150x) |
| `plain-bounded` | `bst 16` | 195.05 -> **5.87** (33.2x) | 193.77 -> **5.71** | 84.45 -> **2.58** (32.7x) | 218.92 -> **6.36** | 206.02 ms -> **4.735 ms** (43.5x) |

## Allocations and equivalence

- `--stats` (`FIXED_RT_STATS=1`) recorded identical allocation and reference-count totals before and after on every benchmark (`allocs: 2, frees: 2, dups: 0, drops: 2`, `frame_allocs: 0` on `direct`/`nofuel` and `1` on `plain-bounded`, `peak_rss_kb: 12460`).
- All boundary inputs (`0, 1, 2, 3, 4, 5, 10`, plus `20` for `fib`) matched across sequential before, sequential after, and 4-lane parallel after.
