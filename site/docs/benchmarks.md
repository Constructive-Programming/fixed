# Benchmarks

Two suites, both reproducible from the repository:

1. **[Runtime baseline](#runtime-baseline)**: 18 Fixed programs under
   `bench/runtime`, compiled to native code, and the same algorithms
   in C. For each: wall time, peak RSS, instructions, cycles, and the
   runtime's allocation, reuse, `dup` and `drop` counters.
2. **[Front-end suite](#front-end-suite)**: JMH over the compiler's
   own scanner, parser, namer and typer, one op = one pass over the
   `examples/` files.

Absolute numbers vary by hardware. The allocation counts are
deterministic: every run of a program gives the same allocations,
reuses, `dup`s and `drop`s.

## Runtime baseline

From [`docs/baselines/runtime-2026-11-23-round3.md`](https://github.com/Constructive-Programming/fixed/blob/main/docs/baselines/runtime-2026-11-23-round3.md),
as that file states its setup:

- Commit: `01d26e5`.
- The C version of `rbset` changed after this run (2026-11-24: one balance function for both sides). It now runs 299.1 M instructions in the same cycles; the rows below keep the numbers of the run.
- Machine: Linux 7.2.15-gentoo-x86_64 x86_64, AMD RYZEN AI MAX+ 395 w/
  Radeon 8060S.
- Toolchain: clang version 23.1.6, `clang -O2` for the Fixed programs
  and for the C ones (`bench/runtime/c`).
- Input: each program reads its sizes from standard input
  (`<program>.input`, one number a line), shown in the Input column.
- Wall time: best of 5 runs of the plain build (`fixed ship`, no
  counters), measured from `main` start to end (no process start-up;
  reading the input is included and costs microseconds). The C
  programs time `run` the same way (`c/bench.h`).
- Instructions and cycles: user space, the whole process (start-up,
  about 0.19 M instructions, included), the least of 5 runs, by
  `perf`. ×C is the Fixed number over the C one.
- Counts are from the `--stats` build, run once: every run gives the
  same allocations, reuses, `dup`s and `drop`s.
- Reuses: without a test (exclusive) / `rc == 1` test passed / test
  failed (the cell is dropped, a fresh one allocated).

### C

| Program | Input | Result | Wall (ms) | Peak RSS (KiB) | Instructions (M) | Cycles (M) |
|---|---|---|---:|---:|---:|---:|
| `acc_loop` | 2000000 | 2235197 | 9.2 | 2512 | 34.2 | 32.3 |
| `bintrees` | 20 | 2097151 20 | 31.2 | 34456 | 425.2 | 92.0 |
| `closures` | 200000 16 | 464893 | 8.3 | 2548 | 68.2 | 29.5 |
| `fail_chain` | 20 100000 | 49999629147 | 3.4 | 2548 | 22.8 | 11.9 |
| `fresh_map` | 10000 200 | 150774781 | 9.1 | 2476 | 33.2 | 32.2 |
| `generic_sum` | 10000 200 | 1979900 997006 998000 | 9.6 | 2512 | 43.2 | 33.6 |
| `inversions` | 5000 | 6226101 | 14.4 | 2512 | 64.5 | 51.3 |
| `list_pipeline` | 10000 200 | 99998838 | 8.7 | 2512 | 34.2 | 31.3 |
| `nat_loop` | 10000 200 | 100385555 | 7.3 | 2512 | 23.2 | 26.2 |
| `pairs` | 5000 200 | 139698 | 15.5 | 2512 | 367.9 | 54.8 |
| `points` | 5000 200 | 491485 | 9.7 | 2524 | 357.8 | 49.0 |
| `rbset` | 200000 | 200000 | 42.8 | 11360 | 245.6 | 209.0 |
| `records` | 10000 100 | 2871480.000000211 | 0.6 | 2528 | 16.7 | 3.4 |
| `scratch_tree` | 6 20000 | 2660000 | 18.7 | 2464 | 442.9 | 94.2 |
| `shared_map` | 10000 200 | 150774781 | 21.5 | 2512 | 728.4 | 100.7 |
| `strings` | 1000000 | 23892 | 25.4 | 2476 | 669.3 | 122.4 |
| `temps` | 2000000 | 6000005000000 | 0.9 | 2512 | 21.2 | 4.6 |
| `tree_twice` | 1000000 | 1000000000000 1000000 | 41.4 | 63872 | 773.9 | 163.5 |

### Fixed, default mode

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 5.9 | 0.64 | 44.2 | 1.29 | 30.3 | 0.94 | 2608 | 4 | 2000000 / 0 / 0 | 4 | 0 | 6 | 0 |
| `bintrees` | 34.4 | 1.10 | 192.6 | 0.45 | 150.9 | 1.64 | 34724 | 1048581 | 0 / 0 / 0 | 1048581 | 2097150 | 4194314 | 0 |
| `closures` | 7.0 | 0.85 | 145.0 | 2.13 | 35.7 | 1.21 | 2528 | 54 | 16 / 0 / 0 | 54 | 3200048 | 3400109 | 0 |
| `fail_chain` | 1.9 | 0.56 | 23.8 | 1.04 | 9.2 | 0.77 | 2512 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `fresh_map` | 6.9 | 0.76 | 40.2 | 1.21 | 32.3 | 1.00 | 2512 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `generic_sum` | 6.6 | 0.68 | 48.6 | 1.12 | 33.3 | 0.99 | 2456 | 20413 | 20000 / 0 / 0 | 20413 | 20000 | 40823 | 0 |
| `inversions` | 13.7 | 0.95 | 264.3 | 4.10 | 69.3 | 1.35 | 2512 | 15004 | 5000 / 0 / 0 | 15004 | 12522500 | 12537511 | 0 |
| `list_pipeline` | 6.3 | 0.72 | 36.2 | 1.06 | 32.3 | 1.03 | 2512 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `nat_loop` | 6.5 | 0.89 | 32.2 | 1.39 | 33.5 | 1.28 | 2520 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 0 |
| `pairs` | 5.5 | 0.35 | 166.2 | 0.45 | 27.8 | 0.51 | 2456 | 1005006 | 1005000 / 0 / 1000000 | 1005006 | 4005400 | 6011412 | 0 |
| `points` | 4.1 | 0.42 | 142.9 | 0.40 | 20.9 | 0.43 | 2512 | 1005006 | 1005000 / 0 / 1000000 | 1005006 | 3005200 | 4011012 | 0 |
| `rbset` | 71.4 | 1.67 | 865.7 | 3.52 | 340.2 | 1.63 | 11376 | 2697986 | 199999 / 6083040 / 0 | 2697986 | 17473116 | 20571105 | 0 |
| `records` | 2.4 | 3.83 | 73.3 | 4.37 | 12.3 | 3.65 | 2512 | 1000005 | 1000000 / 0 / 0 | 1000005 | 2000000 | 4000009 | 0 |
| `scratch_tree` | 10.8 | 0.58 | 210.7 | 0.47 | 51.2 | 0.54 | 2512 | 1260005 | 0 / 0 / 0 | 1260005 | 2520000 | 5140009 | 0 |
| `shared_map` | 12.1 | 0.56 | 289.9 | 0.40 | 56.6 | 0.56 | 2476 | 2010006 | 2010000 / 0 / 2000000 | 2010006 | 6020201 | 8031014 | 0 |
| `strings` | 37.9 | 1.49 | 864.3 | 1.29 | 175.5 | 1.43 | 2476 | 2000004 | 1000000 / 0 / 0 | 2000004 | 3976108 | 6976115 | 0 |
| `temps` | 2.3 | 2.68 | 78.2 | 3.69 | 11.0 | 2.40 | 2524 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 0 |
| `tree_twice` | 58.1 | 1.40 | 387.3 | 0.50 | 206.2 | 1.26 | 79984 | 2000006 | 0 / 0 / 1000000 | 2000006 | 6000001 | 10000017 | 0 |

In every row, frees equal allocations.

### Fixed, without specialisation

The same programs built with `--no-specialise`, which builds only the
mandatory versions of each function (`spec/compilation_model.md`
Rule CM5.7). Witness calls count the `dup` and `drop` calls made
through a value witness (the runtime's `n_wop` counter).

| Program | Wall (ms) | ×C | Instructions (M) | ×C | Cycles (M) | ×C | Peak RSS (KiB) | Allocations | Reuses (excl / pass / fail) | Frees | dups | drops | Witness calls |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `acc_loop` | 6.3 | 0.68 | 44.2 | 1.29 | 30.3 | 0.94 | 2512 | 4 | 0 / 2000000 / 0 | 4 | 0 | 6 | 1 |
| `bintrees` | 40.8 | 1.31 | 192.6 | 0.45 | 127.3 | 1.38 | 34432 | 1048581 | 0 / 0 / 0 | 1048581 | 2097150 | 4194314 | 1 |
| `closures` | 7.7 | 0.93 | 145.0 | 2.13 | 35.6 | 1.20 | 2512 | 54 | 0 / 16 / 0 | 54 | 3200048 | 3400109 | 3200050 |
| `fail_chain` | 2.6 | 0.76 | 23.8 | 1.04 | 9.2 | 0.77 | 2516 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `fresh_map` | 6.8 | 0.75 | 40.2 | 1.21 | 32.3 | 1.00 | 2476 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `generic_sum` | 24.6 | 2.56 | 493.0 | 11.42 | 113.2 | 3.37 | 2468 | 40813 | 0 / 20000 / 0 | 40813 | 16020801 | 16061626 | 12060002 |
| `inversions` | 19.6 | 1.36 | 264.4 | 4.10 | 69.2 | 1.35 | 2512 | 20004 | 0 / 5000 / 0 | 20004 | 12522500 | 12542512 | 12527501 |
| `list_pipeline` | 9.0 | 1.03 | 36.2 | 1.06 | 32.3 | 1.03 | 2512 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `nat_loop` | 9.4 | 1.28 | 32.2 | 1.39 | 33.5 | 1.28 | 2512 | 5 | 0 / 0 / 0 | 5 | 0 | 9 | 2 |
| `pairs` | 13.3 | 0.86 | 284.8 | 0.77 | 46.1 | 0.84 | 2456 | 1872006 | 0 / 1005000 / 1000000 | 1872006 | 8015400 | 11031413 | 4872002 |
| `points` | 6.1 | 0.62 | 148.0 | 0.41 | 21.1 | 0.43 | 2524 | 1010006 | 0 / 1005000 / 1000000 | 1010006 | 3005200 | 4016013 | 3015002 |
| `rbset` | 71.5 | 1.67 | 842.4 | 3.43 | 339.5 | 1.62 | 11100 | 2697986 | 0 / 6283039 / 0 | 2697986 | 17473116 | 20571105 | 1 |
| `records` | 2.4 | 3.78 | 73.3 | 4.37 | 12.3 | 3.65 | 2532 | 1000005 | 0 / 1000000 / 0 | 1000005 | 2000000 | 4000009 | 2 |
| `scratch_tree` | 10.3 | 0.55 | 210.7 | 0.47 | 50.8 | 0.54 | 2468 | 1260005 | 0 / 0 / 0 | 1260005 | 2520000 | 5140009 | 2 |
| `shared_map` | 11.4 | 0.53 | 302.1 | 0.41 | 56.7 | 0.56 | 2476 | 2020006 | 0 / 2010000 / 2000000 | 2020006 | 6020201 | 8041015 | 6040002 |
| `strings` | 35.6 | 1.40 | 869.3 | 1.30 | 177.8 | 1.45 | 2512 | 2000004 | 0 / 1000000 / 0 | 2000004 | 3976108 | 6976115 | 1 |
| `temps` | 2.1 | 2.46 | 78.2 | 3.69 | 11.0 | 2.40 | 2524 | 3 | 0 / 0 / 0 | 3 | 0 | 5 | 1 |
| `tree_twice` | 58.1 | 1.40 | 387.3 | 0.50 | 237.6 | 1.45 | 79732 | 2000006 | 0 / 0 / 1000000 | 2000006 | 6000001 | 10000017 | 3000001 |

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
fork-site facts and copies. `fixed compile <file> --explain-memory`
prints this record, and `--format json` gives it as JSON
([`spec/memory_management.md` §19](memory_management.md)). The JSON
record of example 01 is checked in as
`examples/golden/01_basics.memory.json`, and the test suite
(`FipSuite`) compares it on every run, so a change to it shows up as a
test failure.

## Reproducing

```
bench/runtime/run.sh [RUNS]          # runtime baseline (default 5 runs)
sbt "bench/Jmh/run -prof gc"         # front-end suite
```

`bench/runtime/run.sh` builds every `bench/runtime/<program>.fixed`
with `sbt` twice per mode: plain (`fixed ship`, timed) and with
`--stats` (the runtime's counters). It builds each C version
`bench/runtime/c/<program>.c` with `clang -O2`. It runs each program
on its `.input`, checks the output against its `.expected`, and writes
`docs/baselines/runtime-<date>-<name>.md`. `MODES` lists the build
modes (default `default no-specialise`; a mode is `default`,
`no-specialise` or `no-ownership-clones`), `B` sets the clone budget
(`--budget`), and `NAME` and `NOTE` name and describe the report.
Instructions and cycles come from `perf stat` when it works; without a
counter those columns are left out. It needs `sbt`, `clang` and `bc` on
`PATH`. A program built with `--stats` and run with `FIXED_RT_STATS=1`
prints its counters as JSON on standard error; a plain build prints
only time and memory.
