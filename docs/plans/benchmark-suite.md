# Benchmarks as early warning

[Plans](README.md) · [The performance gate](../../bench/comparison/README.md#the-performance-gate)

The benchmark programs grew study by study. They were organized by the study that added them, most of them guarded the
same optimization, and until step 1 below nothing raised an alarm. This plan put each program in one category, said
what it guards, and made a loss block the change that causes it.

## What the programs guarded before the plan

Measured on 2027-01-01 with the compiler of `3f87ccf6`: 51 programs, each built with one optimization off at a time.
They are the 43 that CI measures, the four of pull request 90 and the four of `bench/comparison/placement`. A program
guards an optimization if it runs over 1% more instructions without it. `mri_sense` was left out of five of the
columns (scalar replacement, step copies, parallel, flat values, recursive inlining).

| Switch | Programs that guard it |
|---|---:|
| `--no-fusion` | 38 |
| `--no-specialise` | 35 |
| `--no-flat-values` | 11 |
| `--no-frames` | 10 |
| `--no-step-copies` | 10 |
| `--no-ownership-clones` | 9 |
| `--no-recursive-inline` | 6 |
| `--no-parallel`, on one lane | 3 |
| `--no-scalar` | 0, now 1 |
| `--no-local-clauses`, added on 2027-01-02 | 1 |
| `--no-loans`, added on 2027-01-02 | 2, now 3 |
| `--no-frame-reuse`, added on 2027-01-02 | 0, now 1 |

- No program guarded scalar replacement. `determinant` now does: 176% more instructions without it.
- `temps` said that it measures placement on the frame, but its records had become plain values, and `--no-frames`
  changed nothing. Its record is now a matrix of nine words, which has to be a cell: 39% more without frames.
- `folders` ran 8% fewer instructions without frames, and as many fewer with `--no-loans`. It was the reset of the frame
  for every file, which puts nothing there. Such a path resets no more, and `folders` now runs 19% more instructions
  without borrowing.
- Borrowing frame cells is guarded by `stream_names` (163% more without it) and `rstr` (74%), and handlers without a saved
  continuation by `subset-sum` with effects (11 times the instructions).
- Nothing guarded the reuse of frame cells in place. `palindromes` now does: 33% more instructions without it.

The three new switches were measured on the 36 programs of CI that are not imaging kernels, and the four of `placement`.

## Which signals can block

| Signal | Noise | Use |
|---|---|---|
| Instructions on one lane | under 0.006% with `perf`, none seen with valgrind | +1% blocks |
| The runtime's counters | none | +1% blocks |
| Memory the compiler allocates | about 0.1% in a warm JVM | +5% blocks |
| Run time, median ratio of 11 paired rounds | at most 4.4% from the full measurement, over 45 pairs | +20% blocks |
| Build time, the same | at most 8.7%, over 12 programs | +20% blocks |

One unpaired run is no signal: single builds of the same program differ by 6% to 31%. Two compilers that give a program
the same number of instructions can differ by 15% in its run time, from the placement of the code alone.

Checked against history: between `d8ae99c0` and `3f87ccf6`, when nobody noticed that builds allocated about 28% more,
the gate reports the loss. With one compiler on both sides it reports nothing in 258 measurements.

## Decisions

- The gate blocks merges from the start.
- Run time and build time block at +20% over a stored baseline, which moves every week and with every release.
- The baseline is stored as a commit, not as milliseconds: hosted runners differ in CPU, so both sides run on one machine.
- The raw data of finished studies leaves the tree. Each study keeps its text and names the last commit that has the data.

## Categories

One category for each program, named by the cost it guards:

| Category | Programs |
|---|---|
| fusion | `list_pipeline`, `nat_loop`, `fresh_map`, `records`, `stream`, `stream_search` |
| placement | `temps`, `determinant`, `palindromes`, `scratch_tree`, `bintrees`, `points`, `pairs`, `inversions`, `rint`, `rstr`, `stream_names`, `folders` |
| reuse | `acc_loop`, `shared_map`, `tree_twice`, `fields`, `scopes` |
| recursion and effects | `fail_chain`, `subset-sum` (direct and effects), `pint`, `pstr`, `queens-13`, `trees`, `rbset` |
| generic calls | `generic_sum`, `generic_chain`, `closures` |
| arrays | eleven imaging kernels, `histogram`, `set-bits` (sparse and dense) |
| scalar and text | `recurrence`, `gcd`, `decimal`, `strings`, `startup` |
| compiler | builds in a warm and in a new JVM, links of packages, the JMH front end |

The layout is `bench/programs/<category>/<name>.*`, with the versions in other languages beside the Fixed source. The
directory is the category, so there is no manifest. `recurrence`, `gcd`, `decimal` and `startup` are modes of
`scalar/scale.fixed`. The Blood versions and the Rust queens stay where their build tools look for them.

A line `// guards: frames, fusion` in the header of a program names the switches that must make it worse. It names those
that made the program run at least 10% more instructions on 2027-01-02; `guards.py` fails at 1% or less. No switch costs
`inversions` or `strings` that much, so they have no line. `parallel` has no line either. Instructions are
counted on one lane, where a program without lanes runs fewer of them. What guards `parallel` is the run time of `histogram`
and `queens-13` on all CPUs, in `gate.py times`.

Measured on 2027-01-02 over the 53 programs that CI builds:

| Switch | Over 1% worse | At least 10% worse |
|---|---:|---:|
| `--no-fusion` | 40 | 34 |
| `--no-specialise` | 36 | 33 |
| `--no-frames` | 13 | 12 |
| `--no-flat-values` | 12 | 5 |
| `--no-step-copies` | 11 | 5 |
| `--no-ownership-clones` | 10 | 8 |
| `--no-recursive-inline` | 7 | 7 |
| `--no-loans` | 3 | 3 |
| `--no-parallel`, on one lane | 3 | 0 |
| `--no-scalar`, `--no-frame-reuse`, `--no-local-clauses` | 1 each | 1 each |

A new optimization brings a switch, a program that gains from it, and a program that must not change.

## Steps

1. **The gate. Built.** `performance.yml` and `gate.py`, over the programs where they are today. Checks run by what changed:
   `.github/changed.sh` decides from the paths.
2. **Fill the gaps. Done.** Programs for scalar replacement and for the reuse of frame cells in place, a `temps` that needs
   the frame, switches for the three optimizations that had none, and the four programs of `placement` in CI.
3. **Check the guards every week. Done.** The job `guards` of `performance.yml` runs `guards.py`, which fails if a program
   no longer needs what its `guards:` line names. A unit test fails if a switch of the compiler has no program.
4. **Move the programs. Done.** All that CI measures is in `bench/programs`. Programs that only a study uses stay with it.
5. **Prune. Done** for raw data and one-off scripts: 213 files, 1.6 MB. Each study names the commit that still has them.
   What is left is to join the runners that overlap.
