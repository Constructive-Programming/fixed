# Runtime baseline, 2026-11-26, closure code pointers back in the payload slots

The owner's decision on the closure layout (`docs/decisions/P6-resolution-round-2026-11-20.md`,
round of 2026-11-25, evening): a closure's two code pointers return to its payload slots 0 and 1
on every target, captures from slot 2, so that a call of an unknown closure loads its code pointer
straight from the closure, not through the static pair (`%fx.codes`) the `wasm32-wasip1` target
brought (`docs/baselines/runtime-2026-11-25-wasm-closures.md`); and every pointer stored into a
slot is its address zero-extended to 64 bits (`spec/compilation_model.md` Rule CM3.3), so that a
slot's upper half is defined on a 32-bit target. Capability tables stay arrays of `ptr` pairs: a
table call loaded its code pointer directly from the table before the wasm commit and still does.

- Builds: before the wasm commit `7c2c60e`, with the pair `39f81f4`, after: this change. The same
  benchmarks and inputs, `fixed ship`, no counters, `clang -O2` (clang 23.1.6), Linux x86_64.
- Instructions: user space, whole process, by `/var/tmp/fixed-hdr/tools/pc`, exact (one run).
  Cycles are not given: the load average was above 10 during every run.
- The wasm lane of `bench/runtime/run.sh` (`WASM=1`) agrees with the native counters on all 19
  programs in both modes.

## Instructions (M)

| Program | Mode | Before wasm | Pair | After | vs before | vs pair |
|---|---|---:|---:|---:|---:|---:|
| `acc_loop` | default | 44.20 | 44.20 | 44.20 | +0.00% | +0.00% |
| `acc_loop` | no-specialise | 44.20 | 44.20 | 44.20 | -0.00% | -0.00% |
| `bintrees` | default | 203.14 | 205.24 | 201.05 | -1.03% | -2.04% |
| `bintrees` | no-specialise | 203.14 | 205.24 | 201.05 | -1.03% | -2.04% |
| `closures` | default | 145.00 | 148.20 | 145.00 | -0.00% | -2.16% |
| `closures` | no-specialise | 145.00 | 148.20 | 145.00 | -0.00% | -2.16% |
| `fail_chain` | default | 23.80 | 23.80 | 23.80 | +0.00% | -0.00% |
| `fail_chain` | no-specialise | 23.80 | 23.80 | 23.80 | -0.00% | -0.00% |
| `fresh_map` | default | 40.25 | 40.25 | 40.25 | -0.00% | +0.00% |
| `fresh_map` | no-specialise | 40.25 | 40.25 | 40.25 | -0.00% | -0.00% |
| `generic_chain` | default | 60.20 | 60.20 | 60.20 | +0.00% | +0.00% |
| `generic_chain` | no-specialise | 60.20 | 60.20 | 60.20 | -0.00% | -0.00% |
| `generic_sum` | default | 47.84 | 47.91 | 47.85 | +0.00% | -0.12% |
| `generic_sum` | no-specialise | 512.25 | 520.29 | 512.25 | +0.00% | -1.55% |
| `inversions` | default | 264.18 | 264.19 | 264.17 | -0.00% | -0.01% |
| `inversions` | no-specialise | 264.26 | 264.28 | 264.25 | -0.00% | -0.01% |
| `list_pipeline` | default | 36.20 | 36.20 | 36.20 | +0.00% | +0.00% |
| `list_pipeline` | no-specialise | 36.20 | 36.20 | 36.20 | -0.00% | -0.00% |
| `nat_loop` | default | 32.20 | 32.20 | 32.20 | -0.00% | -0.00% |
| `nat_loop` | no-specialise | 32.20 | 32.20 | 32.20 | -0.00% | -0.00% |
| `pairs` | default | 132.04 | 134.05 | 132.04 | +0.00% | -1.50% |
| `pairs` | no-specialise | 133.84 | 135.85 | 133.84 | +0.00% | -1.48% |
| `points` | default | 109.75 | 111.76 | 109.75 | -0.00% | -1.80% |
| `points` | no-specialise | 109.83 | 111.84 | 109.83 | +0.00% | -1.80% |
| `rbset` | default | 865.69 | 866.09 | 865.49 | -0.02% | -0.07% |
| `rbset` | no-specialise | 842.37 | 842.77 | 842.17 | -0.02% | -0.07% |
| `records` | default | 18.12 | 18.12 | 18.12 | -0.00% | +0.00% |
| `records` | no-specialise | 18.12 | 18.12 | 18.12 | +0.00% | +0.00% |
| `scratch_tree` | default | 219.70 | 222.22 | 217.18 | -1.15% | -2.27% |
| `scratch_tree` | no-specialise | 219.70 | 222.22 | 217.18 | -1.15% | -2.27% |
| `shared_map` | default | 225.53 | 229.55 | 225.53 | -0.00% | -1.75% |
| `shared_map` | no-specialise | 225.70 | 229.72 | 225.70 | +0.00% | -1.75% |
| `strings` | default | 864.27 | 864.27 | 864.27 | +0.00% | -0.00% |
| `strings` | no-specialise | 869.27 | 869.27 | 869.27 | +0.00% | -0.00% |
| `temps` | default | 38.20 | 38.20 | 38.20 | +0.00% | -0.00% |
| `temps` | no-specialise | 38.20 | 38.20 | 38.20 | +0.00% | +0.00% |
| `tree_twice` | default | 386.31 | 390.31 | 382.31 | -1.04% | -2.05% |
| `tree_twice` | no-specialise | 386.31 | 390.31 | 382.31 | -1.04% | -2.05% |

Against the build before the wasm commit, every program is within 0.01% but four, all faster:
`bintrees` -1.03%, `scratch_tree` -1.15%, `tree_twice` -1.04% (both modes) and `rbset` -0.02%.
Those come from the runtime, not from the closure layout: linked with the runtime of `39f81f4`,
the IR of this change gives `bintrees` 205.24 M and `tree_twice` 390.31 M, the counts of the pair
build. The wasm commit made the walk of a freed cell's references compute each slot's byte offset
(`slot_at`), which cost those three programs about 1%; it now indexes the payload as an array of
`int64_t`, and clang folds `31 - clz` of the reference map into `bsr` and a scaled index, three
instructions fewer for each freed cell and two fewer for each child it queues (`free_cell`).

A pointer is stored into a slot as `i64` (`ptrtoint`), which costs nothing on x86-64. It is read
back as `ptr` from the slot's address, the slot's low bytes on a little-endian target: read as
`i64` and narrowed with `inttoptr` it cost `generic_sum` (default) 8.4% of its instructions, an
extra register move in each step of the loop of `above`, and nothing elsewhere above 0.01%.
