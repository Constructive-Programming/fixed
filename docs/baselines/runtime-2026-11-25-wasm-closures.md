# Runtime baseline, 2026-11-25, wasm32 closure layout

The cost, natively, of the closure layout that the `wasm32-wasip1` target brought
(`docs/decisions/P6-resolution-round-2026-11-20.md`, round of 2026-11-25, evening): a closure's
payload slot 0 points at a static pair of code pointers (`%fx.codes`), where slots 0 and 1 held
the two pointers before, so a call of a closure the code does not know loads one pointer more.
Tables, an array of such pairs already, are reached by index as before.

- Before: `8e84db7` (branch base). After: the integration commits on `s-wasm` (`af2d212`,
  `949eaeb`), the same benchmarks and inputs.
- Machine: Linux x86_64, `clang -O2` (clang 23.1.6); both builds `fixed ship`, no counters.
- Instructions: user space, whole process, by `/var/tmp/fixed-hdr/tools/pc`, exact (one run).
- Cycles: the least of 5 runs, before and after measured one after the other per program, load
  average about 2.3; the noise is about 3% (`inversions` and `rbset`, whose instructions change by
  0.01% and 0.05%, move by -3.8% and -3.2%).
- Counters (allocations, frees, reuses, `dup`s, `drop`s, witness calls) are identical before and
  after in every program and mode: the after run of `bench/runtime/run.sh` against
  `docs/baselines/runtime-2026-11-25-round5.md` (compiler of `8e84db7`).

## Instructions (M)

| Program | Mode | Before | After | Change |
|---|---|---:|---:|---:|
| `acc_loop` | default | 44.20 | 44.20 | -0.00% |
| `acc_loop` | no-specialise | 44.20 | 44.20 | -0.00% |
| `bintrees` | default | 203.14 | 205.24 | +1.03% |
| `bintrees` | no-specialise | 203.14 | 205.24 | +1.03% |
| `closures` | default | 145.00 | 148.20 | +2.21% |
| `closures` | no-specialise | 145.00 | 148.20 | +2.21% |
| `fail_chain` | default | 23.80 | 23.80 | -0.00% |
| `fail_chain` | no-specialise | 23.80 | 23.80 | -0.00% |
| `fresh_map` | default | 40.25 | 40.25 | +0.00% |
| `fresh_map` | no-specialise | 40.25 | 40.25 | +0.00% |
| `generic_chain` | default | 60.20 | 60.20 | -0.00% |
| `generic_chain` | no-specialise | 60.20 | 60.20 | +0.00% |
| `generic_sum` | default | 47.84 | 47.91 | +0.13% |
| `generic_sum` | no-specialise | 512.25 | 520.29 | +1.57% |
| `inversions` | default | 264.18 | 264.19 | +0.01% |
| `inversions` | no-specialise | 264.26 | 264.28 | +0.01% |
| `list_pipeline` | default | 36.20 | 36.20 | +0.00% |
| `list_pipeline` | no-specialise | 36.20 | 36.20 | -0.00% |
| `nat_loop` | default | 32.20 | 32.20 | -0.00% |
| `nat_loop` | no-specialise | 32.20 | 32.20 | +0.00% |
| `pairs` | default | 132.04 | 134.05 | +1.52% |
| `pairs` | no-specialise | 133.84 | 135.85 | +1.50% |
| `points` | default | 109.75 | 111.76 | +1.83% |
| `points` | no-specialise | 109.83 | 111.84 | +1.83% |
| `rbset` | default | 865.69 | 866.09 | +0.05% |
| `rbset` | no-specialise | 842.37 | 842.77 | +0.05% |
| `records` | default | 18.12 | 18.12 | -0.00% |
| `records` | no-specialise | 18.12 | 18.12 | -0.00% |
| `scratch_tree` | default | 219.70 | 222.22 | +1.15% |
| `scratch_tree` | no-specialise | 219.70 | 222.22 | +1.15% |
| `shared_map` | default | 225.53 | 229.55 | +1.78% |
| `shared_map` | no-specialise | 225.70 | 229.72 | +1.78% |
| `strings` | default | 864.27 | 864.27 | +0.00% |
| `strings` | no-specialise | 869.27 | 869.27 | -0.00% |
| `temps` | default | 38.20 | 38.20 | -0.00% |
| `temps` | no-specialise | 38.20 | 38.20 | -0.00% |
| `tree_twice` | default | 386.31 | 390.31 | +1.04% |
| `tree_twice` | no-specialise | 386.31 | 390.31 | +1.04% |

Changes above 0.01%, consistent with the extra load on each call of an unknown closure (not traced per program): `closures` +2.21%, `points` +1.83%,
`shared_map` +1.78%, `generic_sum` (`--no-specialise`) +1.57%, `pairs` +1.52%/+1.50%,
`scratch_tree` +1.15%, `tree_twice` +1.04%, `bintrees` +1.03%, `generic_sum` (default) +0.13%,
`rbset` +0.05%. Eight programs pass 1%; the others change by at most 0.01%.

## Cycles (M), programs that changed

| Program | Mode | Before | After | Change |
|---|---|---:|---:|---:|
| `bintrees` | default | 53.1 | 53.4 | +0.71% |
| `closures` | default | 35.7 | 35.9 | +0.38% |
| `generic_sum` | default | 33.1 | 33.5 | +1.15% |
| `generic_sum` | no-specialise | 111.2 | 108.7 | -2.21% |
| `inversions` | default | 69.3 | 66.7 | -3.81% |
| `pairs` | default | 22.6 | 22.3 | -0.98% |
| `points` | default | 15.5 | 15.3 | -1.08% |
| `rbset` | default | 347.7 | 336.6 | -3.21% |
| `scratch_tree` | default | 50.1 | 50.4 | +0.62% |
| `shared_map` | default | 45.4 | 45.2 | -0.27% |
| `tree_twice` | default | 116.0 | 115.4 | -0.55% |

No cycle change is clearly above the noise of this machine; `generic_sum` (default) +1.15% is the
largest increase, within it.

## What would avoid it

A slot is 64 bits on every target (`spec/compilation_model.md` Rule CM3.3), so the two code
pointers fit in payload slots 0 and 1 on a 32-bit target too, each a `ptr` stored into an 8-byte
slot and read back as `ptr`, at offsets that are the same everywhere. Keeping them in the payload
on every target would remove the load and keep one layout. Not built: the owner decides.
