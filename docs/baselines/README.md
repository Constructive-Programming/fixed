# Baselines

Dated measurement records for the compiler, front end, runtime benchmarks, imaging benchmarks, and parallel lanes. Back to the [documentation guide](../README.md).

Use the [benchmark guide](../../site/docs/benchmarks.md) to reproduce a run.
Check the commit, input size, target, toolchain and timing method before comparing two
records. The tables preserve the historical measurements, including runs with local changes.

## Where to start

* [Runtime, 2027-01-02](runtime-2027-01-02-walks.md) compares Fixed programs and their C counterparts.
* [Imaging kernels, 2027-01-02](imaging-2027-01-02-walks.md) is the latest imaging record.
* [Image registration](imaging-2026-12-26-registration.md) follows the [numeric arrays plan](../plans/phase-5.1-numeric-arrays.md).
* [Parallel lanes](lanes-2026-12-25.md) accompanies the [CPU execution plan](../plans/parallel-lanes.md);
  [sums and folds](sums-2026-12-30.md) are the later part.
* [Compiler measurements](compiler-2026-11-25-cats-eo.md) include the December follow-ups on compiler implementation choices.

## Compiler and tooling measurements

| Record | What changed |
|---|---|
| [cardinality-2026-11-17.txt](cardinality-2026-11-17.txt) | sbt-cardinality baseline for the compiler module, with reduction-pass notes for typer/core (report-reading limits noted) |
| [frontend-2026-11-21.txt](frontend-2026-11-21.txt) | Front-end JMH baseline: scan/parse/namer/typer over `examples/` |
| [compiler-2026-11-25-cats-eo.md](compiler-2026-11-25-cats-eo.md) | Compares derived optics against hand-written walks in the compiler; pilot of `cats-eo` idioms in [implementation-plan.md](../plans/implementation-plan.md) row 46 |
| [compile-size-2027-01-01.md](compile-size-2027-01-01.md) | Time of one compile by the length of a function, before and after three backend passes stopped doing work in the square of it |
| [packages-2027-01-01.md](packages-2027-01-01.md) | Packages compiled as one at a release link, and links that use again what earlier ones made; [step 7 of incremental compilation](../plans/incremental-compilation.md#step-7-a-release-link-that-uses-its-work-again) |

## Runtime

These records measure `bench/runtime` programs in default and `--no-specialise` modes, usually against C twins, with counts and reuses. The latest is [runtime-2027-01-02-walks.md](runtime-2027-01-02-walks.md).

| Record | What changed |
|---|---|
| [runtime-2026-11-20-phase-4.1.md](runtime-2026-11-20-phase-4.1.md) | Phase 4.1 polymorphic baseline plus clones versus monomorphic main; [phase-4.1-baseline-specialiser.md](../plans/phase-4.1-baseline-specialiser.md), [compilation_model.md](../../spec/compilation_model.md) |
| [runtime-2026-11-23-debts.md](runtime-2026-11-23-debts.md) | Settles three open debts: ownership-clone measurement fault (OQ-CM16), `list_pipeline`/`records` cost (OQ-CM17), memory peaks; [compilation_model.md](../../spec/compilation_model.md), [implementation-plan.md](../plans/implementation-plan.md) |
| [runtime-2026-11-23-frames.md](runtime-2026-11-23-frames.md) | First increment of frame allocation for function scopes; [memory_management.md](../../spec/memory_management.md) §3.1, §5.3, §6.1–§6.2; [P6](../decisions/P6-resolution-round-2026-11-20.md) |
| [runtime-2026-11-23-fusion.md](runtime-2026-11-23-fusion.md) | Guaranteed fusion of `unfold` with `fold` and inlining of fused functions; [type_system.md](../../spec/type_system.md) 7.4.b.1–7.4.b.2; [P6](../decisions/P6-resolution-round-2026-11-20.md) |
| [runtime-2026-11-23-immediates.md](runtime-2026-11-23-immediates.md) | Immediates (`spec/compilation_model.md` CM3.5) on branch; [implementation-plan.md](../plans/implementation-plan.md) |
| [runtime-2026-11-23-round3.md](runtime-2026-11-23-round3.md) | Merged head after element ranges, layout, and traffic work; [compilation_model.md](../../spec/compilation_model.md) |
| [runtime-2026-11-23-runtime.md](runtime-2026-11-23-runtime.md) | Runtime changes: counters behind `FX_STATS`, free lists per size, inlined fast paths, internal functions; answers items 1, 2, 6 of `runtime-2026-11-23-debts.md`; [compilation_model.md](../../spec/compilation_model.md), [memory_management.md](../../spec/memory_management.md) |
| [runtime-2026-11-24-arithmetic.md](runtime-2026-11-24-arithmetic.md) | Arithmetic effects `Overflow` and `DivideByZero`, proof-driven check removal, handlers, fusion, compile time; [effects.md](../../spec/effects.md) §3.6; [P6](../decisions/P6-resolution-round-2026-11-20.md) |
| [runtime-2026-11-24-layout.md](runtime-2026-11-24-layout.md) | Layout changes: non-fused tree `unfold` step inlined to one cell; parameterised instances as immediates where no baseline is reached; compared with `final` `3a13d86`; [P6](../decisions/P6-resolution-round-2026-11-20.md) |
| [runtime-2026-11-24-ranges.md](runtime-2026-11-24-ranges.md) | Element premise of the range prover for lambdas/steps; [effects.md](../../spec/effects.md) E3.6.d item 4; [P6](../decisions/P6-resolution-round-2026-11-20.md) |
| [runtime-2026-11-24-traffic.md](runtime-2026-11-24-traffic.md) | Borrowing in loops and borrowed fields, direct calls of known loop closures, call guard; compares with `final`, layout and ranges; [compilation_model.md](../../spec/compilation_model.md), [type_system.md](../../spec/type_system.md), [P6](../decisions/P6-resolution-round-2026-11-20.md) |
| [runtime-2026-11-25-generic-fusion.md](runtime-2026-11-25-generic-fusion.md) | Fusion through generic consumers and transformers, clone chains; owner's round of 2026-11-24 item 18 in [P6](../decisions/P6-resolution-round-2026-11-20.md); [type_system.md](../../spec/type_system.md) 7.4.b.1; [memory_management.md](../../spec/memory_management.md); implementation-plan item 39 |
| [runtime-2026-11-25-holes.md](runtime-2026-11-25-holes.md) | Holes (F6, decision 15): lists built in order, trees node-first; [memory_management.md](../../spec/memory_management.md) §7.1; [P6](../decisions/P6-resolution-round-2026-11-20.md) |
| [runtime-2026-11-25-hole-markers.md](runtime-2026-11-25-hole-markers.md) | Removing hole markers where the builder cannot abort; [memory_management.md](../../spec/memory_management.md) §7.1 |
| [runtime-2026-11-25-scalar.md](runtime-2026-11-25-scalar.md) | Scalar replacement: values only read are not built; [memory_management.md](../../spec/memory_management.md) MM3.4 |
| [runtime-2026-11-25-width.md](runtime-2026-11-25-width.md) | Width witnesses and accessors for parameterised types in baseline/clones; [compilation_model.md](../../spec/compilation_model.md) CM4.1, CM3.7; [P6](../decisions/P6-resolution-round-2026-11-20.md) round 2026-11-24 item 13 |
| [runtime-2026-11-25-wasm-closures.md](runtime-2026-11-25-wasm-closures.md) | Native cost of wasm32 closure layout (static pair `%fx.codes`); [P6](../decisions/P6-resolution-round-2026-11-20.md) 2026-11-25 evening; [compilation_model.md](../../spec/compilation_model.md) |
| [runtime-2026-11-25-round4.md](runtime-2026-11-25-round4.md) | Merged head after four-agent round: typing/proving fixpoint, holes, scalar replacement, small items |
| [runtime-2026-11-25-round5.md](runtime-2026-11-25-round5.md) | Runtime benchmarks in each mode vs C |
| [runtime-2026-11-26-closure-slots.md](runtime-2026-11-26-closure-slots.md) | Closure code pointers returned to payload slots 0 and 1; pointer slots zero-extended on 32-bit; [P6](../decisions/P6-resolution-round-2026-11-20.md); [compilation_model.md](../../spec/compilation_model.md) CM3.3 |
| [runtime-2026-11-26-round6.md](runtime-2026-11-26-round6.md) | Runtime benchmarks in each mode vs C |
| [runtime-2026-12-15-round7.md](runtime-2026-12-15-round7.md) | Equality round and `fip` work: fields moved out of decomposed cells, branch borrowing, static values uncounted, runtime skips counts to static/frame; compares with round6; [P6](../decisions/P6-resolution-round-2026-11-20.md) 2026-12-16/2026-12-22 records; [implementation-plan.md](../plans/implementation-plan.md) Phase 4.2 |
| [recursion-2027-01-01-walks.md](recursion-2027-01-01-walks.md) | Recursive inlining through a partner and tests for a leaf: subset sum beside Goose and Rust, handlers with two resumptions; [compiler-performance.md](../plans/compiler-performance.md) |
| [runtime-2027-01-02-walks.md](runtime-2027-01-02-walks.md) | Default mode at `df8a8e2a`, 26 programs (clang turns the C version of `temps` into a formula, so its ratio says nothing), for the [benchmarks page](../../site/docs/benchmarks.md) |
| [runtime-2026-12-29-site.md](runtime-2026-12-29-site.md) | Default mode at `5469326e`, for the [benchmarks page](../../site/docs/benchmarks.md); its local changes are the site and `bench/languages`, not the compiler; compare ratios with older records, not times: another machine |
| [streams-2026-12-31.md](streams-2026-12-31.md) | Streams of `codata` with and without fusion, beside thunks and loops written by hand; time and allocations; [P14](../decisions/P14-codata.md) |
| [stream-lanes-2027-01-01.md](stream-lanes-2027-01-01.md) | The loops of known streams cut into runs: wall times at 1 and 16 lanes, and one thread before and after; [streams.md](../plans/streams.md) |
| [sums-2026-12-30.md](sums-2026-12-30.md) | Counted loops cut into runs: wall times at 1, 4 and 16 lanes, and what one lane pays; [quantities.md](../../spec/quantities.md) Q5.13.a, site 3; [parallel-lanes.md](../plans/parallel-lanes.md) |

## Imaging

All imaging baselines compare `bench/imaging` kernels with C twins. The latest is [imaging-2027-01-02-walks.md](imaging-2027-01-02-walks.md).

| Record | What changed |
|---|---|
| [imaging-2026-12-22-s4.md](imaging-2026-12-22-s4.md) | First baseline over built-in packed array, plan slice S4; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) §6 |
| [imaging-2026-12-22-s6.md](imaging-2026-12-22-s6.md) | After S5 and S6, first measured CT slice `lodopab_fbp`; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2026-12-22-s7.md](imaging-2026-12-22-s7.md) | After S7: redundant bounds checks removed; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2026-12-22-s8.md](imaging-2026-12-22-s8.md) | After S8: truncated-float checks removed; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2026-12-22-s9.md](imaging-2026-12-22-s9.md) | After S9: what LLVM is told (`nuw`/`nsw` on proved operations); [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2026-12-22-s10.md](imaging-2026-12-22-s10.md) | After S10: `Grid.tabulate` and position limit; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2026-12-22-s11.md](imaging-2026-12-22-s11.md) | After S11: binary input; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2026-12-22-grid.md](imaging-2026-12-22-grid.md) | Adds `filter_grid` compared with flat `filter_chain`; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2026-12-23.md](imaging-2026-12-23.md) | First baseline with `components`, `phantom_cone`, `walnut_fdk`; also records results-in-caller-area allocation changes; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md), [result-areas.md](../plans/result-areas.md) |
| [imaging-2026-12-24.md](imaging-2026-12-24.md) | First baseline with `median_filter` and `sirt`, refined `set`/abort exit/inlining, refined `phantom_cone` signatures; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2026-12-26.md](imaging-2026-12-26.md) | First baseline of all ten kernels after parallel lanes; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md), [parallel-lanes.md](../plans/parallel-lanes.md) |
| [imaging-2026-12-26-signed-c.md](imaging-2026-12-26-signed-c.md) | C twins changed to `int64_t` conversions; Fixed programs are those of `imaging-2026-12-26.md`; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2026-12-26-signed-u64.md](imaging-2026-12-26-signed-u64.md) | After slice S13: `u64`/float conversions as signed after sign test or proof below 2^63; [effects.md](../../spec/effects.md) E3.6.e.10; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2026-12-26-registration.md](imaging-2026-12-26-registration.md) | First run with `registration`, all eleven kernels on this machine; compare ratios, not times; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2026-12-29-site.md](imaging-2026-12-29-site.md) | Eleven kernels at `5469326e` on one thread, without `walnut_fdk` (no data on this machine); for the [benchmarks page](../../site/docs/benchmarks.md) |
| [imaging-2026-12-29-site-lanes16.md](imaging-2026-12-29-site-lanes16.md) | The same with `LANES=16`; [parallel-lanes.md](../plans/parallel-lanes.md) |
| [imaging-2026-12-29-octree.md](imaging-2026-12-29-octree.md) | The first run with `octree_cast`, on the Threadripper, one thread; that program on 1 to 16 threads; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2026-12-30-octree-parallel.md](imaging-2026-12-30-octree-parallel.md) | All thirteen kernels at `29388a57` on the same machine, one thread, after `unfold` got lanes; `octree_cast` on 1 to 16 threads; [phase-5.1-numeric-arrays.md](../plans/phase-5.1-numeric-arrays.md) |
| [imaging-2027-01-02-walks.md](imaging-2027-01-02-walks.md) | Twelve kernels at `7eaab9cd` on one thread, without `walnut_fdk` (no data on this machine); for the [benchmarks page](../../site/docs/benchmarks.md) |
| [imaging-2027-01-02-walks-lanes16.md](imaging-2027-01-02-walks-lanes16.md) | The same with `LANES=16`; [parallel-lanes.md](../plans/parallel-lanes.md) |

## Parallel lanes

| Record | What changed |
|---|---|
| [lanes-2026-12-25.md](lanes-2026-12-25.md) | CPU lanes on `tabulate` (steps 2–4) and independent calls (step 5), with `--no-parallel` and `FIXED_RT_LANES` 1/4/8/16; Thread/AddressSanitizer and Lean-model conformance notes; [parallel-lanes.md](../plans/parallel-lanes.md) |
