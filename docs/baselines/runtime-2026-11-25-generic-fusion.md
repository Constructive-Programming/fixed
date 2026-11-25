# Runtime baseline, 2026-11-25: fusion through generic consumers and transformers

Owner's decision: round of 2026-11-24, item 18 (`docs/decisions/P6-resolution-round-2026-11-20.md`):
condition 1 of Rule 7.4.b.1 takes the wording proposed in
`docs/baselines/runtime-2026-11-23-fusion.md`, generic consumers and transformers included. That
wording is now condition 1 (`spec/type_system.md`). Base: `524098c`.

- Machine: AMD RYZEN AI MAX+ 395, `clang -O2`; the machine was loaded (load average 10 to 14), so
  cycles carry noise. Instructions are exact (`/var/tmp/fixed-hdr/tools/pc`), allocations from a
  `--stats` build (`FIXED_RT_STATS=1`).

## Where the gaps were

1. **A generic consumer** (`fn total(xs: List of N is Numeric, z: N) -> N`) called on a fresh
   `upto(n)`: by default it was already fused. The rounds of `Specialise` lower the program again
   with the clones chosen, and `Fusion` runs at the end of each round's lowering, so in the last
   round the call is to `total[u64]`, which is monomorphic and is inlined. The gap was the clone
   not being built: with `--no-specialise` (budget 0), or past a function's budget, the call went
   to the baseline version, whose witness and table parameters stop `Fusion.consumed` (and
   `Fusion.builder`). Probe: 1,000 rounds of `total(upto(1000), i)`, 2,002,001 allocations with
   `--no-specialise`, 1 by default.

   **Closed** where it is: fusion records the keys of a baseline version it would have inlined
   (`Fusion.needed`, from the requests the examined code made, its own and that of the consumers
   and builders being inlined into it), and `Specialise` builds those clones in every mode,
   uncharged (`spec/compilation_model.md` Rule CM5.5, item 1). The next round fuses the site. The
   probe: 1 allocation in both modes. Fusion does not inline a baseline version through its
   tables; a call in a baseline version whose type arguments are its own type parameters
   (`fn outer(x: A) = count(copies(x, 100))`, `--no-specialise`) has no clone to call and is not
   fused. Rule 7.4.b.1 now says the guarantee holds at a call whose type arguments are known,
   which, through the mandatory clone, is every mode *(author's choice)*.
2. **A generic transformer** (`fn same(xs: List of A) -> List of A = xs.map(…)`,
   `fn through(xs: List of A, f: A -> A) -> List of A = xs.map(f)`): the same gap and the same fix.
3. **A chain of transformers.** Smallest reproduction: `bumped(xs) = xs.map((x) -> x % 7)`,
   `twice(xs) = bumped(bumped(xs))`, and 1,000 rounds of `checksum(twice(upto(1000)), i)`:
   1,001,001 allocations in both modes, one list of 1,000 cells per round (`total(bumped(upto(n)))`
   written at the call was fused). A transformer had to end in one derived `map`; `twice`'s body
   is two calls. `Fusion.builder` now takes, after its `let`s, a chain of calls each used once,
   the last returned, and resolves it as a producer (`Fusion.chain`), every call of the chain
   removed by the fusion or nothing is inlined: 1 allocation in both modes. The same covers a
   builder that calls a builder.
4. **The guarantee visible.** Nothing told the programmer that a fold was left unfused. The memory
   report now gives per function `unfused`: each fold of a fresh producer's structure (a derived
   fold, or a call of a function that folds its parameter, with the result of a producer's call
   used once) left unfused, at the fold or the call, with the reason (`spec/memory_management.md`
   §19). Example 01's `fibIter` shows
   `{"at":"38:5","reason":"a step or `map` function has an effect in its row (condition 4)"}`.

## A chain with a closure between its calls (2026-11-25, later)

The coordinator's probe (lists of `String`, `both(xs) = wrap(bang(bang(xs)), (s) -> "<".concat(s))`,
a generic consumer whose step calls `show`, one whose step performs `Fail` under a handler) fused
nothing and the report listed nothing. Neither the `String` elements, `concat`, the `Show` call,
`Fail` nor the second argument was the cause: `both` lowers its lambda after the two inner calls,
and a chain had to be calls only, after the leading lets, so `both` was no transformer; and the
report counted only arguments built by what fusion recognises as a producer, so it was silent.
Now a chain may have lets without effects and closures used once anywhere among its calls (they
run first, at the fold, and none may read a list of the chain), and the report lists every fold of
the result of a call used once. On the probe: 125 allocations (126 unfused) became 93, with the
same output in every mode; the sites of `main` and `caught` fuse. `shared` folds `both(xs)` of
a list `xs` it folds again, so condition 2 promises nothing there; the report names it, and a fold
of a list literal, with "its producer is not an `unfold`, a builder or a transformer that fusion
inlines, or a structure on the way is used again (condition 2)" (`modes/fusion_strings`).

## Soundness

The conditions of the rule are checked as before, in the clone: a `map` function that may
overflow is not fused (`fusion_generic`'s `refused`). The lets moved are those `Fusion.plain`
allows; a chain's lets keep their order before the producer's, every call of the chain is removed
or none is. `modes/fusion_generic` aborts part way through a fused chain with `Fail` from the
fold's function (through a function value) and with `Overflow` under a handler, and prints what
the unfused build prints; every build checks leaks, and the test build runs with `FX_CHECK_EXCL`,
`FX_CHECK_FRAME` and `FX_CHECK_FREE`; valgrind reports nothing on it in either mode. Fused code
builds no cell where the hole marker of `Aborts.total` would matter; the cells left (refusals)
are built by the same builders as before.

## Benchmarks

No existing benchmark has a generic chain, and none of the 18 changes: their instructions are
the base's within ±40, and their IR differs from the base's only in the numbers of fused loops
(`pairs`, `points`). `generic_chain` is added: `fresh_map` through a chain of two generic
transformers (`twice` calls `through` twice) into a generic `checksum`.

| `generic_chain` | Instructions (M) | Cycles (M, min of 5, loaded) | Cells (heap + frame) | Peak RSS (KiB) |
|---|---:|---:|---:|---:|
| base, default | 420.41 | 74.9 | 2,000,205 | 2,836 |
| base, `--no-specialise` | 540.41 | 106.4 | 4,000,405 | 2,536 |
| new, default | 60.20 | 32.9 | 5 | 2,832 |
| new, `--no-specialise` | 60.20 | 33.0 | 5 | 2,836 |
| C | 66.20 | 36.7 | — | — |

Measured again on `76b1eca` (width witnesses) with the combined compiler: 60.20 M instructions
in both modes, 32.9 M cycles (load 10); 5 cells, by default 3 on the heap and 2 in frames.

## Not built

- Inlining a baseline version through its tables, for a call at the version's own type
  parameters (reported under `unfused`).
- The check that a site needs a clone does not decide the rest of the site, so it builds more
  clones than fuse: one whose fold then does not fuse (a `map` function with an effect) is still
  built; a consumer is any function with a fold on its spine, not only one of the parameter
  passed; and every key of that function the same code requests is built, not only the call's.
  Each such clone is code size, uncharged, never a change of meaning.
