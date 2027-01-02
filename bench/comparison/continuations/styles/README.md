# Three ways to write the Fixed continuation suite

> This study is finished. Commit [`dc6e774e`](https://github.com/Constructive-Programming/fixed/tree/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/styles) is the last with its raw data and all of its scripts. Check it out to run the commands below.

[All measured medians](RESULTS.md) · [Earlier peer comparison](../FIXED-RESULTS.md) · [Source assembly and runner](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuation_styles.py)

**The strongest design opportunity is making fusion predictable.** On Fixed 1af4151e, one redundant bound changed BST enumeration from 2,606 MiB to 2.11 MiB and from 1,605 to 177 ms of CPU time. In contrast, the straightforward linear fold matched the direct loop to within 1%.

## What changed in the programs

| Style | Core | Extended | Control flow |
|---|---|---|---|
| Direct | [Source](../direct.fixed) | [Source](../extended/direct.fixed) | Original hand-written recursion and accumulators |
| Plain | [Source](core-plain.fixed.inc) | [Source](ext-plain.fixed.inc) | Derived folds and unfolds, ordinary branching, no custom handlers |
| Handlers | [Source](core-handlers.fixed.inc) | [Source](ext-handlers.fixed.inc) | Folds and unfolds with operation-specific linear, affine, abortive and multi-shot handlers |

The two higher-level versions have **zero explicit recursive functions**. They share [descent](common.fixed.inc), the [core driver](core-main.fixed.inc), [board operations, array traversal and extended driver](ext-main.fixed.inc), and [parallel prefixes](native.fixed.inc). The test checks the named call graph for cycles. A compiler-generated traversal may still recurse. A callback such as `build` is part of the derived scheme.

The direct program anchors the cost of each computation. Plain and handlers use the same inputs and output oracles. Their control flow can differ substantially. For instance, plain N-Queens builds a tree of legal alternatives, while the handler explores one path per resumption. The ratio measures the complete implementations. It cannot isolate a single resume instruction. The earlier [recursive handler programs](../extended/effects.fixed) remain available for investigating that distinction.

Fibonacci retains exponential branching in both higher-level programs. Depth uses a derived fold over a path of saved words. The chosen depth specifies logical work, with no guarantee about native stack layout. The array tests allocate before branching, checksum every branch, and observe whether updates leak into another branch.

## How to improve Fixed

### 1. Carry bounds through recursion schemes

[Plain BST](ext-plain.fixed.inc) starts with one slot. Filling a slot adds one net slot and consumes one key. An empty child removes a slot. With 16 keys there can be at most 17 slots. In the [controlled rerun](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/style_fusion.py), the sole source change was

```diff
-            if slots == 0: Branches.Answer(0)
+            if slots == 0 || slots > 34: Branches.Answer(0)
```

All ten timed executions returned 35,357,670. The extra condition makes the upper bound visible at `slots + 1`. I inspected generated LLVM for this pair. The original `countTrees` called a specialized `Branches.unfoldN` followed by `Branches.fold`. The bounded version called a fused function. The [fusion rule](../../../../spec/type_system.md) requires an effect-free producer, including sufficiently proved integer arithmetic.

Teach the prover to propagate seed bounds through bounded unfolds or accept an invariant such as `keys + slots <= 17` for this input. Show the exact arithmetic expression preventing fusion and suggest a sufficient bound in the memory report. Keep checked arithmetic. The same source should approach direct memory usage without a redundant branch.

### 2. Delay representation choices

The new digest requires only `is RandomAccess of (u32, u64)`. Construction and updates request `Updating` as well. Neither consumer names a concrete array implementation. The compiler infers local state, callback parameters and accumulator values from the surrounding expressions.

There are remaining commitments. The range helper names `List` to obtain a derived unfold. Tree and path schemes require named data shapes. Fixed's prelude provides `Folding` and `foldMap`, while the indexed interface alone supplies no element fold or sum. Add a bounded range fold and a dense indexed fold with a proven valid index, then derive sum from the appropriate additive capability. Provide a bounded branching fold that accepts a seed and an algebra without requiring the author to define a disposable tree. Specify evaluation order and early exit before enabling fusion for effectful producers.

Keep explicit 32-bit words for the memory footprint and wrapping arithmetic contract. The input protocol, slot counts and depths need fewer representation commitments. Numeric literals and inferred locals already help. A probe using `type Word = u32` failed with T001 on `wrappingMul` and T002 on arithmetic, so this declaration did not work as a transparent scalar synonym. Explore inferring count types from bounds and keeping conversions at API boundaries. The abortive operation still carries a widened value because the original direct u32 payload triggered B005 in this compiler. Add a backend regression for that payload.

### 3. Specialize effectful folds

The full-size generator took 84.52 ms plain and 1,636.88 ms with handlers. Fork took 269.81 and 4,631.94 ms. Profile the callback and continuation frames together. Preserve last-use ownership and distinguish local one-shot suspension from reusable multi-shot state. Check both allocations and emitted calls before attributing the difference to a particular optimization. The linear handler fold itself cost about 10% over plain in this run.

The [separate allocation runs](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/styles/counters.json) found 196,572,002 heap allocations for the fold-based fork and 102,600,002 for the generator. The [earlier recursive handlers](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/counters.json) recorded 98,280,002 and 51,200,002 respectively on the same compiler. The higher-level forms roughly doubled these counts. Check the additional live state introduced at the fold boundary. Both linear and nested loops recorded only two heap allocations across all three styles.

Heap counts alone miss an important case. Plain BST recorded two heap allocations but 195,041,467 frame allocations. Include both counters and peak RSS in regression tests for fusion.

### 4. Recognize local handlers inside parallel work

The native tabulation programs distribute 256 two-row prefixes. Explicit [par](../extended/lanes.fixed.inc) distributes 13 first-column searches. Each handler is local to its subtree. The new handler implementation also triggers E113 for explicit lanes. The compiler reports a dependency between calls. Agy's investigation of the earlier programs found that captured operations were marked as escaping their own handlers, which interrupted lane recognition. Confirm the same lowering on these folds and test the fix with independent prompts, escaping effects and abort cleanup. Require a diagnostic that identifies any value actually shared between lanes.

Separate processes successfully counted the same solutions for all three variants. That provides a correctness control for partitioning. The host was heavily loaded, so these wall times cannot establish reliable speedups. Keep native bit operations as a separate priority for the arithmetic board masks.

## Reproduction and limits

The run used the December 28, 2026 pre-review compiler at 1af4151e on an AMD Threadripper PRO 3955WX. Suites overlapped on a busy shared host. CPU measurements include process launch and exclude builds. Serial runs use one logical CPU. Randomized orders use fixed seeds. Core has seven timed trials per configuration after correctness probes. Extended, native and explicit lanes have three after a warmup. The bound experiment has five per variant. Process RSS is the largest worker peak. The original four peer studies were retained for context. They were measured separately.

From bench/comparison on Linux with GNU time, at least eight available CPUs and `FIXED_CP` set to the compiler classpath, run

```sh
python3 -B continuation_styles.py core
python3 -B continuation_styles.py ext
python3 -B continuation_styles.py native
python3 -B continuation_styles.py par
python3 -B style_fusion.py
python3 -B continuation_stats.py --styles
python3 -B style_results.py > continuations/styles/RESULTS.md
python3 -B -m unittest test_continuation_styles
```

Use `python3 -B continuation_styles.py par-handlers` separately to reproduce E113. Use `python3 -B continuation_styles.py ext --emit handlers` to print a standalone source file. Each runner replaces its own output. Allow at least 3 GiB for the unfused BST process.

Raw trials cover [core](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/styles/core-samples.csv), [extended and process search](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/styles/ext-samples.csv), [native tabulation](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/styles/native-samples.csv), [explicit lanes](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/styles/par-samples.csv) and [the paired bound experiment](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/styles/fusion-samples.csv).
