# Bit manipulation in Fixed

**Proposal · 29 December 2026** · [Benchmark findings](benchmark-opportunities.md#1-native-word-operations) · [Combined measurements](../../bench/comparison/continuations/integrated/RESULTS.md) · Follow-up: [Sets of small numbers](bit-set.md), whose first stage is built

Give fixed-width integers named bit operations, width queries, bit inspection, set-bit folds and rotations. All primitives are pure. A fold carries its callback’s effects. Keep the existing meanings of arithmetic, Boolean operators and integer conversions.

## What users would write

These were proposed examples. The first is the entire mixing step in the [histogram](../../bench/comparison/memory/histogram.fixed). The second can operate on any provider of the capability, with the caller choosing the representation.

```fixed
fn mix(x: N is Bits) -> N =
    let a = x.xor(x.shiftLeft(13))
    let b = a.xor(a.shiftRightLogical(17))
    b.xor(b.shiftLeft(5))

fn clear(x: W is Bits, mask: W) -> W =
    x.and(mask.not())
```

The mixer depends only on `Bits` and can be instantiated at any satisfying width (choosing `u32` at the histogram generator boundary). A mask utility needs only the requested operations. Keep width choices at those boundaries and infer intermediate values.

## Proposed contract

Add five capabilities to the [prelude](../../compiler/src/main/resources/stdlib/prelude.fixed). Keep them independent of `Numeric` and `Integral`. Existing numeric providers acquire no new obligations. A bit field can supply the operations without implementing division or order.

```fixed
cap Bits:
    fn and(other: Self) -> Self
    fn or(other: Self) -> Self
    fn xor(other: Self) -> Self
    fn not -> Self
    fn shiftLeft(distance: u64) -> Self
    fn shiftRightLogical(distance: u64) -> Self

cap SignedBits extends Bits:
    fn shiftRightArithmetic(distance: u64) -> Self

cap BitSize:
    fn bitSize -> u64

cap BitComposition extends BitSize:
    fn countOnes -> u64
    fn leadingZeros -> u64
    fn trailingZeros -> u64
    fn bitIndex(i: u64) -> bool
    fn foldSetBits(init: R, f: (R, Self) -> R with E) -> R with E

cap BitRotation:
    fn rotateLeft(distance: u64) -> Self
    fn rotateRight(distance: u64) -> Self
```

- Provide `Bits`, `BitComposition` (including `BitSize`) and `BitRotation` for `u8`, `u16`, `u32`, `u64` and their signed counterparts. Only signed integers also provide `SignedBits`. A generic caller can request just `BitSize` or just `BitRotation`. Neither requires `Bits`.
- Keep `bool` under `Boolean` and exclude floats. Resolve `x.not()` by capability. The existing `Boolean.not` negates a truth value and `Bits.not` complements a word. Keep `&&`, `||` and `!` unchanged.
- Binary mask operands have the same type, including signedness. Infer a fitting literal from its receiver. Require explicit conversion for mismatched variables. The result retains the receiver type. Operate on its exact-width bit pattern, interpreting signed results as two’s complement.
- Use `u64` distances to accept collection indices and sizes directly. Integer literals such as `13` need no annotation. Reject negative distances. Evaluate the distance at full width before narrowing it for an instruction.
- Shifts discard bits that leave the word. Left and logical right shifts fill with zeros. Arithmetic right shift fills with the original sign bit. All are total and pure. A distance at least the width fills the **entire** result with the fill bit. Keep checked multiplication and division unchanged.

| Expression, with types shown for clarity | Result |
|---|---:|
| `(1 is u8).shiftLeft(7)` | 128 |
| `(1 is u8).shiftLeft(8)` or `.shiftLeft(256)` | 0 |
| `(-2 is i8).shiftRightLogical(1)` | 127 |
| `(-2 is i8).shiftRightArithmetic(1)` | −1 |
| `(-2 is i8).shiftRightArithmetic(8)` | −1 |
| `(0 is u8).not()` | 255 |

Use named members first. This leaves precedence, grammar and the interpretation of a generic right shift out of the initial decision. Revisit notation after using the methods in real programs.

### Size, composition and rotation

Let `x` be `(44 is u8)`, whose bit pattern is `00101100`. Positions start at zero at the least significant bit.

| Expression | Result | Contract |
|---|---:|---|
| `x.bitSize()` | 8 | Full representation width W, including leading zeros and any sign bit |
| `x.countOnes()` | 3 | Number of set bits in the W-bit pattern |
| `x.leadingZeros()` | 2 | Zeros before the highest set bit, or W for zero |
| `x.trailingZeros()` | 2 | Zeros below the lowest set bit, or W for zero |
| `x.bitIndex(3)` | `true` | Read bit 3. Propose `false` for all indices at or above W, including on signed words |
| `x.foldSetBits(0, (acc, bit) -> acc.or(bit))` | 44 | Pass the accumulator and each single-bit mask in order, here 4, 8, 32 |
| `x.rotateLeft(5)` | 133 | Wrap high bits around to the low end |
| `x.rotateRight(5)` | 97 | Wrap low bits around to the high end |

For rotations, reduce the unsigned distance modulo W. Zero and multiples of W preserve the receiver. Both rotations preserve population count and reversing direction with the same distance restores the original value.

For `foldSetBits`, the mask has type `Self` so the callback can combine it with a board directly. The initial value determines the accumulator type independently. An empty word returns the initial value without invoking the callback. Ordinary completion visits each set bit once, from low to high. For signed words the highest mask represents the minimum signed value. Preserve callback effect order, early exits and resumption semantics. Do not implicitly parallelize the fold.

## Delivery order

### 1. Make mask operations work end to end

Implement the four Boolean operations on words together. Start with `xor` in the histogram to isolate its contribution.

1. Specify the capabilities and primitive instances in [the standard library specification](../../spec/stdlib.md) and prelude. Check inference, visibility, overlapping member names and satisfaction across package boundaries. Extend the [primitive replacement rules](../../compiler/src/main/scala/fixed/typer/Replacements.scala) consistently with `E066` for operations the compiler interprets.
2. Add distinct [Core primitives](../../compiler/src/main/scala/fixed/backend/Core.scala). Boolean `Not` already emits an `i1` operation. Give word complement its own operation. Resolve the actual prelude member and built-in integer provider before emitting a primitive. Preserve user implementations, including unrelated methods with the same name.
3. Use the same mapping in [direct calls](../../compiler/src/main/scala/fixed/backend/Methods.scala) and [capability tables](../../compiler/src/main/scala/fixed/backend/Tables.scala). Test specialized and unspecialized calls, including a custom provider whose behavior distinguishes the two paths.
4. Implement exact-width [constant evaluation](../../compiler/src/main/scala/fixed/backend/Constants.scala) and [LLVM emission](../../compiler/src/main/scala/fixed/backend/EmitLLVM.scala). Emit `and`, `or`, `xor` and XOR with an all-ones word for complement. No runtime helper, allocation, effect check or witness call should remain in a concrete integer loop.

**Exit test.** Replace only the histogram’s arithmetic XOR with `xor`. Keep its existing multiplication, division, data layout and reduction. Compare with the arithmetic and temporary LLVM versions in the same run.

### 2. Add total shifts

Implement all three shifts. A shift has unlike argument types when the receiver is narrower than `u64`. Audit both direct lowering and table entries for assumptions that the second argument has type `Self`.

For a word of width **W**, compare the original unsigned distance with W. For left and logical right shifts, select a safe distance of zero when out of range, shift, then select zero for an out-of-range result. For arithmetic right shift, clamp the distance to W − 1. Convert the safe distance to the instruction width only after these steps. Fold known counts so the mixer uses three constant shifts without dynamic tests.

This avoids [LLVM shift poison](https://llvm.org/docs/LangRef.html#shl-instruction) and accidental host-language count masking. Do not attach flags requiring shifted-out bits to be zero. In the constant evaluator, test the full distance before any host integer conversion or large shift.

**Exit test.** Replace the remaining arithmetic shifts in the mixer. Verify the same keys, buckets and checksums. Compare zero, width − 1, width, width + 1, 256, 2³² and the largest `u64` distance on every width.

### 3. Use the operations in recursion-free Queens

Retain the [plain unfold](../../bench/comparison/continuations/styles/ext-plain.fixed.inc) and [multi-shot handler](../../bench/comparison/continuations/styles/ext-handlers.fixed.inc). First replace column tests and diagonal updates with masks, keeping search order unchanged. Then change only the enumeration strategy to take the lowest available bit, as in the [Rust solver](../../bench/comparison/continuations/idiomatic/queens.rs).

```fixed
let free = full.and(cols.or(left).or(right).not())
let bit = free.and(free.wrappingNegate())
let remaining = free.xor(bit)
let nextCols = cols.or(bit)
let nextLeft = left.or(bit).shiftLeft(1)
let nextRight = right.or(bit).shiftRightLogical(1)
```

Check for a solved board before testing whether `free` is empty. Execute the extraction only when `free` is nonzero. A take branch advances to the next row. A skip branch retains `remaining` on the current row. A forced move needs no choice. Keep the answer sum checked. Preserve the same prefix partitions and the bound on traversal depth, and verify that no valid branch reaches the fallback leaf.

Use `--explain-memory` to check whether the producer is now pure and fuses. If another check still blocks fusion, record its location. Neither removing overflow checks from the sum nor changing observable failure order is acceptable.

**Exit test.** Check small boards independently and all 73,712 solutions for N = 13. Record search nodes, choices, heap and frame allocations, peak RSS, CPU time and elapsed time. Compare plain and handler variants for 1, 2, 4 and 8 lanes, including automatic tabulation and explicit `par`.

### 4. Implement BitSize, BitComposition and BitRotation

- Fold `bitSize()` to a constant for built-in integers. Lower the three counts to population and zero-count instructions with defined behavior at zero. Widen their results to `u64`. Reuse the safe logical shift for `bitIndex`, test the low bit and return a Boolean.
- Implement `foldSetBits` for primitive integers with a bounded unfold and fold. Extract the lowest mask and clear it at each step. Bound the traversal by W. The capability itself requires only `BitSize`, so a custom provider supplies its own traversal. Verify that specialized loops avoid intermediate lists, closure allocation and visits to unset bits.
- Lower rotations to funnel shifts where supported. For a shift-and-OR fallback, handle a reduced distance of zero without shifting by W. Share the same semantics with constant evaluation.

**Exit test.** Compare a `foldSetBits` traversal to the explicit lowest-bit loop for sparse and dense inputs. Check zero, the sign bit alone and all ones. Assert that OR of the masks reconstructs the receiver, their positions increase strictly and the callback count equals `countOnes()` for a pure fold. Test an aborting callback and a multi-shot callback separately. Verify rotation round trips and indexing at W and above. Compile programs that require only one of the three capabilities to catch accidental dependencies.

## Correctness and performance gates

- Exhaust all byte pairs for signed and unsigned mask operations, all byte complements, and all byte values at boundary shift counts. On wider words add high-bit-only, alternating, all-ones and reproducible random vectors. Compare an independent bit-vector oracle with folded constants, runtime inputs, generic calls and separately compiled packages.
- Use Lean `BitVec` to prove the safe-count lowering agrees with the proposed total shifts. Prove that selecting and removing the lowest set bit partitions a nonempty mask and decreases its population by one. Keep these separate from tests of the actual compiler output.
- Initially restrict compiler range facts to built-in integers. A useful first fact is that `x.and(255)` on an unsigned word lies in 0…255. Prove it before using it to discharge bounds. Never infer primitive laws solely from a user-defined capability name.
- Check native and WASI results against the same vectors. Check AMD GPU IR and run device tests where available. Exercise constant propagation, recursive inlining on and off, specialization on and off, lane-local handlers, ownership and linear-resource regression suites. Primitive operations consume scalar values and cannot authorize duplicating effects or resources.
- Run the [histogram sweep](../../bench/comparison/multicore.py) with 2²² and 2²⁴ keys. Require checksums **2,193,965,948** and **3,619,189,904** respectively. Preserve a frozen arithmetic control when updating the runner. Compare medians and dispersion from interleaved runs. Target native source within 10% of the same-run XOR probe on one CPU. Investigate larger gaps in generated code before drawing conclusions about parallelism.
- The [combined baseline](https://github.com/Constructive-Programming/fixed/blob/dc6e774e7b8a3f10ddde9674c067ea4e2ba7979d/bench/comparison/continuations/integrated/multicore/results.csv) took 1,268.25 ms for 2²⁴ keys on one CPU and 173.34 ms on 16. The experimental LLVM probe took 47.06 and 32.58 ms. These are comparison points for this workload. Queens has separate costs from branching, fusion and resumption.
- In each implementation change, update the affected spec, prelude, examples and site together. Publish trial data and actual target coverage with the results.
