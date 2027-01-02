# Phase 5.1 — Numeric arrays, binary input and float maths

**Status:** S1 built (2026-12-19), S2.0 built (2026-12-20); S2 built (2026-12-21; the built-in `Array` of integer and float elements); S3 built (2026-12-21; `Bytes` an alias over the array, `LittleEndian`, `readAll`); S4 built (2026-12-22; `bench/imaging`); S5 built (2026-12-22; reads proved in range, within one body and at a call, Rules S4.16.e and S4.16.g); S6 built (2026-12-22; `Grid` and `Raster`, Rule S4.16.f); S7 built (2026-12-22; redundant checks, Rules E3.6.e.6 and S4.16.h); S8 built (2026-12-22; truncated floats, Rule E3.6.e.7); S9 built (2026-12-22; what LLVM is told, Rule E3.6.e.8); S10 built (2026-12-22; `Grid.tabulate` and the limit of positions, Rules S4.16.e and S4.16.f); S11 built (2026-12-22; binary input, Rule S4.16.e); S12 built (2026-12-23; image output, `Console.writeByte`); S13 built (2026-12-26; conversions of `u64` to and from floats, Rule E3.6.e.10); one measured CT slice added to the benchmarks (2026-12-22, §6), two cone-beam programs over volumes (2026-12-23, §6), and a volume cast through an octree (2026-12-29, §6). Newest baseline: `docs/baselines/imaging-2026-12-29-octree.md`. Reviewed the day it was written (coherence, feasibility, scope, adversarial and over-engineering passes; §9). Rebased the same day onto the `Indexed`/`DenseIndexed` work (Rule S4.16), `Bytes`, `readBytes` and `Decode`; §4 builds on those.
**Parent:** `docs/plans/implementation-plan.md`, Phase 5 (Standard Library)
**Spec:** `spec/stdlib.md` §3.7 (`Bytes`), §4.9 (`Numeric`, `Float`), §4.12 (cost contracts), Rule S4.16 (`DenseIndexed`); `spec/cost.md` Rule CT4.1 (cost props); `spec/type_system.md` §6.6 (the contiguous array as a candidate); `spec/effects.md` §3.6 (abortive effects and their handlers); `spec/compilation_model.md` Rule CM3.3 (cells describe themselves); `spec/memory_management.md` Rule PR3.1 (cell layout)
**Driver:** medical imaging workloads (X-ray and CT reconstruction) as tests of the performance and usefulness of Fixed programs, and what the stdlib lacks to run them (research of 2026-12-19).

## 1. Goal

A Fixed program can read a radiograph or a sinogram from standard input, hold it in a flat buffer, transform it with float maths, and report a result that a C twin checks.

The library grows by the language's rules, not around them:

1. **Capabilities, not data.** A program asks for `is RandomAccess of (f32, u64)`. The compiler picks the contiguous array, the one candidate that declares the capability. A program has no reason to name the array type.
2. **In place by ownership (FBIP).** `set` returns `Self`. It writes in place when the buffer is held alone, and copies once after a failed `rc == 1` test. No mutable type and no effect for mutation.
3. **Failures are effects.** An index outside the buffer is the abortive effect `OutOfBounds`, built like `Overflow` (`spec/effects.md` §3.6). The ways out are the same: a handler turns it into an `Optional`, or `main` aborts with the position of the operation. A later slice lets the prover remove the test (S5). Nothing is clamped or wrapped silently.
4. **Cells need no type to be released.** An array cell holds no counted value, so `drop` needs no type information (Rule CM3.3); the code knows the element width from the type. An `Array of u8` is laid out as a string, so the byte operations serve it as they are.
5. **Members, not free functions.** Float maths joins `Float` as `sqrt` did (Rule S4.9.h). Conversions are members of the numeric types. Little-endian readers are members of `LittleEndian`, which `Bytes` includes.
6. **Build on what is there.** `Indexed of (Index, Value)` is lookup, `DenseIndexed of (A, I)` adds `size` and the law that every position below it is present (Rule S4.16). This phase adds a cost law, writing and one built-in type, not a second lookup capability.

## 2. Non-goals

Each is deferred with the condition that brings it back.

- **Arrays of counted references, and elements wider than 8 bytes.** *(Built 2026-12-29: `docs/plans/flat-values.md`, step 4.)* Imaging arrays hold `u8`, `u16`, `f32` or `f64`. `Array of A` with `A` a counted reference, or wider than 8 bytes, is `B005` in this phase. Comes back when a program needs an array of strings or of records. It then needs an array branch in every runtime drop and reuse path (`fixed_rt.c`: `free_cell`, `drop_children_but`, `reclaim_but`, `fx_reuse*`), all of which read only the `refs` bitmap today.
- **`Folding`, `Functor`, `Empty`, `Show` on the array.** *(`Folding` and `Functor` came with `cap Parallel` on 2026-12-29, `spec/stdlib.md` Rule S4.18.c. The array has no constructor a program can write, so `List` remains the representation of `is Folding + Sized`.)* (`Sized` comes through `DenseIndexed`; `Sequencing`, `Eq`, `Ord`, `Clone` come in S3 with `Bytes`, §4.4.) No benchmark needs them: loops are `upto(a.size()).fold(…)`, and results leave as numbers. They come back when a program needs them. That work must also say how a type that satisfies `Folding` without declaring it stays out of the candidates for `is Folding`, so `List` remains its representation. `spec/type_system.md` §6.6 lists all of them for the contiguous array; this phase builds part of that row and says so.
- **Writing files.** Results leave by standard output, as text (`printLine`) or bytes (`writeByte`, S12). Comes back with the first program that has two outputs.
- **`FileSystem` reads.** Standard input covers one input per program. Comes back with the first program that needs two inputs.
- **A 3D image type.** Values by column and row are `Grid` (§4.5), added when two programs needed the shape. A volume is a type a program declares itself; `phantom_cone` and `walnut_fdk` do, over one flat packed array (§6).
- **GPU kernels, SIMD, threads, region allocation.** Come after this phase measures the CPU baseline.

## 3. What exists

| Needed | State at `b0dc7bf` |
|---|---|
| Contiguous array | Specified as a candidate (`spec/type_system.md` §6.6 table; plan, "LLVM IR representation mapping": `{len, cap, data}`). Not built. A list literal is a linked list |
| Lookup by position | `Indexed of (Index, Value)` with `get -> is Optional of Value` (`type Map = Indexed`); `DenseIndexed of (A, I is DenseIndex)` extends it and `Sized of (A, I)` with law `validIndex` (Rule S4.16). No prelude type satisfies either; `modes/dense_indexed` writes its own |
| `Bytes`, `Console.readBytes`, `Decode` | Built: a built-in data type beside `String` on the same cell (`fx_string`: header, `len`, bytes at offset 24); `Sequencing of u8`, `Eq`, `Ord`, `Clone`, `Substitutive`; `readBytes` reads all of standard input; `readLine` is `readBytes` then `fromUtf8` with `Decode` |
| Representation selection | Fills a candidate's parameters from the rightmost arguments of a bound (`Representation.scala`, `at`): `Array of A` for `RandomAccess of (f32, u64)` would be `Array of u64`. `Bytes` gives way to any other candidate (the `fallback` set) |
| Float maths | `sqrt`, `abs` and `pi` (Rule S4.9.h): PrimOps `Sqrt` and `Abs`, LLVM intrinsics |
| Integer to float, float to integer | None. `Numeric.fromI64` gives a float from an `i64` literal's value. There is no `toF64` of `u64` (plan, "Examples": `07`, `10`), and no `floor` or truncation |
| Counted loops | Each benchmark writes its own `fn upto(n: u64) -> List of u64` through `List.unfold` *(since 2027-01-01, `FoldingSequence.indices(n)`)*. Fusion removes the list, and a fold's step may perform effects (`backend/Fusion.scala`, condition 3: only the unfold step and `map` functions need an empty row) |
| Maths library | Linked on every target, `wasm32` included (`backend/Backend.scala`, `-lm`) |
| Cost props (`spec/cost.md` Rule CT4.1) | In the grammar, not in the compiler: `prop getSteps: steps(get) is O(1)` is an error. Deferred to a future release (owner, 2026-12-22) |
| Measurement | `bench/programs/run.sh`: wall time, peak RSS, perf instructions and cycles, Perceus counts (`--stats`), a C twin per program; both built with `clang -O2` |

## 4. Design

Choices marked **(D*n*)** wait on the owner (§7). Until decided, the recommendation is the author's choice and the spec marks it so.

### 4.1 Prelude declarations

```fixed
pub effect OutOfBounds:
    fn outOfBounds -> !

pub fn boundsOrNone(body: () -> A with OutOfBounds + E) -> is Optional of A with E =
    handle body():
        OutOfBounds.outOfBounds() => Optional.none
        return(v) => Optional.some(v)

// Added to Rule S4.16's capability: a present value or an abort, never a silent default.   (D6)
cap DenseIndexed of (A, I is DenseIndex) extends Indexed of (I, A) + Sized of (A, I):
    prop validIndex: ...                                   // unchanged
    fn at(index: I) -> A with OutOfBounds = self.get(index).fold((v) -> v, () -> OutOfBounds.outOfBounds())

// A tag over dense lookup; its law, a constant-time `get`, waits for cost props.          (D1)
pub cap RandomAccess of (A, I is DenseIndex) extends DenseIndexed of (A, I)

// Building and replacing by position.                                                   (D2)
pub cap Updating of (A, I is Integral) extends DenseIndexed of (A, I):
    Self.fn tabulate(size: I, f: (I is indexBelow(size)) -> A) -> Self
    fn set(index: I is within(self), value: A) -> Self
```

- **`RandomAccess` is a tag and a law (owner, 2026-12-19).** It adds no member. Lookup is `Indexed`'s `get`, size and presence are `DenseIndexed`'s; `RandomAccess` states that `get` takes constant time, the cost prop `spec/cost.md` §4.1 writes for it (deferred to a future release, so today the law is prose). A linked list could satisfy `DenseIndexed` with `get` in `O(n)` and never `RandomAccess`, so the bound is to exclude it by its contract (`spec/cost.md` §8.1), not by its members. Kernels ask for `is RandomAccess of (f32, u64)`; code that only needs positions asks for `is DenseIndexed of (f32, u64)`.
- **Over `DenseIndexed`, not bare `Indexed`.** Constant time means something only for positions, and a kernel needs the size to loop. `DenseIndexed` already pairs the two with one index type `I` and the presence law that S5's prover uses (`spec/properties.md` §9.2 cites `validIndex` for exactly this).
- **`at` aborts where `get` gives `none`.** A kernel that writes `a.get(i).fold((v) -> v, () -> 0.0)` hides a wrong index behind a zero. `at` turns the absent branch into the abortive `OutOfBounds`, built like `Overflow` (`spec/effects.md` §3.6): `boundsOrNone` handles it, and at `main` it aborts. The array's provided `at` reports the index and the size in that message; the operation carries no payload, because `I` is generic. With `validIndex` and a range premise, S5 removes the test. `unreachable` would also abort but cannot be handled.
- **Explicit arguments, Part first.** `RandomAccess of (A, I)` follows `DenseIndexed of (A, I)`, as `spec/cost.md` §4.1 already writes it. The index is any `DenseIndex`; every buffer here uses `u64`. Selection must then bind `Array`'s `A` from the satisfaction `Array satisfies RandomAccess of (A, u64)`, not by right alignment (§4.2).
- **Reading apart from writing.** Read-only code asks for `RandomAccess` and receives a buffer it cannot change. A function that writes asks for `Updating` too (`is RandomAccess of (f32, u64) + Updating of (f32, u64)`).
- **`upto` stays in each program for now.** 41 programs declare it, and a prelude one would make each warn `W060` (S1 row). *(Since 2027-01-01 they call `FoldingSequence.indices`, a member: `spec/stdlib.md` Rule S4.14.e.)*

Cost contracts join §4.12 (`n` is `size`): `RandomAccess`'s `get` takes `O(1)` steps, as the table already states; `DenseIndexed` states none. `set` held alone takes `O(1)` steps and constructs 0. `set` on a shared buffer takes `O(n)` steps and constructs one cell, the copy. `tabulate` takes `O(n · steps(f))` steps and constructs one cell.

### 4.2 The built-in array

The Namer gets a built-in data type `Array of A`, the third after `String` and `Bytes`, and the first with a type parameter. In the prelude, `Array satisfies RandomAccess of (A, u64)` and `Array satisfies Updating of (A, u64)` (and through them `DenseIndexed`, `Indexed`, `Sized`), members provided by the compiler, whose `get` meets the law. These are its only satisfactions, so it competes for no other bound. A program's own type that satisfies the same bound comes first (rule 4 of `spec/type_system.md` Rule 6.5.5): the array joins `Parsed`, `Decoded` and `Bytes` in the stand-in selection's set of prelude types that give way (`modes/select_by_satisfaction`).

One predicate, `SymbolTable.builtinData` (true of `String` and `Array`, named in `SymbolTable.builtinDataNames`), answers "a built-in data type with no declared variants" where a check means that: `Cardinality.isInfinitePrelude` (no variants would make the type uninhabited; with `SuppressedFailure`), `Patterns.finiteData` (no constructor set to enumerate), `Declarations.undefined` (members provided, not derived) and `LinearCheck.isBuiltinType` (no fields to check; with `BigDecimal`). A built-in data type derives nothing from its (absent) fields. The checks that mean only `String`, or only the `Array of u8` that represents `Bytes`, keep their own test: the compiler's own `==` and order (`Premises`, `Replacements`, `Declarations.provided` and `restated`), their runtime code (`Tables`, `Satisfied`, `Methods`), the capabilities each provides (`Satisfaction.providedOnData`), and the stand-in selection's set of types that give way (`Representation`).

**Selection binds by the satisfaction.** `Representation.at` takes a candidate's arguments from the rightmost arguments of the first bound. S2 binds them instead by matching the bound's arguments against the arguments the candidate's satisfaction declares (`Array satisfies RandomAccess of (A, u64)` against `RandomAccess of (f32, u64)` gives `A = f32`), and keeps right alignment for a satisfaction that declares none. `Decoded satisfies Result of (DecodeError, A)` and `Parsed` select as before, since their parameter is already last.

Runtime cell (`fixed_rt.c`), replacing the `{len, cap, data}` row of the representation mapping (an array is never resized, so it needs no capacity and keeps its data inline). Since S3 it is the string cell, so that an `Array of u8` is a byte string (§4.4):

```c
typedef fx_string fx_array;   /* fx_header h (refs = 0: no child to drop); int64_t len; char bytes[]; */
                              /* offset 24: len * width bytes, packed, little-endian, then a zero byte */
```

- **Packed and aligned.** The elements start at offset 24, aligned for every element type (cells are 8-aligned). A 512×512 `f32` image takes 1 MiB, against 2 MiB in 8-byte slots. S2 built a separate cell with a `width` word and the data at offset 32; S3 dropped the word, since the code always knows the width, to share the string cell.
- **Width from the type.** Every access is lowered where `A` is known (the bound that selects the array names it), so it loads and stores at the fixed width through `fx_array_get_<w>`/`fx_array_put_<w>` (`w` one of `8`, `16`, `32`, `64`, `f32`, `f64`); the copy and the little-endian readers take the width as an argument.
- **`set`.** The code calls `fx_array_own`, which gives the array back when its count is 1 and otherwise copies the bytes once (`array_copy`, a function of its own, so that the test is inlined), and then `fx_array_put_<w>`. Neither tests the index: the typer proved it (Rule S4.16.c). `--stats` counts the two outcomes as `reuse_test_pass` and `reuse_test_fail`, as it counts other reuse tests (`ArraySuite`).
- **`tabulate`.** Two generated functions per element type (`backend/Arrays.scala`): one allocates with `fx_array_new`, the other is the loop, a self call in tail position (a jump) that calls `f` through its closure and stores in place. Fusion is not involved.
- **Bounds.** `at`, which is the prelude's body in the place of the call, compares `index < len` (unsigned). On failure it records the `OutOfBounds` abort (`fx_abort_arith`, kind 2, with the call's position), which `boundsOrNone` handles and which ends the program at `main` with `fixed: panic: index out of bounds at` the position. The panic carries no index or size, as Rule S4.16.b gives the operation no payload. The device runtime (`fixed_rt_gpu.cpp`) defines the same functions, so the `amdgcn` target builds the array too (`GpuSuite`).

### 4.3 Conversions and float maths

Conversions, as members of the numeric types (D3):

```fixed
fn toF64 -> f64                         // every integer type and f32: exact, or the nearest
fn toF32 -> f32                         // every integer type and f64: the nearest
fn truncateToI64 -> i64 with Overflow   // f32, f64: toward zero; NaN and out of range overflow
fn truncateToU64 -> u64 with Overflow   // f32, f64: toward zero; NaN, negative and out of range overflow
fn truncateToU8 -> u8 with Overflow     // the same (S12), for the pixels of an 8-bit image
```

`x.floor().truncateToU64()` is the index of a sample. A negative or NaN index overflows; it is never cast silently. Integer-to-integer conversion was out of scope, because indices are already `u64`; it was added later (owner, 2026-12-26) as `ToInteger` (`spec/stdlib.md` Rule S4.9.l), with the same form: `n.toU16()`, `n.toI64()`.

`Float` gains required members, provided on `f32` and `f64`, IEEE 754 as the C maths library gives them. They are new PrimOps beside `Sqrt` and `Abs`:

| Member | Lowering | Imaging use |
|---|---|---|
| `sin`, `cos` | `llvm.sin`, `llvm.cos` | back-projection angles |
| `exp`, `log` | `llvm.exp`, `llvm.log` | Gaussian kernels, Beer–Lambert `-log(I / I0)` |
| `floor` | `llvm.floor` | linear interpolation |

Unlike `sqrt`, these four are calls into the maths library on native and `wasm32`, which the link already has. On `amdgcn` the `f64` forms need the device library: `llc` decides, and what it refuses is `B005` (D4).

### 4.4 `Bytes`

`Bytes` stops being a built-in data type and becomes a prelude alias of capabilities (owner, 2026-12-20, D5):

```fixed
// The bytes of a packed buffer, little-endian, from a byte offset.
cap LittleEndian:
    fn u16Le(at: u64) -> u16 with OutOfBounds
    fn f32Le(at: u64) -> f32 with OutOfBounds

type Bytes = RandomAccess of (u8, u64) + Sequencing of u8 + Eq + Ord + LittleEndian
```

- **Why an alias.** A program asks for bytes by what it does with them; the compiler picks `Array of u8`, the one candidate with all five. This is principle 1 applied to the type the prelude already names. `Console.readBytes -> Bytes`, `String.fromUtf8(bytes: Bytes)`, `b: Bytes` and `Bytes.cons(h, t)` keep their spelling: an alias of several capabilities written bare is its anonymous bound, and `Alias.m(…)` is its capability's static call at that bound (D7, `spec/type_system.md` Rule 5.8.a). Two parameters `b: Bytes, c: Bytes` are two types; a function that compares them writes `b: B is Bytes, c: B`.
- **A choice point takes its uses.** `let b = Bytes.empty()` or `let c = Updating.tabulate(…)` is a choice point whose bound the uses in the function add to (D7, `spec/type_system.md` §6.5.1), and so is a call passed straight to a bounded parameter, `doubled(Updating.tabulate(…))`, whose expected type is an unsolved variable with the parameter's bounds (`Typer.typedStaticCall`): the call's type is a variable that carries the bound, the bounds of every parameter it is passed to join it (`Unifier.bind`, a capability both name, or both reach through `extends`, having its arguments unified), a member called on it adds the one capability in scope that declares the member (`Typer.introduced`), and it is solved to the bound they leave when the unit's defaults are applied (`Unifier.applyDefaults`), so later phases see a bound as before. Not built: a bound that no type satisfies (a string array passed where `is RandomAccess of (u8, u64)` is wanted) is refused by `compile` as `B005`, naming the bound, not yet as the `E060` of §6.5.3; and a call that reaches a bounded parameter through an unbounded one (`doubled(same(Updating.tabulate(…)))` with `same(a: A) -> A`) keeps its own bound and is `T010`.
- **Why not a capability with the readers.** No satisfaction can be written for `Array of u8` alone (`Box of u8 satisfies …` is `P001`), so a `cap Bytes` that only the byte array satisfies cannot be declared. An alias needs none: `type Octets = RandomAccess of (u8, u64) + Show` compiles and selects today.
- **`LittleEndian` on every array.** The array satisfies it for any element type, reading its packed storage at a byte offset. On `Array of u8` that is the file's bytes; on `Array of f32` it is the same little-endian layout the cell already has. Raw X-ray and CT data is `u16` or `f32` little-endian; other widths and big-endian come with a dataset that needs them.
- **What moves.** The array gains `Sequencing of A`, `Eq`, `Ord`, `Clone` and `Substitutive`, the set `Bytes` had (Rule S3.7.a), with `cons` and `tail` taking `O(n)` and constructing one cell. The array takes `Bytes`'s place in selection's `fallback` set, so `is Sequencing of u8` keeps selecting `List` and only a bound with `RandomAccess` selects the array. The built-in `Bytes` data type is gone from the `Namer`; the array cell is the string cell, so the `fx_string`-backed byte code (`fx_bytes_*`, `fx_str_eq`, `fx_str_cmp`, `fx_str_from_utf8`, `fx_read_bytes`, the `Tables` and `Methods` entries) serves `Array of u8` unchanged, through `Satisfied.isBytesType`. Those members were lowered for `Array of u8` only; on another element type they were `B005`. *(Since 2026-12-29 `Sequencing` is written in the prelude for every element, over one runtime function that copies a block of elements, `fx_array_part`; the `fx_bytes_*` functions are gone (`spec/stdlib.md` Rule S4.14.c). Written with `tabulate` instead, `tail` took 1.7 to 40 times as long as a block copy in C, by the element. The copy before a write to a shared array is the same function and costs the same cycles as before; `trim` of a short string takes 10 instructions more, 3% of its cycles. The GPU was not measured. Since 2026-12-29 `==`, the order and `show` are derived from the elements, of any type: `spec/stdlib.md` Rule S4.7.f. A comparison of two million-element arrays of `u64` takes 1.8 to 2 times as long as the loop in C.)*
- **Binary input.** `Console.readBytes` keeps its meaning, the bytes of one line without its end (`readLine` is `readBytes` then `fromUtf8`). The new `Console.readAll -> Bytes` reads the rest of standard input, every byte as it is, for binary data (`fx_read_all`).

### 4.5 `Grid` and `Raster`

The owner chose a capability for two-dimensional positions (2026-12-22). `Grid of A` has `tabulate(w, h, f)`, `width`, `height`, `at(x, y)`, `set(x, y, v)` and `pixels` (`spec/stdlib.md` Rule S4.16.f).

- **A library type, not a second built-in cell.** `Raster of A` is a data type of the prelude written in Fixed over `Array of A`. A built-in type would need its own cell and twelve more access functions in each of two runtimes, and would do the same loads. The library form needed one thing of the compiler, which every program gains: an array in code that does not know its element type (`spec/compilation_model.md` Rule CM3.6). The backend refused it before (`B005`), so no library type could hold one.
- **`pixels` for work by position.** A sum, a histogram or a checksum folds over positions and does not care about rows. It takes a `RandomAccess` and works on both shapes.
- **The size comes from the image.** A kernel reads `img.width` instead of a separate `n`. A read then needs no fact of the caller about `n * n`.
- **No clamped read yet.** Both filters of `filter_chain` clamp to the edge through their own `near`. It comes back with a second program that needs it.
- **Two tests a read, unless the prover removes them.** `at` tests the two coordinates and the array tests the index. The inner one follows from the outer pair and `cells.size() == width * height`, an invariant of `Raster`. The outer pair needs the result of `near` and a version of `at` without its test (§5, S5b). Both are now removed where they are proved (§5, "The tests of `Raster.at`").

Measured on the kernels rewritten over `Grid` before those proofs, user cycles in millions, least of 15 runs:

| Program | C | Flat | `Grid` | `Grid`, both tests left out by a private build |
|---|---:|---:|---:|---:|
| `filter_chain` | 62 | 114 | 243 | 143 |
| `phantom_fbp` | 855 | 932 | 921 | not measured |

`phantom_fbp` in `bench/imaging` is the `Grid` form. `filter_chain` stays flat (§5).

## 5. Slices

Each slice ships its spec text, plan row, site page and tests in one change (`CLAUDE.md`). A test is `compiler/src/test/fixed/modes/<name>.fixed` with `<name>.expected`, which `ModesCorpus` runs in both of its modes (`EmitHarness.modes`: the default build and `--no-specialise`), plus a ScalaTest suite for each refusal.

| Slice | Content | Done when |
|---|---|---|
| **S1** (built) | Conversions (§4.3); `sin`, `cos`, `exp`, `log`, `floor` in `Float` | Done: `spec/stdlib.md` Rules S4.9.i, S4.9.j. `modes/float_transcendental` and `modes/numeric_convert` pass in both modes; `FloatsSuite` pins `T001` on an integer, `bool` and `String` and the `T010` list of a program's `satisfies Float`; `modes/float_own` writes all fifteen members. `llc` builds the IR for `wasm32` (`WasmSuite` compares outputs where a WASI sysroot is present); for `amdgcn`, `f32` forms select device instructions and `f64` `sin`, `cos`, `exp`, `log` are `B004` (`GpuSuite`, D4). The prelude's `upto` is deferred: it would make 41 programs that declare their own warn `W060`, and moving it needs a check that fusion still sees through a prelude builder |
| **S2.0** (built) | `RandomAccess` in the prelude as a tag over `DenseIndexed` (Rule S4.16.a). It was first built with cost props parsed and recorded `open`; that part was taken out when the owner deferred cost props (2026-12-22): a bound nothing checks is not accepted | Done: `modes/random_access` satisfies it. Its law is prose until cost props exist |
| **S2** (built) | `OutOfBounds`, `boundsOrNone`; `at` on `DenseIndexed`; `Updating`; selection by satisfaction arguments; built-in `Array` of integer and float elements | Done: Rules S4.16.b, S4.16.c; `modes/dense_at`, `modes/select_by_satisfaction`, `modes/array_basic` (`tabulate`, `at`, `get`, `set`, `size`, through a bound and on the array, in both modes); `ArraySuite`: `set` in place three times on an array held alone and one copy of a shared one, `at` and `set` past the end end the program with status 101 at the call, `Array of String` is `B005`; `ArithmeticRunSuite` pins the abort of the default `at`; `SymbolTable.builtinData` is the one predicate for built-in data types (§4.2); `--explain-memory` reports each array type lowered as a `cell` with its header, `len`, packed data at offset 24 and the element width its type gives (`MemorySuite`; the same cell since S3). The panic gives the position only, as Rule S4.16.b gives `OutOfBounds` no payload. Prelude capabilities may have both props and default bodies (`TyperPhase.preludeDefaults`). A capability-qualified static call at a bound of more than one capability (`Updating.tabulate` at `RandomAccess + Updating`) takes the bound as its type. |
| **S3** (built) | `LittleEndian`; `type Bytes` as an alias (§4.4); the array's `Sequencing`, `Eq`, `Ord`, `Clone`, `Substitutive`; built-in `Bytes` retired onto the array cell; `Console.readAll`; a bare alias of capabilities and `Alias.m(…)`; choice points that take their uses (D7) | Done: `ArraySuite` reads binary standard input with a newline byte in it through `readAll`, `u16Le` and `f32Le`, in both modes, with no leak, and an offset past the end is `OutOfBounds`; every existing `Bytes` and `readLine` test passes unchanged but one, which compares two `Bytes` and now names their type (`B is Bytes`, `EffectsSuite`); `Bytes.cons` and `Bytes.empty` select the array; `let c = Updating.tabulate(…)` passed where `RandomAccess` is wanted selects the array over a type without it. `Sequencing`, `Eq`, `Ord` and `Clone` on an array of another element than `u8` were `B005` (both built 2026-12-29). `modes/choice_uses`: a use fixes the literals' types through a shared `DenseIndexed`, and `c.u16Le(0)` adds `LittleEndian`. A literal no use constrains is still `i64`, and no array has an `i64` index: `Updating.tabulate(8, …)` used only through its own members is `B005`. `modes/alias_bound`: a bare alias as a bound, and a static call at it; `modes/choice_narrowed`: the uses of a choice point rule out a type that lacks `RandomAccess` |
| **S4** (built) | `bench/imaging/`, three programs with C twins (§6), run by `SUITE=imaging bench/programs/run.sh`; baseline `docs/baselines/imaging-2026-12-22-s4.md` | Done: each program prints its C twin's result within 1e-9 relative in both modes, and copies no array (`ImagingSuite` checks both on small inputs, with no leak). Cycles over C, default mode: `beer_lambert` 1.10, `phantom_fbp` 1.09, `filter_chain` 1.88; peak RSS within 6% of C. The bounds tests cost 21% of `filter_chain`'s cycles, 5% of `phantom_fbp`'s and nothing measurable in `beer_lambert` |
| **S5** (built) | A read whose index the prover shows in range has no test (`spec/stdlib.md` Rule S4.16.e). S5a, built: the proof within one body. S5b, built: the reads of the image kernels, whose proof needs facts of the caller (`spec/effects.md` Rule E3.6.e.5, `spec/stdlib.md` Rule S4.16.g) | S5a done: `ArraySuite` counts tested and untested reads of `modes/array_in_range`, which also runs a program type that breaks the laws of `Updating`. S5b done: of the reads in the compiled code, `filter_chain` tests 4 of 25 (it tested 20) and the flat form of `phantom_fbp` 6 of 14 (it tested 13); `ArraySuite` pins the counts of the programs as they are (`phantom_fbp` now reads through `Grid`, S6: one array read keeps its test, and the tests left on its images are those of a coordinate) and runs `modes/array_callers`, where a call without a proof aborts. Not measured apart: what the tests left cost |
| **S6** (built) | `Grid` and `Raster` (§4.5); the built-in array at an unknown element type; an array too large for the address space is out of memory | Done: Rule S4.16.f; `modes/grid_basic` (both modes, with a generic program type over the array and signed elements); `ArraySuite`: `set` in place and one copy when shared, `Grid of String` is `B005`, no abort test after a branch or a call that cannot abort; `modes/grid_proved`: near misses keep their test and abort, a program grid that breaks the laws among them; `InvariantsSuite`: `Raster`'s constructor |
| **S7** (built) | What the profile of `filter_chain` left: overflow checks that a proof makes redundant (`spec/effects.md` Rule E3.6.e.6), one test for an index read and then written (`spec/stdlib.md` Rule S4.16.h), short constant folds unrolled, and a new array marked `noalias` | Done: `ChecksSuite` pins the checks, tests and loop hints in the code; `modes/overflow_proved` runs the near misses, which still abort; over the 188 programs of the corpus that compile, 1211 overflow checks became 1034, the code shrank by 0.8%, and no diagnostic changed |
| **S8** (built) | What the profile of the reconstruction kernels left: the range check of a truncated float that conditions bound, and the overflow checks and tests of the indices made from it (`spec/effects.md` Rule E3.6.e.7) | Done: `ChecksSuite` pins which functions of `modes/truncation_proved` keep a check or a test; the program runs the near misses (NaN after a false condition, one side only, `<=` against a bound that rounds up, an unsigned bound for an `i64`, a shadowed float), which still abort |
| **S9** (built) | What LLVM did not know in the blur: the address of an element counted in elements, and that a proved operation cannot overflow (`spec/effects.md` Rule E3.6.e.8) | Done: `ChecksSuite` pins which operations of `modes/overflow_proved` have the mark, and that `wrapping…` ones and checked ones have none; every one of the 654 marked operations in the 188 programs of the corpus that compile, and those of the three kernels here, was replaced by a checked one that stops the program: none stopped |
| **S10** (built) | What kept `filter_chain` over `Grid` behind its flat form: a branch in each cell of `Grid.tabulate`, and the limit of the positions that `tabulate` passes (`spec/stdlib.md` Rules S4.16.e, S4.16.f) | Done: `ChecksSuite` pins that `i * 2 + 1` has no check for a position `i` and `i * 2 + 4` has one, and that a program's own `tabulate` gives no limit; the 670 marked operations of the corpus were run with checks again: none stopped |
| **S11** (built) | What the profile of `beer_lambert` left: the test of a little-endian read proved in range (`spec/stdlib.md` Rule S4.16.e), the copy `readAll` made of its input, and the zeroing of a new array | Done: `ArraySuite` counts the tested and untested reads of `modes/bytes_in_range`, whose near misses abort, and reads inputs of 0 to 20000 bytes about the sizes where the cell grows; the corpus gives the same output with new arrays filled with 0xAA and with every untested read tested again |
| **S12** (built) | Image output (owner, 2026-12-23): `Console.writeByte(byte: u8) -> ()`, and `Float.truncateToU8`, since nothing made a `u8` from a computed value | Done: `ArraySuite` writes back all 256 byte values, in order with `printLine`, with no leak; a first form, `writeBytes(bytes: Bytes)`, was dropped: its bounded parameter made valid programs `E085`, and the runtime read a program's own byte type as the packed array; `modes/numeric_convert` has the edges of `u8`; `phantom_fbp` and `filter_chain` write a PGM image when the second line of input is `pgm` (`ImagingSuite`), and run the same instructions and cycles as before without it |
| **S13** (built) | The conversions between `u64` and the floats, most of the distance of the reconstructions to C (`spec/effects.md` Rule E3.6.e.10, `spec/stdlib.md` Rule S4.9.j) | Done: `modes/numeric_convert` rounds 21 integers about 2^24, 2^53, 2^63 and 2^64 to both float types and back, with the values a C compiler gives, and runs on WebAssembly and the GPU too; `ChecksSuite` pins which conversions of `modes/sign_bit` are signed and which keep the test; with a trap at each conversion proved below 2^63, the test programs and `sirt`, `phantom_cone`, `lodopab_fbp` and `walnut_fdk` at full size ran with none reached |

S5a removes the test and not the effect: on an unknown type the effect could go only by an established `validIndex`, which is open for every satisfaction. Six reads of the benchmarks lose their test: five in `filter_chain` (two in `greatest`, one each in `checksum`, `histogram` and `equalised`) and one in `phantom_fbp` (`rmse`). They are not the hot ones, so the gain is small: 0.4% of `filter_chain`'s instructions, out of the 28% that all its tests take.

S5b is the hot reads, `img.at(row + near(x, dx, n))` in `weighed` and `sobel`. Their proof needs three things, all built:

1. `img.size() == n * n`, known only to the caller: the table of a `fn` has entries for reads and the size of its result (Rule E3.6.e.5, `typer/ReadTables.scala`), a call proves them or passes them on, and the backend builds a version of the callee without the tests for the calls that prove them (Rule S4.16.g, `backend/ReadVersions.scala`), at most two for each callee.
2. The result of `near`, a function whose body is an `if`, as a fact at its call (Rule E3.6.e.4). `modes/array_branches` reads through such an index, and `EffectTableSuite` has the arithmetic goals.
3. `a < n && b < n implies a * n + b < n * n`, and `i < n * n implies i / n < n`: lemmas for the products a goal names, and the quotient and remainder of a division by a variable (Rule E3.6.d, item 2). `modes/array_products` reads at such positions; `ProductsSuite` evaluates the lemmas on random integers.

Measured on a loaded machine (2026-12-22), user instructions before and after: `filter_chain` at 1024, 793.4 and 591.1 million (-25%; C 324.0); at 256, 49.9 and 37.2 (-25%); `phantom_fbp` at 256, 3529.6 and 3176.6 (-10%; C 2541.7). That `phantom_fbp` is its flat form, before S6. Outputs are the same to the last digit. Cycles follow for `filter_chain` at 1024 (median of three, 123 and 85 million; C 64); for `phantom_fbp` the change is within the noise of the machine. An uncached compile of `filter_chain` runs 42% more instructions (mean of four) and takes 34% more time; one with its `props.lock` runs about as many as before.

These reads keep their test: `histogram`'s `h.at(b)` and `equalised`'s `cdf.at(level(…))`, whose index comes from a float; `cumulative`'s two, on the accumulator of a fold; `bilinear`'s four and `backProjected`'s two, whose coordinates are truncated floats. S8 reaches the last six by a fact about `truncateToU64` under a float comparison; an invariant of a fold's accumulator (its size is kept by `set`) would reach `cumulative`'s.

The owner chose both ways (2026-12-22): the stronger prover, and the capability for two-dimensional positions of §4.5. Measured with both (least user cycles, in millions): `filter_chain`, which stays flat, 111.5 before S5b and 84.9 after (C 60.0), and 242.6 written over `Grid`; `phantom_fbp` over `Grid` 906 (C 854), with the same instructions before and after S5b.

**The tests of `Raster.at`** (built, 2026-12-22). It tested `x` and `y`, and the array under it tested `y * width + x` again.

- **The array's test** goes by the invariant `Raster.full`, which states `cells.size() == width * height` by a quotient and a remainder, so that no product of it overflows. The prover reads `size()` of an array field in an invariant, a quotient by a variable in a premise, and the wrapping operations of `at` where they are in range. The constructor is now checked: a program that calls `Raster.Raster` with too few cells gets `E111`.
- **The coordinates' tests** go as those of an array do (Rules S4.16.e, S4.16.g): entries for each side, the width and height of a result, and a version of `at` without its `if` (`backend/ReadVersions.scala`).
- **The check for a pending abort** after a call goes where the callee is proved unable to abort, by the analysis that already decided the markers of holes (`backend/Aborts.scala`, `total`). This holds for every program, not only for arrays.

Least user cycles and instructions of five runs, in millions, on a loaded machine; outputs are the same to the last digit:

| Program | C | Before | After |
|---|---:|---:|---:|
| `filter_chain`, flat (as in `bench/imaging`) | 60 / 324 | 86 / 591 | 88 / 581 |
| `filter_chain` over `Grid` | 60 / 324 | 244 / 1727 | 130 / 893 |
| `phantom_fbp` over `Grid` (as in `bench/imaging`) | 853 / 2542 | 921 / 3529 | 924 / 3114 |

`filter_chain` over `Grid` has no tested `Grid.at` left; the three tested reads in it are of flat arrays, whose index comes from a float or an accumulator. It still takes 1.5 times the cycles of the flat form, so the benchmark stays flat. What is left is not a bounds test: `near` clamps against `img.width` and `img.height`, read from the raster at each step, and `n - 1` keeps its check for `n == 0`. Two changes to the emitted code were tried by hand and give little: `weighed` always inlined, nothing; the loads of the sides marked as invariant, 3%.

**Checks the prover makes redundant** (S7, built 2026-12-22). A profile of `filter_chain` put two thirds of the gap to C in the 5×5 neighbourhood, where the index arithmetic kept its overflow checks. Four changes, in this order, since a loop unrolled with its checks in it runs slower than before:

1. **Arithmetic** is asked again with the premises of a read (Rule E3.6.e.6): in `typer/Ranges.scala` (`unneeded`) for the body, and as entries beside those of reads for a call (`typer/ReadTables.scala`, `backend/ReadVersions.scala`).
2. **`near`** is proved at its calls that way. It needs `n * n` in range to bound `x + d`, a new lemma for squares (`prover/Products.scala`).
3. **Loops** (`backend/LoopHints.scala`). A fold whose every call starts it at two constants at most 8 apart is marked for full unrolling, and the array that the loop of `tabulate` fills is `noalias`, since nothing else holds it yet.
4. **An index already read** (`backend/Retests.scala`, Rule S4.16.h): the histogram's `h.set(b, c + 1)` after `h.at(b)`. The read keeps its test, because `b` comes from a float. (Since 2026-12-24 a `set` has no test at all, and that read is what proves its index.)

`filter_chain` at 1024 goes from 1.45 to 1.15 times the cycles of C (88.7 to 70.1 million; instructions 576.4 to 400.2 million); the first two changes alone gave 4% of its cycles. The other programs stay level (`docs/baselines/imaging-2026-12-22-s7.md`). Compiling the corpus with no `props.lock` takes no more time than before.

Found on the way and fixed: `Grid.tabulate` in a program that declares its own type satisfying `Updating` could build that type as the raster's cells, and a read of it crashed (`spec/type_system.md` §8.5, item 1; `modes/grid_own_updating`).

**Coordinates that are truncated floats** (S8, built 2026-12-22). Both reconstruction kernels compute a detector or pixel position as a float, compare it with `0.0` and with `(n - 1).toF64()`, truncate it and read at `d` and `d + 1`. Two changes, both Rule E3.6.e.7 (`typer/FloatBound.scala`):

1. **The truncation's check** goes where the comparisons bound the float (`typer/Ranges.scala`, `truncation`). This needs no prover: the ranges of the types decide it.
2. **The integer** is known to be below `n - 1` (`typer/RangeGoal.scala`, `truncated`), so `d + 1` has no overflow check, and the four reads of `bilinear` and those of `backProjected` have no test. The profile assumed that this needs `n - 1 <= 2^53`, where a conversion is exact. It does not: rounding keeps order, so `u < (n - 1).toF64()` gives `u < n - 1` for every `n`.

Least user cycles of 15 runs against C, in millions: `phantom_fbp` 847 (C 849; 913 before), `lodopab_fbp` 2303 (C 2219; 2381 before). Outputs are the same to the last digit. The compiled `bilinear` and the inner loop of `backProjected` have no check and no test left. Over the 188 programs of the corpus that compile, no diagnostic changed. The full baseline is `docs/baselines/imaging-2026-12-22-s8.md`.

What `lodopab_fbp` still takes over C was not profiled again: its hand-edited code with every check out ran 2288.

**What LLVM is told** (S9, built 2026-12-22). A second profile of `filter_chain` found the blur at 34.3 million cycles against 27.7 in C, with no check left in its inner loops. The rest was index arithmetic that LLVM did not simplify, because the emitted code hid what was already known. Two changes, for every program:

1. **The address of an element** is counted in elements and not in bytes (`fx_array_get_<w>`, `fx_array_put_<w>` in `fixed_rt.c`), so LLVM splits `row + column` as it does in C. The device runtime already did this.
2. **A proved operation** is marked as one that cannot overflow (Rule E3.6.e.8; `PrimOp.Exact`, made in `backend/Arith.scala` where a proof removed the check, and for the counter of `tabulate`). An operation without the mark is the safe default.

User cycles in millions, each change alone by hand-edited code, then both as built; outputs are the same to the last digit:

| Program | C | Before | Address | Marks | Both |
|---|---:|---:|---:|---:|---:|
| `filter_chain` | 61.1 | 70.2 | 67.7 | 63.3 | 60.8 |
| `phantom_fbp` | 853.7 | 857.0 | 834.4 | 847.0 | 840.0 |
| `lodopab_fbp` | 2220.6 | 2302.8 | 2272.1 | 2303.3 | 2276.2 |

The checks left in `filter_chain` (the histogram's test and count, the truncations, the zero divisor) take 3.7 of its 60 million cycles together. They need facts of a fold's accumulator, so they stay. (Since 2026-12-30 no bounds test is left: the program states the size of the counts, and `level` holds its result below 256; `docs/plans/proved-reads.md`.)

**The same program over `Grid`** (S10, built 2026-12-22). `filter_chain` written with `Grid.tabulate` and `img.at(x, y)` took 76.8 million cycles, 1.28 times C, against 58.7 for the flat form of `bench/imaging`. Two checks in the pixel loop explain it. Either one makes LLVM load the 25 weights of the blur again for each pixel, so the two changes gain more together:

1. **`Grid.tabulate`** tested `width == 0` in each cell, to divide by `width` safely. It now tests once, before the loop.
2. **Positions are below 2^63**, because the array is allocated before the first call of `f` and the runtime refuses a longer one. With this premise (`positions` in `typer/RangeGoal.scala`) `x + d` in `near` has no overflow check.

| `filter_chain` over `Grid` | Cycles (M) | ×C |
|---|---:|---:|
| Before | 76.8 | 1.28 |
| 1 only | 72.2 | 1.21 |
| 2 only | 71.8 | 1.20 |
| Both, as built | 61.4 | 1.01 |

The least of 12 to 20 runs at `n` = 1024; C took 59.8 to 60.5. Output is the same to the last digit. The rows for one change are of hand-edited code or a changed prelude. Tried without gain (2% or less): the sides of the grid loaded once, the row product moved out of the inner loop, a mark on the arithmetic of `Raster.at`, and the premises of a version given to LLVM. The five overflow checks of the gradient stay (at most 1 million cycles): `x * 3` fits for no reason that holds for every width.

**Binary input** (S11, built 2026-12-22). `beer_lambert` took 84.6 million cycles against 77.0 in C, and most of both is the logarithm. Three changes close the difference, measured on hand-edited code and then as built:

1. **`u16Le` and `f32Le`** always tested their position, and the loop tested for an abort after them: 9 of the 76 instructions of a count. The prover is now asked whether the value's last byte is in range, as for `at` (`typer/Ranges.scala`, `read`).
2. **`readAll`** filled a buffer and copied it into a cell. It reads into the cell now, which grows by `realloc`.
3. **A new array** is not zeroed, on the host and on the device: `tabulate` writes each element before anything reads it, and an array whose `tabulate` aborts is freed unread.

| `beer_lambert` | Cycles (M) | ×C | Instructions (M) |
|---|---:|---:|---:|
| Before | 84.6 | 1.10 | 320.6 |
| 1 | 80.7 | 1.05 | 278.7 |
| 1 and 2 | 78.8 | 1.02 | 280.4 |
| 1 and 3 | 79.9 | 1.04 | 277.7 |
| All, as built | 77.2 | 1.00 | 277.4 |

The least of 12 runs; C ran 281.5 million instructions. The page faults fall from 10413 to 8364 (C 8357).

## 6. Benchmarks and validation (S4)

Both sides are built as the runtime baselines are (`clang -O2`). Both go through LLVM's auto-vectoriser, so neither side gets SIMD the other lacks. Targets, recorded and not enforced: wall ≤ 2× C at the largest size, peak RSS ≤ 1.25× C.

| Program | Input | Kernel | Validates by |
|---|---|---|---|
| `phantom_fbp` | size `n` (256) on stdin | Shepp–Logan phantom built in Fixed; Radon transform by line sampling; Ram-Lak ramp filter as a spatial convolution (no FFT, both sides); back-projection with linear interpolation | the RMSE against the phantom equal to the C twin's within 1e-9 relative, 0.0447 at `n` = 256; below 0.1 at `n` = 64 (`ImagingSuite`) |
| `filter_chain` | size `n` (1024) | synthetic gradient image; Gaussian 5×5, Sobel magnitude, histogram equalisation | checksum equal to the C twin's within 1e-9 relative |
| `filter_grid` | size `n` (1024) | `filter_chain` written over the prelude's `Grid` (added after S10): what `Grid` costs over a flat array | checksum as `filter_chain`'s; its C twin is `filter_chain.c` |
| `median_filter` | size `n` (512) on stdin | a smooth image with impulse noise in a tenth of its pixels; the median of each 5×5 neighbourhood, by a partial exchange sort in an array of its own (added 2026-12-24) | the sum of the differences from the clean image equal to the C twin's |
| `sirt` | size `n` (128) on stdin | the phantom and Radon transform of `phantom_fbp`; ten rounds of SIRT, each with a forward projection and a back-projection (added 2026-12-24) | the RMSE against the phantom equal to the C twin's within 1e-9 relative, 0.1407 at `n` = 128 |
| `registration` | size `n` (256) on stdin | the phantom, and a second image of it turned, shifted and with other values for each tissue; rigid registration by mutual information: a pattern search at half the size, then at the full one, whose cost is a closure and whose six costs of a round run in one `par` (added 2026-12-26) | the target registration error, the most a corner is off, in pixels: equal to the C twin's within 1e-9 relative, 0.381 at `n` = 256; below 1 at `n` = 64 (`ImagingSuite`) |
| `mri_sense` | size `n` (256), a power of two, on stdin | the phantom seen by eight coils and its Fourier transform at a quarter of the grid's points; CG-SENSE, ten rounds of conjugate gradients with a two-dimensional radix-2 FFT and its inverse for each coil in each; the coils are a tree whose halves run in a `par` (added 2026-12-27) | the RMSE of the magnitude against the phantom equal to the C twin's within 1e-9 relative, 0.00211 at `n` = 256; below 0.003 at `n` = 32 (`ImagingSuite`) |
| `octree_cast` | size `n` (128), a power of two, on stdin | the three-dimensional phantom of `phantom_cone` on `n`³ voxels; an octree of its uniform parts, built from the leaves up by an `unfold`; the image of `2n` × `2n` rays that go from leaf to leaf, with a sample every half voxel and a closure for the colour of a value (added 2026-12-29; "A volume cast through an octree" below) | the mean of the image equal to the C twin's within 1e-9 relative; with `check` on a second line, the number of pixels that differ in any bit from the caster that visits every sample: 0 at `n` = 1 to 128 (`ImagingSuite` up to 32) |
| `beer_lambert` | `n` `u16` counts, raw on stdin (4,194,304, written by the seeded `c/beer_lambert.gen.c`) | `-log(I / I0)` per pixel, through `readAll` and `U16s` | sum equal to the C twin's within 1e-9 relative |
| `components` | size `n` (2048) | a synthetic mask; 4-connected components by union-find in one array of parents; their areas (added after S12) | the sum of the squared areas equal to the C twin's |
| `lodopab_fbp` | one measured sinogram and its ground truth, raw `f32` on stdin (below) | the reconstruction half of `phantom_fbp` at 1000 angles × 513 detectors, to 362 × 362 | PSNR equal to the C twin's within 1e-9 relative |
| `phantom_cone` | size `n` (64) on stdin | a three-dimensional Shepp–Logan phantom; its cone-beam projections from `n` places on a circle, on a flat detector of `n` × `n`, by ray sampling with trilinear interpolation; FDK reconstruction (cosine weights, Ram-Lak in space along the rows, distance-weighted back-projection with bilinear interpolation) | the RMSE against the phantom equal to the C twin's within 1e-9 relative, 0.0846 at `n` = 64; below 0.12 at `n` = 24 (`ImagingSuite`) |
| `walnut_fdk` | one measured cone-beam scan and its reference volume, raw `f32` on stdin (below) | the reconstruction half of `phantom_cone` at 120 places × 243 × 192 detector cells, to 100³, with a measured geometry | PSNR equal to the C twin's within 1e-9 relative |

**Real data** (built, 2026-12-22). `lodopab_fbp` reconstructs one measured slice of LoDoPaB-CT (Zenodo DOI 10.5281/zenodo.3384092, CC-BY-4.0): 1000 angles × 513 detectors to 362 × 362 pixels, by the filter and interpolation of `phantom_fbp`, and prints the PSNR against the slice's ground truth.

- **One input, no `FileSystem`.** The ground truth follows the sinogram on standard input, so the program computes the PSNR itself. `FileSystem` reads stay a non-goal (§2).
- **Input.** `lodopab_fbp.input`, 2,576,176 bytes: row 1 of `observation_test_000.hdf5` (513,000 values), then row 1 of `ground_truth_test_000.hdf5` (131,044 values), both as little-endian `f32`. SHA-256 `f755f4504c5f43c4f2be1ea2be8ea9ec286d265c3ddd99d400974e0f122f3166`. A script outside the repository fetches and converts it to `/var/tmp/fixed-imaging/` (`DATA` names another directory); no data is committed. Without the file the runner says so and leaves the program out.
- **Geometry.** The image is a square of 26 cm, the detector as long as its diagonal, and angle `k` is `(k + 0.5) π / 1000`. The first axis of the ground truth goes with the cosine.
- **Result.** 28.644 dB in Fixed, in C and in a separate NumPy reconstruction used to find the geometry. The value depends on the slice: with the same method row 0 gives 15.98 dB and row 64 gives 23.13 dB. The filter has no window against noise, so the number checks the kernel and does not rate the method.
- **Without the data**, `ImagingSuite` runs the program on the exact sinogram of a disc in the same shape: above 25 dB, equal to C, no array copied.

**Cone beam** (built, 2026-12-23). `phantom_cone` and `walnut_fdk` work on volumes, both in `f64`. Each declares `data Volume`, three sides and one flat packed array, and reads it by `voxel(v, x, y, z)`.

`walnut_fdk` reconstructs one walnut of the collection of Der Sarkissian et al. (scans 33 to 37: Zenodo DOI 10.5281/zenodo.2687897, CC-BY-4.0) and prints the PSNR against the collection's own iterative reconstruction, which uses all three source circles.

- **Data.** Each of the 42 walnuts is one zip of about 6 GB: three circles of 1201 projections (972 × 768 cells of 0.15 mm after 2 × 2 binning, `u16` TIFF), dark and flat fields, a text file of geometry and the reconstructions (501³ voxels of 0.1 mm, `f32` TIFF). A line of the geometry is twelve numbers in millimetres: the source, the centre of the detector, and the steps along its rows and its columns.
- **Input.** `walnut_fdk.input`, 26,400,640 bytes of little-endian `f32`, from walnut 34: every tenth place of the middle circle (120), its geometry, then the line integrals, binned 4 × 4 to 243 × 192, then the reference, averaged to 100³ cells of 0.4 mm. SHA-256 `0467e66529fcec20079e5a3c2556fd9007695c6861b03edef5218013d1e90764`. A script outside the repository makes it; as for `lodopab_fbp`, no data is committed and the runner leaves the program out without the file.
- **Result.** 24.305 dB in Fixed, in C and in a separate NumPy reconstruction. A turned or mirrored volume gives about 12 dB.
- **Without the data**, `ImagingSuite` runs the program on the exact projections of a ball in the same shape: above 20 dB, equal to C.

Least user cycles and instructions, in millions, of 12 interleaved runs (`phantom_cone`) and 10 (`walnut_fdk`). The last column is the emitted code edited by hand, with no bounds test, no overflow check and no test for an abort:

| Program | C | Fixed | ×C | Fixed without checks |
|---|---:|---:|---:|---:|
| `phantom_cone` | 1574 / 4076 | 1622 / 7541 | 1.03 / 1.85 | 1479 / 4578 |
| `walnut_fdk` | 6197 / 22103 | 9024 / 51201 | 1.46 / 2.32 | 6211 / 24736 |

The checks are the whole difference. They are those of `voxel`: `(z * height + y) * width + x` keeps four overflow checks and a bounds test at most calls. `Raster` loses them by its invariant, but the prover does not show the same invariant for three sides where a `Volume` is built, and assuming it does not remove the checks. `walnut_fdk` pays more because its inner loop also reads twelve matrix entries through `voxel`.

**What a call knows of a volume** (2026-12-23). With three sides, the count of the rows as a field, and two invariants (`rows / height == depth`, `cells.size() / width == rows`), and `let row = z * v.height + y` in `voxel`, a call that knows its three coordinates in range runs `voxel` with no overflow check and no bounds test. It kept the test before: the call equated only the fields named `width` and `height`, by the rule for a grid's sides, and not `depth`, `rows` and `cells.size()`. By the same rule it took a signed field named `width` for a size, so an operation on it lost a check that it needed; each field now has its own type (`spec/effects.md` Rule E3.6.e.5, `RangeGoal.sized`). A constant coordinate, `voxel(p, x, y, 2)`, proves as much as a variable: before, `z == 2` made `z * height + y` a sum without products, which took the place of `row`, so that neither `z * height` nor `row * width` was a product with premises (`Products.linear`; Rule E3.6.d, item 2). `modes/field_callers` has the calls that prove the read and those that must keep the test. The table above is of the programs before they stated these invariants.

**The facts in the types** (2026-12-23, `docs/decisions/P9-algebraic-props.md`, stage 3). `walnut_fdk` now says in its signatures what each function expects of a volume and of a position, and has three props at the top level and the invariant of its three sides. No check is left in the loops of the reconstruction: 5861 / 24734 against 6072 / 22103 of C, 0.97 / 1.12 (least of 10 interleaved runs; 8506 / 51201 before, in the same runs). `psnr` keeps a bounds test for each voxel.

`phantom_cone` says the same since 2026-12-24, with the same three props and invariant: 1459 / 4609 against 1538 / 6228 before (least of 9 interleaved runs), which is the code without checks of the table above. Its loops keep no check; `rmse` keeps one bounds test for each voxel. The cosines and sines of the places are two fields of one type, `Orbit is around(v)`. As two parameters `cs: L is Line + places(q), sn: L` they compiled too, but `backProjected` kept the bounds tests of both reads.

**What the loops of `phantom_cone` compute twice** (2026-12-24, `n` = 64, least of 5 interleaved runs, million user cycles). With the checks gone the profile has 64% of the cycles in the projection and 31% in the back-projection, all of it arithmetic. Two values were computed at each step though they do not change with it, in Fixed and in C: the depth of a sample along the ray, a division, and in the back-projection the growth of a ray and its detector column, a division and seven products, which do not depend on the height of the voxel. Each is now read from a table, in both versions, with the same result to the last bit:

| Variant | C | Fixed |
|---|---:|---:|
| before | 1593 | 1482 |
| the depths in a table | 1254 | 1205 |
| and the growth and the column, for each place and column of voxels | 979 | 983 |

The two tables of the back-projection hold `n`³ values each, 4 MB in all, so the peak memory goes from 8 to 12 MB. An interpolation written `a + (b - a) * f`, with one product and not two, gained nothing. Of the samples along the rays 82% lie inside the volume, so a clipped range of them has little to gain.

**A `u64` to a float and back** (S13, built 2026-12-26). `sirt` spent a third of its cycles on conversions: x86-64 converts a signed integer in one instruction and a `u64` in about five. Two changes, the second on top of the first:

- **A test of the sign** (`fx_u64_to_f64` and its three companions in the runtime, inlined). Below 2^63 the signed conversion is taken. WebAssembly, ARM and x86-64 with AVX-512 (`--cpu`) have an instruction for `u64`, so there is no test.
- **A proof** (`typer/SignBit.scala`), with the premises of a read. The one fact that was missing is that the count and the sides of a `tabulate` are below 2^63 while its lambda runs. In `lodopab_fbp`, `phantom_fbp`, `sirt` and `walnut_fdk` it covers every conversion of the inner loops. What is left there is a side read before the loop and `size()` after it.

`phantom_cone` builds its volumes with a function of its own, whose lambda takes `x: u64 is below(width)`, and 24 conversions keep the test. With `n <= 9223372036854775807` added to `below`, which the prover shows at the call, 7 are left, and the cycles stay the same within the noise; the program was not changed. A goal that no premise bounds is not given to the prover: without that, `phantom_cone` had 328 more records in `props.lock` and took 4.4 s more to compile, for the same proofs.

**Median and SIRT** (built, 2026-12-24). Both kernels use code the others do not: a small array for each pixel that is written in place, and images that live from one round to the next. Neither needed a change of the compiler. Least user cycles and instructions, in millions, of 11 runs:

| Program | C | Fixed | ×C |
|---|---:|---:|---:|
| `median_filter` | 325 / 593 | 339 / 721 | 1.04 / 1.22 |
| `sirt` | 1193 / 3363 | 1141 / 3403 | 0.96 / 1.01 |

`median_filter` allocates its 25 values on the heap for each pixel, where C has them on the stack. What the programs could not say, or only in one way:

- **Integers of two widths.** No member takes a `u64` to a `u16` or back, so an image of `u16` cannot be computed from its coordinates or summed in a `u64`. The kernel holds `f32`. The one way today is through a float (`x.toF64().truncateToU8()`).
- **A size across a call.** `median` builds its window itself: as a parameter of a bounded type the window had no known size, and `set` was refused (`E107`).

2DeteCT and TomoBank are not used yet.

**What `components` costs** (2026-12-23, `n` = 2048, on a loaded machine; the least of 8 runs, million user cycles, the changes made by hand in the emitted code). C takes 99 to 103.

| Variant | Cycles (M) | Instructions (M) |
|---|---:|---:|
| As built | 165 | 609 |
| No range test and no abort test in the three loops that hold the array | 143 | 505 |
| No test that the array is held alone before a write | 145 | 444 |
| Neither | 117 | 354 |
| Neither, and `joined` inlined | 112 | 354 |

The two causes: the prover knows nothing of an array that is a fold's accumulator, though `set` keeps its size; and every `set` asks whether the array is held alone, though a loop that owns it once owns it throughout. The second is built since 2026-12-28 (`flat-values.md`, step 4).

**Which part of that can be had** (2026-12-23, commit `3ea9755c`; the least of 12 interleaved runs, million user cycles; C takes 111). The table above removes every range test, but most positions here are read from memory (`parent.at(p)`, `a.at(labels.at(i))`). The size of the array proves nothing about them.

| Variant | Cycles (M) | ×C | Instructions (M) |
|---|---:|---:|---:|
| As built | 168 to 171 | 1.52 | 619 |
| A. `fx_array_own` split: the count test is inlined, the copy is a cold call | 143 to 145 | 1.30 | 487 |
| A, and the range tests go that a size fact proves (position `i` of the loop) | 147 | 1.33 | 470 |
| B. A, and a failed range test branches to the abort exit itself, no flag is read | 140 | 1.26 | 468 |
| C. A, and `joined` inlined | 129 | 1.17 | 463 |
| A, B and C | 127 | 1.15 | 453 |
| A, and no range test and no abort test at all | 122 | 1.10 | 393 |
| No held-alone test, no range test and no abort test | 118 to 120 | 1.07 | 347 to 361 |

The cost of the held-alone test was the call, not the test: LLVM did not inline `fx_array_own`, because the copy is in the same function. Without the call, moving the test out of the loop gains 2 to 6 million cycles more, and a size fact for the accumulator gains nothing that can be measured. The last 10% needs a fact about the elements of an array (each parent is below the size), which no prop can state today. A also takes `filter_chain` from 59.9 to 57.8 million cycles and `filter_grid` from 62.3 to 60.2, with the same results. A is built (`array_copy` in `fixed_rt.c`); B and C are built as rules for any code (below).

**`at` from the prelude's body** (built, 2026-12-23). `at` has a body in the prelude (`get`, then `fold`), but on an `Array` the compiler called a runtime function, `fx_array_at_<w>`, in its place. Those functions are gone: a read not proved in range is the prelude's body.

- **In the place of the call** (`Satisfied.bodyInPlace`). As a function of its own the body was slow: `components` took 226 million cycles against 157, and `phantom_cone` 3204 against 1889, since each read built an `Optional` and the caller then read the abort flag. In place, the abort also names the call's position with no parameter for it.
- **`fold` as a `match`** (`Methods.foldInPlace`). In a prelude body, a `fold` whose functions are written in the call builds no function. A program's own `xs.get(i).fold(…)` still does; it could go the same way.
- **The `Optional` taken apart** (`ScalarReplace.met`, `spec/memory_management.md` Rule MM3.4).
- **The abort leaves the function** (`Aborts`, Rule MM14.2 there), which is B above for any code.
- **An index already read** (`Retests`, `spec/stdlib.md` Rule S4.16.h) is found by the comparison with the size.

Against the runtime's functions, the least of 7 interleaved runs, million user cycles: `components` 145 to 141 (instructions 487 to 467 million), `phantom_cone` 1629 to 1618, `filter_chain`, `filter_grid` and `phantom_fbp` the same within 1%. `set` still tested in the runtime (`fx_array_set_<w>`) then.

**`set` without a test** (built, 2026-12-24; owner's decision). `set` is there only with a refined index: `fn set(index: I is within(self), value: A) -> Self`, with no `OutOfBounds`, no `Optional` and no second member that tests. The seven functions `fx_array_set_*` are gone from the runtime and the device runtime. A trial that wrote `set` in the prelude over a member `put -> is Optional of Self` ran the same instructions as before and was dropped for this. What it took in the typer (`spec/effects.md` Rule E3.6.e): refinements on the parameters of a capability's method, `self` as their argument, the size of a value of a bound in a refinement, and a read that ran as a premise.

`filter_chain` and `filter_grid` needed no change. In `components`, `root` and `joined` take and return positions of the labels (`u64 is within(parent)`), so the walk to the root reads with no test; the two steps of the scan tested their pixel then, since nothing stated the size of a fold's accumulator. Its instructions go from 450.1 to 430.1 million; those of the other two are the same.

**The size of what is built, written and passed on** (built, 2026-12-24; owner's request, before the merge of the refined `set`). Three limits of the refined `set` are gone:

- **A fold's accumulator** keeps its size where each step keeps it (`spec/effects.md` Rule E3.6.e.9; `typer/Folds.scala`). The two tests of the scan of `components` are gone; they skipped a write without a word where they were false. Its instructions go from 430.0 to 406.1 million, with the same cycles on a loaded machine; those of `filter_chain` go from 333.7 to 331.6 and of `filter_grid` from 341.0 to 340.0.
- **A type around an array** passes the index of its `set` on without a test (`spec/stdlib.md` Rules S4.16.c, S4.16.i; `typer/OwnSizes.scala`). `Updating` states what a size is, in three laws; a satisfaction proves them from its bodies, or assumes them.
- **`Grid.set`** has refined coordinates and no `OutOfBounds`, as `Updating.set` has.

What is left: an array in a tuple that a fold passes on, and the `set` of a program's own `Grid` type, whose `at` is always its own, need their tests.

**Rows and columns** (built, 2026-12-28; `backend/Rows.scala`). `Grid.tabulate` builds a flat array, so its step takes the position `i` apart into `i % w` and `i / w`: two divisions for each element, and code in which LLVM does not see that the line stays the same along a row. The loop that fills an array now counts both, wherever its step divides the position by a value that the loop passes on unchanged: in `Grid.tabulate`, in a program's own `Volume` of three sides, and in an `Updating.tabulate(n * n, …)` that names `i % n` and `i / n` itself. It is emitted as a loop over the rows with one over the columns inside, so that what depends on the line alone is computed once for a row. Lanes call the loop for a run of positions, as before; each divides once, for the position it starts at. A width of 0 is still an error where a step divides, and only there. No rule of the specification changes.

A first version, one loop with a column that wraps, was tried by hand on the emitted code: it saves the divisions but keeps the work of a row in each element, and gave 0 % on `lodopab_fbp` where the two loops give 9 %. Before and after, one thread, the least of two or three interleaved runs on a loaded machine, million user cycles:

| Kernel | Before | After | | Instructions (M) |
|---|---:|---:|---:|---:|
| `mri_sense` | 2153 | 1294 | −40 % | 5970 to 5442 |
| `components` | 228 | 165 | −27 % | 363 to 347 |
| `filter_grid` | 110 | 96 | −13 % | 313 to 304 |
| `filter_chain` | 107 | 96 | −11 % | 303 to 319 |
| `lodopab_fbp` | 2995 | 2735 | −9 % | 7120 to 6987 |
| `walnut_fdk` | 9766 | 9167 | −6 % | 22056 to 22378 |
| `median_filter` | 474 | 451 | −5 % | 621 to 617 |
| `phantom_fbp` | 863 | 826 | −4 % | 1973 to 1955 |
| `sirt` | 1186 | 1133 | −4 % | 2755 to 2727 |
| `phantom_cone` | 1226 | 1186 | −3 % | 3278 to 3299 |
| `registration` | 560 | 556 | −1 % | 1085 to 1083 |

The other 20 programs of `bench` have no such loop, and their code is the same to the byte. Against C: `docs/baselines/imaging-2026-12-28-rows.md`. What it does not do: a width known at compile time, whose division is a multiplication already; a second width in one loop; a division in a function that the step calls in turn.

**Small functions in the place of their calls** (built, 2026-12-23; `LoopHints.inlined`), which is C above for any code. A function of at most 24 `let`s with two or three calls (another limit since 2026-12-30, below), that never reaches itself and that nothing names as a value, is marked `alwaysinline`. LLVM's own limit left `joined` a call in the loop of `components`. The code of a library package and device code carry no mark. Before and after, the least of 9 interleaved runs on a loaded machine, million user cycles:

| Kernel | Before | After | Instructions (M) |
|---|---:|---:|---:|
| `components` | 146 | 143 | 467 to 450 |
| `phantom_cone` | 1643 | 1564 | 7562 to 6228 |

The other kernels run the same number of instructions. The code of `components` grows by 5%, of `phantom_cone` and `walnut_fdk` by 1%, and of the others not at all. The gain on `components` is smaller than the 14 million cycles of the trial by hand, which had no direct abort exit.

What the program could not say: `root` needed `Diverge`, since a recursion on an integer that a guard proves smaller was `T027` (accepted since 2026-12-26, `spec/type_system.md` Rule 7.4.h: `components` has no `Diverge`, and runs the same number of instructions); a mask was an array of `u8`, since `Array of bool` was `B005` (built since 2026-12-26, one byte for each element); and an array of zeros that starts a fold needs a function with a result type, since its literal is `i64` before the fold's step is read (`T010`).

### A volume cast through an octree (`octree_cast`, 2026-12-29)

The kernel for trees: one is built and then read by every ray.

```
data Octree:
    Uniform(value: f64, side: u64)
    Mixed(side: u64)
    Split(half: u64, a: Octree, …, h: Octree)
```

- **The same image.** The octree must change no bit of it. A leaf is `Uniform` if every voxel that its samples read has one value, so also the first voxels behind it. The value between two others is `a + (b - a) * f`, which is `a` where both are equal; `a * (1 - f) + b * f`, as `phantom_cone` has it, may round. Sample `k` is at `origin + k * step` and not a running sum, so both casters take the same samples, and the samples in a leaf are one run. A uniform leaf that shows has its colour computed once and laid over once for each sample.
- **The tree.** `Octree.unfold` over a cube of voxels. Its step builds the eight parts and looks at them: eight uniform ones of one value are one leaf. A leaf of 4³ voxels that is not uniform holds no voxels; the volume stays the only copy.
- **The walk.** For each leaf a ray passes, a lazy `para` goes down from the root. The result, `Same(value, side)` or `Varied(side)`, is a flat value.
- **What differs in C.** A node holds its parts in an array, and a position picks one by its index. Fixed has eight fields and three comparisons, as fields have no index. Node and leaf are cells of `malloc` in both.
- **What it does not show.** The phantom has no noise, so most of it is uniform. A measured scan would need the least and the greatest value of each node, and a transfer function that answers for a range.

Measured (`docs/baselines/imaging-2026-12-29-octree.md`): 984 million cycles, 1.02 times those of C, and 2009 million instructions, 1.28 times. Where the extra instructions come from was not taken apart. On 16 threads it takes 30.7 ms in place of 237.3, 7.7 times as fast. The program makes 71,684 cells and frees them all. In C the build of the tree is 2 % of the cycles, so what it loses there hardly shows in the total.

That was at `5a729fa3`. With the compiler of `ecd0ee43` it takes 1058 million cycles to 973 of C, 1.09 times, at the same instructions: the first cause below is mended, so `cast` has two versions, and `cell` and `behind` have four calls where three are the most that `LoopHints.inlined` puts in place.

Two of those four calls stand in the version of `passed` that nothing calls: 70 of the 260 functions in the program's code never ran. Since 2026-12-30 (owner's decision) the code of a program has only what `main` or a `pub fn` reaches (`Forks.Built.from`), and a function goes in the place of its calls while its copies add at most 48 `let`s, whatever their number. The kernel takes 964 million cycles to 975 of C, 0.99 times, and 1935 million instructions, and the code of the benchmarks is 29 % shorter before LLVM reads it. Over 31 benchmarks the mean of the cycles does not change by more than noise, and the programs grow by 0.1 %. A library has neither: its build does not see all calls, and its functions now carry no mark, as this document said before.

Measured again at `29388a57` (`docs/baselines/imaging-2026-12-30-octree-parallel.md`): 951 million cycles, 0.98 times those of C, and 1935 million instructions, 1.24 times. It makes 34,232 cells and no `dup`. On 16 threads it takes 22.5 ms in place of 230.9, 10.3 times as fast, since the tree is built in parallel too.

No read of `voxel` or `trilinear` can fail, and since 2026-12-31 their types say so (`docs/plans/proved-reads.md`): of the casters, only the build of the tree and the final sum still name `OutOfBounds`.

What it found in the compiler, none of it worked around in the program:

1. **An `unfold` whose step looks at what it built makes a closure for each part, and gets no lanes.** Mended the same day (`kryptt/unfold-lanes`). The build of the tree at `n` = 128 made 71,684 cells, of which 37,449 were closures, one for each cube it visits, and ran on one thread. The report said "one call for each level" and nothing of lanes. The causes, each behind the other:
   - The step takes a record of several words. `FlatValues` took the words of a parameter apart before a closure's code loaded its captures, and `Steps` knows such code only by loads that come first. So a known closure with captures and such a parameter was not specialised, in any program. Mended with Rule 7.4.m on 2026-12-29; the closures of `build` stayed.
   - The size limit for optional copies (32 operations) held for the step of the prelude's `$unfolded`, though Rule 7.4.b.2 promises the copy. For `para` this was mended on 2026-12-28.
   - Since the same change of 2026-12-29 a function with a `with E` callback that calls itself called its shared version, and no longer the clone for its types: `recursionFrame` took the row `E` with room for more effects for a type that grows with each call.
   - The step then called itself through two functions that only call on, and `Forks` looks for direct calls. `Forwarders` makes such a call a direct one, where it leads back to its caller.

   Now the kernel makes 34,232 cells, none of them a closure, and no `dup`. The build of a tree of a cube of 512 alone takes 54 million cycles in place of 104, on one thread. The cycles of the whole kernel do not change on one thread, as the build is 2 % of them.
2. **A seed that is a record is seen to run out only where a `match` takes it apart.** Mended on 2026-12-30. With `at.side` in place of `match at: Cube.Cube(x, y, z, side)` the same `unfold` performed `Diverge`, though Rule 7.4.i, case 1, admits a counter in a single-variant wrapper. The check followed names and patterns to a part of the seed; now it follows the read of a field too (since 2026-12-31 in `typer/Origins.scala`, for recursive functions as well).

## 7. Decisions for the owner

- **D1 Form of `RandomAccess`.** Decided by the owner (2026-12-19): `RandomAccess` is a tag and a law over indexed lookup, that `get` takes constant time. Recommended within it: `RandomAccess of (A, I) extends DenseIndexed of (A, I)` (§4.1), with selection binding by satisfaction arguments. Alternative: over bare `Indexed of (I, A)`, which has no size for a kernel's loop.
- **D2 `set` and `tabulate` in `Updating`, apart from `Indexed`.** Recommended, so that read-only code asks for less. Alternative: one capability until a second candidate exists.
- **D3 Conversion names.** Recommended: `toF64`, `toF32`, `truncateToI64`, `truncateToU64`. Alternative: one conversion capability, more general, with no second user yet.
- **D4 `f64` transcendental functions on `amdgcn`.** Recommended: `B005` until the device library is linked.
- **D5 `Bytes`.** Decided by the owner (2026-12-20): a capability or a type alias in the prelude, not a built-in type. Chosen: the alias of §4.4 with `LittleEndian` for the readers, since a capability only the byte array satisfies cannot be declared.
- **D7 Writing `Bytes`.** Decided by the owner (2026-12-21): an alias of several capabilities written bare is its anonymous bound (`b: Bytes` is `b: is Bytes`), and `Bytes.cons(…)` is the static member of the alias's capability at its bound (`spec/type_system.md` Rule 5.8.a), so the existing spellings keep working. The owner also ruled that a choice point must take the requirements of its uses in the function: `let c = Updating.tabulate(…)` passed where `RandomAccess` is wanted must not select a type without it (§6.5.1). Alternatives: only `Alias.m(…)`, with `is Bytes` in signatures; or no new syntax, building bytes through helpers that return `is Bytes`.
- **D6 `at` on `DenseIndexed`.** Agreed by the owner (2026-12-20): a member with a body over `get`, the only way to read a position that neither hides a wrong index nor needs a handler-less `unreachable`. Alternative: on `RandomAccess`, which would then carry an operation, or no `at`, kernels writing `get(i).fold((v) -> v, () -> unreachable)` as `modes/dense_indexed` does.
- **D8 Constants and static tables.** Raised by the owner (2026-12-26, review of the `registration` kernel): the table of a phantom's ellipses should be a constant, a sequence of them, that the compiler finds best kept as a static array. Three steps. (1) **Built (2026-12-27):** a constant at the top level, `let name: T = e` (`spec/type_system.md` Rule 5.13). (2) **Built (2026-12-27):** the compiler computes it, `cos` and `sin` included, to static cells (`spec/compilation_model.md` Rule CM5.9, `spec/memory_management.md` Rule PR3.2.b); one it cannot compute is `W115` and is computed at each use. The four kernels with a phantom, `registration`, `phantom_fbp`, `sirt` and `phantom_cone`, have their table so: 21 static cells each and the same results, with 131,000 instructions fewer of 1157 million in `registration` and of 1999 million in `phantom_fbp`, 33,000 fewer of 2501 million in `sirt`, and no difference in `phantom_cone`. The gain is in what the program says, not in its time. (3) **Built (2026-12-29):** an array of records, also as static data where a record holds no reference (`let table: Array of Ellipse = Updating.tabulate(…)`). **Open:** a selection that prefers it (M11); an array whose elements hold references as static data (`W115` today: it is computed at each use); text that a constant joins; an effect the constant cannot perform but declares, `Overflow` above all, which an evaluation could show.
- **D9 A loop that carries a cell as its fields.** Replaced by flat values (`docs/plans/flat-values.md`; owner's decision of 2026-12-27), which give every record this form and not only the accumulator of a loop, and which are built: `mri_sense` takes 2621 million cycles in place of 6355. Found by `mri_sense` (2026-12-27), whose butterfly is a fold with a record of two images as its accumulator. The first version of this entry priced the causes on a form of the program with flat arrays. That form hides the largest cost, the `Grid` cells that each round builds again. The entry also said that `Grid` does not turn an image by `i % n` and `i / n`; it does, in the prelude's `Raster` (`Grid.tabulate`), and a loop over rows and columns there would save the division of each element.

## 8. Risks

- **The law is not checked.** Cost props wait for a future release (owner, 2026-12-22), so `RandomAccess` excludes nothing by its contract: selection excludes a list only because no list satisfies it, and a program's own slow collection can claim it.

- **Representation selection is a stand-in.** M11 is not built. A new built-in candidate could change what existing bounds select. `Array` declares only the two new capabilities, and S2 runs the whole suite and the golden output to show nothing else moved. M11's scoring may later prefer the array for other bounds, which would be its own decision.
- **Silent sharing.** A kernel that keeps its input alive while it writes a buffer derived from it pays an `O(n)` copy per `set`. S4 asserts zero copies in every kernel under `--stats`.
- **Bounds tests in hot loops.** Measured in S4: 21% of `filter_chain`. S5b removes those of the neighbourhood loops, and S7 the overflow checks of their indices.
- **A line that starts with `-`.** Found in S4 and fixed (owner's decision of 2026-12-22): such a line, indented more than its block, continues the expression above it, and a value that a block drops is `W070` (`spec/quantities.md` Rule Q5.10.a). Before, a Sobel written that way gave a plausible wrong image with no diagnostic.
- **Element types reached only through a baseline version.** The width read from the cell makes them work. They are slower than clones, and S4 shows whether imaging code reaches any.

## 9. Review record (2026-12-19)

Five passes (coherence, feasibility, scope, adversarial, over-engineering). Changes from the first draft:

- Dropping `Sequencing` was justified by a contract that §4.12 does not have. The plan no longer changes Rule S3.7.a: `Bytes`'s `Sequencing`, `Eq` and `Ord` are not built yet, and the spec says so.
- `RandomAccess of (Part, Index)` would have selected `Array of u64` (right-aligned arguments in `Representation.at`). The operations then got an implicit `Part` and a `u64` index; the rebase below replaces that with selection by satisfaction arguments.
- The owner corrected D1: `RandomAccess` carried the operations in the reviewed draft. It is now a tag and a law (`steps(get) is O(1)`) over `DenseIndexed`.
- "Declared but not declaring" satisfactions had no mechanism (`Satisfaction.holds`, `Representation.declares`). The array now satisfies only the two new capabilities.
- Fusion already allows effects in a fold's step. The prover slice is therefore a performance step (S5), measured first, not a precondition of fusion.
- The cell's data was at offset 26. Now 32.
- The owner decided D5 (`Bytes` an alias of capabilities, §4.4) and agreed D6 (`at` on `DenseIndexed`).
- Rebased onto the `Indexed of (Index, Value)` / `DenseIndexed` work, `Bytes`, `readBytes` and `Decode`. The plan's own `Indexed` (implicit `Part`, `u64` index, `size`) is gone: `RandomAccess` and `Updating` extend `DenseIndexed`, `at` moves onto it (D6), and selection binds by satisfaction arguments instead of the implicit `Part`.
- Cut: arrays of counted references and generic witness work (old S2b), `Decode` and `fromUtf8` (stay in item 28), `Tabulating` as a third capability, `u32Le` and `f64Le`, the array's `Show`, `Clone`, `Eq` and `Empty`, and the real-data benchmark from S4.
- Added: `truncateToU64` (indices are `u64`), two-case cost contract of `set`, `tabulate` lowered as a loop and not through fusion, the ramp filter's algorithm fixed on both sides, a zero-copy assertion, and recorded targets.
