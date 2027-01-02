# A proved read performs nothing

**Status:** 2026-12-30. Approved by the owner. All three stages are built: 1 in `typer/OwnSizes.scala`, 2 in `typer/Reads.scala`, and 3, redesigned as a pair of functions, in `typer/Requirements.scala`. The problem below is as it was before them.

## The problem

A `+` that the prover shows in range performs no `Overflow`. A read that it shows in range has no test, but still
performs `OutOfBounds` (`spec/stdlib.md` Rule S4.16.e). So `root` in `bench/programs/arrays/components.fixed` declares an effect
that it cannot perform, and so does each function that calls it:

```fixed
fn root(parent: is RandomAccess of (u64, u64), i: u64 is within(parent)) -> u64 is within(parent) with OutOfBounds
```

The rule has a reason. `parent` may be of any type that satisfies `RandomAccess`. `at` is `get`, and an abort where `get`
gives none. That `get` has a value at each position below the size is the law `validIndex` of `DenseIndexed`, and today
a satisfaction may leave it open (`W116`). Then a proved position proves nothing about the read.

## The rule

`a.at(i)` performs no `OutOfBounds` where the prover shows `0 <= i && i < a.size()`, for `a` of any type. Three things
make this true of every type:

1. **`validIndex` has to be shown.** It joins the laws that code relies on (`spec/properties.md` Rule P3.1.b): `E102`
   where refuted, `E112` until it is proved or the satisfaction writes `assume prop validIndex`. Today an open one is
   `W116`.
2. **An `at` that a type writes itself keeps the promise.** Its body is checked once more with the position in range as
   a premise, and must then not perform `OutOfBounds`. The same check covers `at` of a `Grid`, which has no default
   body: with `x < g.width() && y < g.height()`, the branch of `Raster.at` that aborts is not reached.
3. **The proof takes no law that does not exist.** A proof that rests on the count of a `tabulate` being below 2^63 holds
   of the built-in types alone. On another type the row keeps the effect, as `E107` is refused there. The positions
   that `tabulate` passes and the sides of what `Grid.tabulate` builds were such cases too, until its signature stated
   both (below).

A false `assume prop validIndex` makes the row wrong, as any assumed claim does (Rule P7.8.a). The read stays safe: only
the built-in array reads without a test, and it does not rest on a program's laws.

## What does not change

- Which reads compile without a test (Rules S4.16.e to S4.16.h).
- `u16Le` and `f32Le` keep the effect on a type that is not known: `LittleEndian` has no size and no law. On the
  built-in array a proved one performs nothing. A program reads the values by position instead, through `U16s` or `F32s`
  (`spec/stdlib.md` Rule S4.16.j; owner's decision of 2026-12-30), as `beer_lambert`, `lodopab_fbp` and `walnut_fdk` do.
  So `beer_lambert` names no `OutOfBounds`. It runs 7.5 % more instructions, and the other two no more than before.
- A read that only the caller can prove (Rule S4.16.g) keeps the effect in the callee's row in stage 1.

## Stages

1. **The laws.** Done: points 1 and 2. The compiler now shows `validIndex` of the bodies of `get` and `size`, so a type
   around an array does not have to assume it. No program of `modes/` had to change. Three that got `W116`
   (`array_callers`, `array_in_range`, `grid_own_updating`) are proved. One type of a test (`Framed` in
   `MemberRefinementSuite`) had a height that its `at` did not respect, and was corrected.
2. **The row.** Done. The effect leaves the row where `Reads.read` has a proof, as `Overflow` does. A function that
   declares `with OutOfBounds` and cannot perform it is told so (`spec/effects.md` Rule E3.6.e.3). 33 programs lost it
   from signatures. The step of `root` has an empty row, so the exception that fused a step with proved reads is gone.
3. **The caller.** A read proved at a call leaves the caller's row, by the table that does this for `Overflow` (Rule
   E3.6.e.4). To be redesigned:
   see the next section.

## What still names the effect

Of the programs in `bench/`, 20 still name it, without the queens. By function (counted from `--explain-effects` and the
sources, 2026-12-30):

| Functions | Why |
|---|---|
| 41 | a read in the body that only a caller can prove, such as `bilinear` of a square image |
| 40 | no read of its own: `main`, and functions that call one of the others |
| 20 | no unproved read is listed; most, as `halved` and `gaussian`, read at a position that a `tabulate` of an unknown type passes |
| 3 | the program aborts on purpose |

These are the numbers from before the programs changed. Since then `histogram`, `packed` and `range` of
`bench/comparison/memory` are folds, and no function of them names it. In `bench/languages/search.fixed`, `branch` takes a
position `is within(a) else OutOfBounds`, so the test for an array that is too small is the call's.

That table was made before the first of these decisions of the owner (2026-12-30):

- **The positions of `tabulate` in its signature.** Built (`typer/Callbacks.scala`). The prelude says
  `f: (I is indexBelow(size)) -> A`, and `Grid.tabulate` the same of a column and a row. The generator also says that a
  position is 0 or more, since `I` may be signed. A type that writes its own `tabulate` has to call `f` at positions only,
  `E107` otherwise, and the proof holds on every type. Any capability may state the same of a function it takes. Seven
  functions of `bench/` lost the effect: `gaussian` (twice), `sobel`, `halved`, `filtered` (twice) and `backProjected`. The
  others of the third row of the table also call a function that keeps it, or read what only a caller can prove.
- **A refinement in place of a proof at the call.** The compiler part is built (`spec/effects.md` Rule E3.6.e.15). A
  function such as `rmse` or `bilinear` states what it needs of its parameters, as `voxel` in `phantom_cone` does:
  `b: is Line + sameSizeAs(a)`. The signature of `Grid.tabulate` states its sides, so a grid made with
  `tabulate(n, n, f)` is square on every type. A refinement of a data value reads a field known by a bound
  (`Self.re.width`, for `mri_sense`). The programs change one at a time: in `phantom_fbp` and `sirt`, `bilinear` requires a
  square image and `radon`, `filtered` and `backProjected` say their sides, and `rmse` takes two images of `n` by `n`, so no
  function names the effect; nor in `phantom_cone`, whose `rmse` takes two volumes with the same sides. In `registration` no function names it: `halved` returns an image of `ofSides(n / 2, n / 2)`, since an
  argument of a refinement may be arithmetic (`spec/type_system.md` Rule 6.3.3), and `information` requires the 1024
  cells that `pairs` states. In `filter_grid` and `filter_chain` no function names it either: `weighed` requires 25
  weights and a position of the image, and `level` gives one of 256 levels. The generator `ofSize` is in the prelude
  (`spec/stdlib.md` Rule S4.14.d). `median_filter` names it nowhere: `median` takes a position of the image, and `main`
  walks the sides of the image it reads. In `components` a label read from memory is no proved position, so `areas` counts
  each pixel at `root(labels, i)`, whose type says that it is one. The pass that flattened the labels is gone, there and
  in the C twin.
  In `mri_sense` every function on images requires square ones, `Wave is square(n)`. A `fold` keeps the sizes of the
  fields of a data value (`spec/effects.md` Rule E3.6.e.9; built for this program), so the butterflies, the transforms
  and the rounds of the solver are proved. What is left is a test for each coil, `else OutOfBounds`, as the type of the
  tree of coils does not say the size of the maps in it. At size 256 it runs 1.8 billion instructions, from 5.5, and 0.8
  billion cycles, from 1.4.
- **Stage 3 is a pair of functions from one declaration.** Built (`typer/Requirements.scala`, `spec/effects.md` Rule
  E3.6.e.16). `fn dot(a: Line, b: is Line + sameSizeAs(a) else
  OutOfBounds) -> f64`: where a call proves the requirement, it performs nothing; where not, the requirement is tested
  once before the call, and `OutOfBounds` enters the caller's row. Both share one body, so nothing has to show that
  they agree. A call that fails the test stops before any work, also where it would not have reached the bad read.
  A `pub fn` of a package cannot have a requirement yet: only the version that tests could be exported.
  `psnr` of `lodopab_fbp` and `walnut_fdk` uses it: it requires two values of one size, and a `truth` that is not empty
  (`notEmpty()`). Their `main` does not prove it, so it tests once, and `psnr` reads without a test.
  Their `readImage` and `readVolume` require input of the size they read (`atLeast(start + width * height)`), so a file
  that is too short aborts before any work, at the requirement.

## Cost to a program

A type that satisfies `DenseIndexed` and leaves `validIndex` open compiles with a warning today. It would be an error
until its author proves the law or writes `assume`. This is what `Updating` and `Grid` ask for their laws already.
