# Two reads of a local list

From the repository root, run `python3 bench/comparison/placement.py`. The
driver builds each probe in a temporary directory with `fixed ship --stats`
and sets `FIXED_RT_LANES=1`. Set `FIXED_CP` to an exported compiler
classpath to repeat with a different build. The driver checks the answers
and requires heap and frame frees to match their respective allocations.

Each program builds two cells, sums the fields and finds the greatest
key. It repeats that work a million times. Both consumers see the same
list. The keys are the iteration number modulo three and the constant
one. The other field is either the number five or the same input string
in both cells. A nonempty string contributes two to the sum and an empty
one contributes one. The final checksum is taken modulo 1,000,003.

The recursive readers are controls for the derived folds. The outer
driver and input type deliberately stay fixed within each pair. The
recursion warnings are expected.

| Program | Reader | Field | Heap on 6073fd21 | Frame | Duplications |
|---|---|---|---:|---:|---:|
| [rint](../../programs/placement/rint.fixed) | recursive | u64 | 1 | 2,000,000 | 0 |
| [pint](../../programs/recursion/pint.fixed) | fold | u64 | 4,000,001 | 0 | 0 |
| [rstr](../../programs/placement/rstr.fixed) | recursive | String | 2,000,002 | 0 | 2,000,000 |
| [pstr](../../programs/recursion/pstr.fixed) | fold | String | 4,000,002 | 0 | 4,000,000 |

On that revision, the two constructors in `once` in the integer fold
build on the heap. The first fold must preserve the list for the second
read. Its `foldDown` builds a reversed copy, one allocation per element.
The final read reuses both original cells. The counters include input
and output, so the baseline need not be zero. Both string inputs gave
the same counts. These counts describe the whole run, whereas
`--explain-memory` reports static allocation sites.

Since then the compiler unfolds a derived fold of a list written out in the
same function. `pint` makes 1 heap allocation and `pstr` 2, for the input
and output, with no frame cell and no duplication. The
recursive readers kept the counts above until a frame cell could borrow a
heap reference ([Rule MM4.2](../../../spec/memory_management.md)): `rstr`
now makes 2 heap allocations, for the input and output, 2,000,000 frame
cells and no duplication. `rint` is as it was.

See the [compiler performance record](../../../docs/plans/compiler-performance.md)
for the scope of the optimization and the cases that still require general
fold lowering.