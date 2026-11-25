# Lean proofs

The directory
[`formal/`](https://github.com/Constructive-Programming/fixed/tree/main/formal)
holds a standalone [Lean 4](https://lean-lang.org/) project, with no external
library, that proves properties of small models of Fixed.

## What is proved

- **A small core.** For a simply typed calculus with unit, booleans,
  functions, conditionals and empty elimination: a reduction step keeps the
  type, a closed typed term is a value or can step, and no closed term has
  the empty type. The executable checker accepts exactly the typing rules.
- **Quantities.** The tables of 0, 1 and ω form a commutative semiring,
  and the join of exclusive branches is a lattice.
- **Abstract memory.** Frames keep only pointers to cells that outlive
  them, and a reset leaves nothing dangling; ownership tickets and scoped
  borrows release each obligation exactly once; recursive drops over exact
  reference counts free a cell at its last owner; a run of the core over
  that memory keeps it valid, scales captures by the closure's use and
  erases unused pure arguments.

## What is not proved

These are proofs about the models, not about the compiler or its runtime.
The models assume exact counts on every cell, children built before their
parents, and a cell for every value of a data type or closure. They do not
cover holes, in-place reuse, immediates, values never built, witnesses,
aborts and handlers, or the checked modes, and nothing links them to the
compiler's lowering, the emitted LLVM or the C runtime.
[`formal/Memory.md`](https://github.com/Constructive-Programming/fixed/blob/main/formal/Memory.md)
lists each gap with its rule of the specification.

## Building

With [elan](https://github.com/leanprover/elan) installed, which reads the
toolchain from `formal/lean-toolchain`:

```sh
cd formal
lake build
```

The build checks the proofs, the examples, and an audit of the axioms the
main theorems use; an admitted proof or a new axiom fails it. CI runs the
same build.
