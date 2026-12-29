# P2 — A polymorphic baseline, with specialisation on top

**Status:** Decided 2026-11-20 (design debate with the project owner). Specified in `spec/compilation_model.md` §3–§5.
**Superseded in part by P6** (`docs/decisions/P6-resolution-round-2026-11-20.md`): ownership clones ranked by score are replaced by P6 D15 (requested only where a run-time `rc == 1` test cannot stand in); the lexical weight of decision 5 is replaced by P6 D15 (the weight of the requesting function's own call sites, carried along call edges).
**Decision 2 reversed by the owner (2026-12-27):** a value has the size its type has, in generic code too (§"Decision 2 reversed" below). Specified in `spec/compilation_model.md` Rules CM3.8 and CM3.9; built, and the default, since the same day (`docs/plans/flat-values.md`).
**Decision 3 changed by the owner (2026-12-29):** a clone may use a layout of its own for a value that never leaves code that knows it (§"Decision 3 changed" below). Specified in `spec/compilation_model.md` Rule CM3.4; a permission, of which only the frame cells without a count word are built.
**Affects:** `spec/compilation_model.md` (new), `spec/memory_management.md` §7.3, §7.4, §8.1, §20.3, `spec/quantities.md` §4, §9.3, `spec/type_system.md` §6.5, §7.4, `spec/effects.md` §7.

## Problem

The backend monomorphised every function from `main` during lowering, and treated code it could not monomorphise as a special case. With a package boundary (P1) the special case is the general one: a public function over a capability bound has no type instance to be monomorphised for. The owner's requirement: the compiler must always be able to consume Neut-structured polymorphic code, and generate specialised versions where it can identify the types that matter, avoiding the plumbing cost there. That is also what profile-guided optimisation is for.

## Decisions

1. **Baseline.** Every function has one baseline version: polymorphic, witness-passing, shared-ownership, correct for every lifetime class. It always exists and is always a correct callee. The model inside a package and at its edge is the same; the edge only decides whether the specialiser can see a body.
2. *(Reversed 2026-12-27, below.)* **Uniform slot: 64 bits on every target.** A value of at most 64 bits is stored in the slot; anything wider is behind a pointer. (Rejected: witness-sized values with offsets computed at run time, as Swift does. It avoids boxing but makes every generic field access a computation, keeps values out of registers, and makes reuse fingerprints dynamic. Rejected: a pointer-width slot, which would box `u64` and `f64` on 32-bit targets.)
3. *(Changed 2026-12-29, below.)* **Cloning never changes a layout.** Only representation selection does, and a representation is identified by its witness. Values therefore cross between baseline and clones without conversion, which is what makes "specialise up to a point" possible.
4. **One size budget per function.** Each clone of `f` is charged the size of `f`'s baseline; the sum stays under `B`. One number covers types, ownership, classes and handlers, and a function larger than `B` gets no clones. It replaces the version cap of 4 and the large-function rule. (Rejected: a count cap per function, which ignores size; a cap per axis, whose product is the worst case; a global size budget, under which an edit in one file can evict a clone in another.)
5. **A score chooses within the budget.** `score = witness operation sites removed × weight ÷ size`, with the weight from the `fold` nesting depth of the requesting call sites. Profile data later replaces the weight with measured counts; the formula stays. (Rejected: no clones without a profile; first come, first cloned, which depends on traversal order; a fixed rank list, which profile data would throw away.)
6. **A no-clone mode** (`--no-specialise`) for fast builds and as the reference behaviour clones are compared against.
7. **The body tier is polymorphic Core** (see P4).

## Corrections made while writing the spec

- Fusion and `fold`-step inlining (`type_system.md` Rules 7.4.b.1–2) and `fip fn` are **mandatory specialisations**: outside the budget, in every build mode.
- A known handler is a fourth component of a clone key (`effects.md` §7.6 used to attribute it to monomorphisation).
- An `of` value parameter that a baseline version reads is a hidden argument there.
- The cell header needs a reference map, because a slot of parameter type may hold an immediate or a reference.
- A call through a capability table passes every argument under `own` and so cannot borrow. A clone borrows again. Whether a requirement should be able to state `read` is open (OQ-CM8). Decided since by P6 D9 (`docs/decisions/P6-resolution-round-2026-11-20.md`): the convention is derived from the requirement's signature; OQ-CM8 is closed (not built: `docs/plans/implementation-plan.md`, Phase 4.2, item 1).

## Decision 2 reversed (2026-12-27)

**Owner's decision.** Values have the size of their type wherever code handles them, and generic code takes that size from the type's witness, as Neut's generic code takes `copy` and `discard` from it. A value of unknown size must be impossible.

**What showed it.** The MRI kernel (`bench/imaging/mri_sense.fixed`) takes 9.2 times C's time. Its inner loop carries a record of two images. The compiler had proved that the record has one owner, never leaves the loop and never changes its size, and still had to keep it in memory, since a record over 64 bits is a cell in all code. With the record's fields as plain values in the two inner loops, and nothing else changed, the kernel runs in 2150 million cycles in place of 6220 (`docs/plans/flat-values.md`). As built, with the rule in all code, it takes 2621.

**The reasons of 2026-11-20, looked at again.**

| Reason given against sizes from witnesses | What holds |
|---|---|
| Every generic field access is a computation | Only in code compiled once for all types, and there only for a field that comes after one whose type is a parameter. A field before it has a fixed position. The compiler computes such positions already, for immediates (Rule CM3.7) |
| Values stay out of registers | Only in the same code, and only values of more than one word. Specialised code knows the size and uses registers. The uniform slot kept such values out of registers in all code |
| Reuse compares sizes at run time | One comparison of two word counts, for a cell whose size a parameter decides. A cell records its size already |

**Types with several variants (owner, the same day).** The size of a type is to follow its form, as its cardinality does: `Maybe of A` is one more than `A`. The compiler's count of a type's values says where that "one more" costs nothing: a type with fewer values than its bits can tell apart has a pattern left for `Nothing`. The first version of the rule had left all such types in cells. This also ends the statement of `spec/reports.md` Rule RP4.3 that layout does not use the count, and agrees with P5, decision 3, which had named layout among its users.

**What stays.** A value of one word travels as before. Specialisation still changes no layout of a value that generic code can meet (decision 3, as changed below): generic code and its copies compute the same size, which is proved (`formal/Fixed/Layout.lean`, `size_subst`). The slot of 64 bits stays as the unit: a value is one or more of them. The rejection of a pointer-width slot stands.

## Decision 3 changed (2026-12-29)

**Owner's decision.** A clone may use a layout of its own for a **private** value: one that never leaves code compiled for that layout. Every other value keeps the layout of its type.

**Why the rule was there.** It was decided on 2026-11-20 with the slot of 64 bits. Generic code and its clones hand values to each other. If a clone chose a layout alone, each such value would have to be converted, and specialising one function would force a decision about its callers and callees. The compiler of that day had the fault: it put the fields that are references first, so `Cons(head, tail)` had `head` in slot 1 for `u64` and in slot 0 for `String`.

**Why it said too much.** The reason holds only for values that meet other code. The rule spoke of every value. It forbade a clone to leave out the descriptor of a cell that nothing else reads (`spec/memory_management.md` OQ-MM7), and it did not fit what was built since 2026-11-23: a frame cell that only code compiled for its layout reaches has no count word.

**Rejected: any clone, any layout.**

- A call for which no clone was built goes to the baseline version (Rule CM5.6). It would need a conversion, which for a list copies the list.
- A conversion allocates, so reuse in place and `fip` would fail at each such call.
- To convert nothing, all functions that share the value must be cloned together, and a budget per function (decision 4) no longer bounds the code.
- Which clones a package builds would become part of its ABI (Rule CM6.7).

**What stays.** Values that cross between versions need no conversion. The ABI, the budget and representation selection are as they were, and so is `size_subst` in `formal/Fixed/Layout.lean`, which is about the values that generic code can meet. Representation selection stays the only way to change the layout of a type for the whole program.

## Reference values (provisional)

`B = 512` Core bindings; weight base `W = 8`; at most 8 words for a value that is not a cell, and 256 marks (Rule CM3.9). Chosen before measurement (OQ-CM3). The eight words are measured since: four cost the MRI kernel 30 % more cycles, sixteen gain nothing (`docs/plans/flat-values.md`).
