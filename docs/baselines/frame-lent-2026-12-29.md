# Borrowing what lies on a frame — 2026-12-29

A function that only reads a parameter now borrows it where every call gives it a value on a frame (`spec/memory_management.md` Rule PR8.2.c). Compared with `938fa2e1`, the commit before, on an AMD Ryzen Threadripper PRO 3955WX with clang 23.1.6.

User-space instructions and cycles of the whole process, plain `fixed ship` builds. The machine was busy: of 7 runs, the one with the fewest instructions. A difference in cycles of a few percent is noise.

| Program | Tree | Instructions (M) | | Cycles (M) | |
|---|---|---:|---:|---:|---:|
| `bench/comparison/memory/trees` | on a frame | 1179.6 → 1059.3 | −10% | 476.5 → 391.0 | −18% |
| `bench/runtime/bintrees` | | 121.5 → 118.0 | −3% | 79.5 → 82.1 | +3% |
| `bench/runtime/tree_twice` | | 181.8 → 181.4 | 0% | 109.5 → 112.2 | +3% |
| `bench/runtime/scratch_tree` | | 137.4 → 137.4 | 0% | 51.4 → 51.1 | −1% |
| a count of a tree with texts | on the heap | the same LLVM IR | | | |

The last row is what the condition is for: lent everywhere, such a count took 37 ms, not 32 ms, and a walk that turns the tree into a list needed 68 MiB, not 38 MiB (the experiment in `recursion-2026-12-29-tree-walks.md`, on the branch `kryptt/inline-tree-walks`).
