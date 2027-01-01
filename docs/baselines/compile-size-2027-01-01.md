# Compile time by size of a function, 2027-01-01

How the time of one compile grows with the length of a function. The program is the one of `LocalClausesSuite`, "a
handler whose copies would be too large": a function of `n` rounds, each of which performs an operation of a resuming
handler and branches on its answer, so the backend gets one function for each operation and the rest of the body in it.

- Commit: `a1bc4616`, and the same with the change below
- Machine: AMD Ryzen AI 9 PRO 465, Linux 7.2.15, clang 23.1.6; other work ran on it (load 9 to 13)
- One `fixed compile`, wall seconds, a new JVM each time; best of 2, one run for 400 rounds

| Rounds | Before | After |
|---:|---:|---:|
| 90 | 8.3 | 5.6 |
| 200 | 36.5 | 9.5 |
| 400 | over 200 | 22.6 |

The whole of `LocalClausesSuite`, which builds the program of 90 rounds in every mode: 51.8 s before, 36.6 s after. On
the runner of CI that one test had passed its limit of 120 s (126.5 and 130.6 s).

## What was slow

Three passes did work in the square of the program's size, or worse:

- `Versions.depths` read every `let` of the program for each function it reached. The `let`s are grouped by function
  once.
- `Core.lets` and `Core.operands` appended the list of each rest of a body to the one before. They fill one list now.
- `Rc.Walk` asked each rest of a body again for its free variables and for the cells it reuses. It keeps both answers for
  each expression.

The LLVM IR is the same, byte for byte. Compared: a third of the programs of `compiler/src/test/fixed/modes`,
`bench/runtime` and `examples`, some also with `--no-specialise`, 125 builds in all.

## What is left

No pass stands out at 90 rounds. At 400 the walks of `Versions` and `Demands` lead (28% and 21% of the samples): both ask
at each `let` whether the path of any live variable overlaps another's. To keep the names of the free variables with each
expression, beside the variables, gained nothing that could be measured, and was not kept.
