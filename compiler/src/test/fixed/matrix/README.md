# Matrix files

Each file covers one slice of the [feature matrix](../../../../../docs/feature-matrix.md). Each cell is a program and what the compiler does with it today, so a cell that
changes, for better or worse, fails its test (`compiler/src/test/scala/fixed/matrix`).

- `## program` is the text of every cell's program. `$key` in it stands for a key of the cell's row or column.
- `## column <name>` and `## row <name>` give keys: `@key value` on one line, or `@key` and the value on the lines below.
- A column with `@target wasm` or `@target gpu` is measured by `WasmSuite` or `GpuSuite`, where its tools are, and by no other suite.
- `@site lambda` in a file about lanes asks for the verdict on the lambdas of the cell, in place of that on `run`.
- `=>` ends a row with one verdict a column, in the order of the columns.

A verdict is `yes`, the codes of the errors, or a word that the suite of the file explains. `(gap 9)` after it says that the
verdict is wrong, and names the gap in the document. Whoever closes a gap changes the verdict and takes the mark away; when no
cell has the number any more, its line leaves the document too. Numbers are not used again.
