# Programs divided into packages

Seven programs, each in up to three layouts that `layouts.py` writes:

| Layout | The package | The application |
|---|---|---|
| `one` | none: one file, with the built-in `std.stream` where it has streams | |
| `own` | the program's own functions (with the source of `std.stream`, where it has streams) | `main` |
| `lib` | the source of `std.stream` and nothing else, compiled once for all programs | the pipeline and `main` |

`numbers`, `records` and `series` are pipelines of streams (`pipelines/`). `median_filter` is from `bench/imaging`, `points`
and `rbset` from `bench/runtime`, and `rstr` from `bench/comparison/placement`. Only `lib` is a library that knows nothing of
its clients. `own` is a package made for one pipeline, so it says nothing about fusion across packages in general.

```sh
sbt "compiler/compile; compiler/copyResources"
sbt "export compiler/Runtime/fullClasspath" | tail -n 1 > new.cp    # and the same of another commit: old.cp
bench/packages/run.py old=old.cp new=new.cp                         # the code of the programs
bench/packages/times.py times.tsv 6 old=old.cp new=new.cp           # the time of compiles and links after edits
```

`run.py` checks that every layout of a program prints the same. `times.py` makes one round for each program and layout:

| Step | What is new since the last link |
|---|---|
| `both edited` | both sources; both packages are compiled again |
| `nothing edited` | nothing |
| `client edited` | the source of the application; the package's files are checked to be untouched |
| `package edited` | a body of the package; the application is not compiled again, and its files are checked to be untouched |
| `package edit undone` | the package is what it was two links before |
| `public function added` | a body of the package and one more public function; the application is not compiled again |
| `nothing kept` | nothing, but the folder `link` is gone |
| `for development` | nothing, with `--dev` |

An edit puts a number that was never used before into one place of a source, and it changes the answer. After each link the
program has to print what the same two sources print as one unit built for development by the first compiler, and no answer may
occur twice. So neither a link that reuses stale work nor an edit without effect can pass. Compile and link are timed apart.
The compilers are warm JVMs that take turns; `FRESH=1` starts a new one for each step.
