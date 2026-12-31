# Architecture

The compiler is made of packages, and each may use only some of the others. No packages use one
another in a circle, so each can be read and tested knowing only what is below it.

An arrow means "uses". The diagram leaves out a use that another arrow already implies; the table
has them all.

<!-- packages -->

## How this is enforced

The diagram and the table are made from
[`wiremap/model.txt`](https://github.com/Constructive-Programming/fixed/blob/main/wiremap/model.txt),
which is made from the compiled classes, so a type that the Scala compiler infers counts as a use
too. The same file has a rule for each package. `sbt check` fails, on every pull request, if

- a package uses one that its rule does not name;
- packages use one another in a circle;
- a package has no rule;
- the file is not what the code gives.

There is no list of exceptions. The reasons for the packages, and what is left to do inside them,
are in the
[architecture plan](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/architecture.md).
