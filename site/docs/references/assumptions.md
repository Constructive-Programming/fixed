# Assumptions and limits

The specification is the normative description of Fixed. The compiler
implements a part of it. This page collects the assumptions a reader should
hold while reading the specification and the guides.

## The specification leads the compiler

`spec/` defines the language. The compiler is the reference implementation of
the parts it has reached. A rule may be marked **specified, not built** in a
guide; the mark means the rule is decided and
the compiler does not implement it yet, not that the rule is provisional.

This page does not list which rules are built: that changes with every
change to the compiler. The
[implementation plan](https://github.com/Constructive-Programming/fixed/blob/main/docs/plans/implementation-plan.md)
(Phase status) records it, and the README's
[status section](https://github.com/Constructive-Programming/fixed#status)
summarises it.

## The runtime

The backend emits LLVM IR. Memory management is Perceus-style reference
counting with reuse; there is no tracing collector. `ship` invokes `clang` to
produce a native executable and links the runtime from
`compiler/src/main/resources/runtime`. The runtime's allocation, reuse, `dup`
and `drop` counters are deterministic: every run of a program produces the
same counts.

The runtime numbers on [Benchmarks](../benchmarks.md) are reproducible
*directional* data from one machine, not a cross-platform guarantee. The
allocation counts are the durable part; wall time and peak RSS move with the
host.

## Reading the examples

`examples/` is the living corpus the test suite checks. An example may
type-check while the backend does not compile it. The pinned outputs under
`examples/golden/` say which examples are expected to compile and run, and what
they print; a change to the memory story also shows up there as a diff. See
[Which examples run](../getting-started.md#which-examples-run).
