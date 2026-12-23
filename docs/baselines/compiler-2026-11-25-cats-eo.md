# Compiler measurements, 2026-11-25: derived optics of `cats-eo` against hand-written walks

The pilot of `cats-eo` idioms in the compiler (`docs/plans/implementation-plan.md`, row 46)
measured each derived optic against the code it would replace, by the library's own principle:
an optic costs no more than the code written by hand.

- Base commit: `31d7f90`. `cats-eo` and `cats-eo-generics` 1.3.0 (built with Scala 3.9.0), Scala
  3.10.1, JDK 25.0.5. Load average 11 to 19 (other agents were building), so times carry ±20% and
  allocation per operation (`-prof gc`, `gc.alloc.rate.norm`) decides.
- Micro-benchmarks were throwaway JMH classes in `bench/` (one fork, 5 × 1 s), not kept.

## Walks over `Type`

One operation walks six types (a type reference with two arguments, two arrows with an effect
argument, a tuple, a primitive, a variable). "Union" is `plate[Type | EffectRow | EffectBound]`,
the only derived plate that reaches an arrow's effect arguments as `Type.children` does; "single" is
`plate[Type]`, which misses them and is shown for the cost of the derivation alone. The union
column is from a first run, the others from a second; bytes agreed to the byte between runs.

| Walk | Hand-written | Derived, single | Derived, union |
|---|---|---|---|
| `children` | 168 B, 21 ns | 400 B, 38 ns | 1392 B, 303 ns |
| `mapChildren` | 384 B, 35 ns | 200 B, 25 ns (does not rebuild effect rows) | 536 B, 136 ns |
| `TypeOps.subst` (`Plated.transform`) | 1280 B, 169 ns | 1224 B, 169 ns | 1544 B, 473 ns |
| occurs-style `exists` | 168 B, 84 ns | — | 2720 B, 595 ns (`Plated.universe`) |

Per walk, the union plate costs 1.2 to 16 times the bytes and 2.8 to 14 times the time of the
hand-written walk; the single-sorted plate is at parity for `transform`, and its `children` copies
the list a node already holds. End to end the cost is small: with `children` and `mapChildren`
derived from the union, `FrontEndBench.typer` allocated 49.70 MB per pass against 49.50 MB (+0.4%),
and the Namer 1.250 MB against 1.241 MB. `children`, `mapChildren` and `subst` stay written by
hand, and `TypeChildrenSuite` checks them against the types in each case's fields.

## Lenses into the typer's state

`TyperState.lenses.varBounds` and `.diverging` (`lens[TyperState](_.unifier)` composed with a lens
of `Unifier`) against the nested `copy` they replace, one update of a 20-field `TyperState`:

| Update | Nested `copy` | Lens |
|---|---|---|
| `diverging.incl(3)` (`modify`) | 168 B, 25 ns | 192 B, 36 ns |
| `paramBounds = _ => Nil` (`replace`, a lens not kept) | 144 B, 22 ns | 168 B, 19 ns |

A lens update allocates 24 bytes more: `modify(f)` and `replace(b)` return a function `S => S`
that the call site applies at once. `FrontEndBench.typer` with a first draft of five lens sites (three since reverted as no clearer
than the `copy`): 49.67 MB
(±0.19) against 49.50 MB (±0.09) per pass, within the spread of the runs.

## 2026-12-23: the children of a `Tree`, with `eo` 2.1.1

`Trees.children` walked the fields of a node by reflection (`productIterator`). It now reads
`plate[Tree]`, but for a function and for `CapType`. Both give the same children, the same objects in
the same order, on 733,747 trees: every program of `examples/`, `bench/`, the tests and the prelude,
whole, cut off and damaged (3,788 `Error` nodes). The children of each node of the whole programs,
best of 9 passes after 20 to warm up, on a busy machine: 11.4 ms by reflection, 5.3 ms derived.
