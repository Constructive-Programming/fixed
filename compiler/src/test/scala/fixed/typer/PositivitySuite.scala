package fixed.typer

import fixed.core.{SymKind, SymbolId, SymbolTable, Type}
import fixed.util.{SourceFile, Span}
import fixed.{CompilationUnit, Compiler}

/** The knots of a program (`spec/type_system.md` Rule 7.4.n). In `data` declarations direct and
  * nested occurrences, higher-order codomains and strictly positive data parameters pass; arrow
  * domains, effect rows and non-positive data parameters do not, including the double-negated,
  * mutually recursive and indirect shapes. Effects and capabilities are part of the same graph.
  */
class PositivitySuite extends munit.FunSuite:

  /** Compile `source`, which must have no diagnostic. */
  private def compiled(source: String): CompilationUnit =
    val unit = Compiler.compile(CompilationUnit(SourceFile.fromString("<test>.fixed", source)))
    assertEquals(unit.diagnostics, Nil)
    unit

  /** `(data, variant, field, reason)` for each violation of the top-level `data` type `name`. */
  private def violations(source: String, name: String): List[(String, String, String, String)] =
    val unit = compiled(source)
    Positivity
      .checkData(unit.symbols, unit.symbols.scope(name))
      .map(v => (unit.symbols(v.data).name, v.owner, v.field, v.reason))

  private def positive(source: String, name: String): Unit =
    assertEquals(violations(source, name), Nil, source)

  private def negative(source: String, name: String): List[(String, String, String, String)] =
    val found = violations(source, name)
    assert(found.nonEmpty, source)
    found

  test("a direct occurrence, a tuple field and a non-recursive function field are strictly positive"):
    positive("data L:\n    E\n    C(h: u64, t: L)\n", "L")
    positive("data Twin:\n    MkTwin(pair: (Twin, u64))\n", "Twin")
    positive("data Handler:\n    H(f: u64 -> u64)\n", "Handler")

  test("an occurrence in the codomain of an arrow is strictly positive when the domain is not recursive"):
    positive("data Tree:\n    Leaf\n    Branch(children: u64 -> Tree)\n", "Tree")

  test("a rose tree is strictly positive through List's strictly positive element parameter"):
    positive("data Rose of A:\n    Rose(v: A, kids: List of (Rose of A))\n", "Rose")

  test("a positive data type applied to the group and mutual positive recursion are strictly positive"):
    positive("data Box of A:\n    Box(v: A)\n\ndata UsesBox:\n    U(b: Box of UsesBox)\n", "UsesBox")
    positive("data Even:\n    Zero\n    Succ(o: Odd)\n\ndata Odd:\n    Next(e: Even)\n", "Even")

  test("a direct negative occurrence in an arrow's domain is rejected"):
    val List((owner, variant, field, reason)) = negative("data Rec:\n    R(f: Rec -> u64)\n", "Rec"): @unchecked
    assertEquals((owner, variant, field), ("Rec", "R", "f"))
    assert(reason.contains("domain of an arrow"), reason)

  test("double negation is positive but not strictly positive"):
    val source = "data Cont:\n    C(k: (Cont -> u64) -> u64)\n"
    val List((owner, variant, field, _)) = negative(source, "Cont"): @unchecked
    assertEquals((owner, variant, field), ("Cont", "C", "k"))

  test("an occurrence in an arrow's effect row is rejected"):
    val List((_, _, _, reason)) = negative("data Rec:\n    R(f: u64 -> u64 with Fail of Rec)\n", "Rec"): @unchecked
    assert(reason.contains("effect row"), reason)

  test("mutual negative recursion is rejected from either declaration"):
    val source = "data A:\n    MkA(f: B -> u64)\n\ndata B:\n    MkB(a: A)\n"
    val List((owner, variant, field, _)) = negative(source, "A"): @unchecked
    assertEquals((owner, variant, field), ("A", "MkA", "f"))
    assertEquals(negative(source, "B"), negative(source, "A"))

  test("a negative helper data makes the application to the group non-positive"):
    val source = "data Neg of X:\n    MkNeg(f: X -> u64)\n\ndata Bad:\n    MkBad(n: Neg of Bad)\n"
    val List((owner, variant, field, reason)) = negative(source, "Bad"): @unchecked
    assertEquals((owner, variant, field), ("Bad", "MkBad", "n"))
    assert(reason.contains("not strictly positive"), reason)
    positive(source, "Neg")

  test("a field that applies a type variable to the group is rejected"):
    val List((owner, variant, field, reason)) = negative("data Bad:\n    Mk(f: F of Bad)\n", "Bad"): @unchecked
    assertEquals((owner, variant, field), ("Bad", "Mk", "f"))
    assert(reason.contains("opaque type constructor"), reason)

  test("an abstract type constructor applied to the group is rejected conservatively"):
    /** The Namer never stores an `AppliedVar` in a field, so the table is built directly. */
    val (withData, data) =
      SymbolTable.empty.enter("Bad", SymbolId.Root, SymKind.Data, Type.UnitType, Span.NoSpan)
    val (withVariant, variant) = withData.enter("Mk", data, SymKind.Variant, Type.UnitType, Span.NoSpan)
    val applied = Type.AppliedVar(0, List(Type.TypeRef(data, Nil)))
    val (table, _) = withVariant.enter("f", variant, SymKind.Field, applied, Span.NoSpan)
    val List(violation) = Positivity.checkData(table, data): @unchecked
    assertEquals((table(violation.data).name, violation.owner, violation.field), ("Bad", "Mk", "f"))
    assert(violation.reason.contains("abstract type constructor"), violation.reason)
    val (clean, _) =
      withVariant.enter("g", variant, SymKind.Field, Type.AppliedVar(0, List(Type.PrimType("u64"))), Span.NoSpan)
    assertEquals(Positivity.checkData(clean, data), Nil, "an applied variable over anything but the group is fine")

  test("a symbol that is not a data type has no violations"):
    val unit = compiled("fn f() -> u64 = 0\n")
    assertEquals(Positivity.checkData(unit.symbols, unit.symbols.scope("f")), Nil)

  test("an operation whose result performs its effect is a knot, a parameter that performs it is none"):
    val knot = "effect Ask:\n    fn ask -> (() -> u64 with Ask)\n"
    assertEquals(negative(knot, "Ask").map((_, owner, op, _) => (owner, op)), List(("Ask", "ask")))
    positive("effect Fork:\n    fn fork(f: () -> u64 with Fork) -> u64\n", "Fork")
    negative("effect Ask:\n    fn put(f: (() -> u64 with Ask) -> u64) -> u64\n", "Ask")
    negative("effect Ask:\n    fn put(fs: List of (() -> u64 with Ask)) -> u64\n", "Ask")

  test("two effects that give functions of each other are knots"):
    val source = "effect A:\n    fn a -> (() -> u64 with B)\n\neffect B:\n    fn b -> (() -> u64 with A)\n"
    assertEquals(negative(source, "A").map(_._3).toSet, Set("a", "b"))

  test("a field whose function performs an effect that gives the data type is the knot, not the operation"):
    val source = "data D:\n    D(f: () -> u64 with Ask)\n\neffect Ask:\n    fn ask -> D\n"
    assertEquals(negative(source, "D").map((_, owner, field, _) => (owner, field)), List(("D", "f")))
    assertEquals(negative(source, "Ask"), negative(source, "D"))

  test("a field typed by a capability is a knot where a data type that satisfies it is not strictly positive"):
    val foo = "cap Foo:\n    fn run(p: Part) -> u64\n\ndata D:\n    D(x: is Foo of D)\n\n"
    val held =
      "data Neg of X:\n    N(f: X -> u64)\n\nNeg satisfies Foo:\n    fn run(p: X) = match self:\n        Neg.N(f) => f(p)\n"
    assertEquals(negative(foo + held, "D").map((_, owner, field, _) => (owner, field)), List(("D", "x")))
    val kept = "data Box of X:\n    B(v: X)\n\nBox satisfies Foo:\n    fn run(p: X) = 1\n"
    positive(foo + kept, "D")

  test("the prelude has no knot"):
    assertEquals(Positivity.knots(compiled("fn f() -> u64 = 0\n").symbols), Set.empty)
