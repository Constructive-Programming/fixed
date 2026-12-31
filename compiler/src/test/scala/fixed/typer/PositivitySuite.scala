package fixed.typer

import fixed.core.{SymKind, SymbolId, SymbolTable, Type}
import fixed.diagnostics.DiagCode
import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.{SourceFile, Span}

/** The knots of a program (`spec/type_system.md` Rule 7.4.n). */
class PositivitySuite extends munit.FunSuite:

  /** The names of the knots of `source`, which must have no diagnostic. */
  private def knots(source: String): Set[String] =
    val unit = Compiler.compile(CompilationUnit(SourceFile.fromString("<test>.fixed", source)))
    assertEquals(unit.diagnostics, Nil, source)
    Positivity.knots(unit.symbols).map(unit.symbols(_).name)

  private def positive(source: String): Unit = assertEquals(knots(source), Set.empty, source)

  test("a direct occurrence, a tuple field and a non-recursive function field are strictly positive"):
    positive("data L:\n    E\n    C(h: u64, t: L)\n")
    positive("data Twin:\n    MkTwin(pair: (Twin, u64))\n")
    positive("data Handler:\n    H(f: u64 -> u64)\n")

  test("an occurrence in the codomain of an arrow is strictly positive when the domain is not recursive"):
    positive("data Tree:\n    Leaf\n    Branch(children: u64 -> Tree)\n")

  test("a positive data type applied to the group and mutual positive recursion are strictly positive"):
    positive("data Rose of A:\n    Rose(v: A, kids: List of (Rose of A))\n")
    positive("data Box of A:\n    Box(v: A)\n\ndata UsesBox:\n    U(b: Box of UsesBox)\n")
    positive("data Even:\n    Zero\n    Succ(o: Odd)\n\ndata Odd:\n    Next(e: Even)\n")

  test("an occurrence in an arrow's domain, at any depth, or in its effect row is a knot"):
    assertEquals(knots("data Rec:\n    R(f: Rec -> u64)\n"), Set("f"))
    assertEquals(knots("data Cont:\n    C(k: (Cont -> u64) -> u64)\n"), Set("k"))
    assertEquals(knots("data Rec:\n    R(f: u64 -> u64 with Fail of Rec)\n"), Set("f"))
    assertEquals(knots("data A:\n    MkA(f: B -> u64)\n\ndata B:\n    MkB(a: A)\n"), Set("f"))

  test("an argument of a data type that is not strictly positive there, or of a type variable, is a knot"):
    val source = "data Neg of X:\n    MkNeg(f: X -> u64)\n\ndata Bad:\n    MkBad(n: Neg of Bad)\n"
    assertEquals(knots(source), Set("n"))
    assertEquals(knots("data Bad:\n    Mk(f: F of Bad)\n"), Set("f"))

  test("an abstract type constructor applied to the group is a knot"):
    /** The Namer never stores an `AppliedVar` in a field, so the table is built directly. */
    val (withData, data) =
      SymbolTable.empty.enter("Bad", SymbolId.Root, SymKind.Data, Type.UnitType, Span.NoSpan)
    val (withVariant, variant) = withData.enter("Mk", data, SymKind.Variant, Type.UnitType, Span.NoSpan)
    def over(t: Type) =
      Positivity.knots(withVariant.enter("f", variant, SymKind.Field, Type.AppliedVar(0, List(t)), Span.NoSpan)._1)
    assert(over(Type.TypeRef(data, Nil)).nonEmpty)
    assertEquals(over(Type.PrimType("u64")), Set.empty)

  test("an operation whose result performs its effect is a knot, a parameter that performs it is none"):
    assertEquals(knots("effect Ask:\n    fn ask -> (() -> u64 with Ask)\n"), Set("ask"))
    positive("effect Fork:\n    fn fork(f: () -> u64 with Fork) -> u64\n")
    assertEquals(knots("effect Ask:\n    fn put(f: (() -> u64 with Ask) -> u64) -> u64\n"), Set("put"))
    assertEquals(knots("effect Ask:\n    fn put(fs: List of (() -> u64 with Ask)) -> u64\n"), Set("put"))
    val two = "effect A:\n    fn a -> (() -> u64 with B)\n\neffect B:\n    fn b -> (() -> u64 with A)\n"
    assertEquals(knots(two), Set("a", "b"))

  test("a field whose function performs an effect that gives the data type is the knot, not the operation"):
    assertEquals(knots("data D:\n    D(f: () -> u64 with Ask)\n\neffect Ask:\n    fn ask -> D\n"), Set("f"))

  test("a field typed by a capability is a knot where a data type that satisfies it is not strictly positive"):
    val foo = "cap Foo:\n    fn run(p: Part) -> u64\n\ndata D:\n    D(x: is Foo of D)\n\n"
    val held =
      "data Neg of X:\n    N(f: X -> u64)\n\nNeg satisfies Foo:\n    fn run(p: X) = match self:\n        Neg.N(f) => f(p)\n"
    assertEquals(knots(foo + held), Set("x"))
    positive(foo + "data Box of X:\n    B(v: X)\n\nBox satisfies Foo:\n    fn run(p: X) = 1\n")

  test("a function of a capability in a data type that satisfies it is a knot"):
    val runs = "cap Runs:\n    fn go -> u64\n\ndata Pack of X:\n    P(f: X -> u64)\n\n"
    val w = "data W:\n    W(p: Pack of (is Runs))\n\nW satisfies Runs:\n    fn go -> u64 = 1\n"
    assertEquals(knots(runs + w), Set("p"))
    positive(runs + w.replace("Pack of", "List of"))

  /** The errors of `fn a`, whose parameter `x` holds a function of its own type in the field `f`. */
  private def uses(body: String, ret: String = "u64"): List[DiagCode] =
    val data = "data F(f: F -> u64, n: u64)\n\n"
    val source = s"${data}fn a(x: F) -> $ret =\n" + body.linesIterator.map("    " + _).mkString("", "\n", "\n")
    Compiler.compile(CompilationUnit(SourceFile.fromString("<test>.fixed", source))).diagnostics
      .filter(_.isError).map(_.code).toList.distinct

  test("Rule 7.4.n, item 4: what takes the function out performs `Diverge`, and nothing else does"):
    List(
      "match x:\n    F.F(_f, n) => n",
      "match x:\n    F { f: g, n: n } => g(x).wrappingAdd(n)",
      "let F.F(g, _) = x\ng(x)",
      "let g = x.f()\nx.n",
      "x.fold((_f, n) -> n)"
    ).foreach(body => assertEquals(uses(body), List(DiagCode.E080), body))
    List("match x:\n    F.F(_, n) => n", "match x:\n    F { n: n, .. } => n", "x.n").foreach(body =>
      assertEquals(uses(body), Nil, body)
    )
    assertEquals(uses("F.F((_y) -> 1, x.n)", "F"), Nil, "built")
    assertEquals(uses("[x]", "List of F"), Nil, "passed on")

  test("Rule 7.4.n, item 5: the hint names each knot"):
    val source = "data F:\n    F(f: F -> u64)\n\ndata G:\n    G(g: G -> u64)\n\n" +
      "fn a(x: F) -> u64 =\n    match x:\n        F.F(f) => f(x)\n"
    val found = Compiler.compile(CompilationUnit(SourceFile.fromString("<test>.fixed", source))).diagnostics
    assertEquals(found.map(_.code).toList, List(DiagCode.E080))
    assert(found.flatMap(_.suggestion).exists(h => h.contains("`F.f` or `G.g`")), found)

  test("the prelude has no knot"):
    positive("fn f() -> u64 = 0\n")
