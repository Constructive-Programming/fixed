package fixed.core

import fixed.util.SourceFile
import fixed.{CompilationUnit, Compiler}

/** The count of `spec/reports.md` §4, both its arithmetic (Rules RP4.1.a, RP4.1.a.1, RP4.1.a.2,
  * RP4.1.b) and every worked example of §4.1.3, counted from a compiled unit's symbol table.
  */
class CardinalitySuite extends munit.FunSuite:

  private val program: String =
    """use std.io.Console
      |
      |effect Fail of E:
      |    fn fail(error: E) -> !
      |
      |data TwoStrings:
      |    First(value: String)
      |    Second(value: String)
      |
      |data StringPair:
      |    Pair(left: String, right: String)
      |
      |data StringTriple:
      |    Triple(first: String, second: String, third: String)
      |
      |fn boolArg(x: bool) -> () = ()
      |fn stringArg(x: String) -> () = ()
      |fn twoStringsArg(x: TwoStrings) -> () = ()
      |fn stringPairArg(x: StringPair) -> () = ()
      |fn stringTripleArg(x: StringTriple) -> () = ()
      |fn boolStringArg(x: (bool, String)) -> () = ()
      |fn maybePairArg(x: (Maybe of String, Maybe of String)) -> () = ()
      |fn boolToStringArg(x: bool -> String) -> () = ()
      |fn stringToBoolArg(x: String -> bool) -> () = ()
      |fn stringToStringArg(x: String -> String) -> () = ()
      |fn i64ToStringArg(x: i64 -> String) -> () = ()
      |fn boolBoolConsoleArg(x: bool -> bool with Console) -> () = ()
      |fn boolBoolConsoleDivergeArg(x: bool -> bool with Console + Diverge) -> () = ()
      |fn stringBoolConsoleArg(x: String -> bool with Console) -> () = ()
      |fn listNeverArg(x: List of !) -> () = ()
      |fn listBoolArg(x: List of bool) -> () = ()
      |fn listStringArg(x: List of String) -> () = ()
      |fn natArg(x: Nat) -> () = ()
      |fn natPairArg(x: (Nat, Nat)) -> () = ()
      |fn boolDivergeArg(x: bool -> bool with Diverge) -> () = ()
      |fn boolFailArg(x: bool -> bool with Fail of String) -> () = ()
      |""".stripMargin

  private lazy val unit: CompilationUnit =
    Compiler.compile(CompilationUnit(SourceFile.fromString("<cardinality>", program)))

  private def paramType(name: String): Type =
    assertEquals(unit.diagnostics.filter(_.isError), Nil, name)
    val sym = unit.symbols.scope.getOrElse(name, fail(s"$name is not in scope"))
    unit.symbols(sym).info match
      case Type.ArrowType(Type.TupleType(List(t)), _, _) => t
      case other                                         => fail(s"$name has type ${unit.symbols.render(other)}")

  private def rendered(name: String): String =
    Cardinality.ofType(unit.symbols, paramType(name)).getOrElse(fail(s"$name has no closed count")).render

  test("Rule RP4.1.a.1: counts compare lexicographically by (ε₀, ωⁿ, ω, finite)"):
    assert(Count.OmegaN > Count.Omega + Count.Omega)
    assert(Count.Eps0 + Count.One > Count.Eps0)
    assert(Count.Eps0 + Count.Eps0 > Count.Eps0)
    assert(Count.finite(4) * Count.Eps0 > Count.finite(3) * Count.Eps0)
    assert(Count.finite(5) > Count.finite(4))
    assertEquals(Count.finite(3).compare(Count.finite(3)), 0)

  test("Rule RP4.1.a.2: rendering omits zero terms and a coefficient of one"):
    val forms = List(
      Count.Zero -> "0",
      Count.One -> "1",
      Count.Omega -> "ω",
      Count.Omega + Count.Omega -> "2ω",
      Count.OmegaN -> "ωⁿ",
      Count.OmegaN + Count.OmegaN -> "2ωⁿ",
      Count.Eps0 -> "ε₀",
      Count.Eps0 + Count.Eps0 -> "2ε₀",
      Count.OmegaN + Count.Omega + Count.Omega + Count.One -> "ωⁿ + 2ω + 1",
      Count.Eps0 + Count.Omega + Count.finite(3) -> "ε₀ + ω + 3",
      Count.finite(256) -> "256"
    )
    forms.foreach { case (count, text) => assertEquals(count.render, text) }

  test("Rule RP4.1.b: addition is the natural sum"):
    assertEquals(Count.One + Count.Omega, Count.Omega + Count.One)
    assertEquals(
      (Count.Eps0 + Count.One) + (Count.Omega + Count.finite(3)),
      Count.Eps0 + Count.Omega + Count.finite(4)
    )
    assertEquals(Count.Zero + Count.Omega, Count.Omega)
    assertEquals(Count.Zero * Count.Eps0, Count.Zero)
    assertEquals(Count.One * Count.Eps0, Count.Eps0)

  test("Rule RP4.1.b: multiplication is bilinear over the tier table"):
    val twoOmega = Count.Omega + Count.Omega
    val threeOmega = Count.Omega + Count.Omega + Count.Omega
    assertEquals(twoOmega * threeOmega, Count.OmegaN * Count.finite(6))
    assertEquals(Count.OmegaN * Count.Omega, Count.OmegaN)
    assertEquals((Count.OmegaN + Count.Omega) * Count.Omega, Count.OmegaN + Count.OmegaN)
    assertEquals(twoOmega * (Count.Eps0 + Count.Eps0 + Count.Eps0), Count.Eps0 * Count.finite(6))
    assertEquals(Count.Eps0 * Count.Eps0, Count.Eps0)
    assertEquals(Count.One * Count.Omega, Count.Omega)
    assertEquals(Count.Omega * Count.One, Count.Omega)

  test("Rule RP4.1.b: powers follow the identities and the tier table"):
    val onePlusOmega = Count.One + Count.Omega
    val bases = List(Count.Zero, Count.One, Count.Omega, Count.OmegaN, Count.Eps0, onePlusOmega)
    bases.foreach(x => assertEquals(x.pow(Count.Zero), Count.One))
    bases.foreach(x => assertEquals(x.pow(Count.One), x))
    assertEquals(Count.Zero.pow(Count.Omega), Count.Zero)
    assertEquals(Count.One.pow(Count.Omega), Count.One)
    assertEquals(Count.finite(2).pow(Count.Omega), Count.Omega)
    assertEquals(Count.Omega.pow(Count.Omega), Count.Eps0)
    assertEquals(Count.Omega.pow(Count.finite(2)), Count.OmegaN)
    assertEquals(Count.Omega.pow(Count.finite(64)), Count.OmegaN)
    assertEquals(Count.OmegaN.pow(Count.finite(3)), Count.OmegaN)
    assertEquals(Count.Eps0.pow(Count.finite(3)), Count.Eps0)
    assertEquals(onePlusOmega.pow(Count.finite(2)), Count.OmegaN + Count.Omega + Count.Omega + Count.One)
    assertEquals(Count.finite(2).pow(Count.finite(10)), Count.finite(1024))
    assertEquals(Count.Omega.pow(Count.finite(BigInt(1) << 64)), Count.OmegaN)

  test("a finite count exposes its exact value for compile-time enumeration (Rule P7.3)"):
    assertEquals(Count.finite(7).asFinite, Some(BigInt(7)))
    assertEquals(Count.Omega.asFinite, None)
    assert(Count.finite(0).isFinite)
    assert(!(Count.Omega + Count.One).isFinite)

  test("Rule RP4.1.c: every worked example of spec/reports.md §4.1.3"):
    val examples = List(
      "boolArg" -> "2",
      "stringArg" -> "ω",
      "twoStringsArg" -> "2ω",
      "stringPairArg" -> "ωⁿ",
      "stringTripleArg" -> "ωⁿ",
      "boolStringArg" -> "2ω",
      "maybePairArg" -> "ωⁿ + 2ω + 1",
      "boolToStringArg" -> "ωⁿ",
      "stringToBoolArg" -> "ω",
      "stringToStringArg" -> "ε₀",
      "i64ToStringArg" -> "ωⁿ",
      "boolBoolConsoleArg" -> "4ε₀",
      "boolBoolConsoleDivergeArg" -> "9ε₀",
      "stringBoolConsoleArg" -> "ε₀",
      "listNeverArg" -> "1",
      "listBoolArg" -> "ω",
      "listStringArg" -> "ε₀",
      "natArg" -> "ω",
      "natPairArg" -> "ωⁿ"
    )
    examples.foreach { case (name, expected) => assertEquals(rendered(name), expected, name) }

  test("Rule RP4.1: abortive outcomes add to the result and a resuming operation contributes ε₀"):
    assertEquals(rendered("boolDivergeArg"), "9")
    assertEquals(rendered("boolFailArg"), "ωⁿ + 4ω + 4")
