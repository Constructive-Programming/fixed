package fixed.prover

import fixed.compileCode
import fixed.util.DiagCode

/** Props through the static prover, right after the typer (`spec/properties.md` Rule P7.1). */
class PropsSuite extends munit.FunSuite:

  private def compile(
      props: List[String],
      steps: Long = Prover.defaultBudget,
      members: List[String] = Nil,
      extendsCaps: String = ""
  ) =
    val head = if extendsCaps.isEmpty then "cap Checked:" else s"cap Checked extends $extendsCaps:"
    val code = ((head :: members.map("    " + _)) ++ props.map("    " + _))
      .mkString("", "\n", "\nfn main() -> () = ()\n")
    compileCode(code, steps)

  /** The results by prop name, after checking that a second compile gives the same results, steps included. */
  private def results(props: String*): Map[String, Result] = checked(Nil, "", props.toList)

  private def resultsExtending(members: List[String], extendsCaps: String, props: String*): Map[String, Result] =
    checked(members, extendsCaps, props.toList)

  private def checked(members: List[String], extendsCaps: String, props: List[String]): Map[String, Result] =
    val unit = compile(props, members = members, extendsCaps = extendsCaps)
    assertEquals(compile(props, members = members, extendsCaps = extendsCaps).props, unit.props)
    unit.props.map(v => v.name.stripPrefix("Checked.") -> v.result).toMap

  private def isProved(r: Result) = r match
    case _: Result.Proved => true
    case _                => false

  test("a prop in the fragment is proved, refuted with E102 and its counterexample, or left open by the budget"):
    val fits = "prop fits: forall (x: u8) suchThat x <= 150 -> x + 100 <= 255"
    val r = results(fits, "prop tooMuch: forall (x: u8) suchThat x <= 140 -> x + 100 < 240")
    assert(isProved(r("fits")), r)
    assertEquals(r("tooMuch"), Result.Refuted(Map("x" -> BigInt(140)), r("tooMuch").steps))
    val unit = compile(List(fits, "prop tooMuch: forall (x: u8) suchThat x <= 140 -> x + 100 < 240"))
    assertEquals(
      unit.diagnostics.map(d => (d.code, d.message)),
      List((DiagCode.E102, "prop failed: Checked.tooMuch; counterexample: x = 140"))
    )
    assertEquals(compile(List(fits), steps = 0).props.map(_.result), List(Result.Open("budget exhausted", 0)))

  test("an operation that leaves its type's range is a counterexample, where it is evaluated (Rules P4.2, P5.4)"):
    val r = results(
      "prop wraps: forall (x: u8) -> x + 1 > x",
      "prop guarded: forall (x: u8) suchThat x < 255 -> x + 1 > x",
      "prop shortAnd: forall (x: u8) -> x < 200 && x + 55 <= 254 || x >= 200",
      "prop shortOr: forall (x: u8) -> x > 200 || x + 55 <= 255",
      "prop negMin: forall (x: i64) -> -x != 5 || x == -5",
      "prop neg: forall (x: i64) suchThat x > -9223372036854775808 -> -(-x) == x"
    )
    assertEquals(r("wraps"), Result.Refuted(Map("x" -> BigInt(255)), r("wraps").steps))
    assertEquals(r("negMin"), Result.Refuted(Map("x" -> VarType.I64.lo), r("negMin").steps))
    List("guarded", "shortAnd", "shortOr", "neg").foreach(n => assert(isProved(r(n)), n -> r(n)))
    val msg = compile(List("prop wraps: forall (x: u8) -> x + 1 > x")).diagnostics.map(_.message)
    assertEquals(
      msg,
      List("prop failed: Checked.wraps; counterexample: x = 255 (an integer operation leaves the range of its type)")
    )

  test(
    "Rule P6.2: `implies` is proved, refuted with a counterexample, and evaluates its right operand only when the left holds"
  ):
    val r = results(
      "prop weaker: forall (x: u8) -> x > 3 implies x > 2",
      "prop stronger: forall (x: u8) -> x > 2 implies x > 3",
      "prop guarded: forall (x: u8) -> x < 255 implies x + 1 > x",
      "prop chain: forall (a: bool, b: bool) -> a implies b implies a"
    )
    List("weaker", "guarded", "chain").foreach(n => assert(isProved(r(n)), n -> r(n)))
    assertEquals(r("stronger"), Result.Refuted(Map("x" -> BigInt(3)), r("stronger").steps))
    val unguarded = compile(List("prop unguarded: forall (x: u8) -> x <= 255 implies x + 1 > x")).diagnostics
    assertEquals(
      unguarded.map(_.message),
      List(
        "prop failed: Checked.unguarded; counterexample: x = 255 (an integer operation leaves the range of its type)"
      )
    )

  test("bool binders, bool equality, constants, and u64 at its top"):
    val r = results(
      "prop excluded: forall (a: bool, b: bool) -> (a == b) == (b == a) && (a || !a)",
      "prop closed: 2 * 3 + 1 == 7 || true",
      "prop top: forall (x: u64) -> x <= 18446744073709551615",
      "prop bool: forall (a: bool) -> a"
    )
    List("excluded", "top").foreach(n => assert(isProved(r(n)), n -> r(n)))
    assertEquals(r("closed"), Result.Open("a comparison of literals alone", 0))
    assertEquals(r("bool"), Result.Refuted(Map("a" -> BigInt(0)), r("bool").steps))
    assertEquals(
      compile(List("prop bool: forall (a: bool) -> a")).diagnostics.map(_.message),
      List("prop failed: Checked.bool; counterexample: a = false")
    )

  test("a prop outside the fragment stays open, without a prover step"):
    val r = results(
      "prop ofSelf: forall (s: Self) -> true",
      "prop unsignedNeg: forall (x: u8) -> -x <= 0",
      "prop shadow: forall (x: u8) -> forall (x: u8) -> x >= 0",
      "prop product: forall (x: u8, y: u8) -> x * y >= 0"
    )
    assertEquals(
      r,
      Map(
        "ofSelf" -> Result.Open("binder s of a type outside the fragment", 0),
        "unsignedNeg" -> Result.Open("UnaryOp is outside the fragment", 0),
        "shadow" -> Result.Open("a variable declared twice", 0),
        "product" -> Result.Open("product of two variables", 0)
      )
    )
    val rejected = List(
      "prop mixed: forall (x: u8, y: i8) -> x + y >= 0" -> DiagCode.T002,
      "prop wide: forall (x: u8) -> x <= 300" -> DiagCode.T023,
      "prop free: forall (x: u8) -> x <= limit" -> DiagCode.T001,
      "prop constant: forall (x: i8) -> true || x < 64 * 2" -> DiagCode.T025
    )
    rejected.foreach { (p, code) =>
      val unit = compile(List(p))
      assertEquals(unit.diagnostics.map(_.code), List(code), p)
      assertEquals(unit.props, Nil, p)
    }

  test("a binder hides a `let` of its name, so the prover does not read the `let`'s value for it"):
    val r = results("prop hidden: forall (y: u8) ->\n        let x = y - y\n        forall (x: u8) -> x == 0")
    r("hidden") match
      case Result.Refuted(values, _) => assert(values("x") != 0, values)
      case other                     => fail(s"expected a counterexample, got $other")

  test("props of data types, satisfactions and refinement bodies are found and named by their owner"):
    val code =
      """data Box:
        |    Box(v: u8)
        |    prop small: forall (x: i8) suchThat x < 60 && x > -60 -> x * 2 <= 120
        |cap Sized:
        |    fn size -> u64
        |Box satisfies Sized:
        |    fn size = 1
        |    prop sized: forall (x: u16) -> x >= 0
        |fn bounded() -> cap of i64 =
        |    prop low: forall (y: i32) -> y <= 2147483647
        |fn main() -> () = ()
        |""".stripMargin
    val unit = compileCode(code)
    assertEquals(unit.props.map(_.name), List("Box.small", "Box.Sized.sized", "bounded.low"))
    assert(unit.props.map(_.result).forall(isProved), unit.props)

  test("--prover-steps=N is taken from any position; a malformed one stays for the usage error"):
    assertEquals(
      fixed.Main.proverSteps(List("compile", "--prover-steps=500", "f.fixed")),
      (Some(500L), List("compile", "f.fixed"))
    )
    assertEquals(fixed.Main.proverSteps(List("--prover-steps=7", "f.fixed")), (Some(7L), List("f.fixed")))
    assertEquals(fixed.Main.proverSteps(List("f.fixed", "--prover-steps=7")), (Some(7L), List("f.fixed")))
    assertEquals(fixed.Main.proverSteps(List("f.fixed")), (None, List("f.fixed")))
    assertEquals(fixed.Main.proverSteps(List("--prover-steps=-1")), (None, List("--prover-steps=-1")))
    assertEquals(fixed.Main.proverSteps(List("--prover-steps=x")), (None, List("--prover-steps=x")))

  test("E102 stops the compile before quantity inference; the count names proved and open props"):
    val failed = compile(List("prop wraps: forall (x: u8) -> x + 1 > x", "prop ofSelf: forall (s: Self) -> true"))
    assert(failed.hasErrors && failed.quantities.isEmpty)
    assertEquals(fixed.Main.props(failed), "props: 0 proved, 1 open")
    assertEquals(fixed.Main.exitCode(failed.diagnostics), 11, "a failed prop is class 11 (Rule RP5.5)")
    val typeError = compileCode("fn f() -> u64 = true\n")
    assertEquals(fixed.Main.exitCode(failed.diagnostics ++ typeError.diagnostics), 6, "a type error ranks first")
    val passed = compile(List("prop fits: forall (x: u8) -> x <= 255", "prop k: forall (x: i8) -> x * (2 - 1) == x"))
    assert(!passed.hasErrors && passed.quantities.isDefined)
    assertEquals(fixed.Main.props(passed), "props: 2 proved, 0 open")

  test("division and modulo in props carry their range goals (Rule E3.6.d)"):
    val r = results(
      "prop half: forall (x: u8) -> x / 2 <= x",
      "prop trunc: forall (x: i8) -> x == -7 implies x / 2 == -3",
      "prop remainder: forall (x: u8, d: u8) -> d >= 1 implies x % d < d",
      "prop divZero: forall (x: u8, d: u8) -> x / d <= x",
      "prop minDiv: forall (x: i8) -> x / -1 == x / -1"
    )
    List("half", "trunc", "remainder").foreach(n => assert(isProved(r(n)), n -> r(n)))
    r("divZero") match
      case Result.Refuted(values, _) => assertEquals(values("d"), BigInt(0))
      case other                     => fail(s"expected a counterexample, got $other")
    assertEquals(r("minDiv"), Result.Refuted(Map("x" -> VarType.I8.lo), r("minDiv").steps))

  test("if and let in props, with short-circuiting range goals (Rules P6.2, P6.2.a)"):
    val r = results(
      "prop abs: forall (x: i8) -> (if x >= 0: x else: -x) >= 0",
      "prop absGuarded: forall (x: i8) -> x > -128 implies (if x >= 0: x else: -x) >= 0",
      "prop letHalf: forall (x: u8) ->\n        let y = x / 2\n        y <= x",
      "prop letWraps: forall (x: u8) ->\n        let y = x + 1\n        y > x"
    )
    assertEquals(r("abs"), Result.Refuted(Map("x" -> VarType.I8.lo), r("abs").steps))
    assert(isProved(r("absGuarded")), r("absGuarded"))
    assert(isProved(r("letHalf")), r("letHalf"))
    assertEquals(r("letWraps"), Result.Refuted(Map("x" -> BigInt(255)), r("letWraps").steps))

  test("uninterpreted calls: congruence is proved, a non-congruence stays open"):
    val members = List("fn hash(x: u8) -> u8", "fn f(x: Self) -> Self")
    val r = resultsExtending(
      members,
      "Eq",
      "prop cong: forall (a: u8, b: u8) -> a == b implies hash(a) == hash(b)",
      "prop nonCong: forall (a: u8, b: u8) -> a != b implies hash(a) == hash(b)",
      "prop selfCong: forall (a: Self, b: Self) -> a == b implies f(a) == f(b)"
    )
    assert(isProved(r("cong")), r("cong"))
    assertEquals(r("nonCong"), Result.Open("countermodel has uninterpreted symbols", r("nonCong").steps))
    assert(isProved(r("selfCong")), r("selfCong"))

  test("compile-time finite enumeration decides small finite domains (Rule P7.3)"):
    val r = results(
      "prop square: forall (x: u8) -> x < 16 implies x * x <= 255",
      "prop squareBad: forall (x: u8) -> x <= 16 implies x * x <= 255"
    )
    assertEquals(r("square"), Result.Proved(256))
    assertEquals(r("squareBad"), Result.Refuted(Map("x" -> BigInt(16)), 17))
