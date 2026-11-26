package fixed.prover

import fixed.compileCode
import fixed.util.DiagCode

/** Props through the static prover, right after the typer (`spec/properties.md` Rule P7.1). */
class PropsSuite extends munit.FunSuite:

  private def compile(
      props: List[String],
      steps: Long = Prover.defaultBudget,
      members: List[String] = Nil,
      extendsCaps: String = "",
      requireProved: Boolean = false
  ) =
    val head = if extendsCaps.isEmpty then "cap Checked:" else s"cap Checked extends $extendsCaps:"
    val code = ((head :: members.map("    " + _)) ++ props.map("    " + _))
      .mkString("", "\n", "\nfn main() -> () = ()\n")
    compileCode(code, steps, requireProved)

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

  test("Rule P4.2: a prop body's integers are mathematical, so a prop about overflow states its bounds"):
    val r = results(
      "prop grows: forall (x: u8) -> x + 1 > x",
      "prop negMin: forall (x: i64) -> -x != 5 || x == -5",
      "prop neg: forall (x: i64) -> -(-x) == x",
      "prop bounded: forall (x: u8) -> x + 1 <= 255",
      "prop guarded: forall (x: u8) suchThat x < 255 -> x + 1 <= 255",
      "prop constant: forall (x: i8) -> x < 64 * 2"
    )
    List("grows", "negMin", "neg", "guarded", "constant").foreach(n =>
      assert(isProved(r(n)), n -> r(n))
    )
    assertEquals(r("bounded"), Result.Refuted(Map("x" -> BigInt(255)), r("bounded").steps))
    val unit = compile(List("prop bounded: forall (x: u8) -> x + 1 <= 255"))
    assertEquals(unit.diagnostics.map(_.message), List("prop failed: Checked.bounded; counterexample: x = 255"))
    assertEquals(unit.goals.size, compile(List("prop t: true")).goals.size, "a prop body gives no range goal")

  test(
    "Rule P6.2: `implies` is proved, refuted with a counterexample, and evaluates its right operand only when the left holds"
  ):
    val r = results(
      "prop weaker: forall (x: u8) -> x > 3 implies x > 2",
      "prop stronger: forall (x: u8) -> x > 2 implies x > 3",
      "prop guarded: forall (x: u8, d: u8) -> d != 0 implies x / d <= x",
      "prop shortAnd: forall (x: u8, d: u8) -> d != 0 && x / d <= x || d == 0",
      "prop shortOr: forall (x: u8, d: u8) -> d == 0 || x / d <= x",
      "prop chain: forall (a: bool, b: bool) -> a implies b implies a"
    )
    List("weaker", "guarded", "shortAnd", "shortOr", "chain").foreach(n => assert(isProved(r(n)), n -> r(n)))
    assertEquals(r("stronger"), Result.Refuted(Map("x" -> BigInt(3)), r("stronger").steps))
    val unguarded = compile(List("prop unguarded: forall (x: u8, d: u8) -> x <= 255 implies x / d <= x")).diagnostics
    assertEquals(
      unguarded.map(_.message),
      List("prop failed: Checked.unguarded; counterexample: x = 255, d = 0 (a division by zero)")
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
      "prop free: forall (x: u8) -> x <= limit" -> DiagCode.T001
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

  test("E102 stops the compile before quantity inference; the count names proved, open and failed props"):
    val failed = compile(List("prop bounded: forall (x: u8) -> x + 1 <= 255", "prop ofSelf: forall (s: Self) -> true"))
    assert(failed.hasErrors && failed.quantities.isEmpty)
    assertEquals(fixed.Main.props(failed), "props: 0 proved, 0 assumed, 1 open, 1 failed")
    assertEquals(fixed.Main.exitCode(failed.diagnostics), 11, "a failed prop is class 11 (Rule RP5.5)")
    val typeError = compileCode("fn f() -> u64 = true\n")
    assertEquals(fixed.Main.exitCode(failed.diagnostics ++ typeError.diagnostics), 6, "a type error ranks first")
    val passed = compile(List("prop fits: forall (x: u8) -> x <= 255", "prop k: forall (x: i8) -> x * (2 - 1) == x"))
    assert(!passed.hasErrors && passed.quantities.isDefined)
    assertEquals(fixed.Main.props(passed), "props: 2 proved, 0 assumed, 0 open, 0 failed")

  test(
    "Rule P7.1, step 4: `assume prop` is assumed when open or refuted (W109), proved with W108; E106 under --require-proved"
  ):
    val props = List(
      "assume prop openAssume: forall (s: Self) -> true",
      "assume prop provedAssume: forall (x: u8) -> x <= 255",
      "assume prop refutedAssume: forall (x: u8) -> x < 10",
      "prop plain: forall (s: Self) -> true"
    )
    val unit = compile(props)
    assertEquals(
      unit.props.map(v => v.name.stripPrefix("Checked.") -> v.status),
      List(
        "openAssume" -> PropStatus.Assumed,
        "provedAssume" -> PropStatus.Proved,
        "refutedAssume" -> PropStatus.Assumed,
        "plain" -> PropStatus.Open
      )
    )
    assertEquals(
      unit.diagnostics.map(d => (d.code, d.message)),
      List(
        (DiagCode.W108, "prop Checked.provedAssume is proved; `assume` is unnecessary"),
        (DiagCode.W109, "assumed prop Checked.refutedAssume has a counterexample: x = 255")
      )
    )
    assert(!unit.hasErrors && unit.quantities.isDefined, "an assumed counterexample is a warning")
    assertEquals(fixed.Main.props(unit), "props: 1 proved, 2 assumed, 1 open, 0 failed")
    val strict = compile(props :+ "prop bad: forall (x: u8) -> x < 10", requireProved = true)
    assertEquals(
      strict.diagnostics.filter(_.code == DiagCode.E106).map(_.message),
      List(
        "prop Checked.openAssume is not proved (status: assumed)",
        "prop Checked.refutedAssume is not proved (status: assumed)",
        "prop Checked.plain is not proved (status: open)"
      )
    )
    assert(strict.diagnostics.exists(_.code == DiagCode.E102), "a failed prop is E102, never E106")
    assert(strict.diagnostics.exists(_.code == DiagCode.W108), "W108 and W109 stay beside E106")
    assert(strict.diagnostics.exists(_.code == DiagCode.W109))
    assertEquals(fixed.Main.exitCode(strict.diagnostics), 11, "Rule RP5.5: class 11 ranks before class 20")

  test("Rule P4.2: division and modulo in props truncate toward zero and are defined where the divisor is not zero"):
    val r = results(
      "prop half: forall (x: u8) -> x / 2 <= x",
      "prop trunc: forall (x: i8) -> x == -7 implies x / 2 == -3",
      "prop remainder: forall (x: u8, d: u8) -> d >= 1 implies x % d < d",
      "prop divZero: forall (x: u8, d: u8) -> x / d <= x",
      "prop minDiv: forall (x: i8) -> x < 0 implies x / -1 > 0"
    )
    List("half", "trunc", "remainder").foreach(n => assert(isProved(r(n)), n -> r(n)))
    r("divZero") match
      case Result.Refuted(values, _) => assertEquals(values("d"), BigInt(0))
      case other                     => fail(s"expected a counterexample, got $other")
    assert(isProved(r("minDiv")), "MIN / -1 is a mathematical value")
    val unit = compile(List("prop divZero: forall (x: u8, d: u8) -> x / d <= x"))
    val divZero = r("divZero") match
      case Result.Refuted(values, _) => s"x = ${values("x")}, d = 0"
      case other                     => fail(s"expected a counterexample, got $other")
    assertEquals(
      unit.diagnostics.map(_.message),
      List(s"prop failed: Checked.divZero; counterexample: $divZero (a division by zero)")
    )

  test("if and let in props: a branch is evaluated only when taken, a let where it stands (Rules P6.2, P6.2.a)"):
    val r = results(
      "prop abs: forall (x: i8) -> (if x >= 0: x else: -x) >= 0",
      "prop branch: forall (x: u8, d: u8) -> (if d == 0: 0 else: x / d) <= x",
      "prop letHalf: forall (x: u8) ->\n        let y = x / 2\n        y <= x",
      "prop letDiv: forall (x: u8, d: u8) ->\n        let q = x / d\n        d != 0 implies q <= x"
    )
    List("abs", "branch", "letHalf").foreach(n => assert(isProved(r(n)), n -> r(n)))
    r("letDiv") match
      case Result.Refuted(values, _) => assertEquals(values("d"), BigInt(0))
      case other                     => fail(s"expected a counterexample, got $other")

  test("uninterpreted calls: congruence is proved, a non-congruence stays open, Self's comparisons are its own"):
    val members = List("fn hash(x: u8) -> u8", "fn f(x: Self) -> Self")
    val r = resultsExtending(
      members,
      "Eq",
      "prop cong: forall (a: u8, b: u8) -> a == b implies hash(a) == hash(b)",
      "prop nonCong: forall (a: u8, b: u8) -> a != b implies hash(a) == hash(b)",
      "prop selfCong: forall (a: Self, b: Self) -> a == b implies f(a) == f(b)",
      "prop selfSame: forall (a: Self, b: Self) -> a == b implies a == b"
    )
    assert(isProved(r("cong")), r("cong"))
    assertEquals(r("nonCong"), Result.Open("countermodel has uninterpreted symbols", r("nonCong").steps))
    assertEquals(
      r("selfCong"),
      Result.Open("countermodel has uninterpreted symbols", r("selfCong").steps),
      "Self's == is its own, not the prover's equality"
    )
    assert(isProved(r("selfSame")), r("selfSame"))

  test("compile-time finite enumeration decides small finite domains (Rule P7.3)"):
    val r = results(
      "prop square: forall (x: u8) -> x < 16 implies x * x <= 255",
      "prop squareBad: forall (x: u8) -> x <= 16 implies x * x <= 255"
    )
    assertEquals(r("square"), Result.Proved(256))
    assertEquals(r("squareBad"), Result.Refuted(Map("x" -> BigInt(16)), 17))
