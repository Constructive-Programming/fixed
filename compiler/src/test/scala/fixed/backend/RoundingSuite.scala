package fixed.backend

import fixed.compileCode
import fixed.diagnostics.DiagCode

/** The effect `Rounding` (`spec/effects.md` Rule E3.6.k): what performs it, how a program marks a value and answers for
  * one, where the mark counts for nothing, that it costs nothing, and what it decides (`spec/type_system.md` Rule
  * 6.5.5.a).
  */
class RoundingSuite extends munit.FunSuite, EmitHarness:

  /** The effects that `code` performs and does not declare. */
  private def missing(code: String): Set[String] =
    val ds = compileCode(code).diagnostics.filter(_.isError)
    assert(ds.forall(_.code == DiagCode.E080), (code, ds))
    ds.map(_.message.split(' ')(1)).toSet

  private val rounds = List(
    "x: f64" ->
      List("x + 1.0", "x - x", "x * x", "x / 2.0", "x.add(x)", "x.div(x)", "x.sqrt()", "x.sin()", "x.toF32()"),
    "x: f32" -> List("x + 1.0", "x.exp()", "x.log()", "x.cos()", "x.checkedMul(x)"),
    "x: Decimal64" -> List(
      "x / x",
      "x.checkedAdd(x)",
      "x.roundTo(2)",
      "Decimal64.fromF64(0.5)",
      "Decimal64.fromI64(10000000000000001)",
      "Decimal64.fromDecimal(1, -399)"
    ),
    "x: String" -> List("f64.parse(x)", "Decimal64.parse(x)"),
    "x: u64" -> List(
      "x.toF64()",
      "x.toF32()",
      "f64.fromI64(x.toI64())",
      "Decimal64.fromU64(x)",
      "(x % 9007199254740994).toF64()",
      "f32.fromI64(16777217)"
    ),
    "x: i32" -> List("x.toF32()"),
    "x: T is Numeric" -> List("x + x", "x.checkedDiv(x)", "x + 1"),
    "x: T is Decimal" -> List("T.fromU64(7)", "x.toF64()"),
    "x: T is ToFloat" -> List("x.toF32()")
  )

  private val exact = List(
    "x: f64" -> List(
      "-x",
      "x % 2.0",
      "x.abs()",
      "x.floor()",
      "x < 1.0",
      "x.truncateToI64()",
      "x.toF64()",
      "x.show()",
      "x.fixed(2)",
      "x.scientific(2)",
      "f64.pi",
      "0.1",
      "x.wrappingAdd(x)",
      "x.saturatingMul(x)",
      "x.ordered()"
    ),
    "x: f32" -> List("x.toF64()", "-x"),
    "x: Decimal64" -> List("-x", "x % x", "x == x", "x.show()", "x.toI64()"),
    "x: String" -> List("BigDecimal.parse(x)", "i64.parse(x)"),
    "x: BigDecimal" -> List("BigDecimal.fromU64(7)", "x.show()"),
    "x: u32" -> List("x.toF64()"),
    "x: u16" -> List("x.toF32()", "x.toF64()"),
    "x: u64" -> List(
      "x + x",
      "x / 3",
      "x.checkedMul(x)",
      "(x % 9007199254740993).toF64()",
      "if x < 16777217: x.toF32() else: 0.5",
      "f32.fromI64(-16777216)",
      "Decimal64.fromU64(x % 10000000000000001)",
      "Decimal64.fromI64(-10000000000000000)",
      "Decimal64.fromDecimal(1999, -2)"
    ),
    "x: T is Numeric" -> List("-x", "x % x", "x.wrappingMul(x)")
  )

  test("Rule E3.6.k: what performs Rounding, and what does not"):
    for (all, performs) <- List(rounds -> true, exact -> false); (parameter, uses) <- all; use <- uses do
      val code = s"fn f($parameter) -> () =\n    let _ = $use\n    ()\n"
      assertEquals(missing(code).contains("Rounding"), performs, code)

  test("Rule E3.6.k: a proof that a value is exact removes Rounding, also at a call and for a program's own type"):
    val float = "fn float(n: i64) -> f64 with Rounding = n.toF64()\n"
    assertEquals(missing(float + "fn f(n: i64) -> f64 = if 0 <= n && n < 1000: float(n) else: 0.0\n"), Set.empty)
    assertEquals(missing(float + "fn f(n: i64) -> f64 = if n < 1000: float(n) else: 0.0\n"), Set("Rounding"))
    val cents = "data Cents:\n    Cents(value: i64)\n\nfn half(c: Cents) -> Cents with Rounding =\n" +
      "    if c.value % 2 == 0: Cents.Cents(c.value / 2) else: rounded(Cents.Cents(c.value / 2))\n\n"
    assertEquals(missing(cents + "fn f(c: Cents) -> Cents = if c.value % 2 == 0: half(c) else: c\n"), Set.empty)
    assertEquals(missing(cents + "fn f(c: Cents) -> Cents = half(c)\n"), Set("Rounding"))

  test("Rule E3.6.k, items 1 to 3: a requirement without it admits no body that rounds; rounded, nearest"):
    val celsius = "data Celsius:\n    Celsius(value: f64)\n\nCelsius satisfies Show:\n    fn show -> String = "
    val shown = "self.value * 1.8 + 32.0"
    assertEquals(missing(s"$celsius($shown).show()\n"), Set("Rounding"))
    assertEquals(missing(s"${celsius}nearest(() -> $shown).show().concat(\" F\")\n"), Set.empty)
    assertEquals(missing("fn half(x: u64) -> u64 = rounded(x / 2)\n"), Set("Rounding"))
    assertEquals(missing("fn f(x: u64) -> u64 = nearest(() -> rounded(x) + x)\n"), Set("Overflow"), "the rest stays")
    val passed = "fn twice(f: f64 -> f64 with E, x: f64) -> f64 with E = f(f(x))\n"
    assertEquals(missing(s"${passed}fn g(x: f64) -> f64 = twice((y) -> y / 3.0, x)\n"), Set("Rounding"))

  test("Rule E3.6.k, item 4: a prop, an invariant, a constant and a lane take no mark"):
    val quiet = List(
      "prop p: forall (a: f64) -> (a + a).ieeeEq(2.0 * a)\n",
      "data D:\n    D(x: f64)\n    prop near: (self.x * 2.0).ieeeLt(9.0)\n",
      "let third: f64 = 1.0 / 3.0\nfn f() -> f64 = third\n"
    )
    quiet.foreach(code => assertEquals(missing(code), Set.empty, code))
    val lane = "fn g(x: f64, _y: f64) -> f64 = x\nfn f(x: f64) -> f64 with Rounding = par g(x / 3.0, x.sin())\n"
    assertEquals(compileCode(lane).diagnostics, Nil)

  test("Rule E3.6.k: a value is the same with and without the mark, and no evidence is passed for it"):
    val bodies = List(
      " with Rounding" -> "x / 4.0 + 1.0",
      " with Rounding" -> "rounded(x / 4.0) + 1.0",
      "" -> "nearest(() -> x / 4.0 + 1.0)"
    )
    bodies.zipWithIndex.foreach { case ((row, body), i) =>
      val code = s"use std.io.Console\n\nfn f(x: f64) -> f64$row = $body\n\n" +
        "fn main() -> () with Console + Rounding = Console.printLine(f(2.0).show())\n"
      check(s"rounding$i", code, "1.5\n")
      assert(ir(s"rounding$i", code, Mode.Default).contains("double @\"fx_u_f\"(double %x"), "one parameter")
    }

  /** Two types for `is Mean`: one keeps both numbers, the other has `near` for a body. */
  private def means(near: String, of: String = "Mean") =
    "use std.io.Console\n\ncap Mean:\n    Self.fn of2(a: f64, b: f64) -> Self with Rounding\n    fn text -> String\n\n" +
      "data Exact:\n    Exact(a: f64, b: f64)\n\ndata Near:\n    Near(m: f64)\n\nExact satisfies Mean:\n" +
      "    Self.fn of2(a: f64, b: f64) -> Exact = Exact.Exact(a, b)\n    fn text -> String = self.a.show()\n\n" +
      s"Near satisfies Mean:\n    Self.fn of2(a: f64, b: f64) -> Near = Near.Near($near)\n" +
      s"    fn text -> String = self.m.show()\n\nfn mean(a: f64, b: f64) -> is Mean with Rounding = $of.of2(a, b)\n\n" +
      "fn main() -> () with Console + Rounding = Console.printLine(mean(1.0, 2.0).text())\n"

  private def problems(code: String) =
    Backend.build(Native.compiled("<unit>", code)).fold(identity, _ => Nil).filter(_.isError)

  test("Rule 6.5.5.a: a capability of the program has two candidates, one of which rounds: E064"):
    val found = problems(means("(a + b) / 2.0"))
    assertEquals(found.map(_.code), List(DiagCode.E064))
    assert(found.head.message.contains("(Exact, Near)"), found.head.message)
    assertEquals(problems(means("a")).map(_.code).filter(_ == DiagCode.E064), Nil, "neither rounds")
    assertEquals(problems(means("(a + b) / 2.0", "Near")), Nil, "the body chooses")

end RoundingSuite
