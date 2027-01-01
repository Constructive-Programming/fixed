package fixed.typer

import fixed.diagnostics.DiagCode

/** An integer literal outside the range of the type it takes is `T023` at the literal; a literal in a
  * variant pattern makes the case not cover its variant (`E091`).
  */
class LiteralRangeSuite extends munit.FunSuite, TyperTestSupport:

  private def diags(code: String) =
    typedUnit(code).diags.map(d => (d.code, d.span.start))

  private val decls = "fn byte(x: u8) -> u8 = x\nfn small(x: i8) -> i8 = x\n"

  test("each integer type's bounds, the most negative signed value, and types solved late"):
    val bad = List(
      "fn a() -> u8 = byte(256)\n" -> "256",
      "fn a() -> i8 = small(128)\n" -> "128",
      "fn a() -> i8 = small(-129)\n" -> "-129",
      "fn a() -> u8 = byte(-1)\n" -> "-1",
      "fn a() -> u64 = 18446744073709551616\n" -> "18446744073709551616",
      "fn a() -> i64 = 9223372036854775808\n" -> "9223372036854775808",
      "fn a() -> i64 = -9223372036854775809\n" -> "-9223372036854775809",
      "fn a() -> u8 =\n    let y = 300\n    byte(y)\n" -> "300",
      "fn a(x: N is Numeric) -> N with Arithmetic = x + 9223372036854775808\n" -> "9223372036854775808",
      "fn a(x: u8) -> u8 = match x:\n    300 => 1\n    _ => 2\n" -> "300",
      /** The sign is part of the literal: `-1` is checked at `u8`, whatever is applied to it. */
      "fn a() -> u8 = byte(-(-1))\n" -> "-1)"
    )
    bad.foreach((code, at) =>
      assertEquals(diags(decls + code), List((DiagCode.T023, (decls + code).indexOf(at))), code)
    )
    val good = List(
      "fn a() -> u8 = byte(255)\n",
      "fn a() -> i8 = small(-128)\n",
      "fn a() -> u64 = 18446744073709551615\n",
      "fn a() -> i64 = -9223372036854775808\n",
      "fn a() -> f32 = 100000000000\n",
      "fn a() -> u8 =\n    let y = 200\n    byte(y)\n"
    )
    good.foreach(code => assertEquals(diags(decls + code), Nil, code))

  test("a literal that is already a type mismatch is not also out of range"):
    val code = "fn a() -> String = 99999999999999999999\n"
    assertEquals(diags(code), List((DiagCode.T002, code.indexOf("9"))))

  test("a literal with a point calls `fromDecimal`: T010 where its type has none; it has any number of digits"):
    val none = "fn f(x: N is Numeric) -> N with Arithmetic = x * 0.5\n"
    assertEquals(
      typedUnit(none).diags.map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.T010, none.indexOf("0.5"), "N does not satisfy FromDecimal"))
    )
    val half = "fn half(x: N is Numeric + FromDecimal) -> N with Arithmetic = x * 0.5\n"
    assertEquals(diags(half + "fn f(x: Decimal64) -> Decimal64 with Arithmetic = half(x)\n"), Nil)
    val whole = half + "fn f(x: u64) -> u64 with Arithmetic = half(x)\n"
    assertEquals(diags(whole), List((DiagCode.T010, whole.lastIndexOf("x)"))))
    val most = "fn f() -> Decimal64 = -922337203685477580.700\nfn g() -> f64 = 1.23456789012345678901234567890\n"
    assertEquals(diags(most), Nil)
    val more = List(
      "fn f() -> Decimal64 = 922337203685477580.8\n",
      "fn f() -> Decimal64 = -1234567890123456789012\n",
      "fn f() -> BigDecimal = 12345678901234567891e-3\n",
      "fn f(x: D is FromDecimal) -> D with Overflow + Rounding = if true: x else: 12345678901234567890123\n"
    )
    more.foreach(code => assertEquals(diags(code), Nil, code))

  test("a literal at a type that only `FromInteger` reaches has no operator, and is no pattern"):
    val good = List(
      "fn f() -> BigDecimal = 7\n",
      "fn f() -> BigDecimal = -1.25e-400\n",
      "fn f() -> BigDecimal = -0\n",
      "fn f() -> BigDecimal =\n    let x = -0.0\n    x\n",
      "fn f(x: D is Decimal) -> D with Overflow + Rounding = if x.isInteger(): x else: -0\n",
      "fn f(x: BigDecimal) -> bool = x < 3 || 0.5 == x\n",
      "fn f() -> BigDecimal =\n    let x = 1e3\n    x\n",
      "fn f(x: D is Decimal) -> D with Overflow + Rounding = if x.isInteger(): 2 else: -3\n"
    )
    good.foreach(code => assertEquals(diags(code), Nil, code))
    val bad = List(
      "fn f(x: BigDecimal) -> BigDecimal = x + 1\n" -> "x + 1",
      "fn f(x: BigDecimal) -> BigDecimal = 1 + x\n" -> "1 + x",
      "fn f() -> BigDecimal = 1 + 2\n" -> "1 + 2",
      "fn f() -> BigDecimal = -(-5)\n" -> "-5",
      "fn f() -> String = -0\n" -> "0",
      "fn f() -> BigDecimal =\n    let x = 1 + 2\n    x\n" -> "x\n",
      "fn f(x: BigDecimal) -> u64 = match x:\n    3 => 1\n    _ => 2\n" -> "3 =>",
      "fn f() -> String = 1e3\n" -> "1e3",
      "fn f() -> u64 = 1e3\n" -> "1e3"
    )
    bad.foreach((code, at) => assertEquals(diags(code).take(1), List((DiagCode.T002, code.lastIndexOf(at))), code))

  test("a literal beyond the range of a float type is T023"):
    val bad = List(
      "fn f() -> f64 = 1e309\n" -> "1e",
      "fn f() -> f32 = -3.5e38\n" -> "3.5",
      "fn f() -> f32 =\n    let x = 1e39\n    x\n" -> "1e"
    )
    bad.foreach((code, at) => assertEquals(diags(code), List((DiagCode.T023, code.indexOf(at))), code))
    val good =
      List("f64 = 1.7976931348623157e308", "f64 = 1e-999999999", "f32 = 3.4028235e38", "BigDecimal = 1e999999999")
    good.foreach(code => assertEquals(diags(s"fn f() -> $code\n"), Nil, code))

  test("a variant pattern holding a literal does not cover its variant: E091 at the match"):
    val src = "fn g(m: Maybe of u64) -> u64 =\n    match m:\n        Maybe.Just(0) => 0\n        Maybe.Nothing => 1\n"
    assertEquals(diags(src), List((DiagCode.E091, src.indexOf("match"))))
