package fixed.props

import fixed.compileCode
import fixed.diagnostics.DiagCode

/** Calls in props (`spec/properties.md` Rule P4.2, owner's decision of 2026-11-30, item 6): nothing in a prop may
  * abort, so a call whose row keeps `Overflow` or `DivideByZero` after the prover's removals is `E103`.
  */
class PropCallsSuite extends munit.FunSuite:

  /** Each diagnostic of `code` as the text of `at` it starts at, its code and its message. */
  private def spanned(code: String, at: String*): List[(String, DiagCode, String)] =
    compileCode(code).diagnostics.map(d => (at.find(code.indexOf(_) == d.span.start).getOrElse("?"), d.code, d.message))

  private val callOf = (f: String, fx: String) =>
    s"the call of `$f` in a prop may perform $fx: the prover does not show that it cannot, and nothing in a prop " +
      "may abort"

  test("Rule P4.2: a call in a prop whose row keeps Overflow or DivideByZero after the prover's removals is E103"):
    val head = "fn double(x: u8) -> u8 with Overflow = x + x\nfn loop(x: u8) -> u8 with Overflow =\n" +
      "    if x == 0:\n        0\n    else:\n        loop(x - 1) + 1\ncap Checked:\n"
    val props = List(
      "forall (x: u8) -> double(x) >= x",
      "forall (x: u8) -> x < 128 implies double(x) >= x",
      "forall (x: u8) -> x < 10 implies loop(x) >= 0",
      "forall (x: u8, y: u8) -> x.add(y) >= x",
      "forall (x: u8, y: u8) -> x < 100 && y < 100 implies x.add(y) >= x",
      "forall (x: u8, y: u8) -> y <= x implies x.sub(y) <= x",
      "forall (x: i8) -> x.negate() != 5",
      "forall (x: i8) -> x > 0 implies x.negate() < 0",
      "forall (x: u8, n: u8) -> x.div(n) <= x",
      "forall (x: u8, n: u8) -> n > 0 implies x.wrappingRem(n) < n",
      "forall (x: u8, n: u8) -> x.wrappingRem(n) <= x"
    )
    val code = head + props.zipWithIndex.map((p, i) => s"    prop p$i: $p\n").mkString + "fn main() -> () = ()\n"
    assertEquals(
      spanned(code, "double(x) >= x", "loop(x)", "x.add(y) >= x", "x.negate() != 5", "x.div(n)", "x.wrappingRem(n) <="),
      List(
        ("double(x) >= x", DiagCode.E103, callOf("double", "Overflow")),
        ("loop(x)", DiagCode.E103, callOf("loop", "Overflow")),
        ("x.add(y) >= x", DiagCode.E103, callOf("add", "Overflow")),
        ("x.negate() != 5", DiagCode.E103, callOf("negate", "Overflow")),
        ("x.div(n)", DiagCode.E103, callOf("div", "DivideByZero")),
        ("x.wrappingRem(n) <=", DiagCode.E103, callOf("wrappingRem", "DivideByZero"))
      ),
      "a callee's table or an operator's range goal removes the effect only where the prop's conditions prove it"
    )
    assertEquals(
      compileCode(code).diagnostics.flatMap(_.suggestion).distinct,
      List(
        "state with `implies` the bounds under which the callee performs nothing",
        "state the operands' bounds with `implies` (`x < 255 implies x + 1 > x`), or write the operation as " +
          "Numeric's `wrappingAdd` or `saturatingAdd`",
        "state the operands' bounds with `implies` (`x < 255 implies x + 1 > x`), or write the operation as " +
          "Numeric's `wrappingNegate` or `saturatingNegate`",
        "state that the divisor is not zero with `implies` (`n > 0 implies m % n < n`)"
      )
    )
    val generic =
      "cap Sum of (N is Numeric + Eq):\n    prop r: forall (a: N, b: N) -> b != 0 implies a.wrappingRem(b) == a\n" +
        "fn main() -> () = ()\n"
    assertEquals(
      compileCode(generic).diagnostics.map(d => (d.code, d.suggestion)),
      List(DiagCode.E103 -> None),
      "on a type parameter no bound removes the effect: nothing in a prop may abort"
    )
    val signed = "cap Checked:\n    prop p: forall (x: i8, n: i8) -> x.div(n) <= 127\nfn main() -> () = ()\n"
    assertEquals(spanned(signed, "x.div(n)").map(_._3), List(callOf("div", "Overflow and DivideByZero")))

  test("Rule P4.2: a call in a satisfaction's or a refinement cap's prop is checked; its callee may come later"):
    val later = "cap C:\n    prop p: forall (x: u8) -> x < 128 implies dbl(x) >= x\n" +
      "fn dbl(x: u8) -> u8 with Overflow = twice(x)\nfn twice(x: u8) -> u8 with Overflow = x + x\n" +
      "fn main() -> () = ()\n"
    assertEquals(compileCode(later).diagnostics, Nil, "the rounds go on until the callee's table is final")
    val homes = "fn dbl(x: u8) -> u8 with Overflow = x + x\ndata Box:\n    Box(v: u8)\ncap Sized:\n" +
      "    fn size -> u64\nBox satisfies Sized:\n    fn size = 1\n    prop s: forall (x: u8) -> dbl(x) >= x\n" +
      "    prop t: forall (x: u8) -> x < 128 implies dbl(x) >= x\nfn small() -> cap of u8 =\n" +
      "    prop r: dbl(Self) >= Self\nfn main() -> () = ()\n"
    assertEquals(
      spanned(homes, "dbl(x) >= x", "dbl(Self)").map(e => (e._1, e._2)).filter(_._2 != DiagCode.W060).sortBy(_._1),
      List("dbl(Self)" -> DiagCode.E103, "dbl(x) >= x" -> DiagCode.E103)
    )

  test("Rule P4.2: an effect other than an arithmetic one is E100 alone; Numeric's members keep their row in code"):
    val mixed = "use std.io.Console\nfn loud(x: u8) -> u8 with Console + Overflow = x + x\ncap C:\n" +
      "    prop p: forall (x: u8) -> loud(x) >= x\nfn main() -> () = ()\n"
    assertEquals(
      compileCode(mixed).diagnostics.filter(_.isError).map(_.code),
      List(DiagCode.E100),
      "one site, one diagnostic"
    )
    val code = "fn f(x: u8) -> u8 = if x < 10: x.add(1) else: 0\nfn main() -> () = ()\n"
    assertEquals(compileCode(code).diagnostics.map(_.code), List(DiagCode.E080), "operator goals are a prop's only")
    val literal =
      "cap Sum of (N is Numeric + Eq):\n    prop z: forall (a: N) -> a.wrappingAdd(1) != a\nfn main() -> () = ()\n"
    assertEquals(compileCode(literal).diagnostics, Nil, "a literal at a type parameter in a prop performs nothing")
