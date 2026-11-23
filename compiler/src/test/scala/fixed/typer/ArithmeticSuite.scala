package fixed.typer

import fixed.ast.Trees
import fixed.util.DiagCode

/** The arithmetic effects in the typer (`spec/effects.md` §3.6): which operations perform
  * `Overflow` and `DivideByZero` (Rule E3.6.b), the rows of generic bodies, lambdas and callbacks
  * (Rules E3.6.c, E3.6.f), constant arithmetic (`T025`), and the range goals the static prover
  * removes them by (Rule E3.6.d), with the checks each operation keeps for the backend.
  */
class ArithmeticSuite extends munit.FunSuite, TyperTestSupport:

  /** The diagnostics of `code` as (code, message). */
  private def diags(code: String): List[(DiagCode, String)] = typedUnit(code).diags.map(d => (d.code, d.message))

  /** The checks the typer left on the first operation written as `op` in `code`: Overflow, DivideByZero. */
  private def checks(code: String, op: String, last: Boolean = false): (Boolean, Boolean) =
    val s = typedUnit(code)
    val at = if last then code.lastIndexOf(op) else code.indexOf(op)
    val tree = s.types.trees.find {
      case t @ (_: Trees.BinOp | _: Trees.UnaryOp) => t.span.start == at && t.span.end == at + op.length
      case _                                       => false
    }
    tree.flatMap(s.types.resolution) match
      case Some(Resolution.Arith(o, z)) => (o, z)
      case other                        => fail(s"no decision for `$op`: $other")

  private def undeclared(effect: String, fn: String) = (DiagCode.T015, s"effect $effect is not declared by $fn")

  test("Rule E3.6.b: integer arithmetic on unproved operands performs Overflow; / and % also DivideByZero"):
    assertEquals(diags("fn f(x: u64, y: u64) -> u64 = x + y\n"), List(undeclared("Overflow", "f")))
    assertEquals(diags("fn f(x: u64, y: u64) -> u64 with Overflow = x * y\n"), Nil)
    assertEquals(
      diags("fn f(x: i64, y: i64) -> i64 = x / y\n").toSet,
      Set(undeclared("Overflow", "f"), undeclared("DivideByZero", "f"))
    )
    assertEquals(diags("fn f(x: i64, y: i64) -> i64 with Arithmetic = x % y\n"), Nil)
    assertEquals(diags("fn f(x: u64, y: u64) -> u64 with DivideByZero = x / y\n"), Nil, "unsigned: no MIN / -1")
    assertEquals(diags("fn f(x: i8) -> i8 = -x\n"), List(undeclared("Overflow", "f")))
    assertEquals(diags("fn f(x: u8) -> u8 = -x\n"), List(undeclared("Overflow", "f")))

  test("floats perform neither, by operator or by member; a List's generated length performs nothing"):
    assertEquals(diags("fn f(x: f64, y: f64) -> f64 = x * y / (x - y) + -x\n"), Nil)
    assertEquals(diags("fn f(x: f32) -> f32 = x.add(1.0).div(2.0).negate\n"), Nil)
    assertEquals(diags("fn f(xs: List of u8) -> u64 = xs.length()\n"), Nil)
    assertEquals(diags("fn f(x: u8) -> u8 = x.add(1)\n"), List(undeclared("Overflow", "f")))

  test("Rule E3.6.f: a declared arithmetic effect the body never performs is E081; aliases expand"):
    val unused = (effect: String) => (DiagCode.E081, s"unused declared effect $effect, removed from its row")
    assertEquals(diags("fn f(x: u64) -> u64 with Overflow = if x < 10: x + 1 else: x\n"), List(unused("Overflow")))
    val div = "fn f(x: u64, y: u64) -> u64 with DivideByZero = if y != 0: x / y else: 0\n"
    assertEquals(diags(div), List(unused("DivideByZero")))
    val nested = "type Mine = Overflow + DivideByZero\ntype Both = Mine + Diverge\n" +
      "fn f(x: i64, y: i64) -> i64 with Both = x / y\n"
    assertEquals(diags(nested), List(unused("Diverge")), "an alias of an alias")
    assertEquals(diags("fn f(x: u64, y: u64) -> u64 with DivideByZero = x.div(y)\n"), Nil, "u64's div: no MIN / -1")

  test("Rule E3.6.c: a generic Numeric body performs the requirements' rows, whatever the type supplied"):
    val generic = "fn twice(x: N is Numeric) -> N = x + x\nfn g() -> f64 = twice(1.5)\n"
    assertEquals(diags(generic), List(undeclared("Overflow", "twice")))
    val declared = "fn twice(x: N is Numeric) -> N with Overflow = x + x\nfn g() -> f64 = twice(1.5)\n"
    assertEquals(diags(declared), List(undeclared("Overflow", "g")))
    assertEquals(
      diags("fn q(x: N is Numeric, y: N) -> N with Overflow = x / y\n"),
      List(undeclared("DivideByZero", "q"))
    )
    assertEquals(
      diags("fn one() -> N is Numeric = 1\n"),
      List(undeclared("Overflow", "one")),
      "a literal through fromI64"
    )
    val later = "fn big() -> N is Numeric =\n    let b = 300\n    b\n"
    assertEquals(diags(later), List(undeclared("Overflow", "big")), "a literal whose type is known later")
    val folded = diags("fn two() -> N is Numeric =\n    let a = 100 + 100\n    a\n")
    assert(folded.nonEmpty && folded.forall(_ == undeclared("Overflow", "two")), folded)

  test("Rule E3.6.f: a lambda's row is inferred; a callback's effect joins the function that passes it"):
    val passed = "fn apply(f: u64 -> u64, x: u64) -> u64 = f(x)\nfn g(y: u64) -> u64 = apply((n) -> n * y, 3)\n"
    assertEquals(diags(passed), List(undeclared("Overflow", "g")))
    val fold = "fn sum(xs: List of u64) -> u64 = xs.fold(0, (a, x) -> a + x)\n"
    assertEquals(diags(fold), List(undeclared("Overflow", "sum")))
    val bounded = "fn apply(f: u64 -> u64 with Overflow, x: u64) -> u64 with Overflow = f(x)\n" +
      "fn g(y: u64) -> u64 with Overflow = apply((n) -> n * y, 3)\n"
    assertEquals(diags(bounded), Nil)
    val proved = "fn apply(f: u64 -> u64, x: u64) -> u64 = f(x)\nfn g() -> u64 = apply((n) -> n % 7 + 1, 3)\n"
    assertEquals(diags(proved), Nil)

  test("T025: constant arithmetic that does not fit its type, or divides by zero, is an error at the operation"):
    val code = "fn a() -> u8 = 200 + 100\nfn b() -> i64 = 1 / 0\nfn c() -> u8 =\n    let n = 250\n    n + 5\n"
    assertEquals(
      typedUnit(code).diags.map(d => (d.code, d.span.start)),
      List((DiagCode.T025, code.indexOf("200 + 100")), (DiagCode.T025, code.indexOf("1 / 0")))
    )
    assertEquals(diags("fn d() -> i8 = -128 - 0\nfn e() -> u64 = 18446744073709551614 + 1\n"), Nil)
    assertEquals(diags("fn f() -> i8 = -127 - 2\n").map(_._1), List(DiagCode.T025))

  test("Rule E3.6.d: the range goals at the edges of signed and unsigned types"):
    assertEquals(checks("fn f(x: u8) -> u8 with Overflow = x + 1\n", "x + 1"), (true, false))
    assertEquals(checks("fn f(x: u8) -> u8 = if x <= 254: x + 1 else: x\n", "x + 1"), (false, false))
    assertEquals(checks("fn f(x: u8) -> u8 with Overflow = if x <= 255: x + 1 else: x\n", "x + 1"), (true, false))
    assertEquals(checks("fn f(x: i8) -> i8 = if x > -128: x - 1 else: x\n", "x - 1"), (false, false))
    assertEquals(checks("fn f(x: i8) -> i8 with Overflow = if x >= -128: x - 1 else: x\n", "x - 1"), (true, false))
    assertEquals(checks("fn f(x: i8) -> i8 = if x != -128: -x else: 0\n", "-x"), (false, false))
    val div = "fn f(x: i64, y: i64) -> i64 with Overflow = if y != 0: x / y else: 0\n"
    assertEquals(checks(div, "x / y"), (true, false), "MIN / -1 stays")
    val both = "fn f(x: i64, y: i64) -> i64 = if y != 0 && y != -1: x / y else: 0\n"
    assertEquals(checks(both, "x / y"), (false, false))
    assertEquals(checks("fn f(x: i64) -> i64 with DivideByZero = x % 0\n", "x % 0"), (false, true))
    assertEquals(checks("fn f(x: i64) -> i64 = x / 2 + x % 7\n", "x / 2"), (false, false))
    assertEquals(checks("fn f(x: u64, y: u64) -> u64 = if y != 0: x / y else: 0\n", "x / y"), (false, false))
    assertEquals(checks("fn f(x: u8) -> u8 = if x == 0: -x else: x\n", "-x"), (false, false))

  test("Rule E3.6.d: premises from if branches, match literals, binders and guards, and fields read twice"):
    val loop = "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, i + 1)\n    )\n"
    assertEquals(diags(loop), Nil)
    assertEquals(diags("fn f(n: u64) -> u64 = match n:\n    0 => 0\n    m => m - 1\n"), Nil)
    assertEquals(diags("fn f(n: u64) -> u64 = match n:\n    m if m > 9 => m - 10\n    _ => 0\n"), Nil)
    val field = "data P:\n    P(x: u32)\nfn f(p: P) -> u32 = if p.x < 100: p.x * 2 else: p.x\n"
    assertEquals(diags(field), Nil)
    val bounded = "fn f(x: u64, m: u64) -> u64 with DivideByZero = if m <= 1000: x % m * 3 else: 0\n"
    assertEquals(checks(bounded, "x % m * 3"), (false, false), "a remainder is below its divisor")
    val ran = "fn f(x: u64, m: u64) -> u64 with DivideByZero = if x % m == 5: m - 1 else: 0\n"
    assertEquals(checks(ran, "m - 1"), (false, false), "a remainder that ran had a divisor")
    val skipped = "fn f(a: bool, x: u64, m: u64) -> u64 with Arithmetic = if a || x % m == 5: m - 1 else: 0\n"
    assertEquals(checks(skipped, "m - 1"), (true, false), "a remainder that may not have run")
    val mid = "fn mid(lo: u64, hi: u64) -> u64 = if lo <= hi: lo + (hi - lo) / 2 else: lo\n"
    assertEquals(diags(mid), Nil)

  test("a condition's operation that did not run is no premise: `&&` false, `||` true"):
    val and = "fn f(a: bool, x: i32) -> i32 with Overflow = if a && x + 1 > 5: 0 else: x + 1\n"
    assertEquals(checks(and, "x + 1", last = true), (true, false))
    val or = "fn f(a: bool, x: i32) -> i32 with Overflow = if a || x + 1 > 5: x + 1 else: 0\n"
    assertEquals(checks(or, "x + 1", last = true), (true, false))
    val ran = "fn f(a: bool, x: i32) -> i32 = if a && x + 1 > 5: x + 1 else: 0\n"
    assertEquals(checks(ran, "x + 1", last = true), (false, false))

  test("an unsolved literal's operation is removed only where it holds at every integer type"):
    val small = "fn f() -> List of u8 =\n    List.unfold(0, (i) ->\n        if i >= 2:\n            List.Nil\n" +
      "        else:\n            List.Cons(i, i + 1)\n    )\n"
    assertEquals(diags(small), Nil)
    val big = small.replace("i >= 2", "i >= 255")
    assertEquals(diags(big).map(_._1), List(DiagCode.T015), "at i8, i < 255 leaves i + 1 = 128")

  test("Rule E3.6.e.3: an effect a fn cannot perform is E081 and leaves its row, so callers need not declare it"):
    val code = "fn inc(x: u8) -> u8 with Overflow = if x < 200: x + 1 else: x\n" +
      "fn twice(x: u8) -> u8 with Overflow = inc(inc(x))\nfn user(x: u8) -> u8 = twice(x)\n" +
      "fn outer(x: u8) -> u8 =\n    fn half(y: u8) -> u8 with Arithmetic = y / 2\n    half(x)\n"
    val s = typedUnit(code)
    assertEquals(
      s.diags.map(d => (d.code, d.span.start, d.message)),
      List(
        (DiagCode.E081, 0, "unused declared effect Overflow, removed from its row"),
        (DiagCode.E081, code.indexOf("fn twice"), "unused declared effect Overflow, removed from its row"),
        (DiagCode.E081, code.indexOf("fn half"), "unused declared effect Overflow, removed from its row"),
        (DiagCode.E081, code.indexOf("fn half"), "unused declared effect DivideByZero, removed from its row")
      )
    )
    val kept = "fn run(f: () -> u64) -> u64 with E + Overflow = f()\nfn g() -> u64 = run(() -> 1)\n"
    assertEquals(
      typedUnit(kept).diags.map(_.message),
      List("unused declared effect E", "unused declared effect Overflow, removed from its row"),
      "a row variable is kept"
    )
    val main = "effect Ask:\n    fn ask -> u64\nfn main() -> () with Ask + Overflow = ()\n"
    assertEquals(
      typedUnit(main).diags.map(_.code),
      List(DiagCode.E081, DiagCode.E081, DiagCode.T016),
      "main keeps its row"
    )
