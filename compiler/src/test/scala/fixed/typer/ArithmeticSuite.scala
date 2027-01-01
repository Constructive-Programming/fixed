package fixed.typer

import fixed.ast.Trees
import fixed.core.Type
import fixed.diagnostics.DiagCode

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

  private def undeclared(effect: String, fn: String) = (DiagCode.E080, s"effect $effect is not declared by $fn")

  test("Rule E3.6.d: a premise reaches a goal through a chain of `let`s, exactly"):
    def chain(limit: Int) = diags(
      s"fn f(x: u8) -> u8 =\n    if x < $limit:\n        let a = x + 1\n        let b = a + 1\n        let c = b + 1\n" +
        "        c + 1\n    else: 0\n"
    )
    assertEquals(chain(252), Nil)
    assertEquals(chain(253), List(undeclared("Overflow", "f")))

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

  test("floats perform Rounding alone, by operator or by member; a List's generated size performs nothing"):
    assertEquals(diags("fn f(x: f64, y: f64) -> f64 with Rounding = x * y / (x - y) + -x\n"), Nil)
    assertEquals(diags("fn f(x: f32) -> f32 = x.add(1.0).div(2.0).negate\n"), List.fill(2)(undeclared("Rounding", "f")))
    assertEquals(diags("fn f(xs: List of u8) -> u64 = xs.size()\n"), Nil)
    assertEquals(diags("fn f(x: u8) -> u8 = x.add(1)\n"), List(undeclared("Overflow", "f")))

  test("Rule E3.6.f: a declared arithmetic effect the body never performs is W081; a group, only as a whole"):
    val unused = (effect: String) => (DiagCode.W081, s"unused declared effect $effect, removed from its row")
    assertEquals(diags("fn f(x: u64) -> u64 with Overflow = if x < 10: x + 1 else: x\n"), List(unused("Overflow")))
    val div = "fn f(x: u64, y: u64) -> u64 with DivideByZero = if y != 0: x / y else: 0\n"
    assertEquals(diags(div), List(unused("DivideByZero")))
    val nested = "type Mine = Overflow + DivideByZero\ntype Both = Mine + Diverge\n" +
      "fn f(x: i64, y: i64) -> i64 with Both = x / y\n"
    assertEquals(diags(nested), Nil, "Rule E4.5.f: a part of an alias of an alias")
    val none = "fn f(x: u64) -> u64 with "
    assertEquals(diags(none + "Arithmetic = x\n"), List(unused("Arithmetic")), "one W081, that names the group")
    assertEquals(diags(none + "Arithmetic + Overflow = x * 2\n"), Nil, "in a group and beside it")
    assertEquals(diags(nested.replace("x / y", "x")), List(unused("Both")))
    assertEquals(diags("fn f(x: u64, y: u64) -> u64 with DivideByZero = x.div(y)\n"), Nil, "u64's div: no MIN / -1")

  test("Rule E3.6.c: a call on a prelude data type performs what the prelude's body performs"):
    assertEquals(diags("fn f(x: Decimal64) -> Decimal64 = x.negate()\n"), Nil, "its negate never overflows")
    assertEquals(diags("fn f() -> BigDecimal = BigDecimal.fromI64(7)\n"), Nil)
    assertEquals(diags("fn f(n: i64) -> Decimal64 = Decimal64.fromI64(n)\n"), List(undeclared("Rounding", "f")))
    assertEquals(diags("fn f(x: Decimal64) -> Decimal64 = -x\n"), Nil, "an operator runs the member")
    val both = List(undeclared("Rounding", "f"), undeclared("Overflow", "f"))
    assertEquals(diags("fn f(x: Decimal64) -> Decimal64 = x.add(x)\n"), both)
    assertEquals(diags("fn f(x: Decimal64) -> Decimal64 = x + x\n"), both)
    assertEquals(diags("fn f() -> Decimal64 = 7\nfn g() -> Decimal64 = -1.25\n"), Nil, "the program wrote the value")
    val generic = "fn f(x: N is Numeric + FromDecimal) -> N = if true: x else: 1.5\n"
    assertEquals(diags(generic), both)

  test("Rule E3.6.c, item 1: an operator or a literal at a program's type has the row of the member it runs"):
    val binary = "add sub mul div rem wrappingAdd wrappingSub wrappingMul wrappingDiv wrappingRem " +
      "saturatingAdd saturatingSub saturatingMul saturatingDiv"
    val block = "data M:\n    M(v: u8)\n\nM satisfies Numeric:\n    Self.fn fromI64(n: i64) -> M = M.M(0)\n" +
      binary.split(" ").map(m => s"    fn $m(other: M) -> M = self\n").mkString +
      List("negate", "wrappingNegate", "saturatingNegate").map(m => s"    fn $m() -> M = self\n").mkString
    assertEquals(diags(block + "fn f(x: M, y: M) -> M = -(x + y * x) / y % x - 5\n"), Nil)
    val late = "fn f(x: M) -> M =\n    let g = (a) -> a + a\n    let five = 5\n    g(x) + five\n" +
      "fn h(xs: List of M) -> M = xs.fold(0, (acc, x) -> acc + x)\n"
    assertEquals(diags(block + late), Nil)
    val adding =
      block.replace("fn add(other: M) -> M = self", "fn add(other: M) -> M with Overflow = M.M(self.v + other.v)")
    assertEquals(diags(adding + "fn f(x: M) -> M = x + x\n"), List(undeclared("Overflow", "f")))

  test("Rule E3.6.c: a generic Numeric body performs the requirements' rows, whatever the type supplied"):
    val generic = "fn twice(x: N is Numeric) -> N = x + x\nfn g() -> f64 = twice(1.5)\n"
    val both = (fn: String) => List(undeclared("Rounding", fn), undeclared("Overflow", fn))
    assertEquals(diags(generic), both("twice"))
    val declared = "fn twice(x: N is Numeric) -> N with Overflow + Rounding = x + x\nfn g() -> f64 = twice(1.5)\n"
    assertEquals(diags(declared), both("g"))
    assertEquals(
      diags("fn q(x: N is Numeric, y: N) -> N with Overflow + Rounding = x / y\n"),
      List(undeclared("DivideByZero", "q"))
    )
    assertEquals(
      diags("fn one() -> N is Numeric = 1\n"),
      both("one"),
      "a literal through fromI64"
    )
    val later = "fn big() -> N is Numeric =\n    let b = 300\n    b\n"
    assertEquals(diags(later), both("big"), "a literal whose type is known later")
    val two = "fn two() -> N is Numeric =\n    let a = 100 + 100\n    a\n"
    val (sum, right) = (two.indexOf("100 + 100"), two.lastIndexOf("100"))
    val (op, lhs, rhs) = ((sum, right + 3), (sum, sum + 3), (right, right + 3))
    assertEquals(
      typedUnit(two).diags.map(d => (d.code, d.span.start, d.span.end, d.message)),
      List(lhs, rhs, op).flatMap((from, to) => both("two").map((code, text) => (code, from, to, text))),
      "the operation and each of its literals"
    )

  test("Rule E3.6.f: a lambda's row is inferred; a callback's effect joins the function that passes it"):
    val passed = "fn apply(f: u64 -> u64, x: u64) -> u64 = f(x)\nfn g(y: u64) -> u64 = apply((n) -> n * y, 3)\n"
    assertEquals(diags(passed), List(undeclared("Overflow", "g")))
    val fold = "rec fn sum(xs: List of u64) -> u64 = xs.fold(0, (a, x) -> a + x)\n"
    assertEquals(diags(fold), List(undeclared("Overflow", "sum")))
    val bounded = "fn apply(f: u64 -> u64 with Overflow, x: u64) -> u64 with Overflow = f(x)\n" +
      "fn g(y: u64) -> u64 with Overflow = apply((n) -> n * y, 3)\n"
    assertEquals(diags(bounded), Nil)
    val proved = "fn apply(f: u64 -> u64, x: u64) -> u64 = f(x)\nfn g() -> u64 = apply((n) -> n % 7 + 1, 3)\n"
    assertEquals(diags(proved), Nil)

  /** The effects in the row of the lambda written first as `lambda` in `code`. */
  private def lambdaRow(code: String, lambda: String): List[String] =
    val s = typedUnit(code)
    val at = code.indexOf(lambda)
    s.types.trees.collectFirst { case l: Trees.LambdaExpr if l.span.start == at => s.typeOf(l) }.flatten match
      case Some(Type.ArrowType(_, _, fx)) => fx.effects.map(e => s.symbols(e.sym).name)
      case other                          => fail(s"no function type for `$lambda`: $other")

  test("Rule E3.6.b: an operation typed before its type is solved performs Rounding on f32 or f64, all on integers"):
    val apply = "fn apply(f: A -> B, x: A) -> B = f(x)\n"
    val float = apply + "fn g() -> f64 = apply((n) -> n + 1, 1.5)\n"
    assertEquals(diags(float), List(undeclared("Rounding", "g")))
    assertEquals(lambdaRow(float, "(n) ->"), List("Rounding"))
    val int = apply + "fn g() -> i64 = apply((n) -> n + 1, 2)\n"
    assertEquals(diags(int), List(undeclared("Overflow", "g")), "a literal that defaults to an integer keeps it")
    assertEquals(lambdaRow(int, "(n) ->"), List("Overflow"))
    val local = (ty: String, args: String) =>
      s"fn g(a: $ty, b: $ty) -> $ty =\n    let h = (x, y) -> x * y - 7 / x\n    h($args)\n"
    assertEquals(diags(local("f64", "1.5, 2.5")), List(undeclared("Rounding", "g")))
    assertEquals(lambdaRow(local("f32", "1.5, 2.5"), "(x, y)"), List("Rounding"))
    assertEquals(lambdaRow(local("i64", "a, b"), "(x, y)").toSet, Set("Overflow", "DivideByZero"))
    val let = (ty: String) =>
      s"fn g(b: bool, y: $ty) -> $ty =\n    let a = if b: 0 else: 2\n    let c = a * a - 10 / a\n    a.mul(c) + y\n"
    assertEquals(
      diags(let("f64")).distinct,
      List(undeclared("Rounding", "g")),
      "a let without annotation, and a member"
    )
    assertEquals(diags(let("i64")).toSet, Set(undeclared("Overflow", "g"), undeclared("DivideByZero", "g")))
    val defaulted =
      (k: String) => s"fn g(b: bool) -> String =\n    let a = if b: 1 else: 4000000000\n    (a * a + $k).show()\n"
    assertEquals(
      diags(defaulted("0.5")).distinct,
      List(undeclared("Rounding", "g")),
      "solved only by defaulting to f64"
    )
    assertEquals(diags(defaulted("5")).toSet, Set(undeclared("Overflow", "g")), "defaulted to i64")

  test("T025: constant arithmetic that does not fit its type, or divides by zero, is an error at the operation"):
    val code = "fn a() -> u8 = 200 + 100\nfn b() -> i64 = 1 / 0\nfn c() -> u8 =\n    let n = 250\n    n + 5\n"
    assertEquals(
      typedUnit(code).diags.map(d => (d.code, d.span.start)),
      List((DiagCode.T025, code.indexOf("200 + 100")), (DiagCode.T025, code.indexOf("1 / 0")))
    )
    assertEquals(diags("fn d() -> i8 = -128 - 0\nfn e() -> u64 = 18446744073709551614 + 1\n"), Nil)
    assertEquals(diags("fn f() -> i8 = -127 - 2\n").map(_._1), List(DiagCode.T025))
    assertEquals(diags("fn g() -> i8 = (-127 - 1) % -1\n").map(_._1), List(DiagCode.T025), "the quotient is 128")
    assertEquals(diags("fn g() -> i8 = -127 % -1\nfn h() -> u8 = 200 % 7\n"), Nil)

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
    val loop = "fn upto(n: u64) -> List of u64 =\n    List.unfold(0, (i, build) ->\n        if i >= n:\n" +
      "            List.Nil\n        else:\n            List.Cons(i, build(i + 1))\n    )\n"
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

  test("an operation whose type is known later is decided at that type"):
    val small = "fn f() -> List of u8 =\n    List.unfold(0, (i, build) ->\n        if i >= 2:\n            List.Nil\n" +
      "        else:\n            List.Cons(i, build(i + 1))\n    )\n"
    assertEquals(diags(small), Nil)
    assertEquals(diags(small.replace("i >= 2", "i >= 255")), Nil, "at u8, i < 255 leaves i + 1 <= 255")
    val past = small.replace("unfold(0", "unfold(9").replace("i >= 2", "i == 7")
    assertEquals(diags(past).map(_._1).distinct, List(DiagCode.E080), "nothing bounds i")

  test("a division by -1 that runs says that the value has a negation, and proves nothing of itself"):
    def of(body: String) = diags(s"fn f(x: i32, c: bool) -> i32 =\n    $body\n").map(_._1)
    assertEquals(of("x / -1"), List(DiagCode.E080))
    assertEquals(of("if c && x / -1 > 5: 0 else: 0 - x"), List(DiagCode.E080, DiagCode.E080))

  test("an operation waits for its type: a closure of an effect's argument has the type that the row says"):
    def raised(step: String) = diags(
      s"fn f(n: u64) -> (u64 -> u64) with Fail of (u64 -> u64) = if n < 2: Fail.fail((v) -> $step) else: (v) -> v\n"
    )
    assertEquals(raised("v % 17"), Nil)
    assertEquals(raised("v + 1").map(_._1), List(DiagCode.E080), "the row has no Overflow")

  test("Rule E3.6.e.3: an effect a fn cannot perform is W081 and leaves its row, so callers need not declare it"):
    val code = "fn inc(x: u8) -> u8 with Overflow = if x < 200: x + 1 else: x\n" +
      "fn twice(x: u8) -> u8 with Overflow = inc(inc(x))\nfn user(x: u8) -> u8 = twice(x)\n" +
      "fn outer(x: u8) -> u8 =\n    fn half(y: u8) -> u8 with Arithmetic = y / 2\n    half(x)\n"
    val s = typedUnit(code)
    assertEquals(
      s.diags.map(d => (d.code, d.span.start, d.message)),
      List(
        (DiagCode.W081, 0, "unused declared effect Overflow, removed from its row"),
        (DiagCode.W081, code.indexOf("fn twice"), "unused declared effect Overflow, removed from its row"),
        (DiagCode.W081, code.indexOf("fn half"), "unused declared effect Arithmetic, removed from its row")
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
      List(DiagCode.W081, DiagCode.W081, DiagCode.T016),
      "main keeps its row"
    )

  private val upto = "fn upto(n: u64) -> List of u64 =\n" +
    "    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))\n"

  test("Rule S4.16.e: the size of a binding is one value of its index type"):
    val f = (op: String) =>
      s"fn f(v: is DenseIndexed of (u8, i64)) -> i64 = if v.size() < 10: $op else: 0\n"
    assertEquals(diags(f("v.size() + 1")), Nil)
    assertEquals(diags(f("0 - v.size()")), List(undeclared("Overflow", "f")), "an i64 size may be the least i64")

  test("Rule E3.6.d: a map function or fold step takes its element's range from the list's builder"):
    val guarded = upto + "fn g(n: u64) -> u64 with Overflow =\n    if n < 1000:\n" +
      "        let xs = upto(n).map((x) -> x * 3)\n        xs.map((y) -> y + 1).fold(0, (a, z) -> a + z * 2)\n" +
      "    else:\n        0\n"
    assertEquals(checks(guarded, "x * 3"), (false, false), "x < n < 1000, through a builder's call")
    assertEquals(checks(guarded, "y + 1"), (false, false), "y = x * 3, through a let and a map")
    assertEquals(checks(guarded, "z * 2"), (false, false), "a fold step's element")
    assertEquals(checks(guarded, "a + z * 2"), (true, false), "the accumulator has no range")
    val unbounded = guarded.replace("if n < 1000:", "if n > 0:")
    assertEquals(checks(unbounded, "x * 3"), (true, false), "x < n, with n unbounded")
    assertEquals(checks(unbounded.replace("x * 3", "x + 1"), "x + 1"), (false, false), "x < n gives x + 1 <= n")
    val direct = "fn h(n: u8) -> u8 with Overflow =\n" +
      "    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1))).map((x) -> x + 1).fold(0, (a, x) -> a)\n"
    assertEquals(checks(direct, "x + 1"), (false, false), "an unfold in view")
    val shared = direct.replace("(x) -> x + 1", "(x) -> n - x")
    assertEquals(checks(shared, "n - x"), (false, false), "the n around the map is the step's n")
    val diverging =
      guarded.replace("List.Cons(i, build(i + 1))", "if i > 5000: unreachable else: List.Cons(i, build(i + 1))")
    assertEquals(diags(diverging), Nil)
    assertEquals(checks(diverging, "x * 3"), (false, false), "a step's result of type ! builds nothing")
    val blocked = guarded.replace("(i, build) -> if i >= n", "(i, build) ->\n        let j = i\n        if j >= n")
      .replace("List.Cons(i, build(i + 1))", "List.Cons(j, build(j + 1))")
    assertEquals(checks(blocked, "x * 3"), (false, false), "a step whose body is a block")
    val matched = guarded.replace(
      "(i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1))",
      "(i, build) ->\n        match i:\n            m if m < n => List.Cons(m, build(m + 1))\n            _ => List.Nil"
    )
    assertEquals(checks(matched, "x * 3"), (false, false), "a step that is a match: its arm's guard holds")
    val evens = upto + "fn evens(n: u64) -> List of u64 with Overflow = upto(n).map((x) -> x * 2)\n" +
      "fn e(m: u64) -> u64 with Overflow = if m < 1000: evens(m).map((y) -> y * 3).fold(0, (a, z) -> a) else: 0\n"
    assertEquals(checks(evens, "y * 3"), (false, false), "a builder that maps another builder")

  test("an element premise is the element's own: none for a parameter, a second element, or a step's other results"):
    val param = "fn s(xs: List of u64) -> u64 with Overflow = xs.map((x) -> x + 1).fold(0, (a, x) -> a)\n"
    assertEquals(checks(param, "x + 1"), (true, false), "a parameter's elements are not known")
    val two = upto + "fn d(n: u64) -> u64 with Overflow =\n" +
      "    upto(n).fold(0, (a, x) -> upto(n).fold(a, (b, y) -> b + (x - y)))\n"
    assertEquals(checks(two, "x - y"), (true, false), "two elements of one builder are not one value")
    val branches =
      upto.replace(
        "List.Cons(i, build(i + 1))",
        "if i < 5: List.Cons(i, build(i + 1)) else: List.Cons(18446744073709551615, build(i + 1))"
      ) +
        "fn b(n: u64) -> u64 with Overflow = if n < 1000: upto(n).map((x) -> x * 3).fold(0, (a, x) -> a) else: 0\n"
    assertEquals(checks(branches, "x * 3"), (true, false), "a step that builds in two places gives nothing")
    val consed = "fn bump(xs: List of u8) -> List of u8 with Overflow = List.Cons(0, xs).map((x) -> x + 255)\n"
    assertEquals(checks(consed, "x + 255"), (true, false), "a Cons outside a step: its tail's elements are not h")
    val prepended = "fn pre(v: u8, xs: List of u8) -> List of u8 = List.Cons(v, xs)\n" +
      "fn q(ys: List of u8) -> u8 with Overflow =\n    let zs = pre(0, ys)\n    zs.fold(0, (a, x) -> x * 200)\n"
    assertEquals(checks(prepended, "x * 200"), (true, false), "nor through a fn and a let")
    val guardedFolds = upto + "fn r(n: u64) -> u64 with Overflow =\n    if n < 1000:\n" +
      "        upto(n).foldRight(0, (x, acc) -> acc * 3) + upto(n).fold((h, acc) -> acc * 5, () -> 0)\n    else:\n        0\n"
    assertEquals(checks(guardedFolds, "acc * 3"), (true, false), "foldRight's last parameter is its accumulator")
    assertEquals(checks(guardedFolds, "acc * 5"), (true, false), "nor does the derived fold take a premise")

  test("Rule E3.6.e: rounds of typing make a row independent of the order of declarations"):
    val caller = "fn g(n: u64) -> u64 = if n < 1000: upto(n).map((x) -> x * 3).fold(0, (a, x) -> a) else: 0\n"
    val other = "fn h(a: u64) -> u64 = a + 1\n"
    val h = List(undeclared("Overflow", "h"))
    assertEquals(diags(upto + caller + other), h, "builder first")
    assertEquals(diags(caller + other + upto), h, "builder after its caller: round 1's E080 on g is not reported")
    assertEquals(checks(caller + upto, "x * 3"), (false, false))
    val b2 = "fn b2(n: u64) -> List of u64 with Overflow = upto(n).map((x) -> x * 2)\n"
    val b3 = "fn b3(n: u64) -> List of u64 with Overflow = b2(n).map((y) -> y + 1)\n"
    val top = "fn c(m: u64) -> u64 with Overflow = if m < 1000: b3(m).map((z) -> z * 3).fold(0, (a, w) -> a) else: 0\n"
    assertEquals(checks(upto + b2 + b3 + top, "z * 3"), (false, false), "a chain of three builders in order")
    assertEquals(checks(top + b3 + b2 + upto, "z * 3"), (false, false), "and in the worst order")
    assertEquals(checks(top + b3 + b2.replace("upto(n)", "b3(n)"), "z * 3"), (true, false), "a cycle: no premise")
    val self = "fn s(n: u64) -> List of u64 with Overflow = s(n).map((y) -> y + 1)\n"
    assertEquals(checks(self + top.replace("b3(m)", "s(m)"), "z * 3"), (true, false), "a builder that calls itself")
    val f = "fn f(n: u64) -> List of u64 with Overflow + Diverge =\n" +
      "    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + g(i))))\n"
    val g = "fn g(m: u64) -> u64 with Overflow + Diverge = f(m).fold(0, (a, x) -> x + 1)\n"
    assertEquals(diags(f + g), Nil, "a premise taken in a cycle before the cycle is seen removes nothing")
    assertEquals(diags(g + f), Nil)

  test("Rule P7.3: a range goal over a small finite domain is enumerated within the budget, one step per case"):
    val code = "fn sq(x: u8) -> u8 = if x < 6: x * x * x else: 0\nfn main() -> () = ()\n"
    val unit = fixed.compileCode(code)
    assertEquals(unit.diagnostics, Nil, "x * x * x stays in u8 for every x below 6")
    assert(unit.goals.exists(_._2 == fixed.prover.Result.Proved(256)), unit.goals)
    val small = fixed.compileCode(code, proverSteps = 100)
    assertEquals(small.diagnostics.map(_.code), List(DiagCode.E080), "256 cases exceed a budget of 100 steps")
    assert(small.goals.exists(_._2 == fixed.prover.Result.Open(fixed.prover.Prover.exhausted, 100)), small.goals)

  test("item 8 of 2026-11-30: an earlier case's guard is a premise of a later case, where its pattern covers it"):
    val decls = "data E:\n    E(k: u8)\ndata M:\n    A(k: u8)\n    B(k: u8)\nfn h(x: u8) -> u8 =\n" +
      "    if x > 5:\n        x\n    else:\n        1\n"

    /** Whether `f`'s one division performs DivideByZero. */
    val zero = (s: String) => diags(decls + s).contains(undeclared("DivideByZero", "f"))
    def body(params: String, scrut: String, cases: String*) =
      s"fn f($params) -> u8 =\n    match $scrut:\n" + cases.map("        " + _ + "\n").mkString
    assert(!zero(body("d: E", "d", "E(v) if v == 0 => 0", "E(v) => 10 / v")), "the variant of one variant")
    assert(!zero(body("d: E", "d", "E(v) if v == 0 => 0", "_ => 10 / d.k")), "a field read is the binder")
    assert(!zero(body("n: u8", "n", "k if k == 0 => 1", "m => 10 / m")), "a binder is the scrutinee")
    assert(!zero(body("n: u8", "n", "0 if n < 9 => 1", "m => 10 / m")), "a literal's guard: n != 0 || n >= 9")
    assert(!zero(body("d: E", "d.k", "0 if d.k < 9 => 1", "m => 10 / m")), "the same, the scrutinee no binding")
    assert(!zero(body("d: E, b: bool", "d", "E(v) if v == 0 || b => 0", "E(v) => 10 / v")), "!(v == 0 || b)")
    assert(zero(body("d: E, b: bool", "d", "E(v) if v == 0 && b => 0", "E(v) => 10 / v")), "v == 0 where b is false")
    assert(zero(body("d: E, b: bool", "d", "E(v) if b && v == 0 => 0", "E(v) => 10 / v")), "the same, swapped")
    assert(!zero(body("d: M", "d", "A(v) if v == 0 => 0", "B(_) => 1", "A(v) => 10 / v")), "the same variant")
    assert(zero(body("d: M", "d", "A(v) if v == 0 => 0", "B(v) => 10 / v", "A(v) => 1")), "another variant")
    assert(zero(body("d: M, n: u8", "d", "A(_) if n == 0 => 0", "_ => 10 / n")), "d may be B where n is 0")
    assert(zero(body("d: E, v: u8", "d", "E(v) if v == 0 => 0", "E(w) => 10 / v")), "the parameter v is not E's")
    assert(zero(body("n: u8, b: bool", "n", "0 if b => 1", "m => 10 / m")), "n == 0 where b is false")
    assert(zero(body("d: E", "d", "E(v) if h(v) > 1 => 0", "E(v) => 10 / v")), "h(0) is 1: v == 0 reaches the second")
    val pair = "data Q:\n    Q(a: u8, b: u8)\n" + body("q: Q", "q", "Q(a, 0) if a == 0 => 1", "Q(a, _) => 10 / a")
    assert(zero(pair), "Q(0, 1) skips the first case: a pattern with a literal field gives no premise")
    val g = "data G of A:\n    X(k: A)\n    Y(k: A)\n"
    assert(!zero(g + body("d: G of u8", "d", "X(v) if v == 0 => 0", "Y(_) => 1", "X(v) => 10 / v")), "generic, X")
    assert(zero(g + body("d: G of u8", "d", "X(v) if v == 0 => 0", "Y(v) => 10 / v", "X(_) => 1")), "generic, Y")
    val let = "fn f(x: u8) -> u8 =\n    let y = x / 2 + 1\n    match y:\n"
    assert(!zero(let + "        m => 10 / m\n"), "a let-bound scrutinee keeps its initialiser through a binder")
    assert(!zero(let + "        k if k == 3 => 0\n        m => 10 / m\n"), "the same, after a guarded case")
    val inner = "fn f(n: u8) -> u8 =\n    match n:\n        k if k == 0 => 1\n        _ =>\n"
    assert(!zero(inner + "            match n:\n                m => 10 / m\n"), "an inner match on n knows n != 0")
    val ascribed = inner.replace("match n:\n        k", "match n is u8:\n        k")
    assert(!zero(ascribed + "            match n:\n                m => 10 / m\n"), "an ascribed scrutinee is n")
    assert(
      zero(inner + "            let n = 0\n            match n:\n                j => 10 / j\n"),
      "a shadowing n is another variable"
    )
    assert(zero(body("n: u8, k: u8", "n", "k if k == 0 => 1", "m => 10 / k")), "the guard's k is n, the body's k not")
    val nested = "data P:\n    P(e: E, w: u8)\n" +
      body("p: P", "p", "P(E(v), _) if v == 0 => 0", "P(E(v), _) => 10 / v")
    assert(zero(nested), "a nested pattern gives no premise")
    val prop = decls +
      "cap C:\n    prop p: forall (d: M) ->\n        let r = match d:\n            A(v) if v == 0 => 0\n" +
      "            A(v) => 10 / v\n            B(v) => 10 / v\n        r <= 10\n"
    assertEquals(
      typedUnit(prop).diags.map(d => (d.code, prop.substring(d.span.start, d.span.end))),
      List(DiagCode.E103 -> "10 / v"),
      "in a prop, the case of A is accepted and the case of B is E103"
    )
    assertEquals(prop.lastIndexOf("10 / v"), typedUnit(prop).diags.head.span.start)

  test("Rule E3.6.d: on a let typed by bounds, an earlier guard is a premise, each pattern read as the type it names"):
    val zero = (s: String) => diags(s).contains(undeclared("DivideByZero", "f"))
    def parse(scrutinee: String, cases: String*) =
      s"fn f(s: String) -> u8 =\n    let r = u8.parse(s)\n    match $scrutinee:\n" +
        cases.map("        " + _ + "\n").mkString
    val cases = List("Parsed.Err(_) => 0", "Parsed.Ok(v) if v == 0 => 0", "Parsed.Ok(v) => 10 / v")
    assert(!zero(parse("r", cases*)), "r is a binding: v is its Ok's value in both cases")
    val outcome = "data Outcome of (E, A):\n    Failure(error: E)\n    Success(value: A)\n" +
      "Outcome satisfies Result:\n    Success as ok\n    Failure as err\n"
    assert(!zero(outcome + parse("r", cases*)), "the program's own Result type represents r")
    assert(zero(parse("u8.parse(s)", cases*)), "a call's result is no binding: no premise")
