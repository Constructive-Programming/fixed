package fixed.typer

import fixed.ast.Trees
import fixed.core.Type
import fixed.diagnostics.DiagCode

/** `prop` typing (`spec/properties.md` §3–§6): the props of a `cap`, a `data`, a `satisfies` block
  * and a `fn -> cap` body, `forall` binders, `implies`, and the errors a prop body reports.
  */
class PropTyperSuite extends munit.FunSuite with TyperTestSupport:

  private def codesOf(code: String): List[DiagCode] = codes(typedUnit(code))

  test("Rule P4.3.a: a prop outside a cap, data, satisfies or refinement body, or inside a prop, is E100"):
    assertEquals(codesOf("fn h(x: u8) -> u8 =\n    prop p: x > 0\n    x\n"), List(DiagCode.E100))
    val nested = "cap C:\n    prop p: forall (x: u8) ->\n        if x > 3:\n            prop q: true\n" +
      "            true\n        else:\n            false\n"
    assertEquals(codesOf(nested), List(DiagCode.E100))
    assertEquals(codesOf("fn h() -> u8 =\n    assume prop p: true\n    0\n"), List(DiagCode.E100))
    val nestedFn = "fn outer() -> u8 =\n    fn pos() -> cap of u8 =\n        prop p: Self > 0\n    0\n"
    assertEquals(codesOf(nestedFn).count(_ == DiagCode.E100), 1)
    val homes = "cap C:\n    assume prop p: true\ndata D:\n    A\n    assume prop d: true\n" +
      "D satisfies C:\n    assume prop s: true\nfn pos() -> cap of u64 =\n    assume prop q: Self > 0\n"
    assertEquals(codesOf(homes), Nil)
    assertEquals(codesOf("cap C:\n    prop p: true\n    assume prop p: true\n    prop q: true\n"), List(DiagCode.T003))

  test("a capability's props see `Self`, its value parameters, and its members unqualified"):
    val code =
      """cap Sized:
        |    fn size -> u64
        |
        |cap NonEmpty extends Sized:
        |    prop nonEmpty: size > 0
        |
        |cap Stack extends Sequencing + Sized:
        |    fn push(value: Part) -> Self
        |    fn pop -> Self
        |
        |    prop pushIncrements: forall (s: Self, x: Part) ->
        |        s.size < 18446744073709551615 implies s.push(x).size == s.size + 1
        |
        |    prop popDecrements: forall (s: Self) ->
        |        s.size > 0 implies s.pop().size == s.size - 1
        |""".stripMargin
    assertEquals(codesOf(code), Nil)
    assertEquals(
      codesOf(code.replace("s.size < 18446744073709551615 implies ", "")),
      List(DiagCode.E103),
      "`s.size + 1` may overflow `u64`"
    )

  test("a data invariant sees `Self`, a constructor's fields, and the `of` value parameters"):
    val code =
      """data Bounded of (N is Numeric + Ord, lo: N = 16, hi: N = 24):
        |    Bounded(value: N)
        |
        |    prop inRange: forall (b: Self) -> b.value <= hi && lo <= b.value
        |""".stripMargin
    assertEquals(codesOf(code), Nil)

  test("a satisfaction's props see the satisfying type as `Self` and the capability's members"):
    val code =
      """data Box:
        |    Box(v: u8)
        |
        |cap Sized:
        |    fn size -> u64
        |
        |Box satisfies Sized:
        |    fn size = 1
        |
        |    prop sized: forall (x: u16) -> x >= 0
        |    prop nonEmpty: size > 0
        |""".stripMargin
    assertEquals(codesOf(code), Nil)

  test("a `fn -> cap` body constrains `Self` with the function's parameters in scope"):
    val code =
      """fn between(min: N is Ord, max: N) -> cap of N =
        |    prop inRange: min <= Self && Self <= max
        |
        |fn positive() -> cap of (N is Numeric + Ord) =
        |    prop positive: Self > 0
        |
        |fn nonZero() -> cap of (N is Numeric + Eq) =
        |    prop nonZero: Self != 0
        |
        |fn multipleOf(divisor: N is Numeric + Eq) -> cap of N =
        |    prop multiple: self.wrappingMul(divisor) == self
        |
        |fn maxLength(limit: u64) -> cap extends Sized =
        |    prop bounded: size <= limit
        |
        |fn minLength(limit: u64) -> cap extends Sized =
        |    prop bounded: size >= limit
        |
        |fn boundedPositive(lo: N is Numeric + Ord, hi: N) -> cap of N =
        |    prop lower: lo <= Self
        |    prop upper: Self <= hi
        |    prop pos: Self > 0
        |""".stripMargin
    assertEquals(codesOf(code), Nil)

  test("binders range over primitives, `Self`, `Part` and data types; `implies` nests to the right"):
    val code =
      """data Box:
        |    Box(v: u8)
        |
        |cap Checked:
        |    prop bounded: forall (b: Box) -> b.v <= 255
        |    prop chain: forall (x: u8) -> x < 1 implies x < 2 implies x < 3
        |    prop shadowed: forall (x: u8) -> forall (x: u8) -> x >= 0
        |""".stripMargin
    assertEquals(codesOf(code), Nil)

  test("a prop body that is not `bool` is T002"):
    assertEquals(codesOf("cap Checked:\n    prop bad: \"no\"\n"), List(DiagCode.T002))

  test("a type mismatch inside a prop body is T002"):
    val code = "cap Checked:\n    prop mixed: forall (x: u8, y: i8) -> x + y >= 0\n"
    assertEquals(codesOf(code), List(DiagCode.T002))

  test("a `suchThat` condition is typed as `bool` over the binders (Rule P5.4.a)"):
    assertEquals(
      codesOf("cap Checked:\n    prop f: forall (x: u8) suchThat x <= limit -> x >= 0\n"),
      List(DiagCode.T001)
    )
    assertEquals(codesOf("cap Checked:\n    prop f: forall (x: u8) suchThat x -> x >= 0\n"), List(DiagCode.T002))
    assertEquals(codesOf("cap Checked:\n    prop f: forall (x: u8) suchThat x < 9 -> x >= 0\n"), Nil)

  test("an unknown identifier in a prop body is T001"):
    val code = "cap Checked:\n    prop free: forall (x: u8) -> x <= limit\n"
    assertEquals(codesOf(code), List(DiagCode.T001))

  test("a literal outside its type's range in a prop body is T023"):
    val code = "cap Checked:\n    prop wide: forall (x: u8) -> x <= 300\n"
    assertEquals(codesOf(code), List(DiagCode.T023))

  test("Rule P4.2: a literal at a type parameter in a prop is T023 where an instantiation fixes a type it misfits"):
    val code =
      """cap Sum of (N is Numeric + Eq):
        |    fn total -> N
        |    prop z: forall (a: N) -> a.wrappingAdd(300) != a
        |data Box:
        |    Box(v: u8)
        |Box satisfies Sum of u8:
        |    fn total = 1
        |fn wide(x: is Sum of i8) -> i8 = x.total()
        |fn fits(x: is Sum of u16) -> u16 = x.total()
        |fn small() -> cap of (N is Numeric + Eq) =
        |    prop s: Self != -1000
        |fn take(n: i8 is small()) -> i8 = n
        |fn takeOk(n: i16 is small()) -> i16 = n
        |data Pair of (N is Numeric + Eq):
        |    Pair(a: N, b: N)
        |    prop p: forall (x: N) -> x.wrappingAdd(-200) != x
        |fn first(p: Pair of i8) -> i8 = p.a
        |fn firstOk(p: Pair of i16) -> i16 = p.a
        |""".stripMargin
    val s = typedUnit(code)
    val at = (d: fixed.diagnostics.Diagnostic) => code.take(d.span.start).count(_ == '\n') + 1
    assertEquals(
      s.diags.map(d => (d.code, at(d), d.message.takeWhile(_ != ':'))).sortBy(_._2),
      List(
        (DiagCode.T023, 6, "300 is out of the range of u8 (0 to 255)"),
        (DiagCode.T023, 8, "300 is out of the range of i8 (-128 to 127)"),
        (DiagCode.T023, 12, "-1000 is out of the range of i8 (-128 to 127)"),
        (DiagCode.T023, 17, "-200 is out of the range of i8 (-128 to 127)")
      ),
      "the satisfaction, the bound, the refinement and the data type at i8 or u8; none at u16 or i16, none in the props"
    )
    assert(s.diags.head.message.endsWith("a prop speaks of the types its literals fit"), s.diags.head.message)
    val aligned =
      """cap Two of (A is Numeric + Eq, B is Numeric + Eq):
        |    fn b -> B
        |    fn bump(a: B) -> B with Arithmetic = a.wrappingAdd(300)
        |    prop z: forall (y: B) -> y.wrappingAdd(300) != y
        |fn bad(x: is Two of (u16, i8)) -> i8 = x.b()
        |fn ok(x: is Two of (i8, u16)) -> u16 = x.b()
        |data R of (lo: u64, N is Numeric + Eq):
        |    R(v: N)
        |    prop r: forall (x: N) -> x.wrappingAdd(300) != x
        |type Both = Two + Show
        |fn viaValue(r: R of (3, i8)) -> u8 = 0
        |fn viaAlias(x: is Both of (u64, i8)) -> i8 = x.b()
        |""".stripMargin
    assertEquals(
      typedUnit(aligned).diags.map(d => (d.code, aligned.take(d.span.start).count(_ == '\n') + 1)).sortBy(_._2),
      List(DiagCode.T023 -> 5, DiagCode.T023 -> 11, DiagCode.T023 -> 12),
      "each literal against its own parameter's argument, past value arguments and through an alias; not a body's"
    )
    val negation = "cap Neg of (N is Numeric + Eq):\n    fn n -> N\n    prop q: forall (a: N) -> -a != a\n"
    assertEquals(codesOf(negation), List(DiagCode.E103), "a negation that is not of a literal stays E103")

  test("Rule P10.3 is retired: a child's prop named as a parent's need not imply it, and is a prop of its own"):
    val code = "cap Parent:\n    fn n -> u8\n    prop p: n > 0\ncap Child extends Parent:\n    prop p: n < 200\n" +
      "fn main() -> () = ()\n"
    val unit = fixed.compileCode(code)
    assertEquals(unit.diagnostics, Nil)
    assertEquals(unit.props.map(_.name), List("Parent.p", "Child.p"))

  test("an effect performed in a prop body is E100 (Rule P4.2)"):
    val code =
      """use std.io.Console
        |
        |cap Noisy:
        |    prop noisy: Console.printLine("x") == ()
        |""".stripMargin
    val s = typedUnit(code)
    assertEquals(codes(s), List(DiagCode.E100))
    assert(s.diags.exists(_.message == "effect Console performed in prop body"), s.diags)

  test("a prop is `()` in a declaration and the refinement cap's type in a `fn -> cap` body"):
    val (tree, table) = indexed(
      "cap C:\n    prop p: true\nfn f() -> cap of u64 =\n    prop q: Self >= 0\n"
    )
    val s = TyperPhase.typeBodies(tree, table)
    assertEquals(codes(s), Nil)
    val props = Trees.subtrees(tree).collect { case p: Trees.PropDecl => p }
    assertEquals(
      props.map(s.typeOf),
      List(Some(Type.UnitType), Some(Type.CapType(Some(Type.PrimType("u64")))))
    )

  test("Rule P4.2: a prop body has quantity 0: no E107, no W021 for its binders; its range goals are decided"):
    val head =
      """fn between(min: N is Ord, max: N) -> cap of N =
        |    prop inRange: min <= Self && Self <= max
        |
        |fn triple(n: u64 is between(0, 1000)) -> u64 = n * 3
        |
        |fn inc(x: u8) -> u8 with Overflow = x + 1
        |
        |fn seven() -> u64 = triple(7)
        |
        |fn main() -> () = ()
        |""".stripMargin
    val prop = "cap Checked:\n    prop p: forall (x: u8, y: u8, xs: List of u64) ->\n" +
      "        x < 252 implies x + 1 > x && x < 63 * 4 && triple(5000) >= 0 && inc(x) > 0 && xs.map(triple).size >= 0\n"
    val (without, unit) = (fixed.compileCode(head), fixed.compileCode(head + prop))
    assertEquals(unit.diagnostics, Nil)
    val results = (u: fixed.driver.CompilationUnit) => u.goals.map((_, r) => (r.productPrefix, r.steps)).sorted
    assertEquals(
      results(unit).diff(results(without)).map(_._1),
      List("Proved", "Proved"),
      "the prop's `x + 1` and the entry of `inc`'s table at `inc(x)` add their range goals"
    )
    val folded = fixed.compileCode(head + prop.replace("63 * 4", "64 * 4")).diagnostics.map(_.code)
    assertEquals(folded, List(DiagCode.T025), "constant arithmetic that does not fit is T025, as in code")
    assertEquals(
      unit.props.map(_.name),
      List("Checked.p"),
      "a prop of `Self` in a generator is a condition, not a claim"
    )

  test("Rule P3.4.a: `--require-proved` asks nothing of the condition that a generator states"):
    val code = "fn below(n: u64) -> cap of u64 =\n    prop under: Self < n\n\n" +
      "fn half(n: u64, i: u64 is below(n)) -> u64 = i / 2\n\nfn main() -> () = ()\n"
    val source = fixed.source.SourceFile.fromString("required.fixed", code)
    val unit = fixed.driver.Compiler.compile(fixed.driver.CompilationUnit(source, requireProved = true))
    assertEquals((unit.diagnostics.filter(_.isError), unit.props), (Nil, Nil))
