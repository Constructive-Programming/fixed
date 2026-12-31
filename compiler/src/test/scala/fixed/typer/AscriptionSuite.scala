package fixed.typer

import fixed.diagnostics.DiagCode

/** `e is T` (`spec/type_system.md` Rule 5.11). */
class AscriptionSuite extends munit.FunSuite, TyperTestSupport:

  private def errors(code: String): List[(DiagCode, String)] =
    typedUnit(code).diags.filter(_.isError).map(d => (d.code, d.message))

  private val listLen = "fn len(xs: List of u8) -> u64 = xs.size()\n"

  test("Rule 5.11: a literal, a list and a constructor's `of` arguments take the ascribed type"):
    val ok = listLen + "fn a() -> u64 = len([] is List of u8)\nfn b() -> u64 = len([1, 2, 3] is List of u8)\n" +
      "fn c() -> u8 = 255 is u8\nfn d() -> i8 = -128 is i8\nfn e() -> f32 = 1.5 is f32\n" +
      "fn f() -> String = \"s\" is String\nfn g() -> u16 = 2 * 3 is u16\n" +
      "fn h(n: u8) -> u8 = (n / 2) is u8\nfn i(x: A) -> A = x is A\n"
    assertEquals(typedUnit(ok).diags, Nil)
    val named = "cap Named:\n    fn name -> String\nString satisfies Named:\n    fn name = self\n" +
      "data Mb of A:\n    Just(value: A)\n    Nothing\nfn need(x: Mb of (A is Named)) -> u8 = 0\n"
    assertEquals(typedUnit(named + "fn g() -> u8 = need(Mb.Nothing is Mb of String)\n").diags, Nil)
    val unfixed =
      fixed.compileCode(named + "fn g() -> u8 = need(Mb.Nothing)\n").diagnostics.map(d => (d.code, d.suggestion))
    val hint = Some("for example `Mb.Nothing is Mb of T`, with a `T` that satisfies Named")
    assertEquals(unfixed, List((DiagCode.T029, hint)), "the bounded argument's hint gives the `is` form")
    val onData = "cap Named:\n    fn name -> String\nString satisfies Named:\n    fn name = self\n" +
      "data Mb of (A is Named):\n    Just(value: A)\n    Nothing\nfn need(x: Mb of (A is Named)) -> u8 = 0\n"
    assertEquals(codes(typedUnit(onData + "fn g() -> u8 = need(Mb.Nothing)\n")), List(DiagCode.T029), "a bound on data")
    assertEquals(typedUnit(onData + "fn g() -> u8 = need(Mb.Nothing is Mb of String)\n").diags, Nil)

  /** `e` ascribed where nothing else expects a type, so that only the ascription can give its errors. */
  private def alone(e: String): List[DiagCode] = errors(s"fn f() -> u8 =\n    let _x = $e\n    0\n").map(_._1)

  test("Rule 5.11: the range check applies at the ascribed type"):
    assertEquals(alone("256 is u8"), List(DiagCode.T023))
    assertEquals(alone("-129 is i8"), List(DiagCode.T023))
    assertEquals(alone("[1, 256] is List of u8"), List(DiagCode.T023))
    assertEquals(alone("(255 is u8) + 1"), List(DiagCode.T025), "a constant through the ascription")

  test("Rule 5.11: not a conversion: an expression of another type is T002"):
    List("\"s\" is u8", "'c' is u8", "true is u8", "1.5 is u8").foreach(e =>
      assertEquals(alone(e), List(DiagCode.T002), e)
    )
    val list = "fn f(xs: List of u8) -> u64 =\n    let _y = xs is List of u16\n    0\n"
    assertEquals(errors(list).map(_._1), List(DiagCode.T002))
    val param = "fn f(x: R is Sequencing of u8) -> R = [1] is List of u8\n"
    assertEquals(errors(param).map(_._1), List(DiagCode.T002), "a type parameter's place takes it alone")
    assertEquals(errors("fn f() -> u16 = 1 is u8\n").map(_._1), List(DiagCode.T002), "the ascription is the type")

  test("Rule 5.11: an ascription names a type, not a bound: T024"):
    val bound = "an ascription names a type, not a bound"
    val alias = "cap Named:\n    fn name -> String\ntype Both = Named + Show\n"
    val nested = List("List of (B is Show)", "List of is Show", "List of Show", "List of Both", "(is Show) -> u8")
    (List("is Show", "A is Show", "Show", "cap", "Both", "u8 is between(0, 9)") ++ nested).foreach { t =>
      assertEquals(errors(s"${alias}fn f() -> u8 =\n    let _x = 1 is $t\n    0\n"), List((DiagCode.T024, bound)), t)
    }
    assertEquals(errors("fn f() -> u8 = 1 is Nowhere\n"), List((DiagCode.T001, "not found: type Nowhere")))
    assertEquals(errors("fn f() -> u8 = 1 is nowhere\n"), List((DiagCode.T001, "not found: type nowhere")))
