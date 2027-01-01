package fixed.backend

import fixed.compileCode
import fixed.diagnostics.DiagCode.*

/** A requirement that an effect stands for where a call does not prove it (`spec/effects.md` Rule E3.6.e.16). */
class RequirementSuite extends munit.FunSuite, EmitHarness:
  private val prelude =
    """use std.io.Console
      |
      |type Line = RandomAccess of (f64, u64)
      |
      |fn upto(n: u64) -> List of u64 =
      |    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))
      |
      |fn sameSizeAs(a: Line) -> cap of Line =
      |    prop long: Self.size() == a.size()
      |
      |fn above(k: u64) -> cap of u64 =
      |    prop over: Self > k
      |
      |fn dot(a: Line, b: is Line + sameSizeAs(a) else OutOfBounds) -> f64 with Rounding =
      |    upto(a.size()).fold(0.0, (s, i) -> s + a.at(i) * b.at(i))
      |
      |fn part(n: u64, i: u64 is indexBelow(n) else OutOfBounds, d: u64 is above(0) else DivideByZero) -> u64 = (n - i) / d
      |
      |fn ramp(n: u64) -> Array of f64 with Rounding = Updating.tabulate(n, (i) -> i.toF64())
      |""".stripMargin

  private def errors(code: String, main: String = "fn main() -> () = ()") =
    val text = s"$prelude\n$code\n$main\n"
    compileCode(text).diagnostics.filter(_.isError).map(d => (d.code, text.substring(d.span.start, d.span.end)))

  test("a call that proves the requirement performs nothing, another performs its effect"):
    List(
      "fn g(n: u64) -> f64 with Rounding = dot(ramp(n), ramp(n))",
      "fn g(a: Line, b: Line) -> f64 with Rounding = if a.size() == b.size(): dot(a, b) else: 0.0",
      "fn g(a: Line, b: Line) -> f64 with OutOfBounds + Rounding = dot(a, b)",
      "fn g(n: u64) -> u64 = if n > 3: part(n, 3, 2) else: 0",
      "fn g(n: u64, d: u64) -> u64 with DivideByZero = if n > 3: part(n, 3, d) else: 0",
      "fn g(n: u64, d: u64) -> u64 with OutOfBounds + DivideByZero = part(n, 3, d)"
    ).foreach(c => assertEquals(errors(c), Nil, c))
    assertEquals(errors("fn g(a: Line, b: Line) -> f64 with Rounding = dot(a, b)"), List(E080 -> "dot(a, b)"))
    assertEquals(errors("fn g(a: Line, b: Line) -> f64 with OutOfBounds + Rounding = a |> dot(b)"), List(E107 -> "dot"))
    assertEquals(errors("prop p: forall (n: u64) -> n > 3 implies part(n, 3, 1) == n - 3"), Nil)

  test("a program typed again for a call that tests asks the prover for no goal twice"):
    val asked = scala.collection.mutable.ListBuffer.empty[fixed.prover.Obligation]
    val code = s"$prelude\nfn g(n: u64, i: u64) -> u64 with OutOfBounds = part(n, i, 2)\nfn main() -> () = ()\n"
    val unit = fixed.driver.CompilationUnit(
      fixed.source.SourceFile.fromString("<unit>", code),
      prover = (ob, steps) =>
        asked += ob
        fixed.prover.Prover.prove(ob, steps)
    )
    assertEquals(fixed.driver.Compiler.compile(unit).diagnostics.filter(_.isError), Nil)
    assert(asked.nonEmpty)
    assertEquals(asked.diff(asked.distinct).toList, Nil)

  test("a requirement by a generator made from others has the props of each"):
    val both = "fn inner(n: u64) -> cap of u64 = indexBelow(n) + above(0)\n\n" +
      "fn mid(n: u64, i: u64 is inner(n) else OutOfBounds) -> u64 = n / i\n"
    List(
      "fn g(n: u64) -> u64 = if n > 3: mid(n, 3) else: 0" -> Nil,
      "fn g(n: u64) -> u64 with OutOfBounds = mid(n, 3)" -> Nil,
      "fn g(n: u64, i: u64) -> u64 = if i < n: mid(n, i) else: 0" -> List(E080 -> "mid(n, i)"),
      "fn g(n: u64, i: u64) -> u64 = if i > 0: mid(n, i) else: 0" -> List(E080 -> "mid(n, i)")
    ).foreach((c, want) => assertEquals(errors(s"$both\n$c"), want, c))

  test("the error of a call says which requirement is not proved, and no warning speaks of the test"):
    val unit =
      compileCode(s"$prelude\nfn g(a: Line, b: Line) -> f64 with Rounding = dot(a, b)\n\nfn main() -> () = ()\n")
    val List(d) = unit.diagnostics.filter(_.isError): @unchecked
    assert(d.suggestion.exists(_.contains("sameSizeAs(a)")), d)
    val tested =
      compileCode(
        s"$prelude\nfn g(a: Line, b: Line) -> f64 with OutOfBounds + Rounding = dot(a, b)\n\nfn main() -> () = ()\n"
      )
    assertEquals(tested.diagnostics, Nil)

  test("an `else` that no call could test is E115"):
    val near = "fn near(n: u64) -> cap of u64 =\n    prop all: forall (k: u64) -> k < Self implies k < n\n"
    val fixed = "let most: u64 = 9\n\nfn small() -> cap of u64 =\n    prop low: Self < most\n"
    List(
      s"$near\nfn f(n: u64, i: u64 is near(n) else OutOfBounds) -> u64 = i" -> "near(n)",
      s"$fixed\nfn f(most: u64, i: u64 is small() else OutOfBounds) -> u64 = i + most" -> "small()",
      "fn f(n: u64, i: u64 is indexBelow(n) else Console) -> u64 = i" -> "Console",
      "fn f(i: u64 else OutOfBounds) -> u64 = i" -> "else OutOfBounds",
      "cap C:\n    fn m(i: u64 is indexBelow(3) else OutOfBounds) -> u64" -> "else OutOfBounds"
    ).foreach((c, at) =>
      val found = errors(c).filter(_._1 == E115)
      assert(found.sizeIs == 1 && found.head._2.startsWith(at), s"$c: $found")
    )

  test("a test that fails stops the call before its body, with the arguments evaluated once"):
    val main =
      """fn shown(a: Array of f64, b: Array of f64) -> String with Rounding =
        |    boundsOrNone(() -> dot(a, b)).fold((v) -> v.show(), () -> "stopped")
        |
        |fn told(n: u64) -> u64 with Console =
        |    Console.printLine(n.show())
        |    n
        |
        |fn main() -> () with Console + OutOfBounds + Arithmetic =
        |    Console.printLine(shown(ramp(3), ramp(3)))
        |    Console.printLine(shown(ramp(3), ramp(4)))
        |    Console.printLine(shown(ramp(4), ramp(3)))
        |    Console.printLine(part(told(9), told(3), told(2)).show())
        |    Console.printLine(part(told(9), told(3), told(0)).show())
        |""".stripMargin
    val unit = Native.compiled("requirement.fixed", s"$prelude\n$main")
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    val ir = Backend.linkages(unit, Mode.Default).fold(ds => fail(s"$ds"), _._2)
    val exe = Backend.ship(ir(false), dir.resolve("requirement"), checks = true, stats = true)
      .fold(d => fail(d.message), identity)
    val (code, out, err) = Native.run(exe, "")
    assertEquals((code, out), (101, "5.0\nstopped\nstopped\n9\n3\n2\n3\n9\n3\n0\n"), err)
    assert(err.contains("division by zero"), err)
