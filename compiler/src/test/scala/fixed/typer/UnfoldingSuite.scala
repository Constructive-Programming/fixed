package fixed.typer

import fixed.compileCode
import fixed.util.DiagCode
import munit.FunSuite

/** What the typer says of an `unfold` whose step does more with `build` than give it to a constructor
  * (`spec/type_system.md` Rules 7.4.b, 7.4.i); what such steps compute is in `modes/unfold_build`.
  */
class UnfoldingSuite extends FunSuite:
  import TotalitySuite.accepted

  private def errors(source: String): List[(DiagCode, String)] =
    compileCode(source).diagnostics.filter(_.isError).map(d => d.code -> d.message)

  test("a step of one parameter, and `end` after the step, are refused with the form to write"):
    val old = "fn f(n: u64) -> List of u64 = List.unfold(n, (k) -> if k == 0: List.Nil else: List.Cons(k, k - 1))\n"
    assertEquals(
      errors(old),
      List(DiagCode.T006 -> "the step of `List.unfold` takes two parameters, the seed and `build`")
    )
    val last =
      "fn f(n: u64) -> List of u64 = List.unfoldN(n, 0 is u64, (k, build) -> List.Cons(1, build(k)), List.Nil)\n"
    assertEquals(errors(last), List(DiagCode.T006 -> "`List.unfoldN` takes `end` before the step"))

  test("`build` that is called on a smaller seed adds no `Diverge`, wherever the call stands"):
    val of =
      (body: String) => s"fn f(n: u64) -> List of u64 =\n    List.unfold(n, (k, build) -> if k == 0: [] else: $body)\n"
    val shrinking = List(
      "build(k - 1)",
      "build(k - 1).map((x) -> x)",
      "if build(k - 1).fold(true, (_, _) -> false): [k] else: build(k / 2)",
      "[k, k].fold([], (xs, x) -> List.Cons(x, build(k - 1)))"
    )
    shrinking.foreach(b => accepted(of(b)))
    val rest = List("build(k)", "List.Cons(k, build(k).map((x) -> x))", "[k - 1].fold([], (_, x) -> build(x))")
    rest.foreach(b => assertEquals(errors(of(b)).map(_._1), List(DiagCode.E080), b))

  test("a guard with `<` or `<=` and a number is as good as the strict one beside it"):
    def of(ty: String, body: String) =
      s"fn f(n: $ty) -> List of $ty with Overflow = List.unfold(n, (k, build) -> $body)\n"
    val ending = List(
      of("u32", "if k < 2: [k] else: if build(k - 2).fold(true, (_, _) -> false): [] else: build(k - 1)"),
      of("u32", "if 1 <= k: build(k / 2) else: []"),
      of("i32", "if k < 0: [] else: List.Cons(k, build(k - 1))"),
      of("u8", "if k > 254: [] else: List.Cons(k, build(k + 1))"),
      of("u8", "if 9 >= k: build(2 * k + 1) else: []")
    )
    ending.foreach(accepted)
    val endless = List(
      of("u32", "if k < 0: [] else: build(k / 2)"),
      of("u32", "if k >= 0: build(0) else: []"),
      of("u8", "if k <= 255: build(k + 1) else: []"),
      of("u32", "if k <= 2: build(k - 1) else: []"),
      of("u32", "if n < k: [] else: build(k + 1)")
    )
    endless.foreach(p => assertEquals(errors(p).map(_._1), List(DiagCode.E080), p))

  test("a remainder by the counter is smaller, where the counter is unsigned and not 0"):
    def of(ty: String, body: String) =
      s"""fn f(a: $ty, b: $ty) -> List of $ty with DivideByZero + Overflow =
         |    List.unfold((a, b), (pair, build) ->
         |        let (x, y) = pair
         |        $body)
         |""".stripMargin
    accepted(of("u32", "if y == 0: [] else: List.Cons(y, build((y, x % y)))"))
    accepted(of("u64", "if y > 0: (if x > 9: build((y, x % y)) else: build((x, y / 2))) else: []"))
    val endless = List(
      of("u32", "List.Cons(y, build((y, x % y)))"),
      of("u32", "if x == 0: [] else: build((y, x % y))"),
      of("u32", "if y == 0: [] else: build((x, y % x))"),
      of("u32", "if y == 0: [] else: build((y, x % 7))"),
      of("u32", "if y == 0: [] else: build((y, (x % y) + 1))"),
      of("i32", "if y == 0: [] else: build((y, x % y))")
    )
    endless.foreach(p => assertEquals(errors(p).map(_._1), List(DiagCode.E080), p))

  /** Refused: the same value again, a test of something else, a name bound again after the test, and both directions. */
  test("a seed that its guard states to be past the counter is, whatever it is made of"):
    def of(ty: String, body: String) =
      s"""fn t(f: $ty -> $ty, s: $ty) -> List of $ty =
         |    List.unfold(s, (i, build) ->
         |        let p = f(i)
         |        $body)
         |""".stripMargin
    val ending = List(
      "if p < i: List.Cons(i, build(p)) else: []",
      "if p > i && i != 7: List.Cons(i, build(p)) else: []",
      "if p >= i: [] else: List.Cons(i, build(p))",
      "if i <= p || i == 7: [] else: List.Cons(i, build(p))",
      "let q = p\n        if i > p: List.Cons(i, build(q)) else: []"
    )
    val endless = List(
      "if p <= i: List.Cons(i, build(p)) else: []",
      "if p < s: List.Cons(i, build(p)) else: []",
      "if p < i || i == 7: List.Cons(i, build(p)) else: []",
      "if p < i: List.Cons(i, build(f(p))) else: []",
      "if p < i:\n            let p = f(p)\n            List.Cons(i, build(p))\n        else: []",
      "if p < i: List.Cons(i, build(p)) else: if p > i: List.Cons(i, build(p)) else: []"
    )
    List("u64", "i32").foreach { ty =>
      ending.foreach(b => accepted(of(ty, b)))
      endless.foreach(b => assertEquals(errors(of(ty, b)).map(_._1), List(DiagCode.E080), b))
    }

  test("`build` passed on, or a step that is not in view, performs `Diverge`, in the rows of both"):
    val header = "fn give(b: (u64) -> List of u64, k: u64) -> List of u64 = b(k)\n\n"
    val passed = (row: String) =>
      header +
        s"fn f(n: u64) -> List of u64$row =\n    List.unfold(n, (k, build) -> if k == 0: [] else: give(build, k - 1))\n"
    assertEquals(errors(passed("")).map(_._1), List(DiagCode.E080))
    accepted(passed(" with Diverge"))
    val named = "fn f(s: S, step: (S, (S) -> List of A with Diverge) -> List of A with Diverge) -> List of A"
    accepted(s"$named with Diverge = List.unfold(s, step)\n")
    assertEquals(errors(s"$named = List.unfold(s, step)\n").map(_._1), List(DiagCode.E080))

  test("what a branch returns has the type, and what `build` takes is the seed"):
    val of =
      (body: String) => s"fn f(n: u64) -> List of u64 = List.unfold(n, (k, build) -> if k == 0: [] else: $body)\n"
    List("List.Cons(k, build(\"a\"))", "List.Cons(k, build(k - 1).size())", "k", "List.Cons(\"a\", build(k - 1))")
      .foreach(b => assertEquals(errors(of(b)).map(_._1).distinct, List(DiagCode.T002), b))

  test("no program can write the names the compiler gives the forms"):
    assert(errors("fn f(n: u64) -> Nat = Nat.$unfold(n, (k) -> Nat.Zero)\n").nonEmpty)
