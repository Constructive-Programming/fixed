package fixed.parsing

import fixed.ast.Trees
import fixed.diagnostics.DiagCode
import munit.FunSuite

/** What `par` stands before, and which arguments are its lanes (`spec/quantities.md` Rule Q5.13.e.1). */
class ParSuite extends FunSuite with ParserTestSupport:

  /** The source text of each lane in `e`, in order. */
  private def lanes(e: String): List[String] =
    val head = "fn main() -> u64 = "
    val src = s"$head$e\n"
    Trees.subtrees(single(parseClean(src))).toList.collect { case Trees.Ascribed(_, Trees.Lane(_, at, _), _) =>
      src.substring(at.start, at.end)
    }

  test("the arguments that take something to compute are lanes, the receiver included"):
    List(
      "par f(a(1), b(2))" -> List("a(1)", "b(2)"),
      "par T.C(a(1), 7, b(2))" -> List("a(1)", "b(2)"),
      "par a(1).join(b(2))" -> List("a(1)", "b(2)"),
      "par (a(1), b(2))" -> List("a(1)", "b(2)"),
      "par [a(1), x, b(2), c(3)]" -> List("a(1)", "b(2)", "c(3)"),
      "par (a(1) + b(2))" -> List("a(1)", "b(2)"),
      "par ((x, y) -> x)(a(1), b(2))" -> List("a(1)", "b(2)"),
      "par f(x, -1, T.E, () -> a(1), (), \"s\", a(1), b(2))" -> List("a(1)", "b(2)")
    ).foreach((e, expected) => assertEquals(lanes(e), expected, e))

  test("`par` takes the last call after it, before any operator, and one inside a lane has lanes of its own"):
    assertEquals(lanes("par f(a(1), b(2)) + g(c(3), d(4))"), List("a(1)", "b(2)"))
    assertEquals(lanes("par f(a(1), b(2)).join(c(3))"), List("f(a(1), b(2))", "c(3)"))
    assertEquals(lanes("par f(par g(a(1), b(2)), c(3))"), List("g(a(1), b(2))", "a(1)", "b(2)", "c(3)"))

  test("Rule Q5.13.e.2: `par` before a `tabulate` marks the call as a whole, however few arguments it has"):
    List("C.tabulate(a(1), (i) -> i)", "C.tabulate(9, f)", "C.tabulate(a(1), b(2), (x, y) -> x)").foreach(e =>
      assertEquals(lanes(s"par $e"), List(e))
    )
    assertEquals(lanes("par C.tabulate(9, f).join(a(1))"), List("C.tabulate(9, f)", "a(1)"))

  test("Rule Q5.13.e.3: `par` before a `fold` marks the call as a whole, or the pipe that it ends"):
    List("xs.fold(a(1), f)", "fold(s, a(1), b(2))", "C.fold(xs, 0, f)").foreach(e =>
      assertEquals(lanes(s"par $e"), List(e))
    )
    assertEquals(lanes("par (s |> map(f) |> fold(0, g))").size, 1)
    assertEquals(lanes("s |> map(f) |> par fold(0, g) |> h"), List("s |> map(f) |> par fold(0, g)"))

  test("no call, one lane or more than eight are P020, once"):
    val nine = List.tabulate(9)(i => s"a($i)").mkString(", ")
    List(
      "par x" -> "there is no call",
      "par (a(1) == 1 && b(2) == 2)" -> "there is no call",
      "par f(x, 1)" -> "here are 0",
      "par f(a(1))" -> "here is one",
      "par f(a(1)) + g(b(2))" -> "here is one",
      s"par f($nine)" -> "here are 9"
    ).foreach { (e, why) =>
      val ds = parseResult(s"fn main() -> u64 = $e\n").diagnostics.toList
      assertEquals(ds.map(_.code), List(DiagCode.P020), e)
      assert(ds.head.message.contains(why), ds.head.message)
    }
