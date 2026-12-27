package fixed.backend

/** Structural cleanup when a release fails (`docs/plans/resource-ownership.md`, item 52): a data value, tuple or list
  * cleaned field by field attempts every field, last first, even after one fails. The first failure reaches the
  * handler; the later ones are kept on it as suppressed and released with it. A recording `release` prints each attempt
  * and fails for the numbers in `failing`; every program runs in each build mode and the plain build, with no leak.
  */
class StructuralCleanupRunSuite extends munit.FunSuite, EmitHarness:

  private val prelude =
    """use std.io.Console
      |
      |data Handle:
      |    Handle(n: u64)
      |
      |fn failing(n: u64) -> bool = n == 3 || n == 5 || n >= 100
      |
      |Handle satisfies Resource of (Console + Fail of String):
      |    fn release =
      |        Console.printLine("release ".concat(self.n.show()))
      |        if failing(self.n): Fail.fail("close ".concat(self.n.show())) else: ()
      |
      |data Box:
      |    Full(a: Handle, b: Handle, c: Handle)
      |    Empty
      |
      |fn discard(consume x: T) -> () = ()
      |
      |fn h(n: u64) -> Handle = Handle.Handle(n)
      |
      |""".stripMargin

  private def handled(call: String): String =
    s"""    handle $call:
       |        Fail.fail(e) => Console.printLine("caught ".concat(e))
       |""".stripMargin

  private def releases(ns: Int*): String = ns.map(n => s"release $n\n").mkString

  test("a list released through a generic discard attempts every element, last first, then the first failure"):
    val src = prelude +
      "fn main() -> () with Console =\n" +
      handled("discard([h(1), h(2), h(3)])") +
      handled("discard([h(3), h(4), h(5)])") +
      handled("discard([h(1), h(2)])") +
      "    Console.printLine(\"end\")\n"
    check(
      "structural_list",
      src,
      releases(3, 2, 1) + "caught close 3\n" + releases(5, 4, 3) + "caught close 5\n" + releases(2, 1) + "end\n"
    )

  test("tuples and data fields: every field attempted last first, first failure wins, empty variants clean nothing"):
    val src = prelude +
      "fn main() -> () with Console =\n" +
      handled("discard((h(1), (h(3), h(2))))") +
      handled("discard(((h(3), h(4)), h(5)))") +
      handled("discard(Box.Full(h(5), h(3), h(1)))") +
      handled("discard(Box.Empty)") +
      handled("discard([] is List of Handle)") +
      "    Console.printLine(\"end\")\n"
    check(
      "structural_fields",
      src,
      releases(2, 3, 1) + "caught close 3\n" + releases(5, 4, 3) + "caught close 5\n" +
        releases(1, 3, 5) + "caught close 3\nend\n"
    )

  test("nested containers: inner values are cleaned whole, last first, failures in several of them"):
    val src = prelude +
      "fn main() -> () with Console =\n" +
      handled("discard([(h(1), h(3)), (h(4), h(5))])") +
      handled("discard(([h(1), h(3)], (Box.Full(h(5), h(6), h(7)), [[h(8)], [], [h(9), h(10)]])))") +
      handled("discard([Box.Empty, Box.Full(h(1), h(2), h(3))])") +
      "    Console.printLine(\"end\")\n"
    check(
      "structural_nested",
      src,
      releases(5, 4, 3, 1) + "caught close 5\n" + releases(10, 9, 8, 7, 6, 5, 3, 1) + "caught close 5\n" +
        releases(3, 2, 1) + "caught close 3\nend\n"
    )

  test("a failing body wins over failing structural cleanup of its owned list"):
    val src = prelude +
      """fn work(fail: bool) -> u64 with Console + Fail of String =
        |    let xs = [h(1), h(3), h(5)]
        |    if fail: Fail.fail("boom") else: 7
        |
        |fn main() -> () with Console =
        |    let a = handle work(true):
        |        Fail.fail(e) =>
        |            Console.printLine("caught ".concat(e))
        |            0
        |    let b = handle work(false):
        |        Fail.fail(e) =>
        |            Console.printLine("caught ".concat(e))
        |            0
        |    Console.printLine(a.show().concat(" ").concat(b.show()))
        |""".stripMargin
    check(
      "structural_body",
      src,
      releases(5, 3, 1) + "caught boom\n" + releases(5, 3, 1) + "caught close 5\n0 0\n"
    )

  test("a long list whose every release fails: all attempted, first failure caught, suppressed ones released"):
    val src = prelude +
      """fn handles(from: u64, to: u64) -> List of Handle =
        |    List.unfold(from, (i, build) ->
        |        if i >= to:
        |            List.Nil
        |        else:
        |            List.Cons(h(i), build(i + 1))
        |    )
        |
        |fn main() -> () with Console =
        |""".stripMargin +
      handled("discard(handles(100, 400))") +
      "    Console.printLine(\"end\")\n"
    check("structural_long", src, releases((399 to 100 by -1)*) + "caught close 399\nend\n")
