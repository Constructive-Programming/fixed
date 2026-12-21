package fixed.backend

/** Abort protection of an owner from its acquisition up to the point that moves it (`docs/plans/resource-ownership.md`,
  * item 52): an abort before the move releases it once, in the scope that acquired it; after the move its receiver
  * alone releases it, also when the receiver or a later call aborts. Covers straight-line code, an abort before a
  * branch and one in the moving arm, owned parameters, `let` locals and case binders, mixed with owners cleaned where
  * their scope ends (reverse acquisition order). A recording `release` prints each attempt; every program runs in each
  * build mode, `--no-specialise` included, with no leak.
  */
class MoveAbortCleanupRunSuite extends munit.FunSuite, EmitHarness:

  private val prelude =
    """use std.io.Console
      |
      |data Handle:
      |    Handle(n: u64)
      |
      |Handle satisfies Resource of Console:
      |    fn release = Console.printLine("release ".concat(self.n.show()))
      |
      |data Box:
      |    Full(h: Handle, m: Handle)
      |    Empty
      |
      |fn boom(fail: bool) -> () with Fail of String =
      |    if fail: Fail.fail("failed") else: ()
      |
      |fn sink(consume x: Handle) -> () with Console = Console.printLine("sink ".concat(x.n.show()))
      |
      |""".stripMargin

  private def handled(call: String): String =
    s"""    handle $call:
       |        Fail.fail(e) => Console.printLine(e)
       |""".stripMargin

  private def main(calls: String*): String =
    "fn main() -> () with Console =\n" + calls.map(handled).mkString + "    Console.printLine(\"end\")\n"

  test("a straight-line owner is released once by an abort before its move, and only by its receiver after it"):
    val src = prelude +
      """fn straight(n: u64, before: bool, after: bool) -> () with Console + Fail of String =
        |    let h = Handle.Handle(n)
        |    boom(before)
        |    sink(h)
        |    boom(after)
        |
        |""".stripMargin + main("straight(1, false, false)", "straight(2, true, false)", "straight(3, false, true)")
    check("moveabort_straight", src, "sink 1\nrelease 1\nrelease 2\nfailed\nsink 3\nrelease 3\nfailed\nend\n")

  test("an owner one branch moves is released by an abort before the branch and in the moving arm before the move"):
    val src = prelude +
      """fn before(n: u64, take: bool, fail: bool, after: bool) -> () with Console + Fail of String =
        |    let h = Handle.Handle(n)
        |    boom(fail)
        |    if take: sink(h) else: Console.printLine("kept")
        |    boom(after)
        |
        |fn during(n: u64, take: bool, fail: bool, after: bool) -> () with Console + Fail of String =
        |    let h = Handle.Handle(n)
        |    if take:
        |        boom(fail)
        |        sink(h)
        |        boom(after)
        |    else: Console.printLine("kept")
        |
        |""".stripMargin + main(
        "before(1, true, true, false)",
        "before(2, true, false, true)",
        "before(3, false, true, false)",
        "before(4, false, false, true)",
        "during(5, true, true, false)",
        "during(6, true, false, true)",
        "during(7, false, false, false)"
      )
    check(
      "moveabort_branch",
      src,
      "release 1\nfailed\nsink 2\nrelease 2\nfailed\nrelease 3\nfailed\nkept\nrelease 4\nfailed\n" +
        "release 5\nfailed\nsink 6\nrelease 6\nfailed\nkept\nrelease 7\nend\n"
    )

  test("a moved owned parameter is released by an abort before its move, after the later-acquired ones"):
    val src = prelude +
      """fn param(consume h: Handle, consume g: Handle, fail: bool, after: bool) -> () with Console + Fail of String =
        |    let k = Handle.Handle(9)
        |    boom(fail)
        |    sink(h)
        |    boom(after)
        |
        |""".stripMargin + main(
        "param(Handle.Handle(1), Handle.Handle(2), true, false)",
        "param(Handle.Handle(3), Handle.Handle(4), false, true)",
        "param(Handle.Handle(5), Handle.Handle(6), false, false)"
      )
    check(
      "moveabort_param",
      src,
      "release 9\nrelease 2\nrelease 1\nfailed\nsink 3\nrelease 3\nrelease 9\nrelease 4\nfailed\n" +
        "sink 5\nrelease 5\nrelease 9\nrelease 6\nend\n"
    )

  test("moved locals and case binders keep reverse acquisition order with owners their scope cleans"):
    val src = prelude +
      """fn locals(n: u64, o: u64, p: u64, fail: bool) -> () with Console + Fail of String =
        |    let a = Handle.Handle(n)
        |    let b = Handle.Handle(o)
        |    let c = Handle.Handle(p)
        |    boom(fail)
        |    sink(c)
        |    sink(a)
        |
        |fn arm(x: Box, fail: bool) -> () with Console + Fail of String =
        |    match x:
        |        Box.Full(h, m) =>
        |            boom(fail)
        |            sink(h)
        |        Box.Empty => ()
        |
        |""".stripMargin + main(
        "locals(1, 2, 3, true)",
        "locals(4, 5, 6, false)",
        "arm(Box.Full(Handle.Handle(7), Handle.Handle(8)), true)",
        "arm(Box.Full(Handle.Handle(9), Handle.Handle(10)), false)"
      )
    check(
      "moveabort_order",
      src,
      "release 3\nrelease 2\nrelease 1\nfailed\nsink 6\nrelease 6\nsink 4\nrelease 4\nrelease 5\n" +
        "release 8\nrelease 7\nfailed\nsink 9\nrelease 9\nrelease 10\nend\n"
    )

  test("a generic forwarder that can abort before moving its owner releases it through inferred cleanup evidence"):
    val src = prelude +
      """fn keep(consume x: T) -> () with Console = Console.printLine("kept")
        |
        |fn forward(consume x: T, fail: bool) -> () with Console + Fail of String =
        |    boom(fail)
        |    keep(x)
        |
        |""".stripMargin +
      main("forward(Handle.Handle(1), true)", "forward(Handle.Handle(2), false)", "forward(5, true)")
    check("moveabort_generic", src, "release 1\nfailed\nkept\nrelease 2\nfailed\nend\n")
