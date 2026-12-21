package fixed.backend

/** Abort boundaries of pending owners (`docs/plans/resource-ownership.md`, item 52) at the two places a pending owner's
  * protection used to have a gap. A call or operator that moves an earlier owner while a later owner is live across it:
  * an abort in an operand before the move cleans the later owner first (reverse acquisition order); an abort in the
  * callee after the move leaves the moved owner to the callee and cleans the later one once. A dropped value (a
  * discarded statement, `let _`, a wildcard that drops an owned part) whose release aborts: the live pending owners
  * are still cleaned, and the first failure is the one handled, also when their releases fail too. A recording
  * `release` prints each attempt; every program runs in each build mode, `--no-specialise` included, with no leak.
  */
class PendingAbortBoundaryRunSuite extends munit.FunSuite, EmitHarness:

  private val prelude =
    """use std.io.Console
      |
      |data H:
      |    H(n: u64, fails: bool)
      |
      |H satisfies Resource of (Console + Fail of String):
      |    fn release =
      |        Console.printLine("release ".concat(self.n.show()))
      |        if self.fails: Fail.fail("fail ".concat(self.n.show())) else: ()
      |
      |fn boom(fail: bool) -> u64 with Fail of String =
      |    if fail: Fail.fail("failed") else: 0
      |
      |fn sink(n: u64, consume h: H, fail: bool) -> () with Console + Fail of String =
      |    Console.printLine("sink ".concat(h.n.show()))
      |    let _ = boom(fail)
      |    ()
      |
      |fn mk(n: u64, fails: bool) -> H = H.H(n, fails)
      |
      |""".stripMargin

  private def handled(call: String): String =
    s"""    handle $call:
       |        Fail.fail(e) => Console.printLine(e)
       |""".stripMargin

  private def main(calls: String*): String =
    "fn main() -> () with Console =\n" + calls.map(handled).mkString + "    Console.printLine(\"end\")\n"

  test("an operand abort before a call moves an earlier owner cleans the later live owner first"):
    val src = prelude +
      """fn call(before: bool, inside: bool) -> () with Console + Fail of String =
        |    let earlier = H.H(1, false)
        |    let later = H.H(2, false)
        |    sink(boom(before), earlier, inside)
        |
        |fn piped(before: bool, inside: bool) -> () with Console + Fail of String =
        |    let earlier = H.H(3, false)
        |    let later = H.H(4, false)
        |    boom(before) |> sink(earlier, inside)
        |
        |""".stripMargin + main(
        "call(true, false)",
        "call(false, true)",
        "call(false, false)",
        "piped(true, false)",
        "piped(false, true)"
      )
    check(
      "pendingabort_lifo",
      src,
      "release 2\nrelease 1\nfailed\n" + "sink 1\nrelease 1\nrelease 2\nfailed\n" + "sink 1\nrelease 1\nrelease 2\n" +
        "release 4\nrelease 3\nfailed\n" + "sink 3\nrelease 3\nrelease 4\nfailed\nend\n"
    )

  test("a later owner that is itself moved later is cleaned once, before the earlier one, by an operand abort"):
    val src = prelude +
      """fn both(before: bool, inside: bool, after: bool) -> () with Console + Fail of String =
        |    let earlier = H.H(1, false)
        |    let later = H.H(2, false)
        |    sink(boom(before), earlier, inside)
        |    sink(0, later, after)
        |
        |""".stripMargin + main("both(true, false, false)", "both(false, true, false)", "both(false, false, true)")
    check(
      "pendingabort_lifo_moved",
      src,
      "release 2\nrelease 1\nfailed\n" + "sink 1\nrelease 1\nrelease 2\nfailed\n" +
        "sink 1\nrelease 1\nsink 2\nrelease 2\nfailed\nend\n"
    )

  test("a dropped value whose release aborts leaves no pending owner behind, and the first failure wins"):
    val src = prelude +
      """fn dropLet(second: bool) -> () with Console + Fail of String =
        |    let h = H.H(2, second)
        |    let _ = H.H(1, true)
        |    sink(0, h, false)
        |
        |fn dropStatement(second: bool) -> () with Console + Fail of String =
        |    let h = H.H(4, second)
        |    mk(3, true)
        |    sink(0, h, false)
        |
        |fn dropPart() -> () with Console + Fail of String =
        |    let h = H.H(6, false)
        |    let (_, n) = (H.H(5, true), 7)
        |    sink(n, h, false)
        |
        |fn noAbort() -> () with Console + Fail of String =
        |    let h = H.H(9, false)
        |    let _ = H.H(8, false)
        |    sink(0, h, false)
        |
        |""".stripMargin + main(
        "dropLet(false)",
        "dropLet(true)",
        "dropStatement(false)",
        "dropStatement(true)",
        "dropPart()",
        "noAbort()"
      )
    check(
      "pendingabort_discard",
      src,
      "release 1\nrelease 2\nfail 1\n" + "release 1\nrelease 2\nfail 1\n" + "release 3\nrelease 4\nfail 3\n" +
        "release 3\nrelease 4\nfail 3\n" + "release 5\nrelease 6\nfail 5\n" + "release 8\nsink 9\nrelease 9\nend\n"
    )
