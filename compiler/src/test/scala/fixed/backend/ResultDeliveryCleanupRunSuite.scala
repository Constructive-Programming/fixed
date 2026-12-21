package fixed.backend

/** An owned result is protected until it reaches its receiver (`docs/plans/resource-ownership.md`, item 52): when a
  * scope ends normally and one of its own cleanups aborts, the result already produced is cleaned too, once, after
  * those cleanups; the first failure goes on, and one the result's cleanup adds is kept on it as suppressed. A result
  * delivered is never cleaned again, and a scope whose body aborted has no result to clean. A recording `release`
  * prints each attempt and fails for 1 and 5; every program runs in each build mode and the plain build, with no leak.
  */
class ResultDeliveryCleanupRunSuite extends munit.FunSuite, EmitHarness:

  private val prelude =
    """use std.io.Console
      |
      |data H:
      |    H(n: u64)
      |
      |fn failing(n: u64) -> bool = n == 1 || n == 5
      |
      |H satisfies Resource of (Console + Fail of String):
      |    fn release =
      |        Console.printLine("release ".concat(self.n.show()))
      |        if failing(self.n): Fail.fail("close ".concat(self.n.show())) else: ()
      |
      |data Two:
      |    Two(a: H, b: H)
      |
      |fn sink(consume h: H) -> () with Console + Fail of String = Console.printLine("received ".concat(h.n.show()))
      |
      |fn sinkTwo(consume t: Two) -> () with Console + Fail of String = Console.printLine("received two")
      |
      |""".stripMargin

  private def handled(call: String): String =
    s"""    handle $call:
       |        Fail.fail(e) => Console.printLine("caught ".concat(e))
       |""".stripMargin

  private def main(calls: String*): String =
    "fn main() -> () with Console =\n" + calls.map(handled).mkString + "    Console.printLine(\"end\")\n"

  private def lines(ls: String*): String = ls.map(_ + "\n").mkString

  test("a function's local release aborts delivery: the produced result is cleaned once, the failure goes on"):
    val src = prelude +
      """fn make(n: u64, r: u64) -> H with Console + Fail of String =
        |    let local = H.H(n)
        |    H.H(r)
        |
        |""".stripMargin + main("sink(make(1, 2))", "sink(make(3, 2))", "sink(make(1, 5))", "sink(make(3, 5))")
    check(
      "delivery_function",
      src,
      lines(
        "release 1",
        "release 2",
        "caught close 1",
        "release 3",
        "received 2",
        "release 2",
        "release 1",
        "release 5",
        "caught close 1",
        "release 3",
        "received 5",
        "release 5",
        "caught close 5",
        "end"
      )
    )

  test("an owned parameter's exit cleanup aborts delivery: the result is cleaned once"):
    val src = prelude +
      """fn swap(consume old: H, r: u64) -> H with Console + Fail of String = H.H(r)
        |
        |""".stripMargin + main("sink(swap(H.H(1), 2))", "sink(swap(H.H(3), 2))", "sink(swap(H.H(1), 5))")
    check(
      "delivery_param",
      src,
      lines(
        "release 1",
        "release 2",
        "caught close 1",
        "release 3",
        "received 2",
        "release 2",
        "release 1",
        "release 5",
        "caught close 1",
        "end"
      )
    )

  test("nested block scopes: the inner result is cleaned by the scope whose cleanup aborted, never twice"):
    val src = prelude +
      """fn nested(n: u64, m: u64) -> H with Console + Fail of String =
        |    let outer = H.H(m)
        |    if n > 0:
        |        let inner = H.H(n)
        |        H.H(2)
        |    else:
        |        H.H(4)
        |
        |""".stripMargin + main("sink(nested(1, 3))", "sink(nested(3, 5))", "sink(nested(3, 4))", "sink(nested(0, 5))")
    check(
      "delivery_nested",
      src,
      lines(
        "release 1",
        "release 2",
        "release 3",
        "caught close 1",
        "release 3",
        "release 5",
        "release 2",
        "caught close 5",
        "release 3",
        "release 4",
        "received 2",
        "release 2",
        "release 5",
        "release 4",
        "caught close 5",
        "end"
      )
    )

  test("a case binder's release aborts delivery of the moved binder; a lambda's owned parameter likewise"):
    val src = prelude +
      """fn pick(consume t: Two) -> H with Console + Fail of String =
        |    match t:
        |        Two.Two(a, b) => b
        |
        |fn run(f: (H) -> H with Console + Fail of String, n: u64) -> H with Console + Fail of String =
        |    f(H.H(n))
        |
        |""".stripMargin + main(
        "sink(pick(Two.Two(H.H(1), H.H(2))))",
        "sink(pick(Two.Two(H.H(3), H.H(2))))",
        "sink(run((h) -> H.H(2), 1))",
        "sink(run((h) -> H.H(2), 3))"
      )
    check(
      "delivery_case_lambda",
      src,
      lines(
        "release 1",
        "release 2",
        "caught close 1",
        "release 3",
        "received 2",
        "release 2",
        "release 1",
        "release 2",
        "caught close 1",
        "release 3",
        "received 2",
        "release 2",
        "end"
      )
    )

  test("a structural result is cleaned field by field, last first; generic evidence cleans a result of type T"):
    val src = prelude +
      """fn pair(n: u64) -> Two with Console + Fail of String =
        |    let local = H.H(n)
        |    Two.Two(H.H(2), H.H(3))
        |
        |fn keep(consume a: T, consume b: T) -> T with Fail of String = b
        |
        |""".stripMargin + main(
        "sinkTwo(pair(1))",
        "sinkTwo(pair(4))",
        "sink(keep(H.H(1), H.H(2)))",
        "sink(keep(H.H(3), H.H(2)))"
      )
    check(
      "delivery_structural_generic",
      src,
      lines(
        "release 1",
        "release 3",
        "release 2",
        "caught close 1",
        "release 4",
        "received two",
        "release 3",
        "release 2",
        "release 1",
        "release 2",
        "caught close 1",
        "release 3",
        "received 2",
        "release 2",
        "end"
      )
    )

  test("a local cleaned with a parameter still pending until its move: the result is cleaned once"):
    val src = prelude +
      """fn mixed(consume p: H, n: u64) -> H with Console + Fail of String =
        |    let local = H.H(n)
        |    sink(p)
        |    H.H(2)
        |
        |""".stripMargin + main("sink(mixed(H.H(4), 1))", "sink(mixed(H.H(4), 3))")
    check(
      "delivery_pending",
      src,
      lines(
        "received 4",
        "release 4",
        "release 1",
        "release 2",
        "caught close 1",
        "received 4",
        "release 4",
        "release 3",
        "received 2",
        "release 2",
        "end"
      )
    )

  test("a borrowed temporary's release after the call aborts delivery of the call's result"):
    val src = prelude +
      """fn fresh(h: H) -> H = H.H(2)
        |
        |""".stripMargin + main("sink(fresh(H.H(1)))", "sink(fresh(H.H(3)))")
    check(
      "delivery_temporary",
      src,
      lines("release 1", "release 2", "caught close 1", "release 3", "received 2", "release 2", "end")
    )

  test("controls: a body abort has no result to clean, success cleans nothing extra"):
    val src = prelude +
      """fn early(n: u64, fail: bool) -> H with Console + Fail of String =
        |    let local = H.H(n)
        |    if fail: Fail.fail("body") else: ()
        |    H.H(2)
        |
        |""".stripMargin + main("sink(early(3, true))", "sink(early(1, true))", "sink(early(3, false))")
    check(
      "delivery_controls",
      src,
      lines("release 3", "caught body", "release 1", "caught body", "release 3", "received 2", "release 2", "end")
    )
