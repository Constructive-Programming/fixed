package fixed.backend

/** Generic code that holds an owner where something may abort (`docs/plans/resource-ownership.md`, item 52): a callback
  * of an open row `E`, the cleanup of another type parameter, or a generic wrapper of either. The analysis infers the
  * `Cleanup of T` such code needs, so that an abort before the owner moves, or before an owned result is delivered,
  * cleans it, once. A recording `release` prints each attempt and fails for 1 and 5; every program runs in each build
  * mode and the plain build, with no leak.
  */
class GenericAbortCleanupRunSuite extends munit.FunSuite, EmitHarness:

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
      |fn sink(consume h: H) -> () with Console + Fail of String = Console.printLine("received ".concat(h.n.show()))
      |
      |data Two of (A, B):
      |    Two(a: A, b: B)
      |
      |fn sinkPair(consume p: Two of (H, H)) -> () with Console + Fail of String = Console.printLine("received pair")
      |
      |fn bad() -> () with Fail of String = Fail.fail("boom")
      |
      |fn fine() -> () with Console = Console.printLine("callback")
      |
      |""".stripMargin

  private def handled(call: String): String =
    s"""    handle $call:
       |        Fail.fail(e) => Console.printLine("caught ".concat(e))
       |""".stripMargin

  private def main(calls: String*): String =
    "fn main() -> () with Console =\n" + calls.map(handled).mkString + "    Console.printLine(\"end\")\n"

  private def lines(ls: String*): String = ls.map(_ + "\n").mkString

  test("an open row in a capability call or handler clause protects the enclosing owner's pending move"):
    val src = prelude +
      """cap Runner:
        |    fn run(f: () -> () with E) -> () with E
        |data R:
        |    R
        |R satisfies Runner:
        |    fn run(f: () -> () with E) -> () with E = f()
        |fn viaMethod(consume x: T, f: () -> () with E) -> T with E =
        |    R.R.run(f)
        |    x
        |fn viaClause(consume x: T, f: () -> () with E) -> T with E =
        |    handle bad():
        |        Fail.fail(_err) => f()
        |    x
        |
        |""".stripMargin +
      main("sink(viaMethod(H.H(2), bad))", "sink(viaClause(H.H(3), bad))", "sink(viaClause(H.H(4), fine))")
    check(
      "generic_clause_abort",
      src,
      lines("release 2", "caught boom", "release 3", "caught boom", "callback", "received 4", "release 4", "end")
    )

  test("consuming pair parameters release nested fields last first and continue after a failed release"):
    val src = prelude +
      """fn concrete(consume p: (H, H)) -> () with Console + Fail of String = ()
        |fn generic(consume p: (A, (B, A))) -> () = ()
        |
        |""".stripMargin + main("concrete((H.H(2), H.H(1)))", "generic((H.H(3), (H.H(4), H.H(5))))")
    check(
      "cleanup_pair_param",
      src,
      lines("release 1", "release 2", "caught close 1", "release 5", "release 4", "release 3", "caught close 5", "end")
    )

  test(
    "a callback of an open row aborts while the generic owner is held: it is cleaned once, then the failure goes on"
  ):
    val src = prelude +
      """fn hold(consume x: T, f: () -> () with E) -> T with E =
        |    f()
        |    x
        |
        |fn later(consume x: T, f: () -> () with E) -> T with E =
        |    let y = x
        |    f()
        |    y
        |
        |""".stripMargin + main("sink(hold(H.H(2), bad))", "sink(hold(H.H(2), fine))", "sink(later(H.H(3), bad))")
    check(
      "generic_row_abort",
      src,
      lines("release 2", "caught boom", "callback", "received 2", "release 2", "release 3", "caught boom", "end")
    )

  test("disposing another type parameter aborts delivery of the generic result: it is cleaned once"):
    val src = prelude +
      """fn keep(consume x: T, consume y: U) -> T = x
        |
        |fn keepTwo(consume x: T, consume y: U, consume z: V) -> Two of (T, U) = Two.Two(x, y)
        |
        |""".stripMargin + main(
        "sink(keep(H.H(2), H.H(1)))",
        "sink(keep(H.H(2), H.H(3)))",
        "sinkPair(keepTwo(H.H(2), H.H(3), H.H(1)))",
        "sinkPair(keepTwo(H.H(2), H.H(3), H.H(4)))"
      )
    check(
      "generic_cleanup_abort",
      src,
      lines(
        "release 1",
        "release 2",
        "caught close 1",
        "release 3",
        "received 2",
        "release 2",
        "release 1",
        "release 3",
        "release 2",
        "caught close 1",
        "release 4",
        "received pair",
        "release 3",
        "release 2",
        "end"
      )
    )

  test("generic wrappers pass the inferred cleanup on: the owner is cleaned once, declared after its use"):
    val src = prelude +
      """fn wrapHold(consume x: T, f: () -> () with E) -> T with E = hold(x, f)
        |
        |fn wrapKeep(consume x: T, consume y: U) -> T = keep(x, y)
        |
        |fn hold(consume x: T, f: () -> () with E) -> T with E =
        |    f()
        |    x
        |
        |fn keep(consume x: T, consume y: U) -> T = x
        |
        |""".stripMargin +
      main("sink(wrapHold(H.H(3), bad))", "sink(wrapKeep(H.H(4), H.H(1)))", "sink(wrapKeep(H.H(4), H.H(2)))")
    check(
      "generic_wrapper_abort",
      src,
      lines(
        "release 3",
        "caught boom",
        "release 1",
        "release 4",
        "caught close 1",
        "release 2",
        "received 4",
        "release 4",
        "end"
      )
    )
