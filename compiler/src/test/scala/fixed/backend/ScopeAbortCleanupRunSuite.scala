package fixed.backend

/** Abort protection of the owners a case, a lambda or a branch arm cleans when it ends (`docs/plans/resource-ownership.md`,
  * item 52): an abort inside the scope releases them once, last acquired first, and goes on to its handler; a normal
  * exit releases them once; an owner the scope moved is released by its receiver alone. A recording `release` prints
  * each attempt; every program runs in each build mode, with no leak.
  */
class ScopeAbortCleanupRunSuite extends munit.FunSuite, EmitHarness:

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
      |fn boom(fail: bool) -> u64 with Fail of String =
      |    if fail: Fail.fail("failed") else: 1
      |
      |fn sink(consume x: Handle) -> () with Console = Console.printLine("sink ".concat(x.n.show()))
      |
      |""".stripMargin

  private def handled(call: String): String =
    s"""    handle $call:
       |        Fail.fail(e) => Console.printLine(e)
       |""".stripMargin

  test("case binders are released once on normal exit and on an abort in the case body, last first"):
    val src = prelude +
      """fn arm(b: Box, fail: bool) -> () with Console + Fail of String =
        |    match b:
        |        Box.Full(h, m) =>
        |            Console.printLine("got ".concat(boom(fail).show()))
        |        Box.Empty => Console.printLine("empty")
        |
        |fn main() -> () with Console =
        |""".stripMargin +
      handled("arm(Box.Full(Handle.Handle(1), Handle.Handle(2)), false)") +
      handled("arm(Box.Full(Handle.Handle(3), Handle.Handle(4)), true)") +
      handled("arm(Box.Empty, true)") +
      "    Console.printLine(\"end\")\n"
    check("scopeabort_case", src, "got 1\nrelease 2\nrelease 1\nrelease 4\nrelease 3\nfailed\nempty\nend\n")

  test("a case binder moved before the abort is released by its receiver only"):
    val src = prelude +
      """fn arm(b: Box, fail: bool) -> () with Console + Fail of String =
        |    match b:
        |        Box.Full(h, m) =>
        |            sink(h)
        |            Console.printLine("got ".concat(boom(fail).show()))
        |        Box.Empty => ()
        |
        |fn main() -> () with Console =
        |""".stripMargin +
      handled("arm(Box.Full(Handle.Handle(1), Handle.Handle(2)), false)") +
      handled("arm(Box.Full(Handle.Handle(3), Handle.Handle(4)), true)") +
      "    Console.printLine(\"end\")\n"
    check(
      "scopeabort_casemoved",
      src,
      "sink 1\nrelease 1\ngot 1\nrelease 2\nsink 3\nrelease 3\nrelease 4\nfailed\nend\n"
    )

  test("an outer owner moved in one arm is released once by the other arm, on normal exit and on its abort"):
    val src = prelude +
      """fn branch(n: u64, take: bool, fail: bool) -> () with Console + Fail of String =
        |    let h = Handle.Handle(n)
        |    if take:
        |        sink(h)
        |        Console.printLine("moved ".concat(boom(fail).show()))
        |    else:
        |        Console.printLine("kept ".concat(boom(fail).show()))
        |
        |fn main() -> () with Console =
        |""".stripMargin +
      handled("branch(1, false, false)") +
      handled("branch(2, false, true)") +
      handled("branch(3, true, false)") +
      handled("branch(4, true, true)") +
      "    Console.printLine(\"end\")\n"
    check(
      "scopeabort_branch",
      src,
      "kept 1\nrelease 1\nrelease 2\nfailed\nsink 3\nrelease 3\nmoved 1\nsink 4\nrelease 4\nfailed\nend\n"
    )

  test("a case arm that does not move an outer owner releases it on its abort; the moving arm leaves it to the callee"):
    val src = prelude +
      """fn pick(n: u64, k: u64) -> () with Console + Fail of String =
        |    let h = Handle.Handle(n)
        |    match k:
        |        0 => sink(h)
        |        _ => Console.printLine("kept ".concat(boom(k > 1).show()))
        |
        |fn main() -> () with Console =
        |""".stripMargin +
      handled("pick(1, 0)") +
      handled("pick(2, 1)") +
      handled("pick(3, 2)") +
      "    Console.printLine(\"end\")\n"
    check("scopeabort_matcharm", src, "sink 1\nrelease 1\nkept 1\nrelease 2\nrelease 3\nfailed\nend\n")

  test("a lambda's owned parameter is released once on normal exit and on an abort in its body"):
    val src = prelude +
      """fn run(f: (Handle) -> u64 with Console + Fail of String, n: u64) -> u64 with Console + Fail of String =
        |    f(Handle.Handle(n))
        |
        |fn main() -> () with Console =
        |    let ok = handle run((h) -> boom(false), 1):
        |        Fail.fail(e) => 0
        |    Console.printLine(ok.show())
        |    let bad = handle run((h) -> boom(true), 2):
        |        Fail.fail(e) =>
        |            Console.printLine(e)
        |            0
        |    Console.printLine(bad.show())
        |""".stripMargin
    check("scopeabort_lambda", src, "release 1\n1\nrelease 2\nfailed\n0\n")
