package fixed.backend

/** Owned values during argument evaluation (`docs/plans/resource-ownership.md`, item 52): an owned temporary or a
  * moved owner already evaluated is cleaned when a later argument aborts, before the callee takes it at call entry; a
  * borrowed temporary is cleaned also when the callee aborts; an owned argument the callee took is never cleaned twice.
  * A moved field is its owner's until the move, the siblings left in it stay so after; an `if` or `match` yielding a
  * fresh or moved owner is held like any owned argument, one yielding a borrowed owner is not.
  * A recording `release` prints each attempt; every program runs in each build mode, with no leak.
  */
class ArgumentAbortCleanupRunSuite extends munit.FunSuite, EmitHarness:

  private val prelude =
    """use std.io.Console
      |
      |data Handle:
      |    Handle(n: u64)
      |
      |Handle satisfies Resource of Console:
      |    fn release = Console.printLine("release ".concat(self.n.show()))
      |
      |fn bad() -> u64 with Fail of String = Fail.fail("failed")
      |
      |fn good() -> u64 = 1
      |
      |fn mk(n: u64) -> Handle = Handle.Handle(n)
      |
      |fn sink(consume x: Handle, n: u64) -> () with Console = Console.printLine("sink ".concat(n.show()))
      |
      |""".stripMargin

  private def handled(call: String): String =
    s"""    handle $call:
       |        Fail.fail(e) => Console.printLine(e)
       |""".stripMargin

  test("a later argument's abort cleans the owned temporaries evaluated before it, last first"):
    val src = prelude +
      """fn sink2(consume x: Handle, consume y: Handle, n: u64) -> () with Console = Console.printLine(n.show())
        |
        |fn first(n: u64, consume x: Handle) -> () with Console = Console.printLine(n.show())
        |
        |fn main() -> () with Console =
        |""".stripMargin +
      handled("sink(Handle.Handle(8), bad())") +
      handled("sink2(Handle.Handle(10), mk(11), bad())") +
      handled("first(bad(), Handle.Handle(12))") +
      "    Console.printLine(\"end\")\n"
    check("argabort_later", src, "release 8\nfailed\nrelease 11\nrelease 10\nfailed\nfailed\nend\n")

  test("success and a callee abort clean an owned argument once, in the callee"):
    val src = prelude +
      """fn sinkfail(consume x: Handle, n: u64) -> () with Console + Fail of String = Fail.fail("callee")
        |
        |fn main() -> () with Console =
        |""".stripMargin +
      handled("sink(Handle.Handle(9), good())") +
      handled("sinkfail(Handle.Handle(13), good())") +
      "    Console.printLine(\"end\")\n"
    check("argabort_callee", src, "sink 1\nrelease 9\nrelease 13\ncallee\nend\n")

  test("a borrowed temporary is cleaned when a later argument or the callee aborts, and after a normal call"):
    val src = prelude +
      """fn peek(x: Handle, n: u64) -> () with Console = Console.printLine("peek ".concat(n.show()))
        |
        |fn peekfail(x: Handle, n: u64) -> () with Fail of String = Fail.fail("callee")
        |
        |fn main() -> () with Console =
        |""".stripMargin +
      handled("peek(Handle.Handle(14), bad())") +
      handled("peek(Handle.Handle(15), good())") +
      handled("peekfail(Handle.Handle(16), good())") +
      "    Console.printLine(\"end\")\n"
    check("argabort_borrowed", src, "release 14\nfailed\npeek 1\nrelease 15\nrelease 16\ncallee\nend\n")

  test("a moved owner, a generic owned argument and a tuple element are cleaned when a later one aborts"):
    val src = prelude +
      """fn moved() -> () with Console + Fail of String =
        |    let h = Handle.Handle(30)
        |    sink(h, bad())
        |
        |fn gsink(consume x: T, n: u64) -> () = ()
        |
        |fn generic(consume x: T) -> () with Fail of String = gsink(x, bad())
        |
        |fn tuple() -> () with Console + Fail of String =
        |    let _p = (Handle.Handle(50), bad())
        |    Console.printLine("built")
        |
        |fn main() -> () with Console =
        |""".stripMargin +
      handled("moved()") +
      handled("generic(Handle.Handle(40))") +
      handled("tuple()") +
      "    Console.printLine(\"end\")\n"
    check("argabort_moved", src, "release 30\nfailed\nrelease 40\nfailed\nrelease 50\nfailed\nend\n")

  private val records =
    """data P:
      |    P(h: Handle)
      |
      |data Q:
      |    Q(a: Handle, b: Handle)
      |
      |fn sinkfail(consume x: Handle, n: u64) -> () with Console + Fail of String = Fail.fail("callee")
      |
      |fn sink2(consume x: Handle, consume y: Handle, n: u64) -> () with Console = Console.printLine(n.show())
      |
      |fn peek(x: Handle, n: u64) -> () with Console = Console.printLine("peek ".concat(n.show()))
      |
      |""".stripMargin

  test(
    "a moved field is cleaned on an abort before its move or in a later argument, once, never after the callee has it"
  ):
    val src = prelude + records +
      """fn ok() -> () with Console + Fail of String =
        |    let p = P.P(Handle.Handle(1))
        |    sink(p.h, good())
        |
        |fn later() -> () with Console + Fail of String =
        |    let p = P.P(Handle.Handle(2))
        |    sink(p.h, bad())
        |
        |fn borrowed() -> () with Console + Fail of String =
        |    let p = P.P(Handle.Handle(3))
        |    peek(p.h, bad())
        |
        |fn before() -> () with Console + Fail of String =
        |    let p = P.P(Handle.Handle(4))
        |    let n = bad()
        |    sink(p.h, n)
        |
        |fn callee() -> () with Console + Fail of String =
        |    let p = P.P(Handle.Handle(5))
        |    sinkfail(p.h, good())
        |
        |fn main() -> () with Console =
        |""".stripMargin +
      handled("ok()") + handled("later()") + handled("borrowed()") + handled("before()") + handled("callee()") +
      "    Console.printLine(\"end\")\n"
    check(
      "argabort_field",
      src,
      "sink 1\nrelease 1\nrelease 2\nfailed\nrelease 3\nfailed\nrelease 4\nfailed\nrelease 5\ncallee\nend\n"
    )

  test("fields moved one by one: the siblings left in the owner are cleaned with the held ones, last acquired first"):
    val src = prelude + records +
      """fn both() -> () with Console + Fail of String =
        |    let q = Q.Q(Handle.Handle(6), Handle.Handle(7))
        |    sink2(q.a, q.b, bad())
        |
        |fn between() -> () with Console + Fail of String =
        |    let q = Q.Q(Handle.Handle(8), Handle.Handle(9))
        |    sink(q.a, good())
        |    let n = bad()
        |    sink(q.b, n)
        |
        |fn sibling() -> () with Console + Fail of String =
        |    let q = Q.Q(Handle.Handle(10), Handle.Handle(11))
        |    sink(q.a, bad())
        |    sink(q.b, good())
        |
        |fn main() -> () with Console =
        |""".stripMargin +
      handled("both()") + handled("between()") + handled("sibling()") +
      "    Console.printLine(\"end\")\n"
    check(
      "argabort_fields",
      src,
      "release 7\nrelease 6\nfailed\nsink 1\nrelease 8\nrelease 9\nfailed\nrelease 11\nrelease 10\nfailed\nend\n"
    )

  test(
    "an if or match yielding a fresh or moved owner is held until the callee has it; a borrowed one stays its scope's"
  ):
    val src = prelude + records +
      """fn branch(t: bool) -> () with Console + Fail of String =
        |    sink((if t: Handle.Handle(12) else: Handle.Handle(13)), bad())
        |
        |fn branchOk(t: bool) -> () with Console + Fail of String =
        |    sink((if t: Handle.Handle(14) else: Handle.Handle(15)), good())
        |
        |fn matched(t: bool) -> () with Console + Fail of String =
        |    let h = Handle.Handle(17)
        |    sink((match t:
        |        true => h
        |        false => Handle.Handle(18)), bad())
        |
        |fn moved(t: bool) -> () with Console + Fail of String =
        |    let h = Handle.Handle(19)
        |    sink((if t: h else: mk(20)), bad())
        |
        |fn alias(t: bool) -> () with Console + Fail of String =
        |    let h1 = Handle.Handle(21)
        |    let h2 = Handle.Handle(22)
        |    peek((if t: h1 else: h2), bad())
        |
        |fn main() -> () with Console =
        |""".stripMargin +
      handled("branch(true)") + handled("branch(false)") + handled("branchOk(false)") + handled("matched(true)") +
      handled("matched(false)") + handled("moved(true)") + handled("moved(false)") + handled("alias(true)") +
      "    Console.printLine(\"end\")\n"
    check(
      "argabort_branch",
      src,
      "release 12\nfailed\nrelease 13\nfailed\nsink 1\nrelease 15\nrelease 17\nfailed\nrelease 17\nrelease 18\nfailed\n" +
        "release 19\nfailed\nrelease 19\nrelease 20\nfailed\nrelease 22\nrelease 21\nfailed\nend\n"
    )
