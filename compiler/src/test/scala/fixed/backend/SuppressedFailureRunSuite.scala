package fixed.backend

/** Failures that cleanup lets escape while another is pending (`docs/plans/resource-ownership.md`, failure precedence
  * and suppression): the first failure reaches its handler, every release is attempted once, and the payload of each
  * later failure, which the runtime keeps on the first, is released with it. Payloads are built at run time; every
  * program runs in each build mode and the plain build, with no leak.
  */
class SuppressedFailureRunSuite extends munit.FunSuite, EmitHarness:

  private val prelude =
    """use std.io.Console
      |
      |data Handle:
      |    Handle(n: u64)
      |
      |Handle satisfies Resource of (Console + Fail of String):
      |    fn release =
      |        Console.printLine("release ".concat(self.n.show()))
      |        if self.n > 1: Fail.fail("close ".concat(self.n.show())) else: ()
      |
      |fn open(n: u64) -> Handle = Handle.Handle(n)
      |
      |fn work(fail: bool) -> u64 with Console + Fail of String =
      |    let a = open(1)
      |    let b = open(2)
      |    let c = open(3)
      |    if fail: Fail.fail("boom ".concat(a.n.show())) else: 7
      |
      |""".stripMargin

  test("the body's failure wins over two failing closes; with the body done the first close wins; no payload leaks"):
    val src = prelude +
      """fn main() -> () with Console =
        |    let r = handle work(false):
        |        Fail.fail(e) =>
        |            Console.printLine("caught ".concat(e))
        |            0
        |    Console.printLine(r.show())
        |    let s = handle work(true):
        |        Fail.fail(e) =>
        |            Console.printLine("caught ".concat(e))
        |            0
        |    Console.printLine(s.show())
        |    let t = handle work(true):
        |        Fail.fail(_) => 5
        |    Console.printLine(t.show())
        |""".stripMargin
    val once = "release 3\nrelease 2\nrelease 1\n"
    check("suppressed_closes", src, once + "caught close 3\n0\n" + once + "caught boom 1\n0\n" + once + "5\n")

  test("a release that fails after its own failing cleanup: nested suspensions keep every payload until the handler"):
    val src = prelude +
      """data Duo:
        |    Duo(n: u64)
        |
        |fn closing(n: u64) -> () with Console + Fail of String =
        |    let h = open(n)
        |    Fail.fail("pair ".concat(n.show()))
        |
        |Duo satisfies Resource of (Console + Fail of String):
        |    fn release = closing(self.n)
        |
        |fn two(fail: bool) -> u64 with Console + Fail of String =
        |    let p = Duo.Duo(4)
        |    let q = Duo.Duo(5)
        |    if fail: Fail.fail("body".concat("")) else: 1
        |
        |fn main() -> () with Console =
        |    let r = handle two(true):
        |        Fail.fail(e) =>
        |            Console.printLine("caught ".concat(e))
        |            0
        |    Console.printLine(r.show())
        |    let s = handle two(false):
        |        Fail.fail(e) =>
        |            Console.printLine("caught ".concat(e))
        |            0
        |    Console.printLine(s.show())
        |""".stripMargin
    check("suppressed_nested", src, "release 5\nrelease 4\ncaught body\n0\nrelease 5\nrelease 4\ncaught pair 5\n0\n")

  test("a clause that fails again inside a clause: the inner caught failure and its suppressed ones are released"):
    val src = prelude +
      """fn again(fail: bool) -> u64 with Console + Fail of String =
        |    handle work(fail):
        |        Fail.fail(e) =>
        |            Console.printLine("inner ".concat(e))
        |            Fail.fail("again ".concat(e))
        |
        |fn main() -> () with Console =
        |    let n = handle again(true):
        |        Fail.fail(e) =>
        |            Console.printLine("outer ".concat(e))
        |            0
        |    Console.printLine(n.show())
        |""".stripMargin
    check("suppressed_again", src, "release 3\nrelease 2\nrelease 1\ninner boom 1\nouter again boom 1\n0\n")

  test("payloads of parameter type and immediates travel with their witness: taken, ignored and suppressed"):
    val src =
      """use std.io.Console
        |
        |data Code:
        |    Code(n: u64)
        |
        |data Handle:
        |    Handle(n: u64)
        |
        |Handle satisfies Resource of (Console + Fail of Code):
        |    fn release =
        |        Console.printLine("release ".concat(self.n.show()))
        |        Fail.fail(Code.Code(self.n))
        |
        |fn generic(x: T) -> u64 with Fail of T = Fail.fail(x)
        |
        |fn codes(fail: bool) -> u64 with Console + Fail of Code =
        |    let a = Handle.Handle(1)
        |    let b = Handle.Handle(2)
        |    if fail: Fail.fail(Code.Code(9)) else: 0
        |
        |fn main() -> () with Console =
        |    let g = handle generic("heap ".concat("payload")):
        |        Fail.fail(e) =>
        |            Console.printLine(e)
        |            2
        |    Console.printLine(g.show())
        |    let h = handle generic("dropped ".concat("payload")):
        |        Fail.fail(_) => 1
        |    Console.printLine(h.show())
        |    let i = handle codes(true):
        |        Fail.fail(c) => c.n
        |    Console.printLine(i.show())
        |    let j = handle codes(false):
        |        Fail.fail(c) => c.n
        |    Console.printLine(j.show())
        |""".stripMargin
    check(
      "suppressed_witness",
      src,
      "heap payload\n2\n1\nrelease 2\nrelease 1\n9\nrelease 2\nrelease 1\n2\n"
    )
