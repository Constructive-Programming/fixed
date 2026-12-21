package fixed.backend

/** The payload of a caught prelude `Fail.fail` (`docs/plans/resource-ownership.md`, item 52): `Fail.fail(x)` transfers
  * `x` to the runtime and on to the catching clause, which owns it. A clause binder still holding it at the clause's
  * end, normal or by an abort, releases it there; a wildcard releases it at once; a move (release, rethrow, result)
  * hands it on, once. The payload holds a `String`, so it is a heap cell and a leak shows in the counters; every
  * program runs in each build mode and the plain build.
  */
class PayloadOwnershipRunSuite extends munit.FunSuite, EmitHarness:

  private val prelude =
    """use std.io.Console
      |
      |data H:
      |    H(n: u64, label: String)
      |
      |H satisfies Resource of Console:
      |    fn release = Console.printLine("release ".concat(self.label))
      |
      |fn run(n: u64) -> () with Fail of H = Fail.fail(H.H(n, "p".concat(n.show())))
      |
      |""".stripMargin

  test("an unused payload is released at the clause's end, a released one once"):
    val src = prelude +
      """fn main() -> () with Console =
        |    handle run(1):
        |        Fail.fail(err) => Console.printLine("caught")
        |    handle run(2):
        |        Fail.fail(err) =>
        |            err.release()
        |            Console.printLine("released")
        |""".stripMargin
    check("payload_unused", src, "caught\nrelease p1\nrelease p2\nreleased\n")

  test("a wildcard or `let _` drops the payload at once; a branch that does not move it releases it at its end"):
    val src = prelude +
      """fn pick(n: u64) -> () with Console =
        |    handle run(n):
        |        Fail.fail(err) =>
        |            if err.n > 3: err.release() else: Console.printLine("small")
        |fn main() -> () with Console =
        |    handle run(1):
        |        Fail.fail(_) => Console.printLine("wild")
        |    handle run(2):
        |        Fail.fail(err) =>
        |            let _ = err
        |            Console.printLine("dropped")
        |    pick(3)
        |    pick(4)
        |""".stripMargin
    check("payload_dropped", src, "release p1\nwild\nrelease p2\ndropped\nsmall\nrelease p3\nrelease p4\n")

  test("a moved payload goes to its receiver once: a result, a rethrow to an outer handler"):
    val src = prelude +
      """fn make() -> H with Fail of H = Fail.fail(H.H(5, "kept"))
        |fn get() -> H with Console =
        |    handle make():
        |        Fail.fail(err) => err
        |fn inner() -> () with Console + Fail of H =
        |    handle run(6):
        |        Fail.fail(err) =>
        |            Console.printLine("inner")
        |            Fail.fail(err)
        |fn main() -> () with Console =
        |    let h = get()
        |    Console.printLine("got ".concat(h.label))
        |    h.release()
        |    handle inner():
        |        Fail.fail(e) => Console.printLine("outer ".concat(e.label))
        |""".stripMargin
    check("payload_moved", src, "got kept\nrelease kept\ninner\nouter p6\nrelease p6\n")

  test("a clause that aborts releases its payload before the abort goes on; nested clauses each own theirs"):
    val src = prelude +
      """fn mid() -> () with Console + Fail of String =
        |    handle run(7):
        |        Fail.fail(err) =>
        |            Console.printLine("mid")
        |            Fail.fail("oops")
        |fn main() -> () with Console =
        |    handle mid():
        |        Fail.fail(o) => Console.printLine(o)
        |    handle run(8):
        |        Fail.fail(a) =>
        |            handle run(9):
        |                Fail.fail(b) => Console.printLine("both")
        |""".stripMargin
    check("payload_abort", src, "mid\nrelease p7\noops\nboth\nrelease p9\nrelease p8\n")

  test("plain-data payloads are unchanged"):
    val src = header +
      """fn fail(n: u64) -> u64 with Fail of String = if n > 1: Fail.fail("big ".concat(n.show())) else: n
        |fn main() -> () with Console =
        |    let r = handle fail(2):
        |        Fail.fail(e) =>
        |            Console.printLine(e)
        |            0
        |    let s = handle fail(1):
        |        Fail.fail(_) => 9
        |    Console.printLine(r.show().concat(" ").concat(s.show()))
        |""".stripMargin
    check("payload_plain", src, "big 2\n0 1\n")
