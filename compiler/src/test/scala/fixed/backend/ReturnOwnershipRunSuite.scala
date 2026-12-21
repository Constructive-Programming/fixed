package fixed.backend

class ReturnOwnershipRunSuite extends munit.FunSuite, EmitHarness:
  private val prelude =
    """use std.io.Console
      |data H:
      |    H(n: u64)
      |H satisfies Resource of Console:
      |    fn release = Console.printLine(self.n.show())
      |fn get(n: u64) -> H with Fail of String =
      |    if n == 0: Fail.fail("none") else: H.H(n)
      |""".stripMargin

  test("a return clause cleans its binder on exit, drops a wildcard immediately and skips both on failure"):
    val src = prelude +
      """fn run(n: u64) -> () with Console =
        |    handle get(n):
        |        Fail.fail(err) => Console.printLine(err)
        |        return(h) => Console.printLine("ok")
        |fn main() -> () with Console =
        |    run(1)
        |    run(0)
        |    handle get(2):
        |        Fail.fail(err) => Console.printLine(err)
        |        return(_) => Console.printLine("after")
        |""".stripMargin
    check("return_owned", src, "ok\n1\nnone\n2\nafter\n")

  test("a destructuring return pattern drops only its wildcard and a borrowed result stays with the caller"):
    val src = prelude +
      """fn pair() -> (H, H) with Fail of String = (get(5), H.H(6))
        |fn read(h: H) -> () with Console = Console.printLine("read ".concat(h.n.show()))
        |fn main() -> () with Console =
        |    read(handle pair():
        |        Fail.fail(err) => H.H(0)
        |        return((_, h)) => h
        |    )
        |""".stripMargin
    check("return_borrowed", src, "5\nread 6\n6\n")

  test("a returned owner transfers once and an aborting return clause releases its live binder"):
    val src = prelude +
      """fn transfer() -> H with Console =
        |    handle get(3):
        |        Fail.fail(err) => H.H(0)
        |        return(h) => h
        |fn fail() -> () with Console + Fail of String =
        |    handle get(4):
        |        Fail.fail(err) => ()
        |        return(h) => Fail.fail("later")
        |fn main() -> () with Console =
        |    let x = transfer()
        |    Console.printLine("received")
        |    x.release()
        |    handle fail():
        |        Fail.fail(err) => Console.printLine(err)
        |""".stripMargin
    check("return_transfer", src, "received\n3\n4\nlater\n")
