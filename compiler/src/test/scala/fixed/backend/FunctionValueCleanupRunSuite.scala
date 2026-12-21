package fixed.backend

/** Generic functions used as values (`docs/plans/resource-ownership.md`, item 52): the closure over the function passes
  * the `Cleanup of T` evidence its baseline or clone takes, whether the row writes it or the analysis inferred it. Each
  * program runs in the default build and in `--no-specialise`; a recording `release` prints one line per cleanup.
  */
class FunctionValueCleanupRunSuite extends munit.FunSuite, EmitHarness:

  test("an effectful callback supplies handler evidence to the function value's cleanup closure"):
    val src =
      """use std.io.Console
        |linear effect Tag:
        |    fn tag(id: u64) -> u64
        |data Tagged:
        |    Tagged(n: u64)
        |Tagged satisfies Resource of (Console + Tag):
        |    fn release = Console.printLine(Tag.tag(self.n).show())
        |fn close(consume x: T is Resource of (Console + Tag)) -> () with Console + Tag + Cleanup of T = x.release()
        |fn discard(consume x: T) -> () with Cleanup of T = ()
        |fn apply(f: (Tagged) -> () with Console + Tag, n: u64) -> () with Console + Tag = f(Tagged.Tagged(n))
        |fn main() -> () with Console =
        |    handle apply(close, 3):
        |        Tag.tag(i) => resume(i.wrappingAdd(200))
        |    handle apply(discard, 4):
        |        Tag.tag(i) => resume(i.wrappingAdd(300))
        |    let alias = discard
        |    handle apply(alias, 5):
        |        Tag.tag(i) => resume(i.wrappingAdd(400))
        |""".stripMargin
    val _ = check("fnvalue_handler_cleanup", src, "203\n304\n405\n")

  private val prelude =
    """use std.io.Console
      |
      |data Handle:
      |    Handle(n: u64)
      |
      |Handle satisfies Resource of Console:
      |    fn release = Console.printLine("release ".concat(self.n.show()))
      |
      |fn apply(f: (A) -> B, x: A) -> B = f(x)
      |
      |fn dropit(consume x: T) -> () = ()
      |
      |fn dropc(consume x: T) -> () with Cleanup of T = ()
      |
      |""".stripMargin

  test("a function with an inferred Cleanup of T used as a value at a plain type gets no-op evidence"):
    val src = prelude +
      """fn main() -> () with Console =
        |    apply(dropit, 5)
        |    let d = dropit
        |    d(6)
        |    Console.printLine("ok")
        |""".stripMargin
    val _ = check("fnvalue_inferred_plain", src, "ok\n")

  test("a function with a written Cleanup of T used as a value at an owned type releases once per call"):
    val src = prelude +
      """fn main() -> () with Console =
        |    let d = dropc
        |    d(Handle.Handle(3))
        |    apply(dropc, Handle.Handle(4))
        |    Console.printLine("ok")
        |""".stripMargin
    val _ = check("fnvalue_written_owned", src, "release 3\nrelease 4\nok\n")

  test("generic code forwards its own Cleanup of T evidence to a function value"):
    val src = prelude +
      """fn fwd(consume x: T) -> () with Cleanup of T = apply(dropc, x)
        |
        |fn fwdlet(consume x: T) -> () with Cleanup of T =
        |    let d = dropc
        |    d(x)
        |
        |fn main() -> () with Console =
        |    fwd(Handle.Handle(1))
        |    fwdlet(Handle.Handle(2))
        |    fwd(7)
        |    Console.printLine("ok")
        |""".stripMargin
    val _ = check("fnvalue_forwarded", src, "release 1\nrelease 2\nok\n")
