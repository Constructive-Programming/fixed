package fixed.backend

/** Executable cleanup of a data type whose `Resource` (or `AffineResource`) satisfaction is inherited through a
  * capability that extends it (`docs/plans/resource-ownership.md`, item 52; Rule 8.4.e): `H satisfies Closeable` with
  * `cap Closeable extends Resource of E` owns, releases and passes the handler evidence of `E` exactly as `H satisfies
  * Resource of E` does. Each program runs in every build mode, `--no-specialise` included.
  */
class InheritedResourceRunSuite extends munit.FunSuite, EmitHarness:

  private val tag = "use std.io.Console\nlinear effect Tag:\n    fn tag(id: u64) -> u64\n"

  test("an inherited open release row takes cleanup evidence in shared code and clones"):
    val src = tag +
      """singular cap Closeable of E extends Resource of E:
        |    fn stamp -> u64
        |data H:
        |    H(n: u64)
        |H satisfies Closeable of (Console + Tag):
        |    fn release = Console.printLine(Tag.tag(self.n).show())
        |    fn stamp = self.n
        |fn close(consume x: T is Closeable of E) -> () with E = x.release()
        |fn main() -> () with Console =
        |    handle close(H.H(42)):
        |        Tag.tag(i) => resume(i.wrappingAdd(100))
        |""".stripMargin
    val _ = check("inherited_open_release", src, "142\n")

  test("reordered Resource arguments preserve the two handler evidence slots"):
    val src = tag +
      """linear effect Scale:
        |    fn scale(id: u64) -> u64
        |data H:
        |    H(n: u64)
        |H satisfies Resource of (Tag + Scale + Console):
        |    fn release = Console.printLine(Scale.scale(Tag.tag(self.n)).show())
        |fn close(x: T is Resource of (Console + Scale + Tag)) -> () with Console + Scale + Tag = x.release()
        |fn main() -> () with Console =
        |    handle close(H.H(3)):
        |        Tag.tag(i) => resume(i.wrappingAdd(1))
        |        Scale.scale(i) => resume(i.wrappingMul(10))
        |""".stripMargin
    val _ = check("release_row_order", src, "40\n")

  test("automatic release at scope exit through an inherited Resource satisfaction"):
    val src =
      """use std.io.Console
        |singular cap Closeable extends Resource of Console:
        |    fn stamp -> u64
        |data H:
        |    H(n: u64)
        |H satisfies Closeable:
        |    fn release = Console.printLine(self.n.show())
        |    fn stamp = self.n
        |fn main() -> () with Console =
        |    let h = H.H(42)
        |    Console.printLine("done")
        |""".stripMargin
    val _ = check("inherited_scope_exit", src, "done\n42\n")

  test("explicit release through a table runs the inherited release body under the caller's linear handler"):
    val src = tag +
      """singular cap Closeable extends Resource of (Console + Tag):
        |    fn stamp -> u64
        |data H:
        |    H(n: u64)
        |H satisfies Closeable:
        |    fn release = Console.printLine(Tag.tag(self.n).show())
        |    fn stamp = self.n
        |fn close(x: T is Closeable) -> () with Console + Tag = x.release()
        |fn main() -> () with Console =
        |    handle close(H.H(42)):
        |        Tag.tag(i) => resume(i.wrappingAdd(100))
        |""".stripMargin
    val _ = check("inherited_explicit_release", src, "142\n")

  test("an explicit Resource satisfaction with a child relying on the same release"):
    val src = tag +
      """singular cap Closeable extends Resource of (Console + Tag):
        |    fn stamp -> u64
        |data H:
        |    H(n: u64)
        |H satisfies Resource of (Console + Tag):
        |    fn release = Console.printLine(Tag.tag(self.n).show())
        |H satisfies Closeable:
        |    fn stamp = self.n
        |fn close(x: T is Closeable) -> () with Console + Tag = x.release()
        |fn main() -> () with Console =
        |    handle close(H.H(42)):
        |        Tag.tag(i) => resume(i.wrappingAdd(100))
        |""".stripMargin
    val _ = check("inherited_coherent_release", src, "142\n")

  test("inferred cleanup forwards the linear handler evidence of an inherited release row"):
    val src = tag +
      """cap Closeable extends Resource of (Console + Tag)
        |data H:
        |    H(n: u64)
        |H satisfies Closeable:
        |    fn release = Console.printLine("release ".concat(Tag.tag(self.n).show()))
        |fn dispose(consume x: T) -> () = ()
        |fn wrap(consume x: T) -> () = dispose(x)
        |fn run() -> () with Console + Tag =
        |    let a = H.H(1)
        |    dispose(H.H(2))
        |    wrap([H.H(3), H.H(4)])
        |    H.H(5).release()
        |fn main() -> () with Console =
        |    handle run():
        |        Tag.tag(i) => resume(i.wrappingAdd(100))
        |    Console.printLine("end")
        |""".stripMargin
    val _ = check("inherited_inferred", src, List(2, 4, 3, 5, 1).map(n => s"release ${100 + n}\n").mkString + "end\n")

  test("a generic chain reaches Resource with the arguments written along it; structural cleanup finds it"):
    val src =
      """use std.io.Console
        |cap Closer of E extends Resource of E
        |cap Closeable extends Closer of Console
        |data H:
        |    H(n: u64)
        |H satisfies Closeable:
        |    fn release = Console.printLine("release ".concat(self.n.show()))
        |data Box of A:
        |    Box(v: A)
        |fn discard(consume x: T) -> () with Cleanup of T = ()
        |fn main() -> () with Console =
        |    discard(Box.Box(H.H(1)))
        |    H.H(2).release()
        |    let k = H.H(3)
        |    Console.printLine("end")
        |""".stripMargin
    val _ = check("inherited_generic_chain", src, "release 1\nrelease 2\nend\nrelease 3\n")
