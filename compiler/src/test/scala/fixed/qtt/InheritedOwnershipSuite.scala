package fixed.qtt

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.driver.CompilationUnit

/** Ownership of a data type whose `Resource` or `AffineResource` satisfaction is inherited through a capability that
  * extends it (item 52, Rule 8.4.e): the same moves, duplicate-use rejection, cleanup effects and inferred
  * `Cleanup of T` as a written satisfaction.
  */
class InheritedOwnershipSuite extends munit.FunSuite:

  private val prelude =
    "use std.io.Console\n" +
      "cap Closeable extends Resource of Console\n" +
      "data H:\n    H(n: u64)\n" +
      "H satisfies Closeable:\n    fn release = Console.printLine(\"r\")\n" +
      "cap Token extends AffineResource\n" +
      "data T:\n    T(n: u64)\n" +
      "T satisfies Token\n" +
      "fn discard(consume _x: A) -> () = ()\n"

  private def compile(code: String): CompilationUnit = compileCode(prelude + code)

  private def errors(code: String): List[DiagCode] = compile(code).diagnostics.filter(_.isError).map(_.code)

  test("duplicate use of an inherited mandatory or affine-only resource is E072"):
    assertEquals(errors("fn twice(h: H) -> (H, H) = (h, h)\n"), List(DiagCode.E072))
    assertEquals(errors("fn twice(t: T) -> (T, T) = (t, t)\n"), List(DiagCode.E072))
    assertEquals(errors("fn f(h: H) -> () with Console =\n    h.release()\n    h.release()\n"), List(DiagCode.E072))

  test("automatic cleanup of an inherited mandatory resource performs its row: omitting it is E080"):
    assertEquals(errors("fn drop() -> () =\n    let h = H.H(1)\n    ()\n"), List(DiagCode.E080))
    assertEquals(errors("fn drop() -> () with Console =\n    let h = H.H(1)\n    ()\n"), Nil)
    assertEquals(errors("fn drop() -> () = discard(H.H(1))\n"), List(DiagCode.E080))
    assertEquals(errors("fn drop() -> () with Console = discard(H.H(1))\n"), Nil)

  test("an inherited affine-only resource may be dropped without effects"):
    assertEquals(errors("fn drop() -> () =\n    let t = T.T(1)\n    discard(T.T(2))\n"), Nil)

  test("an inherited release is tracked: generic disposal infers Cleanup of A"):
    val u = compile("fn g(h: H) -> () with Console = discard(h)\n")
    assertEquals(u.diagnostics.filter(_.isError), Nil)
    val discard = OwnershipTable.of(u).summaryOf(u.symbols.scope("discard")).get
    assertEquals(discard.cleanupTypeParamNames(u.symbols), List("A"))
    assert(Ownership.ownershipTracked(u.symbols)(fixed.core.Type.TypeRef(u.symbols.scope("H"), Nil)))
    assert(Ownership.ownershipTracked(u.symbols)(fixed.core.Type.TypeRef(u.symbols.scope("T"), Nil)))

  test("a default body that hands on `self`, or a closure that reads it, takes no resource, also through a bound"):
    val late = "cap Late:\n    fn val -> u64\n    fn late -> (() -> u64) = () -> self.val\n" +
      "    fn me -> Self = self\n    fn same(o: Self) -> bool = (() -> self.val)() == o.val\n" +
      "    fn two(x: B) -> (B, B) = (x, x)\n    fn swap(consume o: Self) -> Self = o\n" +
      "u64 satisfies Late:\n    fn val = self\n"
    val through = "fn go(x: A is Late) -> bool = x.same(x)\nfn hop(x: A is Late) -> bool = go(x)\n" +
      "cap Runs:\n    fn runs(x: A is Late) -> bool = x.same(x)\nu64 satisfies Runs\n"
    def run(own: String, result: String, body: String) = errors(
      late + through + s"H satisfies Late:\n    fn val = self.n\n$own" +
        s"fn run(n: u64) -> $result with Console =\n    let h = H.H(3)\n    $body\n"
    )
    List(
      "bool" -> "(h.late)() == 3",
      "bool" -> "h.me.val == 3",
      "bool" -> "go(h)",
      "bool" -> "hop(h)",
      "bool" -> "n.runs(h)"
    )
      .foreach((result, body) => assertEquals(run("", result, body), List(DiagCode.E072), body))
    List(
      "bool" -> "h.same(h)",
      "(u64, u64)" -> "h.two(n)",
      "H" -> "h.swap(H.H(4))",
      "u64" -> "n.me.me",
      "bool" -> "go(n)"
    )
      .foreach((result, body) => assertEquals(run("", result, body), Nil, body))

    /** With bodies of its own for the two, a resource may go where the bound is. */
    val own = "    fn late = () -> 5\n    fn me = H.H(8)\n"
    List("h.me.val == 3", "hop(h)", "n.runs(h)").foreach(body => assertEquals(run(own, "bool", body), Nil, body))
