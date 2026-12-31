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
