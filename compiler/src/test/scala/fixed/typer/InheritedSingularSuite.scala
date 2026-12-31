package fixed.typer

import fixed.diagnostics.DiagCode
import fixed.source.SourceFile

/** Singular coherence through `extends` (Rule 8.4.e, `E066`): a satisfaction of a capability that extends a singular
  * one reaches it, so inheritance can neither satisfy it for a foreign type nor install a second, conflicting release.
  */
class InheritedSingularSuite extends munit.FunSuite, TyperTestSupport:

  private def errors(code: String): List[DiagCode] =
    val tree = parsed(SourceFile.fromString("<unit>", code))
    val (table, namerDiags) = Namer.index(tree)
    TyperPhase.typeBodies(tree, table).report(namerDiags).diags.filter(_.isError).map(_.code)

  private val fx = "effect Log:\n    fn log(s: String) -> ()\neffect Audit:\n    fn audit() -> ()\n"
  private val data = "data H:\n    H(n: u64)\n"

  test("equivalent release rows agree through aliases, permutations and repeated entries"):
    val code = fx + "type Both = Log + Audit\ncap Closeable extends Resource of Both\n" + data +
      "H satisfies Resource of (Audit + Log + Audit):\n    fn release = Log.log(\"x\")\nH satisfies Closeable\n"
    assertEquals(errors(code), Nil)
    val single = fx + "cap Closeable extends Resource of (Log + Log)\n" + data +
      "H satisfies Resource of Log:\n    fn release = Log.log(\"x\")\nH satisfies Closeable\n"
    assertEquals(errors(single), Nil)

  test("an explicit Resource satisfaction and a child relying on the same release are coherent"):
    val code = fx + "cap Closeable extends Resource of Log:\n    fn stamp -> u64\n" + data +
      "H satisfies Resource of Log:\n    fn release = Log.log(\"x\")\n" +
      "H satisfies Closeable:\n    fn stamp = self.n\n"
    assertEquals(errors(code), Nil)

  test("a child reaching Resource with another row conflicts"):
    val code = fx + "cap Closeable extends Resource of Audit\n" + data +
      "H satisfies Resource of Log:\n    fn release = Log.log(\"x\")\n" + "H satisfies Closeable\n"
    assert(errors(code).contains(DiagCode.E066), errors(code))
    val siblings = fx + "cap A extends Resource of Log\ncap B extends Resource of Audit\n" + data +
      "H satisfies A:\n    fn release = Log.log(\"x\")\n" + "H satisfies B\n"
    assert(errors(siblings).contains(DiagCode.E066), errors(siblings))

  test("two satisfactions giving release a body conflict, even with the same row"):
    val code = fx + "cap Closeable extends Resource of Log\n" + data +
      "H satisfies Resource of Log:\n    fn release = Log.log(\"a\")\n" +
      "H satisfies Closeable:\n    fn release = Log.log(\"b\")\n"
    assert(errors(code).contains(DiagCode.E066), errors(code))

  test("a capability extending a singular one cannot be satisfied for a foreign type"):
    val code = fx +
      "cap Closeable extends Resource of Log\nString satisfies Closeable:\n    fn release = Log.log(\"a\")\n"
    assertEquals(errors(code), List(DiagCode.E066))
    assertEquals(errors("cap Drop extends AffineResource\nString satisfies Drop\n"), List(DiagCode.E066))

  test("Rule 4.3.a: a program's capability that hides a singular one is not singular"):
    val own = "cap Resource:\n    fn weight -> u64\nu64 satisfies Resource:\n    fn weight -> u64 = 3\n"
    assertEquals(errors(own), Nil)

  test("an affine-only child and a mandatory one share AffineResource coherently"):
    val code = fx + "cap Drop extends AffineResource\ncap Closeable extends Resource of Log\n" + data +
      "H satisfies Drop\nH satisfies Closeable:\n    fn release = Log.log(\"x\")\n"
    assertEquals(errors(code), Nil)
