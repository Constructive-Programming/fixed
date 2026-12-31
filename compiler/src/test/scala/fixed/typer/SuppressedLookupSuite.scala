package fixed.typer

import fixed.diagnostics.{DiagCode, Diagnostic}
import fixed.source.SourceFile

/** `Fail.suppressed()` and the entry intrinsics (`docs/plans/resource-ownership.md`): typed only inside the
  * prelude's `Fail.fail` clause that received the failure, never for a program's own `Fail` or `suppressed`;
  * `payload()` takes its instance from the expected `Maybe of E`.
  */
class SuppressedLookupSuite extends munit.FunSuite, TyperTestSupport:

  private def diags(code: String): List[Diagnostic] =
    val tree = parsed(SourceFile.fromString("<unit>", code))
    val (table, namerDiags) = Namer.index(tree)
    TyperPhase.typeBodies(tree, table).report(namerDiags).diags.filter(_.isError)

  private def codes(code: String): List[DiagCode] = diags(code).map(_.code)

  private val decls =
    """data IOError:
      |    Closed(message: String)
      |fn work() -> u64 with Fail of IOError = Fail.fail(IOError.Closed("io"))
      |fn count(es: List of SuppressedFailure) -> u64 =
      |    match es:
      |        Cons(_, rest) => 1
      |        Nil => 0
      |""".stripMargin

  test("inside the receiving Fail.fail clause, a List of SuppressedFailure; payload() and effectName() type"):
    val src = decls +
      """fn asIO(e: SuppressedFailure) -> Maybe of IOError = e.payload()
        |fn name(e: SuppressedFailure) -> String = e.effectName()
        |fn main() -> u64 =
        |    handle work():
        |        Fail.fail(e) => count(Fail.suppressed())
        |""".stripMargin
    assertEquals(codes(src), Nil)

  test("outside a clause, in another effect's clause and in a nested fn of a clause: T009"):
    val outside = decls + "fn main() -> u64 = count(Fail.suppressed())\n"
    val ds = diags(outside)
    assertEquals(ds.map(_.code), List(DiagCode.T009))
    assert(ds.head.message.contains("outside one"), ds.head.message)
    val other = decls +
      """effect Stop:
        |    fn stop() -> !
        |fn halt() -> u64 with Stop = Stop.stop()
        |fn main() -> u64 =
        |    handle halt():
        |        Stop.stop() => count(Fail.suppressed())
        |""".stripMargin
    assertEquals(codes(other), List(DiagCode.T009))
    val nested = decls +
      """fn main() -> u64 =
        |    handle work():
        |        Fail.fail(e) =>
        |            fn later() -> u64 = count(Fail.suppressed())
        |            later()
        |""".stripMargin
    assertEquals(codes(nested), List(DiagCode.T009))

  test("a program's own Fail effect is not the prelude's: no intrinsic, no suppressed operation"):
    val src =
      """effect Fail:
        |    fn fail() -> !
        |fn work() -> u64 with Fail = Fail.fail()
        |fn main() -> u64 =
        |    handle work():
        |        Fail.fail() =>
        |            let s = Fail.suppressed()
        |            0
        |""".stripMargin
    assert(codes(src).contains(DiagCode.T001), diags(src))

  test("payload() without an expected Maybe of E is T002; an argument is T006"):
    val src = decls +
      """fn main() -> u64 =
        |    handle work():
        |        Fail.fail(e) =>
        |            match Fail.suppressed():
        |                Cons(s, _) =>
        |                    let p = s.payload()
        |                    0
        |                Nil => 0
        |""".stripMargin
    assertEquals(codes(src), List(DiagCode.T002))
    val arg = decls +
      """fn main() -> u64 =
        |    handle work():
        |        Fail.fail(e) => count(Fail.suppressed(1))
        |""".stripMargin
    assertEquals(codes(arg), List(DiagCode.T006))
