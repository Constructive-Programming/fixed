package fixed.backend

import fixed.diagnostics.DiagCode
import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.SourceFile

/** `Optional`'s `isDefined` and `orElse` and `Boolean`'s `not` (`spec/stdlib.md` §4.1, §4.5; the owner's decision of
  * 2026-12-16, "point 2: B"); the programs that run them are `modes/prelude_members` and `modes/boolean_optional`.
  */
class PreludeMemberSuite extends munit.FunSuite:

  private val sw =
    "use std.io.Console\n\ndata Sw:\n    On\n    Off\n\nSw satisfies Boolean:\n    On as yes\n    Off as no\n\n"
  private val flip = "cap Flip:\n    fn not -> Self\n\nSw satisfies Flip:\n    fn not = Sw.On\n\n"

  private def unit(src: String): CompilationUnit = Compiler.compile(CompilationUnit(SourceFile.fromString("t", src)))

  test("a program's own member named `not` on a Boolean type makes `x.not()` E067; `!x` is Boolean's"):
    val main =
      (e: String) => s"fn main() -> () with Console = Console.printLine(($e).fold(() -> \"on\", () -> \"off\"))\n"
    assertEquals(unit(sw + flip + main("Sw.Off.not()")).diagnostics.filter(_.isError).map(_.code), List(DiagCode.E067))
    assert(!unit(sw + flip + main("!Sw.Off")).hasErrors)

  test("a sub-capability of Boolean with its own default `not` is E068 at a satisfaction that writes none"):
    val myBool = "cap MyBool extends Boolean:\n    fn not -> Self = Self.yes\n\nSw satisfies MyBool\n\n"
    val ds = unit(sw + myBool + "fn main() -> () = ()\n").diagnostics.filter(_.isError)
    assertEquals(ds.map(_.code).distinct, List(DiagCode.E068))
    assertEquals(
      ds.head.message,
      "Sw gets 2 bodies for Boolean.not: the default of Boolean.not, the default of MyBool.not; " +
        "a proof that they are equivalent is required"
    )

  test("`!` on bool stays the machine's negation: no call of `not`"):
    val src = "fn neg(b: bool) -> bool = !b\n\nfn main() -> () = if neg(false): () else: ()\n"
    val ir = Backend.compile(Native.compiled("neg", src)).fold(ds => fail(s"$ds"), identity)
    val (_, body) = Native.definitions(ir)("@\"fx_u_neg\"")
    assert(body.contains("xor i1"), body)
    assert(!body.contains("call"), body)

  test("`!` on a type that is not bool and does not satisfy Boolean is still T002"):
    val ds = unit("fn main() -> () =\n    let x = !5\n    ()\n").diagnostics.filter(_.isError)
    assertEquals(ds.map(_.code), List(DiagCode.T002), ds)
