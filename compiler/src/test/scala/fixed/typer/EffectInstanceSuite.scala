package fixed.typer

import fixed.diagnostics.{DiagCode, Diagnostic}
import fixed.source.SourceFile

/** Several instances of one effect in a row (`spec/effects.md` Rules E4.2, E6.1.a, E6.1.b): a clause picks its
  * instance by the type written on a parameter, `E096` where it fits several, coverage and the residual row per
  * instance; a call picks its instance by its arguments' types, `E096` where they fit several.
  */
class EffectInstanceSuite extends munit.FunSuite, TyperTestSupport:

  private def diags(code: String): List[Diagnostic] =
    val tree = parsed(SourceFile.fromString("<unit>", code))
    val (table, namerDiags) = Namer.index(tree)
    TyperPhase.typeBodies(tree, table).report(namerDiags).diags

  private def codes(code: String): List[DiagCode] = diags(code).map(_.code)

  /** Two types of one layout: one `String` field each. */
  private val decls =
    """data DBError:
      |    Timeout(message: String)
      |data IOError:
      |    Closed(message: String)
      |fn choose(db: bool) -> u64 with Fail of DBError + Fail of IOError =
      |    if db: Fail.fail(DBError.Timeout("database")) else: Fail.fail(IOError.Closed("io"))
      |""".stripMargin

  private def handler(row: String, clauses: String*) =
    decls + s"fn report(db: bool) -> u64$row =\n    handle choose(db):\n" + clauses.map("        " + _ + "\n").mkString

  test("a typed clause per instance handles both; the row is empty"):
    assertEquals(codes(handler("", "Fail.fail(e: DBError) => 1", "Fail.fail(e: IOError) => 2")), Nil)

  test("untyped clauses that fit both instances are E096, at each clause, and nothing more"):
    val ds = diags(handler("", "Fail.fail(e) => 1", "Fail.fail(e) => 2"))
    assertEquals(ds.map(_.code), List(DiagCode.E096, DiagCode.E096))
    assert(ds.head.message.contains("matches Fail of DBError and Fail of IOError"), ds.head.message)

  test("one instance handled leaves the other in the row (coverage per instance)"):
    val one = "Fail.fail(e: DBError) => 1"
    assertEquals(codes(handler("", one)), List(DiagCode.E080))
    assert(diags(handler("", one)).head.message.contains("Fail of IOError"))
    assertEquals(codes(handler(" with Fail of IOError", one)), Nil)
    assertEquals(codes(handler(" with Fail of DBError", one)), List(DiagCode.E080))

  test("a second clause of one instance is W092; clauses of two instances are not"):
    assertEquals(
      codes(handler("", "Fail.fail(e: DBError) => 1", "Fail.fail(e: IOError) => 2", "Fail.fail(e: DBError) => 3")),
      List(DiagCode.W092)
    )

  test("a typed clause that fits no instance is a type error"):
    assertEquals(codes(handler("", "Fail.fail(e: DBError) => 1", "Fail.fail(e: String) => 2")), List(DiagCode.T002))

  test("with one instance in the row a typed clause is checked against it, and an untyped one needs no type"):
    val one = "fn f() -> u64 with Fail of String = Fail.fail(\"x\")\n"
    assertEquals(codes(one + "fn g() -> u64 =\n    handle f():\n        Fail.fail(e: String) => 1\n"), Nil)
    assertEquals(codes(one + "fn g() -> u64 =\n    handle f():\n        Fail.fail(e) => 1\n"), Nil)
    assert(codes(one + "fn g() -> u64 =\n    handle f():\n        Fail.fail(e: u64) => 1\n").nonEmpty)

  test("a call picks its instance by its argument's type; a literal between two integer instances is E096"):
    assertEquals(codes(decls), Nil)
    val ints = "fn f(b: bool) -> u64 with Fail of i64 + Fail of u8 =\n    if b: Fail.fail(1) else: 0\n"
    assertEquals(codes(ints), List(DiagCode.E096))
    val ascribed = "fn f(b: bool) -> u64 with Fail of i64 + Fail of u8 =\n    if b: Fail.fail(1 is i64) else: 0\n"
    assertEquals(codes(ascribed), Nil)
