package fixed.typer

import fixed.ast.Tree
import fixed.core.SymbolTable
import fixed.diagnostics.DiagCode
import fixed.parsing.Parser
import fixed.source.SourceFile

/** Shared helpers for the typer suites. */
trait TyperTestSupport:
  this: munit.FunSuite =>

  /** The tree of `src`, which must have no parse error. */
  protected def parsed(src: SourceFile): Tree =
    val result = Parser.parse(src)
    assert(!result.hasErrors, result.diagnostics)
    result.tree

  /** Parse and index `code`, which must have no parse or namer error, each `unfold` in the form it is typed in. */
  protected def indexed(code: String): (Tree, SymbolTable) =
    val written = parsed(SourceFile.fromString("<unit>", code))
    val (named, namerDiags) = Namer.index(written)
    assertEquals(namerDiags, Nil)
    val tree = Unfolding(written, named)
    (tree, Namer.index(tree)._1)

  /** Index and body-type a whole unit, as `TyperPhase` does, without `W060`: many of these programs declare names the
    * prelude declares (`cap Sized`, `cap Show`), which is not what they test; `PreludeScopeSuite` tests `W060`.
    */
  protected def typedUnit(code: String): TyperState =
    val (tree, table) = indexed(code)
    val s = TyperPhase.typeBodies(tree, table)
    s.copy(diags = s.diags.filterNot(_.code == DiagCode.W060))

  protected def codes(s: TyperState): List[DiagCode] = s.diags.map(_.code)

  /** A data type `M` of the program that satisfies `Numeric`. */
  protected val numericData: String =
    def members(names: String, sig: String) = names.split(" ").map(n => s"    fn $n$sig = self\n").mkString
    "data M:\n    M(n: i64)\n\nM satisfies Numeric:\n    Self.fn fromI64(n: i64) -> M with Overflow = M.M(n)\n" +
      members("add sub mul", "(other: M) -> M with Overflow") +
      members("div rem", "(other: M) -> M with Arithmetic") +
      members("negate", " -> M with Overflow") + members("wrappingNegate saturatingNegate", " -> M") +
      members("wrappingAdd wrappingSub wrappingMul saturatingAdd saturatingSub saturatingMul", "(other: M) -> M") +
      members("wrappingDiv wrappingRem saturatingDiv", "(other: M) -> M with DivideByZero")
