package fixed.typer

import fixed.ast.Tree
import fixed.core.SymbolTable
import fixed.parsing.Parser
import fixed.util.{DiagCode, SourceFile}

/** Shared helpers for the typer suites. */
trait TyperTestSupport:
  this: munit.FunSuite =>

  /** The tree of `src`, which must have no parse error. */
  protected def parsed(src: SourceFile): Tree =
    val result = Parser.parse(src)
    assert(!result.hasErrors, result.diagnostics)
    result.tree

  /** Parse and index `code`, which must have no parse or namer error. */
  protected def indexed(code: String): (Tree, SymbolTable) =
    val tree = parsed(SourceFile.fromString("<unit>", code))
    val (table, namerDiags) = Namer.index(tree)
    assertEquals(namerDiags, Nil)
    (tree, table)

  /** Index and body-type a whole unit, as `TyperPhase` does. */
  protected def typedUnit(code: String): TyperState =
    val (tree, table) = indexed(code)
    TyperPhase.typeBodies(tree, table)

  protected def codes(s: TyperState): List[DiagCode] = s.diags.map(_.code)
