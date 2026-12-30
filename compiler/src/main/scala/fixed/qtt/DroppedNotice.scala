package fixed.qtt

import fixed.CompilationUnit
import fixed.ast.Trees
import fixed.core.{Phase, Type}
import fixed.util.{DiagCode, Diagnostic, Severity}

/** The warning `W070` (`spec/quantities.md` Rule Q5.10.a): an expression of a block, not its last, whose value nothing
  * uses. `()` and `!` are no values, and a type left open says nothing. A `do:` with a bind sequences its statements,
  * so none of them is dropped there.
  */
object DroppedNotice extends Phase:
  def run(unit: CompilationUnit): CompilationUnit =
    unit.report(unit.tree.toList.flatMap(Trees.subtrees).flatMap(dropped(unit, _)).sortBy(_.span.start))

  private def dropped(unit: CompilationUnit, t: fixed.ast.Tree): List[Diagnostic] =
    val stmts = t match
      case Trees.Block(ss, _)                                                                  => ss.dropRight(1)
      case Trees.DoExpr(ss, _) if !ss.exists { case _: Trees.DoBind => true; case _ => false } => ss.dropRight(1)
      case _                                                                                   => Nil
    for
      e <- stmts
      if e match { case _: Trees.LetExpr | _: Trees.FnDecl | _: Trees.PropDecl => false; case _ => true }
      ty <- unit.typeOf(e).toList
      if ty match { case Type.UnitType | Type.NeverType | _: Type.TypeVar => false; case _ => true }
    yield Diagnostic(
      Severity.Warning,
      DiagCode.W070,
      e.span,
      "the value of this expression is dropped",
      Some(e match
        case Trees.UnaryOp(Trees.UnaryOperator.Neg, _, _) =>
          "to continue the line above, indent this line deeper than it; to drop the value, write `let _ = …`"
        case _ => "use the value, or write `let _ = …` to drop it")
    )
