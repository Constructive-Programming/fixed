package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.Context
import fixed.typer.Elements.never
import fixed.util.Span

/** What code knows because the code before it did not stop (`spec/effects.md` Rule E3.6.d, item 2). */
object Passed:

  /** The context `ctx` of what runs after `t`, which ran in `at`: each read `a.at(i)` that `t` certainly ran has passed,
    * and so has the test of an `if` one of whose branches does not return.
    */
  def after(s: TyperState, t: Tree, at: Context, ctx: Context): Context =
    def of(ms: List[Trees.MethodCall]) = ms.map(m => m -> m.span)
    def passed(t: Tree): List[(Tree, Span)] = t match
      case Trees.IfExpr(c, a, b, _) if never(s, b)     => (c -> t.span) :: of(reads(c)) ++ passed(a)
      case i @ Trees.IfExpr(c, a, b, _) if never(s, a) => (negated(i) -> t.span) :: of(reads(c)) ++ passed(b)
      case _                                           => of(reads(t))
    val known = passed(t)
    ctx.copy(facts = known.map((c, _) => c -> at.local) ++ ctx.facts, passed = known ++ ctx.passed)

  /** What the second branch of `t` knows. */
  private[typer] def negated(t: Trees.IfExpr): Tree =
    Trees.UnaryOp(Trees.UnaryOperator.Not, t.cond, t.cond.span)

  /** The calls of an `at` in `t` that ran if `t` did. */
  private[typer] def reads(t: Tree): List[Trees.MethodCall] = t match
    case m: Trees.MethodCall =>
      val inner = (m.receiver :: m.args.toList.flatten).flatMap(reads)
      if m.method == "at" then m :: inner else inner
    case Trees.BinOp(Trees.BinOperator.And | Trees.BinOperator.Or, a, _, _) => reads(a)
    case Trees.BinOp(_, a, b, _)                                            => reads(a) ++ reads(b)
    case Trees.UnaryOp(_, a, _)                                             => reads(a)
    case Trees.Ascribed(a, _, _)                                            => reads(a)
    case Trees.IfExpr(c, _, _, _)                                           => reads(c)
    case Trees.TupleExpr(es, _)                                             => es.flatMap(reads)
    case Trees.Apply(_, as, _)                                              => as.flatMap(reads)
    case Trees.StaticCall(_, _, as, _)                                      => as.toList.flatten.flatMap(reads)
    case _                                                                  => Nil
