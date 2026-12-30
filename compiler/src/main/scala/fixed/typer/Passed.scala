package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, Type}

/** What code knows because the code before it did not stop (`spec/effects.md` Rule E3.6.d, item 2). */
object Passed:

  /** The context of what runs after `t`: each read `a.at(i)` that `t` certainly ran has passed, and so has the test of
    * an `if` one of whose branches does not return.
    */
  def after(s: TyperState, t: Tree, ctx: Context): Context =
    def never(b: Tree) = s.typeOf(b).contains(Type.NeverType)
    def passed(t: Tree): List[Tree] = t match
      case Trees.IfExpr(c, a, b, _) if never(b)     => c :: reads(c) ++ passed(a)
      case i @ Trees.IfExpr(c, a, b, _) if never(a) => negated(i) :: reads(c) ++ passed(b)
      case _                                        => reads(t)
    ctx.copy(facts = passed(t).map(_ -> ctx.local) ++ ctx.facts)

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
