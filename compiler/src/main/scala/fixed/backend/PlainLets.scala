package fixed.backend

import fixed.backend.Atom.Var

/** The code around a producer or a fold that [[Fusion]] may move or put in place of a call. */
private[backend] object PlainLets:

  /** How often each variable occurs in `e`. */
  def counts(e: Expr): Map[String, Int] =
    Core.operands(e).flatMap(Core.vars).groupMapReduce(_.name)(_ => 1)(_ + _)

  /** A builder's body `e` as the lets of its calls, those that may run later, at the fold (plain ones and closures used
    * once, by `uses`), and the variable it returns. The calls are an `unfold`, a `map`, or other builders and transformers.
    */
  def calls(e: Expr, uses: Map[String, Int]): Option[(List[(Var, Rhs)], List[(Var, Rhs)], Var)] =
    e match
      case Expr.Let(x, q: Rhs.Call, b) if !q.runtime => calls(b, uses).map((cs, ls, y) => ((x, q) :: cs, ls, y))
      case Expr.Let(x, q, b) if plain(q, closures = uses.get(x.name).contains(1)) =>
        calls(b, uses).map((cs, ls, y) => (cs, (x, q) :: ls, y))
      case Expr.Ret(y: Var) => Some((Nil, Nil, y))
      case _                => None

  /** Whether `rhs`, or with `closures` a closure, may run later than written: it has no effects and cannot abort. An
    * integer `Div` or `Rem` that is not `Checked` had its divisor proved (`spec/effects.md` Rule E3.6.d), so it stays.
    */
  def plain(rhs: Rhs, closures: Boolean): Boolean =
    rhs match
      case Rhs.Prim(_: PrimOp.Checked | PrimOp.Saturating(PrimOp.Div, _), _) => false
      case _: Rhs.Move | _: Rhs.Prim | _: Rhs.Con | _: Rhs.Field             => true
      case _: Rhs.Needs                                                      => true
      case _: Rhs.Closure                                                    => closures
      case Rhs.If(_, t, f) => plainBranch(t, closures) && plainBranch(f, closures)
      case _               => false

  /** A branch of a plain conditional let: plain lets ending in a return, no calls or effects. */
  private def plainBranch(e: Expr, closures: Boolean): Boolean =
    e match
      case Expr.Let(_, q, b) => plain(q, closures) && plainBranch(b, closures)
      case Expr.Ret(_)       => true
      case _                 => false
