package fixed.backend

import fixed.backend.Expr.Let

/** The current handlers after an abort (`spec/effects.md` §3.5): it skips the `fx_ev_leave` of the calls it ends. */
private[backend] object CurrentHandlers:

  private def runtime(f: String, args: List[Atom]): Rhs = Rhs.Call(f, args, runtime = true)

  /** `fns` with the current handlers of before each `Catch` restored after it, if any function sets them. */
  def restored(fns: List[Fn]): List[Fn] =
    val used =
      fns.exists(f => Core.lets(f.body).exists { case (_, Rhs.Call("fx_ev_enter", _, true)) => true; case _ => false })
    if !used then fns
    else
      val ids = Iterator.from(1)
      fns.map(f => f.copy(body = go(f.body, ids)))

  private def go(e: Expr, ids: Iterator[Int]): Expr =
    e match
      case Let(x, rhs: Rhs.Catch, body) =>
        val n = ids.next()
        val depth: Atom.Var = Atom.Var(s"depth.$n", CType.Int(64, signed = true))
        val left: Atom.Var = Atom.Var(s"restored.$n", CType.Unit)
        Let(
          depth,
          runtime("fx_ev_depth", Nil),
          Let(x, rhs, Let(left, runtime("fx_ev_leave", List(depth)), go(body, ids)))
        )
      case Let(x, rhs, body) => Let(x, rhs.mapBranches(go(_, ids)), go(body, ids))
      case Expr.Dup(x, b)    => Expr.Dup(x, go(b, ids))
      case Expr.Drop(x, b)   => Expr.Drop(x, go(b, ids))
      case Expr.Ret(_)       => e
