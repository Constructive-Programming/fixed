package fixed.backend

import fixed.backend.Expr.Let

/** The current handlers after an abort (`spec/effects.md` Rule E7.8): it skips the `fx_ev_leave` of the calls it ends. */
private[backend] object CurrentHandlers:

  def runtime(f: String, args: List[Atom]): Rhs = Rhs.Call(f, args, runtime = true)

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
      /** A capturing handler's after-body manages the evidence stack itself (snapshot, leave and restore). */
      case Let(x, rhs: Rhs.Catch, body) if manages(body) => Let(x, rhs, go(body, ids))
      case Let(x, rhs: Rhs.Catch, body)                  =>
        val n = ids.next()
        val depth: Atom.Var = Atom.Var(s"depth.$n", CType.Int(64, signed = true))
        val left: Atom.Var = Atom.Var(s"restored.$n", CType.Unit)
        body match
          /** A `Catch` split at a yield test: leave only on the non-yielding continuation. */
          case Let(yld, test @ Rhs.Call("fx_yielding", Nil, true), Let(out, Rhs.If(c, yes, no), tail)) if c == yld =>
            Let(
              depth,
              runtime("fx_ev_depth", Nil),
              Let(
                x,
                rhs,
                Let(
                  yld,
                  test,
                  Let(out, Rhs.If(c, yes, Let(left, runtime("fx_ev_leave", List(depth)), go(no, ids))), tail)
                )
              )
            )
          case _ =>
            Let(
              depth,
              runtime("fx_ev_depth", Nil),
              Let(x, rhs, Let(left, runtime("fx_ev_leave", List(depth)), go(body, ids)))
            )
      case Let(x, rhs, body) => Let(x, rhs.mapBranches(go(_, ids)), go(body, ids))
      case Expr.Dup(x, b)    => Expr.Dup(x, go(b, ids))
      case Expr.Drop(x, b)   => Expr.Drop(x, go(b, ids))
      case Expr.Ret(_)       => e

  /** Whether `body` is a capturing handler's after-body, which manages the evidence stack itself. */
  private def manages(body: Expr): Boolean =
    def go(e: Expr): Boolean = e match
      case Let(_, call: Rhs.Call, b) if call.fn == FlatValues.word && call.runtime =>
        call.args match
          case List(_, _) => go(b)
          case _          => false
      case Let(ab, call: Rhs.Call, Let(_, Rhs.If(cond, _, rest), _))
          if call.fn == "fx_aborting" && call.args.isEmpty && call.runtime &&
            (cond match
              case Atom.Var(n, _) => n == ab.name
              case _ => false) =>
        go(rest)
      case Let(_, call: Rhs.Call, _) if call.fn == "fx_yield_catch" && call.runtime => true
      case _                                                                        => false
    go(body)
