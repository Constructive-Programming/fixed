package fixed.backend

import fixed.backend.Expr.Let

/** The current handlers after an abort (`spec/effects.md` Rule E7.8): it skips the `fx_ev_leave` of the calls it ends. */
private[backend] object CurrentHandlers:

  def runtime(f: String, args: List[Atom]): Rhs = Rhs.Call(f, args, runtime = true)

  /** `fns` with the current handlers of before each `Catch` restored after it, if any function sets them. Of a package
    * (`isPackage`) one that it calls may.
    */
  def restored(fns: List[Fn], isPackage: Boolean): List[Fn] =
    if !isPackage && !Core.calls(fns, "fx_ev_enter") then fns
    else
      val ids = Iterator.from(1)
      fns.map(f => f.copy(body = go(f.body, ids)))

  private def go(e: Expr, ids: Iterator[Int]): Expr =
    e match
      /** A capturing handler's after-body manages the evidence stack itself (snapshot, leave and restore). */
      case Let(x, rhs: Rhs.Catch, body) if manages(body) => Let(x, rhs, go(body, ids))
      case Let(x, rhs: Rhs.Catch, body)                  =>
        val n = ids.next()
        val saved: Atom.Var = Atom.Var(s"handlers.$n", CType.Boxed)
        val left: Atom.Var = Atom.Var(s"restored.$n", CType.Unit)
        body match
          /** A `Catch` split at a yield test: leave only on the non-yielding continuation. */
          case Let(yld, test @ Rhs.Call("fx_yielding", Nil, true), Let(out, Rhs.If(c, yes, no), tail)) if c == yld =>
            Let(
              saved,
              runtime("fx_ev_now", Nil),
              Let(
                x,
                rhs,
                Let(
                  yld,
                  test,
                  Let(out, Rhs.If(c, yes, Let(left, runtime("fx_ev_leave", List(saved)), go(no, ids))), tail)
                )
              )
            )
          case _ =>
            Let(
              saved,
              runtime("fx_ev_now", Nil),
              Let(x, rhs, Let(left, runtime("fx_ev_leave", List(saved)), go(body, ids)))
            )
      case Let(x, rhs, body) => Let(x, rhs.mapBranches(go(_, ids)), go(body, ids))
      case Expr.Dup(x, b)    => Expr.Dup(x, go(b, ids))
      case Expr.Drop(x, b)   => Expr.Drop(x, go(b, ids))
      case Expr.Ret(_)       => e

  /** Remove evidence-stack plumbing that no remaining handler can observe.  If no function enters or puts a handler,
    * or reads the stack, capturing handlers need neither snapshots nor restores; `fx_ev_leave` is an unused unit let,
    * and any snapshot value still passed to code that never reads it becomes a static empty cell. For a whole program:
    * what a package calls may read the stack. */
  def stripUnusedEvidence(fns: List[Fn]): List[Fn] =
    def calls(rhs: Rhs): Boolean = rhs match
      case Rhs.Call(f, _, true) => f == "fx_ev_enter" || f == "fx_ev_put" || f == "fx_ev_get" || f == "fx_ev_rest"
      case _                    => false
    val active = fns.exists(f => Core.lets(f.body).exists((_, rhs) => calls(rhs)))
    if active then fns
    else
      def used(x: Atom.Var, e: Expr): Boolean = e.freeVars.exists(_.name == x.name)
      def go(e: Expr): Expr = e match
        case Let(x, rhs, body) =>
          val b = go(body)
          rhs match
            case Rhs.Call("fx_ev_leave", _, true) =>
              if used(x, b) then Let(x, Rhs.Move(Atom.UnitC), b) else b
            case Rhs.Call(f, _, true) if f == "fx_ev_now" || f == "fx_ev_snapshot" || f == "fx_ev_restore" =>
              if used(x, b) then Let(x, Rhs.Con(0, Nil), b) else b
            case _ =>
              Let(x, rhs.mapBranches(go), b)
        case Expr.Dup(x, b) =>
          val inner = go(b)
          Expr.Dup(x, inner)
        case Expr.Drop(x, b) =>
          val inner = go(b)
          Expr.Drop(x, inner)
        case Expr.Ret(_) => e
      fns.map(f => f.copy(body = go(f.body)))

  /** Whether `body` is a capturing handler's after-body, which manages the evidence stack itself. */
  private def manages(body: Expr): Boolean =
    def go(e: Expr): Boolean = e match
      case Let(ab, call: Rhs.Call, Let(_, Rhs.If(cond, _, rest), _))
          if call.fn == "fx_aborting" && call.args.isEmpty && call.runtime &&
            (cond match
              case Atom.Var(n, _) => n == ab.name
              case _ => false) =>
        go(rest)
      case Let(_, call: Rhs.Call, _) if call.fn == "fx_yield_catch" && call.runtime => true
      case Let(_, _: Rhs.Catch, _)                                                  => false
      case Let(_, _, b)                                                             => go(b)
      case _                                                                        => false
    go(body)
