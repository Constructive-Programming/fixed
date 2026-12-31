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
    val active = List("fx_ev_enter", "fx_ev_put", "fx_ev_get", "fx_ev_rest", "fx_ev_outside", "fx_ev_go")
      .exists(Core.calls(fns, _))
    def without(x: Atom.Var, value: Rhs, b: Expr): Expr =
      if b.freeVars.exists(_.name == x.name) then Let(x, value, b) else b
    def strip(e: Expr): Expr = Core.rebuilt(e) {
      case (x, Rhs.Call("fx_ev_leave", _, true), b) => without(x, Rhs.Move(Atom.UnitC), b)
      case (x, Rhs.Call("fx_ev_now" | "fx_ev_snapshot" | "fx_ev_restore", _, true), b) =>
        without(x, Rhs.Con(0, Nil), b)
      case (x, rhs, b) => Let(x, rhs, b)
    }
    if active then fns else fns.map(f => f.copy(body = strip(f.body)))

  /** Whether `body`, which follows a `Catch`, sets the current handlers itself: a capturing handler's after-body does,
    * and code that runs at another level goes back.
    */
  private def manages(body: Expr): Boolean =
    def go(e: Expr): Boolean = e match
      case Let(ab, call: Rhs.Call, Let(_, Rhs.If(cond, _, rest), _))
          if call.fn == "fx_aborting" && call.args.isEmpty && call.runtime &&
            (cond match
              case Atom.Var(n, _) => n == ab.name
              case _ => false) =>
        go(rest)
      case Let(_, call: Rhs.Call, _) if (call.fn == "fx_yield_catch" || call.fn == "fx_ev_back") && call.runtime => true
      case Let(_, _: Rhs.Catch, _) => false
      case Let(_, _, b)            => go(b)
      case _                       => false
    go(body)
