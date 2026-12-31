package fixed.backend

import fixed.backend.Atom.Var

/** Recursive nested functions as ordinary ones (`spec/compilation_model.md` Rule CM4.3): one that is only called takes
  * its captures as parameters in place of a closure. So each is lent, tested and specialised for a known callback
  * ([[Steps]]) as a parameter of a top-level function is, and no lane of a `par` in it shares a closure.
  */
private[backend] object Lifted:

  /** `fns` with each such function lifted, except one that `keep` holds of. */
  def apply(fns: List[Fn], keep: String => Boolean): List[Fn] =
    fns.map(f => Steps.origin(f.name) -> f).collect { case (code, f) if f.name == Steps.direct(code) => code }
      .filterNot(keep).foldLeft(fns)((all, code) => lift(all, code).getOrElse(all))

  /** What `fn` loads from its closure on entry, and the rest of its body. */
  def loaded(fn: Fn): (List[Var], Expr) =
    @annotation.tailrec
    def go(e: Expr, acc: List[Var]): (List[Var], Expr) =
      e match
        case Expr.Let(x, Rhs.Field(o: Var, slot, _), b) if fn.params.headOption.contains(o) && slot == acc.size =>
          go(b, x :: acc)
        case other => (acc.reverse, other)
    go(fn.body, Nil)

  /** `fns` with the nested function `code` lifted, unless its closure is a value somewhere. */
  private def lift(fns: List[Fn], code: String): Option[List[Fn]] =
    for
      own <- fns.find(_.name == Steps.direct(code))
      env <- own.params.headOption
      (captures, body) = loaded(own)
      lanes = fns.filter(f => Forks.lane(f.name) && f.params.contains(env)).map(f => f.name -> f).toMap
      swapped = (lane: Fn, as: List[Atom]) =>
        as.patch(lane.params.indexOf(env), captures.filterNot(lane.params.contains), 1)
      inside = (e: Expr) =>
        Core.mapLets(e) {
          case (_, Rhs.Call(own.name, `env` :: as, false))      => Rhs.Call(code, captures ++ as, false)
          case (_, Rhs.Call(g, as, false)) if lanes.contains(g) => Rhs.Call(g, swapped(lanes(g), as), false)
          case (_, other)                                       => other
        }
      lifted = Fn(code, captures ++ own.params.tail, own.ret, inside(body))
      split = lanes.view.mapValues(l =>
        l.copy(params = swapped(l, l.params).collect { case v: Var => v }, body = inside(l.body))
      ).toMap
      all = fns.filter(_.name != own.name).map(f =>
        if f.name == code then lifted
        else split.getOrElse(f.name, f.copy(body = called(f.body, lifted, Map.empty)))
      )
      if !(lifted :: split.values.toList).exists(_.body.freeVars.contains(env))
      made = Dispatch.built(fns).collect { case (x, `code`) => x }.toSet
      if !all.exists(_.body.freeVars.exists(made))
    yield all

  /** `e` with each call of a closure of `to` as a call of `to` itself, and without the closures: `known`, by variable. */
  private def called(e: Expr, to: Fn, known: Map[Atom, List[Atom]]): Expr =
    e match
      case Expr.Let(x, Rhs.Closure(to.name, captures, _), b) => called(b, to, known + (x -> captures))
      case Expr.Let(x, Rhs.CallClosure(c, as, _), b)
          if known.contains(c) && x.ctype.slot == to.ret.slot =>
        FlatValues.apart(x.name, as)(ws =>
          Expr.Let(x, Rhs.Call(to.name, known(c) ++ ws, false), called(b, to, known))
        )
      case Expr.Let(x, r, b) => Expr.Let(x, r.mapBranches(called(_, to, known)), called(b, to, known))
      case Expr.Dup(x, b)    => Expr.Dup(x, called(b, to, known))
      case Expr.Drop(x, b)   => Expr.Drop(x, called(b, to, known))
      case Expr.Ret(_)       => e
