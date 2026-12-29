package fixed.backend

import fixed.backend.Expr.{Let, Ret}

/** A call of a copy of [[Steps]] that only calls on, and so ends in the function that makes the call, as a call of itself.
  * The step of a plain `unfold` ([[fixed.typer.Unfolding]]) that is given a known `build` calls such a copy, which calls
  * the prelude's function, which calls the step: after this the step calls itself, and [[Forks]] sees its calls of
  * `build` as sides. A lane of a `par` stays a call of its own.
  */
private[backend] object Forwarders:

  def apply(fns: List[Fn]): List[Fn] =
    val byName = fns.map(f => f.name -> f).toMap
    def copied(f: String) = Steps.origin(f) != f && !Forks.lane(f)
    val forwards = byName.filter((f, _) => copied(f)).flatMap((f, fn) => onward(fn, byName).map(f -> _))

    /** Where a call of `c` ends, not through a copy in `seen`. */
    def end(c: Rhs.Call, seen: Set[String]): Rhs.Call =
      forwards.get(c.fn).filter(_ => !seen(c.fn)).fold(c) { to =>
        val passed = byName(c.fn).params.map(p => p: Atom).zip(c.args).toMap
        end(to.copy(args = to.args.map(a => passed.getOrElse(a, a))), seen + c.fn)
      }
    def walk(e: Expr, self: String): Expr =
      e match
        case Let(x, c: Rhs.Call, b) => Let(x, Some(end(c, Set.empty)).filter(_.fn == self).getOrElse(c), walk(b, self))
        case Let(x, r, b)           => Let(x, r.mapBranches(walk(_, self)), walk(b, self))
        case Expr.Dup(x, b)         => Expr.Dup(x, walk(b, self))
        case Expr.Drop(x, b)        => Expr.Drop(x, walk(b, self))
        case Ret(_)                 => e
    fns.map(f => f.copy(body = walk(f.body, f.name)))

  /** The call that is all `f` does, of a function that takes and gives values of the same types. */
  private def onward(f: Fn, byName: Map[String, Fn]): Option[Rhs.Call] =
    f.body match
      case Let(x, c: Rhs.Call, Ret(r)) if r == x && !c.runtime =>
        val plain = c.args.forall { case _: Atom.DynTable => false; case _ => true }
        val same = byName.get(c.fn).exists(g => g.ret == f.ret && g.params.map(_.ctype) == c.args.map(_.tpe))
        Option.when(plain && same)(c)
      case _ => None
