package fixed.backend

import fixed.backend.Expr.{Let, Ret}

/** A call of a copy of [[Steps]] that only calls on, and so ends in the function that makes the call, as a call of itself.
  * The step of a plain `unfold` ([[fixed.typer.Unfolding]]) that is given a known `build` calls such a copy, which calls
  * the prelude's function, which calls the step: after this the step calls itself, and [[Forks]] sees its calls of
  * `build` as sides. A lane of a `par` stays a call of its own.
  *
  * A call of a function that only gives back a reference it gets, as `bytes` of a `String` does, goes: what follows uses
  * the argument. A call of a `fip fn` stays, and so does one in code that a `fip fn` reaches: the contract is the
  * source's, where such a call takes over what it is given.
  */
private[backend] object Forwarders:

  def apply(fip: String => Boolean, fns: List[Fn]): List[Fn] =
    val byName = fns.map(f => f.name -> f).toMap
    def copied(f: String) = Steps.origin(f) != f && !Forks.lane(f)
    val forwards = byName.filter((f, _) => copied(f)).flatMap((f, fn) => onward(fn, byName).map(f -> _))

    /** Where a call of `c` ends, not through a copy in `seen`. */
    def end(c: Rhs.Call, seen: Set[String]): Rhs.Call =
      forwards.get(c.fn).filter(_ => !seen(c.fn)).fold(c) { to =>
        val passed = byName(c.fn).params.map(p => p: Atom).zip(c.args).toMap
        end(to.copy(args = to.args.map(a => passed.getOrElse(a, a))), seen + c.fn)
      }
    val judged = Core.reach(fns.map(_.name).filter(fip).toSet, byName)

    /** Whether `x = c`, in `self`, may be replaced by what `f` gives back: a reference, and none that is a slot. */
    def plain(x: Atom.Var, c: Rhs.Call, self: String, f: Fn): Boolean =
      !c.runtime && !judged(self) && !fip(f.name) && !Forks.lane(f.name) &&
        x.ctype == CType.Boxed && f.ret == CType.Boxed

    /** The reference among its arguments that is all `x = c`, in `self`, gives. */
    def back(x: Atom.Var, c: Rhs.Call, self: String): Option[Atom] =
      byName.get(c.fn).filter(plain(x, c, self, _)).flatMap(f =>
        f.body match
          case Let(y, Rhs.Move(a), Ret(r)) if r == y => c.args.lift(f.params.indexOf(a))
          case Ret(a)                                => c.args.lift(f.params.indexOf(a))
          case _                                     => None
      )
    def body(e: Expr, self: String, sub: Map[Atom.Var, Atom]): Expr =
      e match
        case Let(x, rhs, b) =>
          rhs.mapAtoms(Core.substituted(_, sub)) match
            case c: Rhs.Call =>
              back(x, c, self) match
                case Some(a) => Needs.instead(body(b, self, sub + (x -> a)), x, Ret(a))
                case None    => Let(x, Some(end(c, Set.empty)).filter(_.fn == self).getOrElse(c), body(b, self, sub))
            case r => Let(x, r.mapBranches(body(_, self, sub)), body(b, self, sub))
        case Ret(a) => Ret(Core.substituted(a, sub))
        case _      => e
    fns.map(f => f.copy(body = body(f.body, f.name, Map.empty)))

  /** The call that is all `f` does, of a function that takes and gives values of the same types. What it needs ([[Needs]])
    * the call of `f` needs too.
    */
  private def onward(f: Fn, byName: Map[String, Fn]): Option[Rhs.Call] =
    f.body match
      case Needs.Past(_, Let(x, c: Rhs.Call, Ret(r))) if r == x && !c.runtime =>
        val plain = c.args.forall { case _: Atom.DynTable => false; case _ => true }
        val same = byName.get(c.fn).exists(g => g.ret == f.ret && g.params.map(_.ctype) == c.args.map(_.tpe))
        Option.when(plain && same)(c)
      case _ => None
