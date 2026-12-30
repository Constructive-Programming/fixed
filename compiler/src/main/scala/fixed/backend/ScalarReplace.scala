package fixed.backend

import fixed.backend.Atom.Var

/** Scalar replacement (`spec/memory_management.md` Rule MM3.4) as a pass over the lowered Core,
  * after fusion, before any analysis: a cell built by a constructor whose every use, in the
  * function that builds it, is a field read or a `match` is not built; each read takes the field's
  * value where it was computed, and each `match` its variant's branch. A reference field is then
  * an ordinary variable, counted as one.
  *
  * A call of a reader ([[reader]]) is inlined first where that removes a cell: where it passes a
  * cell built in the caller that every use there only reads (a field read, a `match`, or an
  * argument of a reader's parameter that the reader only reads), or where the reader returns a cell
  * it builds and the caller only reads the result. Which calls are inlined is a matter of cost
  * only: what makes the pass sound is the last check, on the code after inlining, that a cell's
  * every use is a field read or a `match`. Every later pass sees ordinary code; a cell that is
  * kept is placed as before ([[Memory]], [[Frames]]). A call that thereby stops reading what a proof
  * of its arguments relies on is marked ([[Relied]]).
  */
private[backend] trait ScalarReplace:
  this: Lower =>

  /** Every function with its cells that are only read replaced by their fields. */
  private[backend] def scalarReplace(): Unit =
    val readers = fns.values.filter(reader).map(g => g.name -> g).toMap
    fns.values.toList.filterNot(f => fips.contains(f.name)).foreach { f =>
      val others = readers - f.name
      fns(f.name) =
        f.copy(body = marked(Core.fix(noted(f.body, others))(b => replaced(met(inlined(b, others))))))
    }

  /** A function whose calls may be inlined: it calls no user function, builds no closure, takes no
    * witness, table or slot, is neither `fip` nor a baseline version (which [[Specialise]] must
    * still see called), and ends in a `Ret` of its result type.
    */
  private def reader(g: Fn): Boolean =
    val opaque = (v: Var) => v.ctype == CType.Witness || v.ctype == CType.Table || v.ctype.slot
    !fips.contains(g.name) && !baselines(g.name) && !(g.params ++ Core.lets(g.body).map(_._1)).exists(opaque) &&
    Core.lets(g.body).forall {
      case (_, Rhs.Call(_, _, runtime))                                                           => runtime
      case (_, _: Rhs.Move | _: Rhs.Prim | _: Rhs.Con | _: Rhs.Field | _: Rhs.If | _: Rhs.Switch) => true
      case _                                                                                      => false
    } && tail(g.body).exists(_.tpe == g.ret)

  /** The atom `e` returns at the end of its spine, if it ends in a `Ret`. */
  private def tail(e: Expr): Option[Atom] =
    e match
      case Expr.Let(_, _, b) => tail(b)
      case Expr.Ret(a)       => Some(a)
      case _                 => None

  /** The cells `e` builds, by variable: constructors with fields, outside immediates; an open
    * instance's too ([[Accessors]]), which is a cell or an immediate as its witness says: the pass
    * runs before its accessors are expanded and does not depend on its layout.
    */
  private def cells(e: Expr): Map[Var, Rhs.Con] =
    Core.lets(e).collect {
      case (x, c @ Rhs.Con(_, fs)) if fs.nonEmpty && (x.ctype.boxed || isOpen(x.ctype)) => x -> c
    }.toMap

  /** Whether every use of `v` in `e` only reads it: a field read, a `match`, or an argument of a
    * parameter that a reader of `readers` only reads.
    */
  private def onlyRead(v: Var, e: Expr, readers: Map[String, Fn]): Boolean =
    val uses = (as: List[Atom]) => as.flatMap(Core.vars).contains(v)
    !uses(rets(e)) && Core.lets(e).forall {
      case (_, _: Rhs.Field | _: Rhs.Switch)                  => true
      case (_, Rhs.Call(g, as, false)) if readers.contains(g) =>
        as.zip(readers(g).params).forall((a, p) => !uses(List(a)) || a == v && onlyRead(p, readers(g).body, Map.empty))
      case (_, rhs) => !uses(Core.atoms(rhs))
    }

  /** The atoms `e` returns, its branches' included. */
  private[backend] def rets(e: Expr): List[Atom] =
    e match
      case Expr.Let(_, rhs, b) => Core.branches(rhs).flatMap(rets) ++ rets(b)
      case Expr.Ret(a)         => List(a)
      case _                   => Nil

  /** `body` with each call of a reader inlined where that removes a cell (the trait's comment). */
  private def inlined(body: Expr, readers: Map[String, Fn]): Expr =
    val built = cells(body).keySet
    def worth(r: Var, g: Fn, as: List[Atom]): Boolean =
      tail(g.body).exists(a => Core.vars(a).exists(cells(g.body).contains)) && onlyRead(r, body, readers) ||
        as.zip(g.params).exists {
          case (v: Var, p) => built(v) && onlyRead(v, body, readers) && onlyRead(p, g.body, Map.empty)
          case _           => false
        }
    def fits(r: Var, g: Fn, as: List[Atom]) = r.ctype == g.ret && as.map(_.tpe) == g.params.map(_.ctype)
    def read(r: Var, rhs: Rhs): Option[Expr] =
      rhs match
        case Rhs.Call(g, as, false) =>
          readers.get(g).filter(c => fits(r, c, as) && worth(r, c, as)).map(c =>
            rename(c.body, c.params.zip(as).toMap)
          )
        case _ => None
    def go(e: Expr): Expr =
      e match
        case Expr.Let(n, note, call @ Expr.Let(r, rhs, k)) if Relied.note(note).isDefined =>
          read(r, rhs).fold(Expr.Let(n, note, go(call)))(b => splice(renoted(b, Core.atoms(note)), r, go(k)))
        case Expr.Let(x, rhs, k) => read(x, rhs).fold(Expr.Let(x, rhs.mapBranches(go), go(k)))(splice(_, x, go(k)))
        case _                   => e
    go(body)

  /** `e` with the value itself where a `match` on it gives its variant back: `match o: Less => Less …`. A `match` whose
    * every case does so is the value: a call that made `o` in tail position is then a jump, as the last field of a derived
    * `compare`.
    */
  private[backend] def same(e: Expr): Expr =
    e match
      case Expr.Let(x, Rhs.Switch(s: Var, cases), b)
          if x.ctype == s.ctype && x.ctype.immediate && types.get(x.name).exists(types.get(s.name).contains) =>
        val back = cases.map((tag, c) =>
          tag -> (if builds(c).contains(tag) && Core.lets(c).sizeIs == 1 then Expr.Ret(s) else same(c))
        )
        if back.forall(_._2 == Expr.Ret(s)) then rename(same(b), Map(x -> s))
        else Expr.Let(x, Rhs.Switch(s, back), same(b))
      case Expr.Let(x, rhs, b) => Expr.Let(x, rhs.mapBranches(same), same(b))
      case _                   => e

  /** `e` with each `match` on the result of an `if` or a `match` whose every branch builds that result moved into the
    * branches, where its variant is known: `let o = if c: some(v) else: none` and then a `match` on `o` alone. A case that
    * two branches choose would be there twice: then nothing moves.
    */
  private def met(e: Expr): Expr =
    e match
      case Expr.Let(x, join @ (_: Rhs.If | _: Rhs.Switch), Expr.Let(n, note, b @ Expr.Let(_, Rhs.Switch(s, _), _)))
          if s == x && Relied.note(note).isDefined =>
        Expr.Let(n, note, met(Expr.Let(x, join, b)))
      case Expr.Let(x, join @ (_: Rhs.If | _: Rhs.Switch), Expr.Let(r, Rhs.Switch(s, cases), b))
          if s == x && !b.freeVars(x) =>
        val tags = Core.branches(join).map(builds)
        val once = tags.flatten.map(chosen(_, cases)).combinations(2).forall(p => p(0) ne p(1))
        if tags.forall(_.isDefined) && once then
          Expr.Let(r, join.mapBranches(b => into(met(b), x, cases)), met(b))
        else Expr.Let(x, join.mapBranches(met), Expr.Let(r, Rhs.Switch(s, cases.map((t, c) => t -> met(c))), met(b)))
      case Expr.Let(x, rhs, b) => Expr.Let(x, rhs.mapBranches(met), met(b))
      case _                   => e

  /** The variant that `e` returns, where its spine builds it. */
  private def builds(e: Expr): Option[Int] =
    @annotation.tailrec
    def go(e: Expr, built: Map[Atom, Int]): Option[Int] =
      e match
        case Expr.Let(x, Rhs.Con(tag, _), b) => go(b, built + (x -> tag))
        case Expr.Let(_, _, b)               => go(b, built)
        case Expr.Ret(a)                     => built.get(a)
        case _                               => None
    go(e, Map.empty)

  /** `e`, which returns the value [[builds]] finds, then the case of `cases` for it, which reads it as `x`. */
  private def into(e: Expr, x: Var, cases: List[(Int, Expr)]): Expr =
    val tag = builds(e).get
    def go(e: Expr): Expr =
      e match
        case Expr.Let(y, rhs, b) => Expr.Let(y, rhs, go(b))
        case Expr.Ret(a)         => rename(chosen(tag, cases), Map(x -> a))
        case _                   => e
    go(e)

  /** `e`'s spine followed by `k`, with `r` bound to what `e` returns. */
  private[backend] def splice(e: Expr, r: Var, k: Expr): Expr =
    e match
      case Expr.Let(x, rhs, b)             => Expr.Let(x, rhs, splice(b, r, k))
      case Expr.Ret(a) if a.tpe == r.ctype => rename(k, Map(r -> a))
      case Expr.Ret(a)                     => Expr.Let(r, Rhs.Move(a), k)
      case _                               => e

  /** `e` with each cell that is only read replaced by its fields (the trait's comment). */
  private def replaced(e: Expr): Expr =
    val gone: Map[Atom, Rhs.Con] = cells(e).filter((x, c) => onlyRead(x, e, Map.empty) && picks(x, c, e)).toMap
    def go(e: Expr, sub: Map[Var, Atom]): Expr =
      val at = (a: Atom) => substituted(a, sub)
      e match
        case Expr.Let(x, _, b) if gone.contains(x)                       => go(b, sub)
        case Expr.Let(y, Rhs.Field(o: Var, s, _), b) if gone.contains(o) =>
          val a = Layout.of(o, gone(o).fields, s).fold(Atom.UnitC)(at)
          if a.tpe == y.ctype then go(b, sub + (y -> a)) else Expr.Let(y, Rhs.Move(a), go(b, sub))
        case Expr.Let(z, Rhs.Switch(o, cases), b) if gone.contains(o) =>
          go(splice(chosen(gone(o).tag, cases), z, b), sub)
        case Expr.Let(x, rhs, b) => Expr.Let(x, rhs.mapAtoms(at).mapBranches(go(_, sub)), go(b, sub))
        case Expr.Ret(a)         => Expr.Ret(at(a))
        case _                   => e
    go(e, Map.empty)

  /** The branch of a `match` taken by variant `tag`: its case, else the last, which is the default. */
  private def chosen(tag: Int, cases: List[(Int, Expr)]): Expr = cases.find(_._1 == tag).getOrElse(cases.last)._2

  /** Whether each `match` on `x` in `e` has a branch for `c`'s variant that [[splice]] can join. */
  private def picks(x: Var, c: Rhs.Con, e: Expr): Boolean =
    Core.lets(e).forall {
      case (z, Rhs.Switch(`x`, cases)) => tail(chosen(c.tag, cases)).exists(_ != Atom.UnitC || z.ctype == CType.Unit)
      case _                           => true
    }

  private def substituted(a: Atom, sub: Map[Var, Atom]): Atom =
    a match
      case v: Var               => sub.get(v).fold(a)(substituted(_, sub))
      case Atom.DynTable(l, cs) => Atom.DynTable(l, cs.map(substituted(_, sub)))
      case _                    => a
