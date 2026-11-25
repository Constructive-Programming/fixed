package fixed.backend

import fixed.backend.Atom.Var
import fixed.backend.Expr.{Drop, Dup, Let, Ret}

/** Reference-count insertion (`spec/memory_management.md` §10). A function owns its counted
  * parameters (references and slots, [[CType.counted]]), except the borrowed ones (`read` demand,
  * Rule PR8.2), and every counted `Let` result; a slot's `Dup` and `Drop` go through its witness.
  * A consuming use of a variable that is still live afterwards is preceded by a `Dup`, and so is
  * any consuming use of a borrowed parameter, which this function does not own; an owned variable
  * that is dead is dropped at the earliest point. A `Field` read (and the accessor
  * [[Accessors.openGet]], which reads like one) and an argument passed to a borrowed parameter
  * borrow: the variable is dropped only after the use, and a counted `Field` result is dup'ed to own it, unless its object is borrowed: then the field is borrowed too
  * ([[lentFields]]). A `Hole` borrows its cell as a `Field` read does, and a `Fill` consumes its
  * value. A `Reuse` does not use its cell: the cell dies at its last other use, and its
  * drop there becomes the reuse token.
  *
  * ponytail: free variables are recomputed per node (quadratic in function size); cache them per
  * node if large functions make this show up.
  *
  * @param borrowed the indices of each function's borrowed parameters
  * @param frame the variables that hold frame cells ([[Frames]]), parameters of a `#bare` clone
  *   included: never counted (Rule PR3.2)
  */
object Rc:

  def apply(fn: Fn, borrowed: String => Set[Int] = _ => Set.empty, frame: Set[String] = Set.empty): Fn =
    val lent = fn.params.zipWithIndex.collect { case (p, i) if p.ctype.counted && borrowed(fn.name)(i) => p }.toSet
    val owned = fn.params.filter(p => p.ctype.counted && !frame(p.name)).toSet -- lent
    val counted = Walk(borrowed, lentFields(fn.body, lent), frame).go(fn.body, owned)
    fn.copy(body = tokens(counted, Iterator.from(1)))

  /** `lent` and the counted fields read from them, transitively: the caller keeps the borrowed
    * value, and so each part of it, alive for the whole call, and nothing here mutates it (a
    * borrowed value is never dropped, so never a reuse token). A cell some `Reuse` names stays owned.
    */
  def lentFields(e: Expr, lent: Set[Var]): Set[Var] =
    val cells = Core.lets(e).collect { case (_, Rhs.Reuse(c, _, _, _)) => c }.toSet[Atom]
    val readOf: Rhs => Option[Var] =
      case Accessors.Read(o: Var, _) => Some(o)
      case _                         => None
    Core.lets(e).foldLeft(lent) {
      case (acc, (x, rhs)) if readOf(rhs).exists(acc) && x.ctype.counted && !cells(x) => acc + x
      case (acc, _)                                                                   => acc
    }

  /** Drop-guided reuse (Rule MM11.5): where a cell that a later `Reuse` names is dropped, take a
    * token from it instead (`fx_reuse_excl` if every such `Reuse` is unconditional, else Koka's
    * `fx_reuse`), and let the `Reuse` consume the token. From the slot of an open instance
    * ([[Accessors]]) the token is taken only where its witness says it holds a cell
    * (`fx_reuse_open`, `fx_reuse_excl_open`); else it is null, and the constructor allocates. Taking the token releases the cell's
    * children, so a field moved on to an exclusive call is exclusive there. A path on which no
    * `Reuse` consumes the token drops it ([[release]]).
    */
  private def tokens(e: Expr, ids: Iterator[Int]): Expr =
    e match
      case Drop(v, rest) =>
        reuses(rest, v) match
          case Nil   => Drop(v, tokens(rest, ids))
          case flags =>
            val tok: Var = Var(s"${v.name}.tok${ids.next()}", CType.Boxed)
            val take = if flags.forall(identity) then "fx_reuse_excl" else "fx_reuse"
            val taken = Core.witnessOf(v).fold(Rhs.Call(take, List(v), runtime = true))(w =>
              Rhs.Call(s"${take}_open", List(v, w), runtime = true)
            )
            Let(tok, taken, tokens(release(rename(rest, v, tok), tok), ids))
      case Dup(v, rest)      => Dup(v, tokens(rest, ids))
      case Let(x, rhs, body) => Let(x, rhs.mapBranches(tokens(_, ids)), tokens(body, ids))
      case Ret(_)            => e

  /** The `unconditional` flags of the `Reuse`s of cell `v` in `e`. */
  private def reuses(e: Expr, v: Var): List[Boolean] =
    Core.lets(e).collect { case (_, Rhs.Reuse(c, _, _, u)) if c == v => u }

  /** `e` with token `tok` dropped as soon as no `Reuse` ahead on the path consumes it: in a branch
    * of an `If` or `Switch` that does not reuse it, where another branch does.
    */
  private def release(e: Expr, tok: Var): Expr =
    e match
      case _ if reuses(e, tok).isEmpty                     => Drop(tok, e)
      case Let(x, rhs, body) if reuses(body, tok).nonEmpty => Let(x, rhs, release(body, tok))
      case Let(x, rhs, body)                               => Let(x, rhs.mapBranches(release(_, tok)), body)
      case Dup(y, b)                                       => Dup(y, release(b, tok))
      case Drop(y, b)                                      => Drop(y, release(b, tok))
      case Ret(_)                                          => e

  private def rename(e: Expr, v: Var, tok: Var): Expr =
    Core.mapLets(e) {
      case (_, Rhs.Reuse(c, tag, fs, u)) if c == v => Rhs.Reuse(tok, tag, fs, u)
      case (_, rhs)                                => rhs
    }

  final private class Walk(borrowed: String => Set[Int], lent: Set[Var], frame: Set[String]):

    /** The variable `a` is, if reference counting tracks it: counted and not holding a frame cell. */
    private def tracked(a: Atom): Option[Var] = Core.countedVar(a).filterNot(v => frame(v.name))

    def go(e: Expr, owned: Set[Var]): Expr =
      e match
        case Ret(a) =>
          val out = drops(owned -- tracked(a), e)
          tracked(a).filter(lent).fold(out)(Dup(_, out))
        case Let(x, rhs @ (_: Rhs.If | _: Rhs.Switch), body) =>
          val live = free(body)
          val handed = consumed(rhs).toSet -- lent
          val (dead, waiting) = ready(owned -- live -- handed, e)
          val rest = Let(x, rhs.mapBranches(go(_, handed)), go(body, (owned & live) ++ waiting ++ tracked(x)))
          drops(dead, handed.filter(live).foldLeft(rest: Expr)((acc, v) => Dup(v, acc)))
        case Let(x, rhs, body) =>
          val live = free(body)
          val uses = consumed(rhs).groupMapReduce(identity)(_ => 1)(_ + _)
          val read = reads(rhs)
          val (dead, waiting) = ready(owned -- live -- uses.keySet -- read, e)
          val deadAfter = (owned & read) -- live -- (uses.keySet -- read)
          val mine = tracked(x).filterNot(lent)
          val inner = drops(deadAfter, go(body, (owned & live) ++ waiting ++ mine))
          val owning = rhs match
            case _: Rhs.Field | Rhs.Call(Accessors.openGet, _, true) => mine.fold(inner)(Dup(_, inner))
            case _                                                   => inner

          /** One more for a variable live after or lent by the caller, and for one this call also
            * borrows: the callee may reuse what it owns while it reads the borrowed alias, so the
            * caller keeps that count across the call and drops it after (`deadAfter`).
            */
          val dups =
            uses.toList.flatMap((v, n) => List.fill(n - 1 + (if live(v) || lent(v) || read(v) then 1 else 0))(v))
          drops(dead, dups.foldLeft(Let(x, rhs, owning): Expr)((acc, v) => Dup(v, acc)))
        case Dup(_, _) | Drop(_, _) => e

    /** The dead variables `vs` split into those dropped before `e` and those that wait: a slot whose
      * witness `e` binds (a closure's capture, loaded on entry) is dropped once the witness is bound.
      */
    private def ready(vs: Set[Var], e: Expr): (Set[Var], Set[Var]) =
      lazy val bound = Core.lets(e).map(_._1).toSet
      vs.partition(v => !Core.witnessOf(v).exists(bound))

    private def drops(vs: Set[Var], e: Expr): Expr = vs.toList.sortBy(_.name).foldRight(e)(Drop(_, _))

    private def counted(as: List[Atom]) = as.flatMap(tracked)

    /** The counted arguments of a call of `f`, split into consumed and borrowed. */
    private def args(f: String, as: List[Atom]): (List[Var], List[Var]) =
      val (lentArgs, owned) = as.zipWithIndex.partition((_, i) => borrowed(f)(i))
      (counted(owned.map(_._1)), counted(lentArgs.map(_._1)))

    /** Counted variables `rhs` consumes, with multiplicity. A branch consumes what its branches use. */
    private def consumed(rhs: Rhs): List[Var] =
      rhs match
        case Rhs.Move(a)                           => counted(List(a))
        case Rhs.Prim(_, as)                       => counted(as)
        case Rhs.Call(f, as, false)                => args(f, as)._1
        case Rhs.Call(Accessors.openGet, as, true) => counted(as.drop(1))
        case Rhs.Call(_, as, true)                 => counted(as)
        case Rhs.Con(_, fs)                        => counted(fs)
        case Rhs.Closure(_, cs, _)                 => counted(cs)
        case Rhs.CallClosure(c, as, _)             => counted(c :: as)
        case Rhs.CallTable(_, _, as, _)            => counted(as)
        case Rhs.Catch(f, as)                      => args(f, as)._1
        case Rhs.Reuse(_, _, fs, _)                => counted(fs)
        case Rhs.Field(_, _) | Rhs.Hole(_, _)      => Nil
        case Rhs.Fill(_, v)                        => counted(List(v))
        case Rhs.If(c, t, f)                       => (counted(List(c)).toSet ++ free(t) ++ free(f)).toList
        case Rhs.Switch(s, cases) => (counted(List(s)).toSet ++ cases.flatMap((_, c) => free(c))).toList

    /** Counted variables `rhs` only borrows. */
    private def reads(rhs: Rhs): Set[Var] =
      rhs match
        case Rhs.Field(o, _)                           => tracked(o).toSet
        case Rhs.Call(Accessors.openGet, o :: _, true) => tracked(o).toSet
        case Rhs.Hole(c, _)                            => tracked(c).toSet
        case Rhs.Call(f, as, false)                    => args(f, as)._2.toSet
        case Rhs.Catch(f, as)                          => args(f, as)._2.toSet
        case _                                         => Set.empty

    private def free(e: Expr): Set[Var] =
      e match
        case Let(x, rhs, body) => consumed(rhs).toSet ++ reads(rhs) ++ (free(body) - x)
        case Ret(a)            => tracked(a).toSet
        case Dup(x, b)         => free(b) + x
        case Drop(x, b)        => free(b) + x
