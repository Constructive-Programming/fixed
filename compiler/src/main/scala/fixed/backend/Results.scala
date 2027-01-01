package fixed.backend

import Atom.Var
import Expr.{Drop, Dup, Let, Ret}

/** Borrowed results (`spec/memory_management.md` Rule PR8.5): a function lends its result where every path that returns
  * gives a part of what the function borrows, or a constant. Its caller reads the result out of its arguments, as it
  * reads a field out of a cell ([[Accessors.Read]]): it makes a reference only where it keeps the result after the values
  * the result is a part of. The result of a branch is lent in the same way.
  *
  * Not the result of a function that a call does not know (a closure's code, a table entry, `main`, one that another
  * package calls or that a handler runs), nor of a `fip fn`, whose result its caller owns. Several words that travel
  * together ([[CType.Words]]) are lent as one: each of them is a part of what is borrowed, or holds no reference.
  */
private[backend] object Results:

  /** For each function that lends its result, the parameters that the result is a part of; none for any other. */
  type Lends = String => Set[Int]
  val none: Lends = _ => Set.empty

  /** Values that are parts of others, each with those: none of them for a constant. */
  type Known = Map[Var, Set[Var]]

  /** The functions among `fns` that lend their result, where each borrows the parameters `borrowed`, but not those that
    * `owning` says own it: the greatest set that agrees with itself. `known`: what others lend, which `fns` call.
    */
  def apply(
      fns: List[Fn],
      borrowed: String => Set[Int],
      owning: String => Boolean,
      known: Lends = none
  ): Map[String, Set[Int]] =
    val may = fns.filter(f => f.ret.refs && !owning(f.name)).flatMap { f =>
      val at = f.params.indices.filter(i => f.params(i).ctype.counted && borrowed(f.name)(i))
      Option.when(at.nonEmpty)(f -> at.map(i => f.params(i) -> i).toMap)
    }

    /** `found`: whose part each result is so far, for those that still may lend. */
    @annotation.tailrec
    def settle(found: Consume.Borrowed): Consume.Borrowed =
      val next = may.flatMap { (f, at) =>
        found.get(f.name).flatMap { _ =>
          val lends = (g: String) => found.get(g).orElse(some(known)(g))
          val inside = parts(f.body, at.keySet.map(p => p -> Set(p)).toMap, lends, reused(f.body))
          whose(Core.result(f.body), inside, own = false).map(ps => f.name -> ps.flatMap(at.get))
        }
      }.toMap
      if next != found then settle(next)
      else if next.exists(_._2.isEmpty) then settle(next.filter(_._2.nonEmpty))
      else next
    if may.isEmpty then Map.empty else settle(may.map((f, _) => f.name -> Set.empty[Int]).toMap)

  /** The functions of `fns` whose callers do not all know them, or may not see what they return. */
  def unseen(fns: List[Fn]): Set[String] =
    Core.indirectEntries(fns) ++ fns.flatMap(f => Core.lets(f.body).collect { case (_, Rhs.Catch(g, _)) => g }) + "main"

  /** The values that `x = rhs` gives a part of, or one of; nothing for a value of its own. */
  private def sources(rhs: Rhs, lends: String => Option[Set[Int]]): Option[List[Atom]] =
    rhs match
      case Accessors.Read(o, _)                                                    => Some(List(o))
      case FlatValues.Word(o, _)                                                   => Some(List(o))
      case FlatValues.Joined(ws)                                                   => Some(ws)
      case Rhs.Call(f, as, false)                                                  => lends(f).map(_.toList.map(as))
      case _: Rhs.If | _: Rhs.Switch                                               => Some(returned(rhs))
      case _: Rhs.Static | _: Rhs.Panic | Rhs.Con(_, Nil) | Rhs.Closure(_, Nil, _) => Some(Nil)
      case Rhs.Call(Variants.mark, _, true)                                        => Some(Nil)
      case _                                                                       => None

  /** For each variable of `e` that is a part of others, or one of them, those. */
  def holders(e: Expr, lends: Lends): Map[Var, List[Var]] =
    Core.lets(e).flatMap((x, rhs) => sources(rhs, some(lends)).map(as => x -> as.collect { case v: Var => v })).toMap

  /** What the branches of `rhs` give, but for those that end by an abort. */
  private def returned(rhs: Rhs): List[Atom] = Core.branches(rhs).filterNot(Aborts.stops).map(Core.result)

  /** Whether `x = rhs`, a value that is not lent, holds no reference of its own yet: the caller of [[Rc]] has to make it. */
  def reads(rhs: Rhs, lends: Lends): Boolean =
    rhs match
      case Accessors.Read(_, _)  => true
      case Rhs.Call(f, _, true)  => f == FlatValues.wordLent
      case Rhs.Call(f, _, false) => lends(f).nonEmpty
      case _                     => false

  /** Whose part `a` is; with `own`, a value that is no part stands for itself, but not several words: each of those has an
    * owner of its own.
    */
  private def whose(a: Atom, known: Known, own: Boolean): Option[Set[Var]] =
    Core.refsVar(a).fold(Some(Set.empty))(v => known.get(v).orElse(Option.when(own && v.ctype.counted)(Set(v))))

  private def of(rhs: Rhs, known: Known, lends: String => Option[Set[Int]], own: Boolean): Option[Set[Var]] =
    sources(rhs, lends).flatMap { as =>
      val all = as.map(whose(_, known, own))
      lazy val inside = Core.branches(rhs).flatMap(Core.lets).map(_._1).toSet
      Option.when(all.forall(_.isDefined))(all.flatten.flatten.toSet).filterNot(_.exists(inside))
    }

  /** `known` with the counted values of `e` that are parts of others, not those whose cell some `Reuse` names (`cells`). */
  private def parts(
      e: Expr,
      known: Known,
      lends: String => Option[Set[Int]],
      cells: Set[Var],
      own: Boolean = false
  ): Known =
    e match
      case Let(x, rhs, body) =>
        val inner = Core.branches(rhs).foldLeft(known)((k, b) => parts(b, k, lends, cells, own))
        val here = if !x.ctype.refs || cells(x) || known.contains(x) then None else of(rhs, inner, lends, own)
        parts(body, here.fold(inner)(inner.updated(x, _)), lends, cells, own)
      case Dup(_, b)  => parts(b, known, lends, cells, own)
      case Drop(_, b) => parts(b, known, lends, cells, own)
      case Ret(_)     => known

  private def some(lends: Lends)(f: String): Option[Set[Int]] = Some(lends(f)).filter(_.nonEmpty)

  /** The cells some `Reuse` in `e` names. */
  def reused(e: Expr): Set[Var] = Core.lets(e).collect { case (_, Rhs.Reuse(c: Var, _, _, _)) => c }.toSet

  /** `lent` and the counted values that are parts of them, transitively: the caller keeps the borrowed value, and so each
    * part of it, alive for the whole call, and nothing here mutates it (a borrowed value is never dropped, so never a
    * reuse token). A cell some `Reuse` names stays owned.
    */
  def lentParts(e: Expr, lent: Set[Var], lends: Lends): Set[Var] =
    if lent.isEmpty then lent
    else parts(e, lent.map(v => v -> Set(v)).toMap, some(lends), reused(e)).filter(_._2.nonEmpty).keySet

  /** `lent` and the counted parts that the owned values they are parts of outlive (Rule PR5.4.b), with those read from
    * them: on every path such a value is used after their last use. It keeps them alive until then.
    */
  def held(e: Expr, lent: Set[Var], lends: Lends): Set[Var] =
    val cells = reused(e)
    val known = some(lends)

    /** `after`: the owned values that are used after `e` on every path; `found`: the parts so far. */
    def go(e: Expr, found: Known, after: Set[Var]): Known =
      e match
        case Let(x, rhs, body) =>
          val branches = Core.branches(rhs)
          val whose =
            if !x.ctype.refs || cells(x) || lent(x) then None
            else
              of(rhs, branches.foldLeft(found)((k, b) => parts(b, k, known, cells, own = true)), known, own = true)
          val kept = whose.filter(_.forall(r =>
            after(r) || (branches.isEmpty || body.freeVars(r)) && outlived(body, x, r)
          ))
          val inner = branches.foldLeft(found)((k, b) => go(b, k, after ++ kept.getOrElse(Set.empty)))
          go(body, kept.fold(inner)(inner.updated(x, _)), after)
        case Dup(_, b)  => go(b, found, after)
        case Drop(_, b) => go(b, found, after)
        case Ret(_)     => found
    lent ++ go(unreused(e), lent.map(_ -> Set.empty[Var]).toMap, Set.empty).filter(_._2.nonEmpty).keySet

  /** `e` with a new cell for each that takes the memory of another. */
  def unreused(e: Expr): Expr =
    Core.mapLets(e) {
      case (_, Rhs.Reuse(_, tag, fs, _)) => Rhs.Con(tag, fs)
      case (_, rhs)                      => rhs
    }

  /** Whether `root` is used after the last use of `x` on every path of `e` that uses `x`. */
  private def outlived(e: Expr, x: Var, root: Var): Boolean =
    e match
      case Let(y, rhs, body) =>
        val after = body.freeVars
        val inside = Core.branches(rhs)
        if after(x) then outlived(body, x, root)
        else
          after(root) || !Let(y, rhs, Ret(Atom.UnitC)).freeVars(x) ||
          inside.exists(_.freeVars(root)) && inside.forall(outlived(_, x, root))
      case Dup(_, b)  => outlived(b, x, root)
      case Drop(_, b) => outlived(b, x, root)
      case Ret(a)     => a != x
