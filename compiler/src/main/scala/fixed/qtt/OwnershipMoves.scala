package fixed.qtt

import fixed.ast.{Tree, Trees}
import fixed.core.{EffectBound, SymbolId, Type}
import fixed.diagnostics.DiagCode
import fixed.source.Span
import fixed.typer.{Members, OwnerReads, Resolution}

/** Moves of a walk: uses of owners, partial moves through field selection, the ends of scopes and the joins of
  * exclusive arms.
  */
abstract private[qtt] class WalkMoves(
    round: Round,
    decl: Trees.FnLike,
    owner: SymbolId,
    inPrelude: Boolean,
    outer: Option[Walk],
    startDepth: Int
) extends WalkBase(round, decl, owner, inPrelude, startDepth):

  protected def use(b: Binder, pos: Pos, at: Tree): Unit =
    if !live.getOrElse(b.tree, true) then
      duplicated(
        b,
        at,
        s"`${b.name}` is used after its ownership moved${movedSpan.get(b.tree).fold("")(s => s" (at offset ${s.start})")}"
      )
    else if fields.get(b.tree).exists(_.nonEmpty) then
      duplicated(b, at, s"`${b.name}` is used after ${movedNames(b, fields(b.tree))} moved out of it")
    else if pos != Pos.Borrow && lent(b.tree) then handedOn(b, b.name, at)
    else if pos != Pos.Borrow && !capturedMove(b, at, s"captured owner `${b.name}`") then
      live = live.updated(b.tree, false)
      movedSpan(b.tree) = at.span
      moveLog += b.tree
      val _ = round.moves.put(at, b.tree)

      /** An abort before the move cleans the owner where it was acquired (the backend's `untilMoved`), so the
        * function needs its cleanup too when its row can abort.
        */
      if aborts then
        val it = item(b)
        if it.plan != TypeCleanup.NoCleanup then
          cleaned += b.tree
          require(it.plan, at.span, s"`${b.name}` on an abort before it moves")

      /** A concrete owner passed to a duplicating parameter is reported at the call. */
      if pos == Pos.Dup && !concrete(b) then
        duplicated(b, at, s"`${b.name}` is passed to a parameter that duplicates it")

  /** A body hands on `name`, which is or is part of `b`, a value it borrows. */
  private def handedOn(b: Binder, name: String, at: Tree): Unit =
    duplicated(
      b,
      at,
      s"`${decl.name}` only borrows `$name`, which its caller cleans up, so it cannot hand it on; a capability can declare a parameter `consume`"
    )

  /** The borrowed owner that `t` names, or names a part of. */
  protected def lender(t: Tree, env: Env): Option[Binder] = fieldPath(t, env).map(_._1).filter(b => lent(b.tree))

  /** A moving use, inside a closure, of `b` captured from outside it: rejected, as the closure may run more than once.
    */
  private def capturedMove(b: Binder, at: Tree, what: String): Boolean =
    val captured = b.depth < depth
    if captured then duplicated(b, at, s"a closure may run more than once, so it cannot consume $what")
    captured

  /** The moved field paths `paths` of `b`, listed for a message. */
  private def movedNames(b: Binder, paths: Set[List[String]]): String =
    paths.map(p => (b.name :: p).mkString(".")).toList.sorted.mkString("`", "`, `", "`")

  /** `b`'s obligation is used more than once. A concrete owner is E072; a polymorphic one makes the parameters it
    * came from duplicating, so callers cannot pass owned values.
    *
    * ponytail: a polymorphic value with no parameter source (a closure result, a lambda parameter) is not rejected:
    * constrained type parameters such as `N is Numeric` are duplicated by ordinary code. Needs a "carries no
    * obligation" bound on type parameters to close.
    */
  protected def duplicated(b: Binder, at: Tree, msg: String): Unit =
    if concrete(b) then report(DiagCode.E072, at.span, msg) else { val _ = markDup(b.tree) }

  /** Mark `t` and the binders it came from as duplicated; whether one of them is a parameter of this function. */
  protected def markDup(t: Tree): Boolean =
    dup += t
    val fromHere = decl.params.exists(_ eq t) || isMember && (t eq decl)
    val up = origins.getOrElse(t, Set.empty).toList.map(markDup)
    fromHere || up.exists(identity)

  /** Whether `m` selects a field. */
  protected def isField(m: Trees.MethodCall): Boolean =
    unit.resolutionOf(m).collect { case f: Resolution.Field => f }.isDefined

  /** The binder and field path of a selection chain `x.f.g`, if it starts at a tracked binder. */
  protected def fieldPath(t: Tree, env: Env): Option[(Binder, List[String])] = Trees.bare(t) match
    case m: Trees.MethodCall if isField(m) => fieldPath(m.receiver, env).map((b, p) => (b, p :+ m.method))
    case _                                 => varOf(t, env).map(_ -> Nil)

  /** A use of field path `path` of owner `b`: a moving use moves only that part. */
  protected def fieldUse(b: Binder, path: List[String], pos: Pos, at: Tree): Unit =
    val moved = fields.getOrElse(b.tree, Set.empty)
    val name = (b.name :: path).mkString(".")
    if !live.getOrElse(b.tree, true) then use(b, pos, at)
    else if moved.exists(q => q.startsWith(path) || path.startsWith(q)) then
      duplicated(b, at, s"`$name` is used after its ownership moved")
    else if pos != Pos.Borrow && lent(b.tree) then handedOn(b, name, at)
    else if pos != Pos.Borrow && !capturedMove(b, at, s"`$name` of captured owner `${b.name}`") then
      moveLog += b.tree
      val _ = round.moves.put(at, b.tree)
      if pos == Pos.Dup && !concrete(b) then duplicated(b, at, s"`$name` is passed to a parameter that duplicates it")
      if leftovers(b, moved + path).isEmpty then
        /** Every part that needs cleanup has moved: the owner itself is moved. */
        fields = fields - b.tree
        live = live.updated(b.tree, false)
        movedSpan(b.tree) = at.span
      else
        fields = fields.updated(b.tree, moved + path)
        movedSpan(b.tree) = at.span

  /** The parts of `b` that still need cleanup once `paths` moved out of it, as `name.path` and type. A part moved out
    * of a value whose own `release` must run leaves that whole value: its release can no longer run.
    */
  private def leftovers(b: Binder, paths: Set[List[String]]): List[(String, Type)] =
    val isSelf = (b.tree eq decl) && decl.name == "release" && outer.isEmpty
    def go(t: Type, ps: Set[List[String]], top: Boolean, at: String): List[(String, Type)] =
      if ps.contains(Nil) then Nil
      else if ps.isEmpty then if types.cleanup(t) == TypeCleanup.NoCleanup then Nil else List(at -> t)
      else
        t match
          case Type.TypeRef(d, args)
              if symbols(d).kind == fixed.core.SymKind.Data && (top && isSelf || types.releaseRow(d, args).isEmpty) =>
            val by = symbols.argumentsOf(d, args)
            val fs = symbols.variantsOf(d).toList.flatMap(v => symbols.fieldsOf(v.id)).map(f =>
              f.name -> f.info.substituted(by)
            )
            fs.distinctBy(_._1).flatMap((n, ft) => go(ft, ps.collect { case `n` :: r => r }, false, s"$at.$n"))
          case _ => List(at -> t)
    go(b.tpe, paths, top = true, b.name)

  /** End of `b`'s scope (or a join that disagrees): an owner with parts moved out must have nothing left to clean.
    * Returns whether `b` is still live as a whole (and needs its ordinary exit cleanup).
    */
  protected def settle(b: Binder, span: Span): Boolean =
    fields.get(b.tree) match
      case Some(ps) if ps.nonEmpty =>
        fields = fields - b.tree
        live = live.updated(b.tree, false)
        val left = leftovers(b, ps)
        if left.nonEmpty then
          val rest = left.map(_._1).mkString("`", "`, `", "`")
          val msg =
            s"moving ${movedNames(b, ps)} leaves $rest to clean up, which a partial move cannot do; move every owned part, or destructure `${b.name}` with a pattern"
          if left.exists((_, t) => types.concrete(t)) || !markDup(b.tree) then
            report(DiagCode.E072, movedSpan.getOrElse(b.tree, span), msg)
        false
      case _ => live.getOrElse(b.tree, false)

  private val keeping = Keeping(types, typeOf, t => unit.typing.flatMap(_.types.expanded(t)).getOrElse(t))

  /** What the closures read that an owner or a local function of this body keeps, by what binds it. */
  protected val kept: collection.mutable.Map[Tree, Keeping.Reads] = outer.fold(collection.mutable.HashMap.empty)(_.kept)

  private def names(env: Env): Keeping.Names =
    env.collect {
      case (n, Bound.Var(b))        => n -> Keeping.Known(Some(b.tree), kept.getOrElse(b.tree, Map.empty))
      case (n, Bound.Keeper(reads)) => n -> Keeping.Known(None, reads)
      case (n, Bound.LocalFn(f, _)) => n -> Keeping.Known(None, kept.getOrElse(f, Map.empty))
    }.filter((_, k) => k.owner.isDefined || k.reads.nonEmpty)

  protected def keptBy(t: Tree, env: Env): Keeping.Reads = keeping.value(t, names(env))
  protected def keptWithin(t: Tree, env: Env): Keeping.Reads = keeping.within(t, names(env))
  protected def capturedBy(f: Tree, env: Env): Keeping.Reads = keeping.captured(f, names(env))

  /** What the name bound at `b`, no owner, stands for where it is a part of a value that keeps `reads`. */
  protected def plain(b: Tree, reads: Keeping.Reads): Bound =
    val mine = keeping.part(b, reads)
    if mine.isEmpty then Bound.Plain else Bound.Keeper(mine)

  /** `at` uses a value that keeps `reads`: each owner in it, or in a part of it, must not have moved. */
  protected def readable(reads: Keeping.Reads, at: Tree): Unit =
    for
      o <- reads.keys
      b <- binders.get(o)
      if live.get(o).contains(false) || fields.get(o).exists(_.nonEmpty)
      if !concrete(b)
    do stale(b, at)

  /** Evaluate the operands `ts` of one call or built value by `run`. What one of them moves, a closure that another
    * gives may not read: the receiver has both.
    */
  protected def together(ts: List[Tree], env: Env)(run: => Unit): Unit =
    val before = live
    run
    ts.foreach { t =>
      readable(keptBy(t, env).filter((o, _) => before.getOrElse(o, false)), t)
    }

  /** A call given `ts` may perform `row`: an abort in it may take their closures to the clause that catches it. */
  protected def carried(ts: List[Tree], row: List[EffectBound], env: Env): Unit =
    val out = row.filter(carries)
    if out.nonEmpty then
      val reads = ts.foldLeft(Map.empty: Keeping.Reads)((all, t) => all ++ keptBy(t, env))
      out.foreach { e =>
        val entered = current.frames.find(f => f.depth >= current.invocation && f.caught.exists(takes(_, e)))
          .fold(Set.empty)(_.entered)
        reads.keys.foreach(o => if !entered(o) then binders.get(o).foreach(escaped))
      }

  /** Whether clause instance `c` catches `e` with a closure in its payload. */
  private def takes(c: EffectBound, e: EffectBound): Boolean =
    c.sym == e.sym && (c.args.isEmpty || c.args.exists(types.keepsClosure))

  /** Whether an abort of effect `e` has room for a closure. */
  private def carries(e: EffectBound): Boolean =
    symbols.membersOf(e.sym).filter(m => Members.abortive(symbols, e.sym, m.name))
      .exists(m =>
        e.args.exists(types.keepsClosure) ||
          (m.info.function match
            case Type.ArrowType(l, _, _) => types.keepsClosure(l)
            case _                       => false)
      )

  /** `E072` for the use at `at` of a closure that reads owner `b`, which moved. */
  private def stale(b: Binder, at: Tree): Unit =
    duplicated(b, at, s"a closure that reads `${b.name}` is used after the ownership of `${b.name}` moved")

  private def escaped(b: Binder): Unit =
    if !concrete(b) then { val _ = markDup(b.tree) }

  /** The owner that symbol `read` binds, while it is in scope: the one introduced where `read` is. */
  def ownerOf(read: SymbolId): Option[Binder] =
    val d = symbols(read)
    live.keysIterator.flatMap(binders.get).find(b => b.name == d.name && b.tree.span == d.span)
      .orElse(outer.flatMap(_.ownerOf(read)))

  private val reported = collection.mutable.Set.empty[SymbolId]

  /** Rule Q7.6: no type at `at` names an owner that is not in scope there. */
  protected def scoped(t: Type, at: Tree): Unit =
    if unit.typing.exists(_.reads) then
      OwnerReads.in(symbols, t).filter(ownerOf(_).isEmpty).foreach { r =>
        if reported.add(r) then report(DiagCode.E085, at.span, OwnerReads.message(symbols(r).name))
      }

  /** Rule Q7.6: to perform `row` uses each owner that it reads. */
  protected def readBy(row: List[EffectBound], at: Tree): Unit =
    if unit.typing.exists(_.reads) then
      val fx = Type.ArrowType(Type.UnitType, Type.UnitType, fixed.core.EffectRow(row))
      OwnerReads.in(symbols, fx).flatMap(ownerOf).foreach { b =>
        if !live.getOrElse(b.tree, true) || fields.get(b.tree).exists(_.nonEmpty) then
          stale(b, at)
      }

  /** No closure in the value of `scope` may read owner `b`, which ends with it. A generic source can still be
    * instantiated with plain data, just as for repeated moves.
    */
  protected def outlived(scope: Tree, b: Binder): Unit =
    if keeping.closure(scope, b.tree, b.name).isDefined then escaped(b)

  /** The end of scope `scope` at `span` for the binders it introduced: each still live is cleaned there. */
  protected def closeScope(scope: Tree, span: Span, introduced: Iterable[Binder]): Unit =
    introduced.foreach { b =>
      outlived(scope, b)
      if settle(b, span) then exitItem(scope, b, span)
      live = live - b.tree
    }

  /** Call `t`'s result is protected while the borrowed temporaries among `args` are cleaned after it ([[delivered]]). */
  protected def delivers(t: Tree, args: List[Tree]): Unit =
    val dropped = args.flatMap(a => Option(round.discards.get(a)).getOrElse(Nil))
    if dropped.nonEmpty then delivered(typeOf(t), t.span, dropped.exists(d => planAborts(d.plan).nonEmpty))

  /** Evaluate the operands `ts` of one call or built value by `each`, left to right, and then the call itself by `run`.
    * An owned value already evaluated waits for the operands after it: it is live across them as a named owner is,
    * so an abort there cleans it (the backend's `protectedArgs`). The receiver takes it when all are evaluated; one
    * that is only borrowed stays live until the call is over.
    */
  protected def operands(ts: List[Tree])(each: (Tree, Int) => Unit)(run: => Unit): Unit =
    val waiting = ts.zipWithIndex.flatMap { (t, i) =>
      each(t, i)
      val dropped = round.discards.containsKey(Trees.bare(t))
      typeOf(t).filter(tp => types.tracked(tp) && (dropped || round.transfers.containsKey(t))).map { tp =>
        val b = Binder(t, "", tp, depth)
        val _ = bind(b, Map.empty)

        /** Its cleanup is required already, where it is dropped or where the owner that it names moved. */
        if dropped || Option(round.moves.get(Trees.bare(t))).exists(cleaned) then cleaned += t
        b -> dropped
      }
    }
    live = live -- waiting.collect { case (b, false) => b.tree }
    run
    live = live -- waiting.map(_._1.tree)

  /** An owned temporary used where it is only borrowed is dropped right after. */
  protected def temp(t: Tree, pos: Pos): Unit =
    if pos == Pos.Borrow then typeOf(t).filter(types.tracked).foreach(tp => discard(t, t, "", tp))

  /** Exclusive arms from one state: join their final states. An owner moved on some arms but not others is cleaned
    * at the end of the others, and is moved after the join. Arms of type `!` do not reach the join. Parts moved out of
    * an owner on some arms only have no partial cleanup on the other arms.
    */
  protected def alternatives(as: List[(Tree, () => Unit)]): Unit =
    val before = live
    val beforeFields = fields
    val outs = as.map { (branch, run) =>
      live = before
      fields = beforeFields
      run()
      (branch, live, typeOf(branch).contains(Type.NeverType), fields)
    }
    val reachingAll = outs.filterNot(_._3) match
      case Nil => outs
      case rs  => rs
    val split = before.keys.filter(b =>
      reachingAll.map(o => o._4.get(b) -> o._2.get(b)).distinct.size > 1 &&
        reachingAll.exists(_._4.get(b).exists(_.nonEmpty))
    ).toSet
    split.foreach { b =>
      binders.get(b).foreach { x =>
        val at = movedSpan.getOrElse(b, x.tree.span)
        val msg =
          s"part of `${x.name}` moves on some paths only; move the same parts on every path, or destructure `${x.name}` with a pattern"
        if concrete(x) || !markDup(b) then report(DiagCode.E072, at, msg)
      }
    }
    fields = reachingAll.flatMap(_._4).filter((b, ps) => ps.nonEmpty && !split(b)).toMap
    val reaching = reachingAll.map(o => (o._1, o._2.map((b, l) => b -> (l && !split(b))), o._3))
    val joined = before.keys.map { b =>
      val states = reaching.map(_._2.getOrElse(b, false))
      if states.distinct.size > 1 then
        partial += b
        reaching.filter(_._2.getOrElse(b, false)).foreach { (branch, _, _) =>
          binders.get(b).foreach(x => branchItem(branch, x))
        }
      b -> states.forall(identity)
    }.toMap
    live = joined

  protected def branchItem(branch: Tree, b: Binder): Unit =
    cleanupAt(round.branches, branch, b, branch.span, typeOf(branch))
