package fixed.backend

import fixed.ast.{Tree, Trees}
import fixed.core.Type
import fixed.typer.Resolution
import fixed.util.Span

/** Where the cleanups [[Cleanups]] builds run: at the end of a function, a block, a case or a clause, after a dropped
  * value or a borrowed temporary, and, while an owner is live and not yet moved, on every abort that passes it
  * (`docs/plans/resource-ownership.md`, item 52). An abort cleans the live owners together, each once, last acquired
  * first, and goes on.
  */
private[backend] trait CleanupPlacement:
  this: Lower =>

  /** The variable of each abortive clause that owns suppressed payloads ([[obligationPlans]]). */
  private[backend] val clauseObligations = java.util.IdentityHashMap[Tree, Atom.Var]()

  /** The call boundaries [[protectedArgs]] placed, by identity: each goes around its call once. */
  private val placedCalls =
    java.util.Collections.newSetFromMap(java.util.IdentityHashMap[Cleanups.AtCall, java.lang.Boolean]())

  /** Whether `name` occurs as an identifier in any of `trees`. */
  private def names(name: String, trees: List[Tree]): Boolean =
    trees.exists(t =>
      Trees.subtrees(t).exists {
        case Trees.Ident(`name`, _) => true
        case _                      => false
      }
    )

  /** Whether method call `m` selects a field. */
  private def selectsField(m: Trees.MethodCall): Boolean =
    unit.resolutionOf(m).exists {
      case _: Resolution.Field => true
      case _                   => false
    }

  /** The owning parameters of `fn` still owned when its body ends: the analysis's, else those declared `consume` that
    * the body never names.
    */
  private[backend] def exitCleanupParams(fn: Trees.FnLike): Set[String] =
    if releaseMember.isEmpty then Set.empty
    else
      ownershipTable match
        case Some(t) => t.exitCleanups(fn).map(_.name).toSet
        case None    =>
          fn.params.collect {
            case p if p.binding.isConsume && !names(p.binding.name, fn.body.toList) => p.binding.name
          }.toSet

  /** The binders of `scope` (a lambda or a case) the analysis cleans when it ends, and the outer ones it cleans at the
    * end of branch `branch`, with their variables in `sc` and their types, in acquisition order.
    */
  private def planned(scope: Option[Tree], branch: Option[Tree], sc: Scope): List[Cleanups.Pending] =
    ownershipTable.toList.flatMap(t => scope.toList.flatMap(t.exitCleanups) ++ branch.toList.flatMap(t.branchCleanups))
      .flatMap(i => sc.env.get(i.name).map(v => Cleanups.Pending(i.binder, Nil, v, typeAt(zonked(i.tpe), sc))))
      .filter(p => cleanable(p.t, sc))

  /** `body` lowered in `sc` as a value of Core type `rt`, returned after the cleanups the analysis plans at the end of
    * `scope` and of branch `branch`. They run also when `body` aborts ([[scoped]]): each once, last acquired first,
    * the pending abort kept, and the abort goes on after them. An owner `body` moves is not in the plan, so its
    * receiver alone cleans it.
    */
  private[backend] def tailCleaned(body: Tree, sc0: Scope, scope: Option[Tree], branch: Option[Tree], rt: CType)
      : Expr =
    /** An abortive clause's suppressed payloads are acquired after its parameter: released first. */
    val owed = scope.flatMap(c => Option(clauseObligations.get(c)))
      .map(v => Cleanups.Pending(body, Nil, v, Type.PrimType("i64")))
    val items = planned(scope, branch, sc0) ++ owed

    /** An owner this branch cleans at its end is protected by that cleanup; the others its scope binds and `body`
      * moves are protected until their move.
      */
    val armed = ownershipTable.toList.flatMap(t => branch.toList.flatMap(t.branchCleanups)).map(_.binder)
    val binders = scope match
      case Some(c: Trees.MatchCase)       => patternBinders(c.pattern)
      case Some(l: Trees.LambdaExpr)      => l.params.map(p => p -> p.name)
      case Some(c: Trees.OperationClause) => c.params.flatMap(patternBinders)
      case Some(r: Trees.ReturnClause)    => patternBinders(r.param)
      case _                              => Nil
    val outer = sc0.pending.filterNot(p => armed.exists(_ eq p.binder))
    val sc = withPending(binders, List(body), sc0.copy(pending = outer))
    val result = Option.when(items.nonEmpty && ownedArgument(body, sc0))(typeOf(body, sc0))
    exitScoped(items, rt, sc, body.span, result)((s, ret) => expr(body, s)(ret))(Expr.Ret(_))

  /** `region` (the rest of a scope, of Core type `rt`) with `owned` (in acquisition order) cleaned when it ends,
    * normally or by an abort, each once, last acquired first ([[scoped]]). Where owners acquired earlier are still
    * pending ([[untilMoved]]), `owned` join them instead, never moved, so that an abort cleans all the live owners
    * together in reverse acquisition order; the normal exit then cleans `owned` after `region`. `result`: the type
    * of the owned value `region` yields, protected until delivered ([[delivering]]).
    */
  private[backend] def exitScoped(
      owned: List[Cleanups.Pending],
      rt: CType,
      sc: Scope,
      at: Span,
      result: Option[Type]
  )(
      region: (Scope, K) => Expr
  )(k: K): Expr =
    if owned.isEmpty then region(sc, k)
    else if sc.pending.isEmpty then scoped(owned.map(p => p.v -> p.t), rt, sc, at, result)(ret => region(sc, ret))(k)
    else joinPending(owned, result, sc, at)(region)(r => rejoin(k(r)))

  /** `region` with `owned` pending among the owners of `sc`, so that one set of boundaries cleans both in reverse
    * acquisition order on an abort; on a normal end, `owned` cleaned and the result protected until delivered
    * ([[delivering]]), then `after`.
    */
  private def joinPending(owned: List[Cleanups.Pending], result: Option[Type], sc: Scope, at: Span)(
      region: (Scope, K) => Expr
  )(after: K): Expr =
    val values = owned.map(p => p.v -> p.t)
    region(
      holding(sc, owned),
      r => delivering(r, result, sc, at, caught = false)(cleanupGuarded(values, sc, at))(after(r))
    )

  /** The binders of pattern `pat`, with their names. */
  private[backend] def patternBinders(pat: Tree): List[(Tree, String)] =
    Trees.subtrees(pat).collect { case b @ Trees.BinderPat(n, _) => (b: Tree) -> n }

  /** `sc` with the owners `binders` introduce that `body` moves pending ([[untilMoved]]): an abort before the move
    * cleans them. An owner cleaned where its scope ends is not moved, so it is never pending.
    */
  private[backend] def withPending(binders: List[(Tree, String)], body: List[Tree], sc: Scope): Scope =
    if releaseMember.isEmpty || binders.isEmpty then sc
    else
      ownershipTable.fold(sc) { t =>
        lazy val all = body.flatMap(Trees.subtrees)
        val more = binders.flatMap { (b, name) =>
          val sites = all.filter(s => t.movedAt(s).exists(_ eq b))
          for
            site <- sites.headOption
            v <- sc.env.get(name)
            tp = typeOf(rootOf(site), sc)
            if cleanable(tp, sc)
          yield Cleanups.Pending(b, sites, v, tp)
        }
        holding(sc, more)
      }

  /** Lower `t` (by `lower`) with the pending owners of `sc` protected until their move point: an owner `t` moves stays
    * pending inside `t`; one moved before `t` (to its left) is its receiver's; any other is live across `t`, so `t`
    * runs under a `Catch` boundary whose abort cleans it, once, last acquired first, before the abort goes on. After
    * its move the receiver alone cleans it, also when the receiver aborts. An owner whose fields move one by one stays
    * live with the parts not yet moved ([[remaining]]).
    */
  private[backend] def untilMoved(t: Tree, sc0: Scope)(lower: (Scope, K) => Expr)(k: K): Expr =
    /** A call boundary belongs to the tree it was made for, never to its parts. */
    val sc = if sc0.atCall.isEmpty then sc0 else sc0.copy(atCall = None)
    if sc.pending.isEmpty then lower(sc, k)
    else
      val inside = java.util.Collections.newSetFromMap(java.util.IdentityHashMap[Tree, java.lang.Boolean]())
      Trees.subtrees(t).foreach(inside.add)
      val (moving, others) = sc.pending.partition(_.sites.exists(inside.contains))
      val live = others.filter(remaining(_, t.span.start).nonEmpty)
      val (quiet, structural, call) = Trees.bare(t) match
        case _: Trees.Ident | _: Trees.IntLit | _: Trees.FloatLit | _: Trees.BoolLit | _: Trees.CharLit |
            _: Trees.StringLit | _: Trees.UnitLit | _: Trees.LambdaExpr => (true, false, false)
        case _: Trees.Block | _: Trees.IfExpr | _: Trees.MatchExpr => (false, true, false)
        case m: Trees.MethodCall if selectsField(m)                => (false, false, false)
        case _: Trees.Apply | _: Trees.Pipe | _: Trees.StaticCall | _: Trees.MethodCall | _: Trees.BinOp =>
          (false, false, true)
        case _ => (false, false, false)

      /** Inner boundaries clean first. To keep reverse acquisition order, an owner live across `t` but acquired after
        * one `t` moves goes down with it, into the parts of `t`. A block, `if` or `match` aborts nowhere but in its
        * parts. A call or operator also aborts after its operands, in the callee: there the moved owner is the
        * callee's, so the later owners get a boundary of their own around the call alone ([[Cleanups.AtCall]], taken
        * by [[protectedArgs]]), after the operands' boundaries, which clean them first.
        */
      val first = moving.map(_.binder.span.start).minOption
      val (here, down) =
        if structural || call then live.partition(p => first.forall(p.binder.span.start < _)) else (live, Nil)
      val rt = ctype(typeOf(t, sc), t.span)
      val atCall = Option.when(call && down.nonEmpty)(Cleanups.AtCall(down, rt, t.span))
      val inner = sc.copy(pending = (moving ++ down).sortBy(_.binder.span.start), atCall = atCall)
      if (here.isEmpty || quiet) && atCall.isEmpty then lower(inner, k)
      else
        caught(rt)(ret => lower(inner, ret))(r =>
          cleanedOnAbort(parts(here, t.span.start, t.span), sc, t.span)(k(r))
        )

  /** The root identifier of a move site: `p` of `p.h.g`, or the identifier itself. */
  private def rootOf(site: Tree): Tree = Trees.bare(site) match
    case m: Trees.MethodCall => rootOf(m.receiver)
    case other               => other

  /** The field path a move site takes out of its binder: `Nil` for the identifier, `h :: g` for `p.h.g`. */
  private def pathOf(site: Tree): List[String] = Trees.bare(site) match
    case m: Trees.MethodCall => pathOf(m.receiver) :+ m.method
    case _                   => Nil

  /** The parts of pending owner `p` still its own at offset `at`, in field order, as paths and types: all of it, or,
    * once fields moved out of it at earlier sites, the remaining siblings that need cleanup; none once it all moved.
    *
    * Only single-variant data has field selections (Members.field). Multi-variant matches introduce
    * case binders with separate cleanup plans.
    */
  private def remaining(p: Cleanups.Pending, at: Int): List[(List[String], Type)] =
    def go(t: Type, moved: Set[List[String]], path: List[String]): List[(List[String], Type)] =
      if moved.contains(Nil) then Nil
      else if moved.isEmpty then if needsCleanup(t) || obligation(p.v) then List(path -> t) else Nil
      else
        dataOf(t) match
          case Some((d, args)) if symbols.variantsOf(d).size == 1 =>
            val v = symbols.variantsOf(d).next().id
            symbols.fieldsOf(v).toList.zip(fieldTypes(d, args, v)).flatMap { (f, ft) =>
              val n = f.name
              go(ft, moved.collect { case `n` :: rest => rest }, path :+ n)
            }
          case _ => Nil
    go(p.t, p.sites.filter(_.span.end <= at).map(pathOf).toSet, Nil)

  /** `a`'s part at field `path` (`a`, of type `t`, single-variant data down the path, by [[remaining]]). */
  private def load(a: Atom, t: Type, path: List[String], at: Span)(k: Atom => Expr): Expr =
    (path, dataOf(t)) match
      case (f :: rest, Some((d, args))) =>
        val v = symbols.variantsOf(d).next().id
        val fts = fieldTypes(d, args, v)
        val i = symbols.fieldsOf(v).indexWhere(_.name == f)
        val slots = Layout.fieldsOf(ctype(t, at), fts.map(ctype(_, at)), 0, flat)
        val x = typed(fresh(f, ctype(fts(i), at)), fts(i), at)
        Expr.Let(x, Layout.read(a, slots(i)), load(x, fts(i), rest, at)(k))
      case _ => k(a)

  /** The parts the pending owners `ps` still own at offset `at` ([[remaining]]), loaded, in acquisition order. */
  private def parts(ps: List[Cleanups.Pending], at: Int, span: Span)(k: List[(Atom, Type)] => Expr): Expr =
    def go(ws: List[(Cleanups.Pending, List[String], Type)], acc: List[(Atom, Type)]): Expr = ws match
      case Nil                  => k(acc.reverse)
      case (p, path, t) :: more => load(p.v, p.t, path, span)(a => go(more, (a -> t) :: acc))
    go(ps.flatMap(p => remaining(p, at).map((path, t) => (p, path, t))), Nil)

  /** If the program is aborting, clean the values `held` gives (in acquisition order, [[cleanupGuarded]]); then
    * `rest`, after which the abort test returns. `held` loads them only on the abort path. Its test is not named
    * `aborting.N`: [[Aborts]] numbers its own tests by that name, from its own counter.
    */
  private def cleanedOnAbort(held: (List[(Atom, Type)] => Expr) => Expr, sc: Scope, at: Span)(rest: Expr): Expr =
    val aborting = fresh("unwinding", CType.Bool)
    val cleaned = fresh("cleaned", CType.Unit)
    val onAbort = held(hs => cleanupGuarded(hs, sc, at)(Expr.Ret(Atom.UnitC)))
    Expr.Let(
      aborting,
      Rhs.Call(Aborts.test, Nil, runtime = true),
      Expr.Let(cleaned, Rhs.If(aborting, onAbort, Expr.Ret(Atom.UnitC)), rest)
    )

  /** A case body, with the binders of its pattern still owned at its end, and the outer owners a sibling moves. */
  private[backend] def caseTail(c: Trees.MatchCase, sc: Scope, rt: CType): Expr =
    tailCleaned(c.body, sc, Some(c), Some(c.body), rt)

  /** The owned binders of `pat` (a `let` in `block`) that the block cleans on exit, in acquisition order. */
  private def letOwned(pat: Tree, block: Option[Tree], sc: Scope): List[(String, Type)] =
    ownershipTable match
      case Some(t) =>
        val inPattern = Trees.subtrees(pat)
        block.toList.flatMap(t.exitCleanups).filter(i => inPattern.exists(_ eq i.binder))
          .map(i => i.name -> typeAt(zonked(i.tpe), sc))
      case None => Nil

  /** Lower `body` (a function's, whose result has type `ret` and Core type `rt`) and clean the owning parameters
    * `owned` before returning its value, also when it aborts ([[caught]]). The result is protected until returned
    * ([[delivering]]). Pending parameters interleave with these: one set of boundaries cleans both in reverse order
    * ([[joinPending]]).
    */
  private[backend] def withExitCleanup(owned: List[(Tree, Atom.Var, Type)], sc: Scope, at: Span, rt: CType, ret: Type)(
      lowered: (Scope, K) => Expr
  ): Expr =
    val live = owned.collect { case (b, v, t) if cleanable(t, sc) => Cleanups.Pending(b, Nil, v, t) }
    val result = Some(ret)
    if live.isEmpty then lowered(sc, Expr.Ret(_))
    else if sc.pending.isEmpty then
      caught(rt)(lowered(sc, _))(r =>
        delivering(r, result, sc, at, caught = true)(cleanupGuarded(live.map(p => p.v -> p.t), sc, at))(Expr.Ret(r))
      )
    else joinPending(live, result, sc, at)(lowered)(Expr.Ret(_))

  /** `cleanups` (a scope's exit cleanups, given the code after them), then `rest`, with the scope's result `r`
    * protected until delivered: when the scope ended normally and a cleanup aborted, nobody receives `r`, so it is
    * cleaned here too, after the scope's own cleanups, with the abort kept aside ([[cleanupGuarded]]: a failure of
    * its own is suppressed on the first). `result` is `r`'s type, when the scope yields an owned value (else nothing is
    * done). `caught`: `r` comes from a `Catch` boundary, so an abort already pending there means the region aborted
    * and `r` is the zero placeholder, never cleaned; otherwise this code runs only after a normal end. A result
    * delivered (no abort) is never cleaned here.
    */
  private def delivering(r: Atom, result: Option[Type], sc: Scope, at: Span, caught: Boolean)(
      cleanups: Expr => Expr
  )(rest: Expr): Expr =
    result.filter(cleanable(_, sc)) match
      case None    => cleanups(rest)
      case Some(t) =>
        val undelivered = cleanedOnAbort(_(List(r -> t)), sc, at)
        if !caught then cleanups(undelivered(rest))
        else
          val before = fresh("unwinding", CType.Bool)
          val done = fresh("delivered", CType.Unit)
          Expr.Let(
            before,
            Rhs.Call(Aborts.test, Nil, runtime = true),
            cleanups(Expr.Let(done, Rhs.If(before, Expr.Ret(Atom.UnitC), undelivered(Expr.Ret(Atom.UnitC))), rest))
          )

  /** The rest of a block, `region`, whose value has Core type `rt`, with `owned` cleaned when it ends, normally or by an
    * abort; after an abort the block's continuation `k` does not run (the abort test after [[Cleanups.rejoin]]). The
    * owned value of type `result` that `region` yields is protected until delivered ([[delivering]]).
    */
  private[backend] def scoped(owned: List[(Atom, Type)], rt: CType, sc: Scope, at: Span, result: Option[Type])(
      region: K => Expr
  )(k: K): Expr =
    caught(rt)(region)(r =>
      delivering(r, result, sc, at, caught = true)(cleanupGuarded(owned, sc, at))(rejoin(k(r)))
    )

  /** What a block does with `let pat = init` (later statements `rest`): `Left(true)` cleans the value at once (a
    * dropped value), `Right(owned)` binds and cleans `owned` (name, type) when the block ends, `Left(false)` nothing.
    */
  private[backend] def letCleanup(l: Trees.LetExpr, rest: List[Tree], block: Option[Tree], sc: Scope)
      : Either[Boolean, List[(String, Type)]] =
    lazy val tt = typeOf(l.init, sc)
    if releaseMember.isEmpty then Left(false)
    else
      ownershipTable match
        case Some(t) =>
          if t.discardCleanups(l).nonEmpty && cleanable(tt, sc) then Left(true)
          else
            val owned = letOwned(l.pattern, block, sc).filter((_, tp) => cleanable(tp, sc))
            if owned.isEmpty then Left(false) else Right(owned)
        case None =>
          if !cleanable(tt, sc) then Left(false)
          else
            l.pattern match
              case Trees.WildcardPat(_)                           => Left(true)
              case Trees.BinderPat(name, _) if !names(name, rest) => Right(List(name -> tt))
              case _                                              => Left(false)

  /** Whether `e`, a statement or an argument, yields a value dropped there, to clean once it is evaluated (a statement)
    * or once the call it is an argument of returns.
    */
  private[backend] def discarded(e: Tree, sc: Scope, statement: Boolean): Boolean =
    releaseMember.isDefined &&
      (ownershipTable match
        case Some(t) => t.discardCleanups(e).nonEmpty && cleanable(typeOf(e, sc), sc)
        case None    => statement && cleanable(typeOf(e, sc), sc))

  /** The arguments of a call that are owned temporaries in a borrowing position, with their values: cleaned after it. */
  private[backend] def borrowedTemporaries(args: List[Tree], as: List[Atom], sc: Scope): List[(Atom, Type)] =
    args.zip(as).collect { case (e, a) if discarded(e, sc, statement = false) => a -> typeOf(e, sc) }

  /** `rhs` bound as call `at`'s result, then its borrowed temporary arguments cleaned, then `k`. The callee never
    * owns them, so they are cleaned also when it aborts ([[scoped]]).
    */
  private[backend] def callThenClean(
      rhs: Rhs,
      at: Tree,
      args: List[Tree],
      as: List[Atom],
      sc: Scope,
      row: fixed.core.EffectRow
  )(k: K): Expr =
    val value = rhs match
      case _: Rhs.CallClosure => true
      case _                  => false
    val call = underHandlers(row, sc, at.span, value)(bind(rhs, at, sc))
    val temps = borrowedTemporaries(args, as, sc)
    if temps.isEmpty then call(k)
    else
      val tt = typeOf(at, sc)
      scoped(temps, ctype(tt, at.span), sc, at.span, Some(tt))(call)(k)

  /** `t` lowered by `lower`, then the owned temporaries that it only borrows cleaned, also when it aborts
    * ([[scoped]]): the receiver and the arguments of a member's call, the operands of an operator, the value a `match`
    * reads. Where there is one, those operands are evaluated first, in order, and `lower` finds them done. A name or a
    * function needs no evaluation, and `lower` may have to see it as written.
    */
  private[backend] def withTemporaries(t: Tree, sc: Scope)(lower: (Scope, K) => Expr)(k: K): Expr =
    val operands = if releaseMember.isEmpty then Nil
    else
      t match
        case m: Trees.MethodCall => m.receiver :: m.args.getOrElse(Nil)
        case Trees.BinOp(op, l, r, _) if op != Trees.BinOperator.And && op != Trees.BinOperator.Or => List(l, r)
        case u: Trees.UnaryOp                                                                      => List(u.operand)
        case m: Trees.MatchExpr                                                                    => List(m.scrutinee)
        case _                                                                                     => Nil
    if !operands.exists(discarded(_, sc, statement = false)) then lower(sc, k)
    else
      val ts = operands.filter {
        case _: Trees.Ident | _: Trees.LambdaExpr => false
        case _                                    => true
      }
      protectedArgs(ts, sc) { as =>
        val tt = typeOf(t, sc)
        val inner = sc.copy(done = ts.zip(as) ++ sc.done)
        scoped(borrowedTemporaries(ts, as, sc), ctype(tt, t.span), sc, t.span, Some(tt))(lower(inner, _))(k)
      }

  /** Whether `t`, a call argument or an element just evaluated, yields a value nobody else cleans until its receiver
    * (callee, tuple, list) takes it: one whose obligation the analysis transfers there (a fresh owner, a moved binder
    * or field, a block, `if` or `match` yielding one: [[OwnershipTable.transfers]]) or a temporary it drops after the
    * call. A borrowed owner, field or alias stays its scope's. Without the analysis: by the shape of `t`.
    */
  private[backend] def ownedArgument(t: Tree, sc: Scope): Boolean =
    releaseMember.isDefined && cleanable(typeOf(t, sc), sc) &&
      (ownershipTable match
        case Some(tb) => tb.transfers(t) || tb.transfers(Trees.bare(t)) || discarded(t, sc, statement = false)
        case None     =>
          Trees.bare(t) match
            case _: Trees.Apply | _: Trees.Pipe | _: Trees.StaticCall | _: Trees.TupleExpr | _: Trees.ListExpr |
                _: Trees.StructLit => true
            case m: Trees.MethodCall => !selectsField(m)
            case _                   => false)

  /** One type for several values: a pair of the first and the others, as a tuple has two parts. */
  private def paired(types: List[Type]): Type = types.reduceRight((t, rest) => Type.TupleType(List(t, rest)))

  /** The values `as`, of `types`, as one of type [[paired]]. */
  private def packed(as: List[Atom], types: List[Type], at: Span)(k: K): Expr =
    as match
      case a :: (more @ (_ :: _)) =>
        packed(more, types.tail, at) { rest =>
          val t = paired(types)
          val tup = typed(fresh("args", ctype(t, at)), t, at)
          Expr.Let(tup, Rhs.Con(0, List(a, rest)), k(tup))
        }
      case _ => k(as.head)

  /** The values of `types` that `r` holds ([[packed]]). */
  private def unpacked(r: Atom, types: List[Type], at: Span)(k: List[Atom] => Expr): Expr =
    types match
      case t :: (more @ (_ :: _)) =>
        val parts = List(t, paired(more))
        val List(x, rest) = parts.map(p => typed(fresh("arg", ctype(p, at)), p, at)): @unchecked
        val slots = Layout.fieldsOf(ctype(paired(types), at), parts.map(ctype(_, at)), 0, flat)
        Expr.Let(
          x,
          Layout.read(r, slots.head),
          Expr.Let(rest, Layout.read(r, slots(1)), unpacked(rest, more, at)(as => k(x :: as)))
        )
      case _ => k(List(r))

  /** Evaluate `ts` (call arguments, elements) left to right. Once an owned value ([[ownedArgument]]) is held, and what
    * follows may abort by the analysis ([[OwnershipTable.waits]]), the rest are evaluated as their own function under `Catch`: an abort there cleans the held values, last first, and goes on
    * aborting. The receiver takes them only when all are evaluated, so an abort inside the callee cleans nothing here.
    * Without an owned value before the last, this is plain left-to-right evaluation. The call boundary of the tree
    * these are the operands of ([[untilMoved]]) goes around the call alone, once.
    */
  private[backend] def protectedArgs(ts: List[Tree], sc: Scope)(k0: List[Atom] => Expr): Expr =
    val k = sc.atCall.filterNot(placedCalls.contains) match
      case None    => k0
      case Some(c) =>
        val _ = placedCalls.add(c)
        (as: List[Atom]) =>
          caught(c.rt)(_ => k0(as))(r => cleanedOnAbort(parts(c.late, c.at.start, c.at), sc, c.at)(Expr.Ret(r)))
    def go(ts: List[Tree], held: List[(Atom, Type)])(k: List[Atom] => Expr): Expr =
      ts match
        case Nil                => k(Nil)
        case _ if held.nonEmpty =>
          val at = ts.head.span
          val types = ts.map(typeOf(_, sc))
          caught(ctype(paired(types), at))(ret => go(ts, Nil)(as => packed(as, types, at)(ret))) { r =>
            cleanedOnAbort(_(held), sc, at)(unpacked(r, types, at)(k))
          }
        case t :: more =>
          expr(t, sc)(a =>
            val waits = more.nonEmpty && ownershipTable.forall(_.waits(t)) && ownedArgument(t, sc)
            val keep = if waits then List(a -> typeOf(t, sc)) else Nil
            go(more, keep)(as => k(a :: as))
          )
    go(ts, Nil)(k)

  /** Whether wildcard `pat`, matching a part of type `t`, drops an owned part, by the analysis. */
  private[backend] def dropsPart(pat: Tree, t: Type, sc: Scope): Boolean =
    ownershipTable.exists(_.discardCleanups(pat).nonEmpty) && cleanable(t, sc)

  /** Whether pattern `pat` holds a wildcard that drops an owned part, by the analysis. */
  private[backend] def dropsWithin(pat: Tree): Boolean =
    ownershipTable.exists(t =>
      Trees.subtrees(pat).exists {
        case w: Trees.WildcardPat => t.discardCleanups(w).nonEmpty
        case _                    => false
      }
    )

  /** Of `ps` (owners held while a pattern binds, [[Lower.fields]]), those `sc` can clean. */
  private[backend] def siblings(ps: List[Cleanups.Pending], sc: Scope): List[Cleanups.Pending] =
    ps.filter(p => cleanable(p.t, sc))

  /** The owners pattern `pat` bound in `sc`: its binders, with their values and types. */
  private[backend] def boundOwners(pat: Tree, sc: Scope): List[Cleanups.Pending] =
    patternBinders(pat).flatMap { (b, name) =>
      sc.env.get(name).flatMap(v => types.get(v.name).map(t => Cleanups.Pending(b, Nil, v, t)))
    }

  /** `sc` with the owners `held` pending too, in acquisition order: what a dropped part's cleanup protects. */
  private[backend] def holding(sc: Scope, held: List[Cleanups.Pending]): Scope =
    if held.isEmpty then sc else sc.copy(pending = (sc.pending ++ held).sortBy(_.binder.span.start))

  /** A wildcard that drops an owned part of a destructured value, by the analysis. */
  private[backend] def droppedPart(pat: Tree, a: Atom, t: Type, sc: Scope)(rest: Expr): Expr =
    if dropsPart(pat, t, sc) then droppedValue(a, t, sc, pat.span)(rest) else rest

  /** Clean `a` (of `t`, dropped at `at`: a discarded statement, `let _` or a dropped part), then `rest`. The pending
    * owners still live there are protected across the cleanup: if it aborts, they are cleaned, last acquired first,
    * with that failure kept first ([[cleanupGuarded]]), and the abort goes on.
    */
  private[backend] def droppedValue(a: Atom, t: Type, sc: Scope, at: Span)(rest: Expr): Expr =
    val live = sc.pending.filter(remaining(_, at.end).nonEmpty)
    if live.isEmpty then cleanupValue(a, t, sc, at)(rest)
    else
      caught(CType.Unit)(ret => cleanupValue(a, t, sc, at)(ret(Atom.UnitC)))(_ =>
        cleanedOnAbort(parts(live, at.end, at), sc, at)(rest)
      )
