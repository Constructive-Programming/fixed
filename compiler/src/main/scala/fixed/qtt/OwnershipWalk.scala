package fixed.qtt

import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, render}
import fixed.diagnostics.DiagCode
import fixed.source.Span
import fixed.typer.{Members, NameUses, OwnerReads, Paras, Resolution, Unfolding}

/** One function body's walk: its expressions and calls, and the contract read off its final state. `captured` holds
  * the outer binders a local function sees.
  */
final private[qtt] class Walk(
    round: Round,
    decl: Trees.FnLike,
    owner: SymbolId,
    inPrelude: Boolean,
    captured: Map[String, Bound],
    outer: Option[Walk],
    startDepth: Int
) extends WalkMoves(round, decl, owner, inPrelude, outer, startDepth):
  import fixed.core.{EffectBound, SymKind, Type}

  /** The summary of a function body: walk, then read each parameter's mode off its final state. A disposing
    * parameter still live at the end is cleaned on exit; a borrowed one never is. A borrowed parameter is the
    * caller's to clean; a duplicating one carries no obligation.
    */
  def fn(): FnSummary =
    val ps = decl.params
    val pts = paramTypes(ps.size, arrow)
    val pbs = ps.zip(pts).map((p, t) => t.filter(types.tracked).map(Binder(p, p.name, _, depth)))
    val env0: Env = ps.zip(pbs).map((p, b) => p.name -> b.fold(Bound.Plain)(Bound.Var(_))).toMap
    pbs.flatten.foreach(b => bind(b, Map.empty))
    val env = captured ++ env0
    decl.body.foreach(body => expr(body, Pos.Escape, env))
    pbs.flatten.foreach(outlived(decl, _))
    pbs.flatten.foreach(settle(_, decl.span))
    val params = parameterSummaries(ps, pbs)
    val checked = checkMultishot(ps, params)
    checkRowVars(ps, checked)
    pbs.zip(checked).foreach { (b, s) =>
      b.filter(x => live(x.tree) && s.mode == ParamMode.Dispose).foreach(x => exitItem(decl, x, decl.span))
    }
    exposures(pbs.zip(checked).collect {
      case (Some(x), s) if s.mode == ParamMode.Borrow || s.mode == ParamMode.Duplicate => x.tree
    }.toSet)
    unnamed(declares) { p =>
      s"`${decl.name}` cleans up values of type `${symbols(p).name}` of `${symbols(symbols(p).owner).name}`, and no bound here names that type; write it in the bound, as in `D is Folding of A`"
    }
    if decl.body.isEmpty then bodyless(checked) else finish(checked)

  private def parameterSummaries(ps: List[Trees.FnParam], pbs: List[Option[Binder]]): List[ParamSummary] =
    ps.zip(pbs).zipWithIndex.map { case ((p, b), i) =>
      val consume = p.binding.isConsume
      val mode = b match
        case None                       => if consume then ParamMode.Dispose else ParamMode.Borrow
        case Some(x) if dup(x.tree)     => ParamMode.Duplicate
        case Some(x) if live(x.tree)    => if consume then ParamMode.Dispose else ParamMode.Borrow
        case Some(x) if partial(x.tree) => ParamMode.Dispose
        case Some(_)                    => ParamMode.Transfer
      ParamSummary(i, p.name, consume, mode)
    }

  /** Reject an owned resource live across a multi-shot operation or call; a borrowed parameter is read-only and stays
    * allowed, while a polymorphic binder becomes duplicating so resource instantiations are rejected at callers.
    * Returns `modes` with parameters marked duplicating above now showing `ParamMode.Duplicate`.
    */
  private def checkMultishot(ps: List[Trees.FnParam], modes: List[ParamSummary]): List[ParamSummary] =
    val trees = multishotLive.keySet ++ multishotEscapes.keySet ++ multishotContinuationEscapes.keySet
    trees.foreach { tree =>
      binders.get(tree).foreach { b =>
        multishotContinuationEscapes.get(tree) match
          case Some(at) =>
            report(
              DiagCode.E085,
              at,
              s"${shown(b)} is captured in an escaping continuation of a multi-shot effect operation"
            )
          case None =>
            val at = multishotLive.getOrElse(tree, multishotEscapes.getOrElse(tree, Span.NoSpan))
            parameterMode(ps, modes, tree) match
              case Some(ParamMode.Borrow) =>
                if multishotEscapes.contains(tree) then
                  report(
                    DiagCode.E085,
                    at,
                    s"${shown(b)} is a borrowed resource captured in an escaping continuation of a multi-shot effect operation"
                  )
              case _ if types.concrete(b.tpe) =>
                report(
                  DiagCode.E072,
                  at,
                  if b.name.isEmpty then s"${shown(b)} cannot remain live across a multi-shot effect operation"
                  else
                    s"`${b.name}` owns a `${symbols.render(b.tpe)}`, which cannot remain live across a multi-shot effect operation"
                )
              case _ if types.tracked(b.tpe) => if !markDup(b.tree) then unowed(b.tpe)
              case _                         => ()
      }
    }
    ps.zip(modes).map { (p, s) => if dup(p) then s.copy(mode = ParamMode.Duplicate) else s }

  private def parameterMode(ps: List[Trees.FnParam], modes: List[ParamSummary], tree: Tree): Option[ParamMode] =
    ps.indexWhere(_ eq tree) match
      case -1  => None
      case idx => modes.lift(idx).map(_.mode)

  /** Add each row variable across which a non-borrowed live binder was seen to the summary. */
  private def checkRowVars(ps: List[Trees.FnParam], modes: List[ParamSummary]): Unit =
    rowVarLive.foreach { (rowVar, trees) =>
      trees.filter(tree => parameterMode(ps, modes, tree) != Some(ParamMode.Borrow)).flatMap(binders.get)
        .foreach(b => nonMultishotRowVars ++= heldTypes(b.tpe).map(rowVar -> _))
    }

  /** A function without a body (an imported stub): its written `consume` flags and row, or the package contract. */
  private def bodyless(params: List[ParamSummary]): FnSummary =
    val pkg = symbols.packageOf.get(owner.toInt)
    val contract = pkg.flatMap(k => analysis.imports.get((k, decl.name)))
    val ps = contract.fold(params) { c =>
      params.map(p => c.modes.find(_._1 == p.name).fold(p)((_, m, a) => p.copy(mode = m, affineOnly = a)))
    }
    val extra = contract.toList.flatMap(_.cleanupTypeParams.flatMap(n => tparams.find(symbols(_).name == n)))
    val cleanup = (writtenCleanup ++ extra).toList
    FnSummary(
      decl.name,
      ps,
      arrow.exists(a => types.tracked(a.rhs)),
      tparams.filter(cleanup.contains),
      Nil,
      contract.toList.flatMap(ImportedContract.projected(symbols, tparams, _)),
      (for k <- pkg; c <- contract yield ImportedContract.suppressed(symbols, k, tparams, c)).getOrElse(Nil),
      contract.map(importedRowVars(_, owner)).getOrElse(Set.empty)
    )

  private def finish(params: List[ParamSummary]): FnSummary =
    val mine = (cleanupParams ++ writtenCleanup).toSet
    outer.foreach(o => cleanupParams.filterNot(tparams.contains).filter(o.declares).foreach(o.needParam))
    FnSummary(
      decl.name,
      params,
      arrow.exists(a => types.tracked(a.rhs)),
      tparams.filter(mine),
      cleanupFx.toList,
      projected.toList,
      hidden.toList,
      nonMultishotRowVars.toSet
    )

  /** `release` of data type `data`: `self` is owned and must be discharged; its own release never runs again, so
    * what it still holds is the body's to discharge.
    */
  def release(data: SymbolId): FnSummary =
    val args = symbols.ownArguments(data)
    val self = Binder(decl, "self", Type.TypeRef(data, args), 0)
    val env = bind(self, Map.empty)
    decl.body.foreach(body => expr(body, Pos.Escape, env))
    val _ = checkMultishot(Nil, Nil)
    if settle(self, decl.span) then
      types.fieldsCleanup(data, args) match
        case TypeCleanup.NoCleanup => ()
        case _                     =>
          report(
            DiagCode.E072,
            decl.span,
            s"`release` of `${symbols(data).name}` leaves owned fields of `self` undischarged; move each to its terminal operation"
          )
    exposures(Set(self.tree))
    finish(Nil)

  /** The body of `member`. A call through a value lends `self` and the arguments, but for those the capability declares
    * `consume`; a static call hands its arguments over (Rule Q7.6). What the body takes and still owns where it ends is
    * cleaned there. What it borrows it may not hand on, since its caller cleans it.
    */
  def member(member: SymbolId): FnSummary =
    val declaredTypes = symbols.membersOf(owner).collect {
      case d if d.kind == SymKind.ValueParam => d.name -> zonk(d.info)
    }.toMap
    val static = symbols(member).kind == SymKind.StaticMethod
    val self = Option.when(!static)(("self", decl: Tree, false)).toList
    val taken = decl.params.zip(analysis.consumes(member).padTo(decl.params.size, false))
    val ps = self ++ taken.map((p, c) => (p.name, p: Tree, static || c))
    val bs = ps.map((name, t, _) => declaredTypes.get(name).filter(types.tracked).map(Binder(t, name, _, depth)))
    val env = ps.zip(bs).foldLeft(Map.empty: Env) { case (acc, ((name, _, _), b)) =>
      b.fold(acc + (name -> Bound.Plain))(bind(_, acc))
    }
    lent ++= ps.collect { case (_, t, false) => t }
    decl.body.foreach(body => expr(body, Pos.Escape, env))
    bs.flatten.foreach(outlived(decl, _))
    bs.flatten.foreach(settle(_, decl.span))
    ps.zip(bs).collect { case ((_, _, true), Some(b)) if live(b.tree) => exitItem(decl, b, decl.span) }
    val modes = ps.zip(bs).zipWithIndex.map { case (((name, _, owned), b), i) =>
      val mode =
        if b.exists(x => dup(x.tree)) then ParamMode.Duplicate
        else if owned then ParamMode.Dispose else ParamMode.Borrow
      ParamSummary(i, name, owned, mode)
    }
    exposures(lent.toSet)

    /** A value of `T` that comes out of a duplicated parameter carries no obligation: a call with one is refused. */
    val plain = modes.zip(bs).collect { case (m, Some(b)) if m.mode == ParamMode.Duplicate => b.tpe }
    def known(p: SymbolId) = tparams.contains(p) || plain.exists(_.contains(Type.TypeRef(p, Nil)))
    unnamed(known) { p =>
      s"`${decl.name}` cleans up a `${symbols(p).name}`, and a capability's member is given `Cleanup` only for the type parameters of its own; return the value, or take it to a `fn`"
    }
    finish(modes)

  /** Whether `p` is a type parameter of this function or of one around it. */
  private def declares(p: SymbolId): Boolean = tparams.contains(p) || outer.exists(_.declares(p))

  /** `E080` for a cleanup of a type parameter that is not `known`: no caller can give its evidence. A call of a function
    * value gives that of the parameters its type owns (`spec/type_system.md` Rule 5.1.4).
    */
  private def unnamed(known: SymbolId => Boolean)(message: SymbolId => String): Unit =
    def owned(p: SymbolId) = symbols(symbols(p).owner).kind == SymKind.Local
    cleanupParams.find(p => types.anyRelease && !known(p) && !owned(p))
      .foreach(p => report(DiagCode.E080, decl.span, message(p)))

  /** A value in a taking position hands its obligation on (the backend protects it until the receiver has it). */
  private def expr(t: Tree, pos: Pos, env: Env): Unit =
    typeOf(t).foreach { tp =>
      elements(tp)
      scoped(tp, t)
    }
    if pos != Pos.Borrow && typeOf(t).exists(types.tracked) then { val _ = round.transfers.put(t, t) }
    unit.typing.flatMap(_.types.expanded(t)).getOrElse(t) match
      case i @ Trees.Ident(n, _) =>
        env.get(n) match
          case Some(Bound.Var(b)) =>
            kept.get(b.tree).foreach(readable(_, i))
            use(b, pos, i)
          case Some(Bound.LocalFn(d, s)) =>
            kept.get(d).foreach(readable(_, i))
            localSummary(d).foreach(fnValue(s, _, i))
          case Some(Bound.Plain)         => ()
          case Some(Bound.Keeper(reads)) => readable(reads, i)
          case Some(Bound.Entry(_))      => ()
          case Some(Bound.Borrowed(b))   => if pos != Pos.Borrow then borrowedUse(b, i)
          case None                      =>
            scope.get(n).filter(s => symbols(s).kind == SymKind.Fn).foreach { s =>
              round.summaryOf(s).orElse(stub(s)).foreach(fnValue(Some(s), _, i))
            }
      case Trees.Ascribed(e, _, _)  => expr(e, pos, env)
      case Trees.Block(stmts, _)    => block(t, stmts, pos, env)
      case Trees.DoExpr(stmts, _)   => block(t, stmts, pos, env)
      case Trees.IfExpr(c, a, b, _) =>
        expr(c, Pos.Borrow, env)
        alternatives(List(a, b).map(branch => (branch, () => expr(branch, pos, env))))
      case m: Trees.MatchExpr                      => matchExpr(m, pos, env)
      case h: Trees.HandleExpr                     => handle(h, pos, env)
      case l: Trees.LambdaExpr                     => lambda(l, pos, env)
      case Trees.Apply(f, args, _)                 => applied(t, f, args, pos, env)
      case Trees.Pipe(l, Trees.Apply(f, as, _), _) => applied(t, f, l :: as, pos, env)
      case Trees.Pipe(l, f, _)                     => applied(t, f, List(l), pos, env)
      case m: Trees.MethodCall                     => methodCall(m, pos, env)
      case s: Trees.StaticCall                     =>
        unit.qualified(s) match
          case Some(m) => methodCall(m, pos, env)
          case None    =>
            together(s.args.getOrElse(Nil), env)(staticCall(s, env))
            temp(t, pos)
      case Trees.TupleExpr(es, _)                 => built(t, es, pos, env)
      case Trees.ListExpr(es, _)                  => built(t, es, pos, env)
      case Trees.StructLit(_, fs, _)              => built(t, fs.map(_._2), pos, env)
      case Trees.Resume(v, _)                     => v.foreach(expr(_, Pos.Move, env))
      case Trees.BinOp(_, l, r, _)                => operator(t, List(l, r), env)
      case Trees.UnaryOp(_, a, _)                 => operator(t, List(a), env)
      case _: Trees.ForallExpr | _: Trees.Implies => ()
      case f: Trees.FnDecl                        => localFn(f, env)
      case other                                  => Trees.children(other).foreach(expr(_, Pos.Borrow, env))

  /** Operator `t` borrows its operands. The checks that it keeps ([[Resolution.Arith]]) abort once they are in. */
  private def operator(t: Tree, ts: List[Tree], env: Env): Unit =
    operands(ts)((a, _) => expr(a, Pos.Borrow, env)) {
      val checks = unit.resolutionOf(t).toList.flatMap {
        case Resolution.Arith(overflow, zero) => List(overflow -> "Overflow", zero -> "DivideByZero")
        case _                                => Nil
      }
      abortPoint(checks.collect { case (true, e) => symbols.prelude.get(e) }, t.span)
    }

  /** A call `t` of `f` with `args`, in position `pos`. */
  private def applied(t: Tree, f: Tree, args: List[Tree], pos: Pos, env: Env): Unit =
    together(f :: args, env)(call(t, f, args, env))
    carried(args, rowEffects(typeOf(Trees.bare(f))), env)
    delivers(t, args)
    temp(t, pos)

  /** A built value `t` with elements `es`; elements of a value built in an escaping position escape too. */
  private def built(t: Tree, es: List[Tree], pos: Pos, env: Env): Unit =
    together(es, env)(operands(es)((e, _) => expr(e, if pos == Pos.Escape then Pos.Escape else Pos.Move, env))(()))
    temp(t, pos)

  /** A block: statements in order, the last in `pos`; the others dropped. Live `let`s are cleaned at its end. */
  private def block(scopeTree: Tree, stmts: List[Tree], pos: Pos, env0: Env): Unit =
    val introduced = mutable.ArrayBuffer.empty[Binder]
    stmts.zipWithIndex.foldLeft(env0) { case (env, (s, i)) =>
      s match
        case Trees.LetExpr(p, init, _) => provenance(p, init, env).getOrElse(let(s, p, init, env, introduced))
        case Trees.DoBind(p, e, _)     =>
          expr(e, Pos.Move, env)
          patternBinders(p, typeOf(p)).foldLeft(env)((inner, b) => inner + (nameOf(b._1) -> Bound.Plain))
        case f: Trees.FnDecl =>
          val sym = unit.resolutionOf(f).collect { case Resolution.NestedFn(id) => id }
          val inner = env + (f.name -> Bound.LocalFn(f, sym))
          kept(f) = capturedBy(f, env)
          localFn(f, inner)
          inner
        case e if i == stmts.size - 1 => expr(e, pos, env); env
        case e                        => dropped(s, e, env); env
    }
    closeScope(scopeTree, scopeTree.span, introduced)

  /** A `let` binding `p` to `init`: its owned binders are introduced, its wildcards drop what they match. */
  private def let(s: Tree, p: Tree, init: Tree, env: Env, introduced: mutable.ArrayBuffer[Binder]): Env =
    val bs = patternBinders(p, typeOf(init).orElse(typeOf(p)))
    val owned = bs.filter(b => types.tracked(b._2))
    val mark = moveLog.size
    val wildcard = Trees.bare(p) match
      case _: Trees.WildcardPat => true
      case _                    => false
    val lending = lender(init, env)
    if lending.nonEmpty then lent ++= bs.map(_._1)
    else if owned.isEmpty && wildcard then
      expr(init, Pos.Move, env)
      typeOf(init).filter(types.tracked).foreach(tp => discard(s, init, "", tp))
    else
      expr(init, if owned.nonEmpty || bs.isEmpty then Pos.Move else Pos.Borrow, env)
      wildcards(p, typeOf(init), s)
    val from = moveLog.drop(mark).toSet ++ lending.map(_.tree)
    val reads = keptBy(init, env)
    bs.foldLeft(env) { case (inner, (b, tp)) =>
      if types.tracked(tp) then
        val x = Binder(b, nameOf(b), tp, depth)
        origins(b) = from
        introduced += x
        kept(b) = reads
        bind(x, inner)
      else inner + (nameOf(b) -> plain(b, reads))
    }

  /** A non-final statement `e` of a block: its owned value is dropped. */
  private def dropped(s: Tree, e: Tree, env: Env): Unit =
    expr(e, Pos.Move, env)
    typeOf(e).filter(types.tracked).foreach { tp =>
      val (binder, name) = varOf(e, env).fold((e, ""))(b => (b.tree, b.name))
      discard(s, binder, name, tp)
    }

  /** A match case's guard and body, in an environment with its pattern bound. */
  private def caseBody(c: Trees.MatchCase, pos: Pos, inner: Env): Unit =
    c.guard.foreach(expr(_, Pos.Borrow, inner))
    expr(c.body, pos, inner)

  /** A match on a snapshot or on a borrowed payload binds entries or borrows; it moves nothing. */
  private def matchExpr(m: Trees.MatchExpr, pos: Pos, env: Env): Unit =
    if entrySource(m.scrutinee, env).isDefined || borrowSource(m.scrutinee, env) then
      alternatives(m.cases.map { c =>
        (c.body, () => caseBody(c, pos, provenance(c.pattern, m.scrutinee, env).getOrElse(env)))
      })
    else lender(m.scrutinee, env).fold(ownedMatch(m, pos, env))(lentMatch(m, _, pos, env))

  /** A match on a borrowed owner `from` borrows the parts it names. */
  private def lentMatch(m: Trees.MatchExpr, from: Binder, pos: Pos, env: Env): Unit =
    alternatives(m.cases.map { c =>
      (
        c.body,
        () => {
          val (inner, parts) =
            bindAll(patternBinders(c.pattern, typeOf(m.scrutinee)), env, Some(Set(from.tree)), keptBy(m.scrutinee, env))
          lent ++= parts.map(_.tree)
          caseBody(c, pos, inner)
          closeScope(c, c.span, parts)
        }
      )
    })

  private def ownedMatch(m: Trees.MatchExpr, pos: Pos, env: Env): Unit =
    val st = typeOf(m.scrutinee)
    val bindsOwned = m.cases.map(c => patternBinders(c.pattern, st).exists(b => types.tracked(b._2)))
    val scrutBinder = varOf(m.scrutinee, env)
    val tempOwned = scrutBinder.isEmpty && st.exists(types.tracked)
    val mark = moveLog.size
    if scrutBinder.isEmpty then expr(m.scrutinee, if bindsOwned.exists(identity) then Pos.Move else Pos.Borrow, env)
    val from = moveLog.drop(mark).toSet ++ scrutBinder.map(_.tree)
    val reads = keptBy(m.scrutinee, env)
    alternatives(m.cases.zip(bindsOwned).map { (c, owned) =>
      (
        c.body,
        () => {
          if owned then
            scrutBinder.foreach(b => use(b, Pos.Move, m.scrutinee))
            wildcards(c.pattern, st, c)
          else if tempOwned && bindsOwned.exists(identity) then
            st.foreach(tp => branchItem(c.body, Binder(m.scrutinee, "", tp, depth)))
          val (inner, introduced) = bindAll(patternBinders(c.pattern, st), env, Some(from), reads)
          caseBody(c, pos, inner)
          closeScope(c, c.span, introduced)
        }
      )
    })

  /** Bind `bindings` in order over `env`: owned ones as tracked binders (whose obligations came from `from`, when
    * given), the others as plain values. They are parts of a value that keeps `reads`.
    */
  private def bindAll(
      bindings: List[(Trees.BinderPat, Type)],
      env: Env,
      from: Option[Set[Tree]],
      reads: Keeping.Reads
  ): (Env, List[Binder]) =
    val (inner, introduced) = bindings.foldLeft((env, List.empty[Binder])) { case ((acc, bs), (b, tp)) =>
      if types.tracked(tp) then
        val x = Binder(b, b.name, tp, depth)
        val next = bind(x, acc)
        from.foreach(origins(b) = _)
        kept(b) = reads
        (next, x :: bs)
      else (acc + (b.name -> plain(b, reads)), bs)
    }
    (inner, introduced.reverse)

  /** An explicit return pattern takes the subject even when the surrounding expression borrows the result. A failure
    * the clauses do not catch leaves the handle with whatever was suppressed on it: those payloads are the enclosing
    * scope's to account for, as the clause's own are when it catches (a partial, typed handler).
    */
  private def handle(h: Trees.HandleExpr, pos: Pos, env: Env): Unit =
    val effects = h.operationClauses.flatMap(clauseEffect).toSet
    val raised = mutable.LinkedHashMap.empty[EffectBound, Type]
    val raising = mutable.LinkedHashSet.empty[EffectBound]
    val entered = live.collect { case (b, true) => b }.toSet
    val escapes = analysis.escapingHandler(h)
    val caught = h.operationClauses.flatMap(c => unit.typing.flatMap(_.types.clauseOf(c))).collect {
      case i if Members.abortive(symbols, i.effect, i.op) => EffectBound(i.effect, i.args.map(zonk))
    }.toSet
    h.operationClauses.foreach(c =>
      unit.typing.flatMap(_.types.clauseOf(c)).foreach(i => i.args.foreach(a => scoped(zonk(a), c)))
    )
    val frame = HandleFrame(effects, entered, escapes, caught = caught, depth = depth)
    val handed = keptWithin(h.subject, env)
    within(s =>
      s.copy(
        handled = s.handled ++ effects,
        frames = frame :: s.frames,
        collectors = raised :: s.collectors,
        raising = raising :: s.raising,
        escapingContinuation = s.escapingContinuation || escapes
      )
    )(expr(h.subject, if h.returnClause.isDefined then Pos.Move else pos, env))
    frame.across.foreach { (b, at) =>
      val moved = !live.getOrElse(b, false) || fields.get(b).exists(_.nonEmpty)
      if moved then
        val _ = multishotLive.getOrElseUpdate(b, at)
      else if frame.escaping then
        val _ = multishotContinuationEscapes.getOrElseUpdate(b, at)
    }
    val escaping = raising.filterNot(caught)
    current.raising.head ++= escaping
    if escaping.nonEmpty then raised.foreach((e, t) => note(e, t))
    val resultPos = if pos == Pos.Escape then Pos.Escape else Pos.Move
    h.operationClauses.foreach { c =>
      val abortiveOp = clauseEffect(c).exists(e => Members.abortive(symbols, e, c.op))
      clause(c, c.params, c.body, env, handed, raised, abortiveOp, abortiveOp, resultPos)
    }
    h.returnClause.foreach { r =>
      clause(r, List(r.param), r.body, env, keptBy(h.subject, env), raised, owning = true, receiving = false, resultPos)
      temp(h, pos)
    }

  /** A clause of a handle. A caught payload and a successful subject result both transfer to the receiving clause;
    * resumable operation parameters retain their existing borrowing rules. The payloads suppressed on the caught
    * failure (`raised`) are a receiving clause's to release where it ends, after its body and before its own binders
    * (Rule Q7.6.b), whether or not it reads them: their release effects are declared around the clause, and they are
    * exposures of the owners live there, as any cleanup that may abort. Their tags and cleanups depend on the
    * instantiation: every build mode builds a version per instance.
    */
  private def clause(
      c: Tree,
      params: List[Tree],
      body: Tree,
      env: Env,
      handed: Keeping.Reads,
      raised: mutable.LinkedHashMap[EffectBound, Type],
      owning: Boolean,
      receiving: Boolean,
      resultPos: Pos
  ): Unit =
    nested {
      val bindings = params.flatMap(patternBinders(_, None))
      val outerEnv = env -- bindings.map(_._1.name) ++ bindings.map(_._1).map(b => b.name -> plain(b, handed)).collect {
        case (n, k: Bound.Keeper) => n -> k
      }
      if owning then
        params.foreach {
          case w: Trees.WildcardPat => typeOf(w).filter(types.tracked).foreach(tp => discard(w, w, "", tp))
          case p                    => wildcards(p, typeOf(p), c)
        }
      val (inner, introduced) =
        if owning then bindAll(bindings.filter((_, tp) => types.tracked(tp)), outerEnv, None, handed)
        else (outerEnv, Nil)
      within(s => if receiving then s.copy(receiving = Some(depth)) else s)(expr(body, resultPos, inner))
      if receiving && raised.nonEmpty then
        val owed = raised.toList
        val _ = round.suppressedAt.put(c, owed)
        if owed.exists((_, t) => mentionsParam(t)) then round.genericReceivers += owner
        val fails = owed.flatMap { (e, t) =>
          val plan = types.cleanup(t)
          require(
            plan,
            c.span,
            s"a `${symbols.render(t)}` suppressed on the caught failure (`${symbols(e.sym).name} of ${e.args.map(symbols.render).mkString(", ")}`)"
          )
          planAborts(plan)
        }
        abortPoint(fails.distinct, c.span)
        delivered(typeOf(body), c.span, fails.nonEmpty)
      closeScope(c, c.span, introduced)
    }

  /** A closure value may be kept past the clause (a `let` keeps it as a plain value): no capture of a borrow.
    * ponytail: rejects every capture, also of a closure only called in place; a non-escape proof would admit those.
    */
  private def lambda(l: Trees.LambdaExpr, pos: Pos, env: Env): Unit =
    val pts = paramTypes(l.params.size, typeOf(l))
    val row = rowEffects(typeOf(l)).map(_.sym).toSet
    unread(l, env)
    within(s => s.copy(lambdaRow = s.lambdaRow ++ row, depth = s.depth + 1, invocation = s.depth + 1)) {
      val (inner, ps) = bindParams(l.params.zip(pts).map((p, t) => (p, t.filter(types.tracked))), env)
      expr(l.body, Pos.Escape, inner)
      closeScope(l, l.span, ps)
    }
    temp(l, pos)

  /** An owner that closure `l` reads and its type does not tell of: its type was not known where it was read. */
  private def unread(l: Trees.LambdaExpr, env: Env): Unit =
    val told = typeOf(l).fold(Set.empty)(OwnerReads.in(symbols, _)).flatMap(ownerOf).map(_.tree)
    NameUses.free(l).toList.sorted.flatMap(env.get).foreach {
      case Bound.Var(b) if concrete(b) && !told.exists(_ eq b.tree) =>
        report(DiagCode.E085, l.span, s"the type of `${b.name}` is not known where a closure reads it: write it")
      case _ => ()
    }

  /** Bind lambda parameters in order: tracked ones (with a type) as binders, the others as plain values. */
  private def bindParams(params: List[(Trees.LambdaParam, Option[Type])], env: Env): (Env, List[Binder]) =
    val (inner, bs) = params.foldLeft((env, List.empty[Binder])) {
      case ((acc, bs), (p, Some(tp))) =>
        val b = Binder(p, p.name, tp, depth)
        (bind(b, acc), b :: bs)
      case ((acc, bs), (p, None)) => (acc + (p.name -> Bound.Plain), bs)
    }
    (inner, bs.reverse)

  /** A local function may run any number of times: it borrows outer owners. */
  private def localFn(f: Trees.FnDecl, env: Env): Unit =
    val sym = unit.resolutionOf(f).collect { case Resolution.NestedFn(id) => id }
    val s = Walk(round, f, sym.getOrElse(owner), inPrelude, env, Some(this), depth + 1).fn()
    if !localSummary(f).contains(s) then round.changedLocals += f
    val _ = analysis.localSummaries.put(f, s)
    val _ = round.byTree.put(f, s)

  private def localSummary(d: Tree): Option[FnSummary] = Option(analysis.localSummaries.get(d))

  /** The local function that `f` names. */
  private def varFn(f: Tree, env: Env): Option[Tree] = Trees.bare(f) match
    case i: Trees.Ident => env.get(i.name).collect { case Bound.LocalFn(d, _) => d }
    case _              => None

  private def calleeOf(f: Tree, env: Env): Option[(Option[SymbolId], FnSummary)] = Trees.bare(f) match
    case i: Trees.Ident =>
      env.get(i.name) match
        case Some(Bound.LocalFn(d, s)) => localSummary(d).map(s -> _)
        case Some(_)                   => None
        case None => scope.get(i.name).flatMap(s => round.summaryOf(s).orElse(stub(s)).map(Some(s) -> _))
    case _ => None

  /** A function the unit sees without a body: its written contract, or an imported package contract. */
  private def stub(s: SymbolId): Option[FnSummary] =
    if symbols(s).kind != SymKind.Fn then None
    else
      val pkg = symbols.packageOf.get(s.toInt)
      pkg.flatMap(k => analysis.imports.get((k, symbols(s).name)).map(k -> _)).map { (k, c) =>
        val tps = symbols.typeParamsOf(s).toList
        FnSummary(
          symbols(s).name,
          c.modes.zipWithIndex.map { case ((n, m, a), i) => ParamSummary(i, n, m == ParamMode.Dispose, m, a) },
          returnsOwned = false,
          tps.filter(t => c.cleanupTypeParams.contains(symbols(t).name)),
          Nil,
          ImportedContract.projected(symbols, tps, c),
          ImportedContract.suppressed(symbols, k, tps, c),
          importedRowVars(c, s)
        )
      }

  /** A call: a closure or an unknown function takes its arguments. The callee runs once its arguments are in: it may
    * abort by its row or by a cleanup it takes evidence for.
    */
  private def call(t: Tree, f: Tree, args: List[Tree], env: Env): Unit =
    calleeOf(f, env) match
      case None =>
        expr(f, Pos.Borrow, env)
        operands(args)((a, _) => expr(a, Pos.Move, env)) {
          noteUnknown()
          cleaned(typeOf(Trees.bare(f)))
          performed(typeOf(Trees.bare(f)), t)
        }
      case Some((sym, s)) =>
        varFn(f, env).flatMap(kept.get).foreach(readable(_, f))
        val inst = typeOf(Trees.bare(f))
        val by = instantiationAt(sym, f)
        projectingCall(s, by, t)
        noteCallee(s, by)
        val instParams = paramTypes(args.size, inst)
        operands(args)((a, i) => argument(s, s.params.lift(i), instParams.lift(i).flatten, a, env)) {
          checkCalleeRowVars(s, inst, by, t)
          if s.cleanupTypeParams.nonEmpty then
            val ev = s.cleanupTypeParams.map { tp =>
              val it = by.getOrElse(tp, Type.TypeRef(tp, Nil))
              (tp, it, types.cleanup(it))
            }
            val _ = round.calls.put(t, ev)
            ev.foreach((_, it, plan) => require(plan, t.span, s"`${symbols.render(it)}` in a call to `${s.name}`"))
          performed(inst, t, round.calls.getOrDefault(t, Nil).flatMap((_, _, plan) => planAborts(plan)))
        }

  /** A call of a function of type `t` runs at `span`: the owners live there meet what its row may do, and the aborts
    * `more` of the cleanups it takes evidence for.
    */
  private def performed(t: Option[Type], at: Tree, more: List[Option[SymbolId]] = Nil): Unit =
    val span = at.span
    readBy(rowEffects(t), at)
    val ms = multishotEffectsInRow(rowEffects(t))
    if ms.nonEmpty then multishotPoint(ms, span)
    noteRowVarLive(t)
    abortPoint((arrowAborts(t) ++ more).distinct, span)

  /** The cleanups that a closure of type `t` runs by the evidence of its row: that of a type parameter is this
    * function's to be given.
    */
  private def cleaned(t: Option[Type]): Unit =
    t.toList.flatMap(_.row).filter(fixed.typer.Resources.isCleanup(symbols, _)).flatMap(_.args).foreach(x =>
      types.effects(types.cleanup(zonk(x)))._2.foreach(needParam)
    )

  /** Argument `a` of a call of `s` for parameter `p`, instantiated at `instParam`. */
  private def argument(s: FnSummary, p: Option[ParamSummary], instParam: Option[Type], a: Tree, env: Env): Unit =
    val mode = p.fold(ParamMode.Transfer)(_.mode)
    val at = instParam.orElse(typeOf(a))
    val pname = p.fold("")(_.name)
    if mode == ParamMode.Duplicate && at.exists(types.concrete) then
      report(
        DiagCode.E072,
        a.span,
        s"`${s.name}` duplicates (or partly drops) its parameter `$pname`, so it cannot take a value that carries an obligation"
      )
    if p.exists(_.affineOnly) && at.exists(types.mandatory) then
      report(
        DiagCode.E072,
        a.span,
        s"`${s.name}` drops `$pname` without cleanup, so it cannot take a resource that must be released"
      )
    val pos = mode match
      case ParamMode.Borrow    => Pos.Borrow
      case ParamMode.Duplicate => Pos.Dup
      case _                   => Pos.Move
    expr(a, pos, env)

  /** A named function used as a value (`let twice = double`, an argument, a capture): the calls through it are
    * unknown, so its contract is checked at the value's instantiation. A duplicating or affine-only parameter may not
    * be instantiated to a type that may carry an obligation, and the `Cleanup of T` the analysis inferred, which the
    * function's type does not show, may not be needed at all.
    */
  private def fnValue(sym: Option[SymbolId], s: FnSummary, at: Tree): Unit =
    val inst = typeOf(at)
    val by = instantiationAt(sym, at)
    projectingCall(s, by, at)
    noteCallee(s, by)
    s.params.zip(paramTypes(s.params.size, inst)).foreach { (p, t) =>
      t.toList.flatMap(valueMisuses(s.name, p, _)).foreach(report(DiagCode.E072, at.span, _))
    }
    val shown = sym.toList.flatMap(x => rowCleanups(symbols(x).info)).toSet
    s.cleanupTypeParams.filterNot(shown).foreach { tp =>
      val it = by.getOrElse(tp, Type.TypeRef(tp, Nil))
      if types.cleanup(it) != TypeCleanup.NoCleanup then
        report(
          DiagCode.E072,
          at.span,
          s"`${s.name}` cleans up its `${symbols(tp).name}` argument (`${symbols.render(it)}` here) without declaring it, so it cannot be used as a function value; write `with Cleanup of ${symbols(tp).name}` on `${s.name}`"
        )
    }

  /** Why parameter `p` of function `name` cannot be instantiated at `tp` in a function value. A call through a
    * function value hands its arguments over; a borrowing parameter would drop them uncleaned.
    */
  private def valueMisuses(name: String, p: ParamSummary, tp: Type): List[String] =
    List(
      Option.when(p.mode == ParamMode.Duplicate && types.tracked(tp))(
        s"`$name` duplicates its parameter `${p.name}`, so it cannot be used as a function value at `${symbols.render(tp)}`, which may carry an obligation"
      ),
      Option.when(p.mode == ParamMode.Borrow && types.cleanup(tp) != TypeCleanup.NoCleanup)(
        s"`$name` only borrows its parameter `${p.name}`, but a call through a function value hands it over, so a `${symbols.render(tp)}` would never be cleaned up; wrap it in a lambda that takes ownership, such as `(x) -> $name(x)`"
      ),
      Option.when(p.affineOnly && types.mandatory(tp))(
        s"`$name` drops `${p.name}` without cleanup, so it cannot be used as a function value at `${symbols.render(tp)}`"
      )
    ).flatten

  /** The type parameters `T` of the `Cleanup of T` entries a function type's row writes. */
  private def rowCleanups(t: Type): List[SymbolId] = t.function match
    case Type.ArrowType(_, _, row) =>
      row.effects.filter(e => symbols.prelude.get("Cleanup").contains(e.sym)).flatMap(_.args).collect {
        case Type.TypeRef(p, Nil) => p
      }
    case _ => Nil

  private def methodCall(m: Trees.MethodCall, pos: Pos, env: Env): Unit =
    if borrowSource(m, env) then
      if projection(m, env) && pos != Pos.Borrow then borrowedUse("payload()", m)
    else
      genericProjection(m)
      ownedMethodCall(m, pos, env)

  /** A release of `self` inside `release` is rejected. An explicit release on `T is Resource of E` with an open `E`
    * runs through `Cleanup of T` (the backend's `openRelease`): its release takes evidence a row variable cannot
    * carry. Moving an owned field moves only that part of its owner; reading a field borrows.
    */
  private def ownedMethodCall(m: Trees.MethodCall, pos: Pos, env: Env): Unit =
    val isRelease = unit.resolutionOf(m).exists {
      case Resolution.CapMember(cap, member) =>
        symbols.prelude.get("Resource").exists(fixed.typer.Resources.reaches(symbols, cap, _)) &&
        symbols(member).name == "release"
      case _ => false
    } || (m.method == "release" && m.args.forall(_.isEmpty) && typeOf(m.receiver).exists(types.concrete))
    val selects = isField(m)
    if isRelease then
      Trees.bare(m.receiver) match
        case Trees.Ident("self", _) if decl.name == "release" && selfBound(env) && outer.isEmpty =>
          report(DiagCode.E072, m.span, "`release` cannot release `self` again; discharge its parts instead")
        case _ => ()
      expr(m.receiver, Pos.Move, env)
      typeOf(m.receiver).collect {
        case Type.TypeRef(tp, Nil) if fixed.typer.Resources.openReleaseBound(symbols, tp) => tp
      }.foreach(cleanupParams += _)
      performed(signature(m), m)
    else if selects then
      val owned = typeOf(m).exists(types.tracked)
      val p = if owned && pos != Pos.Borrow then pos else Pos.Borrow
      fieldPath(m, env) match
        case Some((b, path)) => fieldUse(b, path, p, m)
        case None            => expr(m.receiver, p, env)
    else
      val member = unit.resolutionOf(m).collect { case Resolution.CapMember(_, id) => id }
      val static = member.exists(symbols(_).kind == SymKind.StaticMethod)
      val consumes = member.fold(Nil)(analysis.consumes)
      val shares = member.exists(handsBack(m, _))
      val parts = m.receiver :: m.args.toList.flatten
      together(parts, env)(operands(parts) { (a, i) =>
        val pos = if i == 0 then partsTo(m)
        else if static || consumes.lift(i - 1).contains(true) then Pos.Move
        else Pos.Borrow
        if shares && pos == Pos.Borrow then
          shared(m, a)
          expr(a, Pos.Dup, env)
        else expr(a, pos, env)
      } {
        member.foreach(handsOn(m, _))
        performed(signature(m), m, cleansFor(m, typeOf(m.receiver)))
      })
      carried(parts, rowEffects(signature(m)), env)
      temp(m, pos)

  private def signature(m: Trees.MemberCall): Option[Type] = unit.typing.flatMap(_.types.methodSignature(m))

  /** What may abort in the cleanups that member call `m`, on a receiver of type `of`, may run, which this function has
    * to be able to run: the backend gives a member the evidence `Cleanup of T` for each type parameter `T` of the
    * member's own (`spec/compilation_model.md` CM4.3).
    */
  private def cleansFor(m: Trees.MemberCall, of: Option[Type]): List[Option[SymbolId]] =
    val unfolded = Unfolding.layered(m.method).toList.flatMap(unfolds(m, _))
    val cleaned = unfolded ++ unit.resolutionOf(m).toList.flatMap {
      case Resolution.DerivedFold(data, form) =>
        typeOf(m).filter(_ => form != Paras.Form.Lazy && aborting(m) && analysis.holding.fold(data)).toList
      case Resolution.CapMember(_, member) =>
        val by = instantiation(member, signature(m))
        cleanedBy(m, member, of).map(p => by.getOrElse(p, Type.TypeRef(p, Nil)))
      case _ => Nil
    }
    cleaned.map(zonk).distinct.flatMap { t =>
      val plan = types.cleanup(t)
      require(plan, m.span, s"`${symbols.render(t)}` in a call to `${m.method}`")
      planAborts(plan)
    }

  /** What the loop of `unfold` `m` holds where its step aborts: what it has built, and the seeds of the children that wait
    * for the one before them. It takes no owner that it might use again or not at all: the seed left at a limit, the
    * value put there, and the seeds inside a field that a `map` rebuilds.
    */
  private def unfolds(m: Trees.MemberCall, how: Unfolding.Layered): List[Type] =
    val data = typeOf(m).collect { case Type.TypeRef(d, _) => d }
    val args = m.args.toList.flatten
    val seed = args.lift(how.step - 1)
    val inside = aborting(m) && data.exists(analysis.holding.nested)
    val end = if how.bounded then args.lift(how.step + 1).filterNot(constant) else None
    val refused = end.map(_ -> "the value at the limit of an `unfoldN`, which it may use several times or never") ++
      seed.filter(_ => how.bounded).map(_ -> "a seed of an `unfoldN`, which drops it at the limit") ++
      seed.filter(_ => inside).map(_ ->
        "a seed of an `unfold` whose step may abort and whose children are inside another type")
    for (a, what) <- refused; t <- typeOf(a) if types.tracked(t) do
      if types.concrete(t) then report(DiagCode.E072, a.span, s"$what, cannot carry an obligation")
      else unowed(t)
    if !aborting(m) then Nil
    else typeOf(m).toList ++ seed.filter(_ => data.exists(analysis.holding.fold)).flatMap(typeOf)

  /** Whether `t` is a constructor without fields, which owns nothing at any type. */
  private def constant(t: Tree): Boolean = Trees.bare(t) match
    case s: Trees.StaticCall   => s.args.forall(_.isEmpty)
    case Trees.ListExpr(es, _) => es.isEmpty
    case _                     => false

  private def aborting(m: Trees.MemberCall): Boolean = arrowAborts(signature(m)).nonEmpty

  /** The type parameters of `member`'s own that call `m` of it may clean a value of: those that the body it runs on a
    * receiver of type `of` does; for one that the compiler makes, or a loop of the prelude, where its function aborts
    * while it holds a result ([[Holding]]); and all for a body that the call does not show. A result `is C` has one of
    * the types that satisfy `C`.
    */
  private def cleanedBy(m: Trees.MemberCall, member: SymbolId, of: Option[Type]): List[SymbolId] =
    val own = symbols.typeParamsOf(member).toList
    def all = own.filterNot(rowVarsOf(member))
    def at(t: Type): List[SymbolId] =
      val body =
        for
          body <- bodyOf(member, Some(t))
          summary <- round.ofBody(body)
        yield symbols.typeParamsOf(analysis.memberOf(body)).zip(own).collect {
          case (p, q) if summary.cleanupTypeParams.contains(p) => q
        }.toList
      val data = Some(t).collect {
        case Type.TypeRef(d, _) if symbols(d).kind == SymKind.Data && symbols.ownerPackage(d).isEmpty => d
      }
      def made = data.flatMap { d =>
        (symbols.preludeName(symbols(member).owner), symbols(member).name) match
          case ("Functor", "map")                         => Some(analysis.holding.map(d))
          case ("Folding", "fold" | "foldRight" | "find") => Some(false)
          case (cap, "fold") if cap.nonEmpty              => Some(analysis.holding.fold(d))
          case _                                          => None
      }
      body.getOrElse(made.fold(all)(holds => if holds && aborting(m) then all else Nil))
    of.toList.flatMap(analysis.standing) match
      case Nil => all
      case ts  => ts.flatMap(at).distinct

  /** How call `m` uses its receiver. A member only borrows it, and so does each body of the program's ([[handsOn]]), but
    * for one that takes a function of the receiver's owned parts: a call of a function hands its arguments over. A
    * `fold` and a `map` hand over each part once, so the receiver moves; a derived `map` also keeps the other parts in
    * its result. Where the function can abort, the parts it did not get to would be lost. Any other such member may also
    * keep the parts, as `filter` does.
    */
  private def partsTo(m: Trees.MethodCall): Pos =
    val fs = m.args.toList.flatten.flatMap(typeOf(_)).map(_.function).collect { case f: Type.ArrowType => f }
    val member = unit.resolutionOf(m).collect { case Resolution.CapMember(_, member) => member }
    val maps = member.exists(f => symbols.preludeName(symbols(f).owner) == "Functor" && symbols(f).name == "map")
    val taken = maps || fs.exists(f => Members.params(f.lhs).exists(types.tracked))
    if !typeOf(m.receiver).exists(types.tracked) || !taken || member.flatMap(bodyOf(_, typeOf(m.receiver))).isDefined
    then Pos.Borrow
    else
      val once = unit.resolutionOf(m).exists {
        case Resolution.DerivedFold(_, form)   => form == Paras.Form.Fold
        case Resolution.CapMember(cap, member) =>
          symbols.preludeName(cap).nonEmpty && Set("fold", "foldRight", "foldMap", "map")(symbols(member).name)
        case _ => false
      }
      val why =
        if !once then Some("keeps or drops the parts that it also hands to a function")
        else
          Option.when(fs.exists(f => arrowAborts(Some(f)).nonEmpty))(
            "loses the parts it has not handed over when the function aborts"
          )
      why.filter(_ => typeOf(m.receiver).exists(types.concrete)).foreach { w =>
        report(
          DiagCode.E072,
          m.span,
          s"`${m.method}` $w, so its receiver cannot hold a value that carries an obligation; use a `match`"
        )
      }
      if why.isEmpty then Pos.Move else Pos.Dup

  /** Whether the result of call `m` of `member`, of the prelude or made by the compiler, may hold a part of what the call
    * borrows, as `tail` and `orElse` do. A body of the program's shows whether it does ([[handsOn]]).
    */
  private def handsBack(m: Trees.MethodCall, member: SymbolId): Boolean =
    def holds(t: Type): Boolean = types.tracked(t) || t.children.exists(holds)
    val known =
      typeOf(m.receiver).exists { case Type.TypeRef(p, _) => symbols(p).kind != SymKind.TypeParam; case _ => true }
    known && bodyOf(member, typeOf(m.receiver)).isEmpty && typeOf(m).exists(holds)

  private def shared(m: Trees.MethodCall, a: Tree): Unit =
    if typeOf(a).exists(types.concrete) then
      report(
        DiagCode.E072,
        a.span,
        s"`${m.method}` may hand on a part of this value, which it only borrows, so it cannot take one that carries an obligation; use a `match`"
      )

  /** The program's body that `member` runs on a value of type `of`: not the prelude's, whose span names its file. */
  private def bodyOf(member: SymbolId, of: Option[Type]): Option[SymbolId] =
    for
      s <- unit.typing
      t <- of
      body <- s.bodies.of(s, t, member) if s.symbols(body).span.file.isEmpty
    yield body

  /** A member whose body hands on a part of what it borrows, of a type that stands for an owner at call `m`. */
  private def handsOn(m: Trees.MethodCall, member: SymbolId): Unit =
    for
      body <- bodyOf(member, typeOf(m.receiver))
      summary <- round.ofBody(body)
      (p, a) <- summary.params.zip(m.receiver :: m.args.toList.flatten)
      if p.mode == ParamMode.Duplicate && typeOf(a).exists(types.concrete)
    do
      report(
        DiagCode.E072,
        a.span,
        s"`${m.method}` hands on a part of `${p.name}`, which it only borrows, so it cannot take a value that carries an obligation"
      )

  private def selfBound(env: Env): Boolean = env.get("self").exists {
    case _: Bound.Var => true
    case _            => false
  }

  /** An abortive operation hands its payload to the runtime and on to the catching clause (`fx_abort`): a transfer.
    * Constructors store their arguments; other static members are abstract and take them.
    */
  private def staticCall(s: Trees.StaticCall, env: Env): Unit =
    val args = s.args.getOrElse(Nil)
    val effect = operationEffect(s)
    val isEffect = effect.exists(q => symbols(q).kind == SymKind.Effect)
    if isEffect then
      val effectName = effect.map(symbols(_).name).getOrElse(s.qualifier)
      val consumes = analysis.consumeFlags.getOrElse((effectName, s.method), Nil)
      val abortive = effect.filter(q => Members.abortive(symbols, q, s.method))
      operands(args)((a, i) =>
        expr(a, if abortive.isDefined || consumes.lift(i).contains(true) then Pos.Move else Pos.Borrow, env)
      ) {
        abortive.foreach { q =>
          abortPoint(List(Some(q)), s.span)
          carried(args, List(EffectBound(q, args.flatMap(typeOf))), env)
        }
        if abortive.isEmpty && effect.exists(q => analysis.isMultishotOp(q, s.method)) then
          multishotPoint(effect.toSet, s.span)
      }
    else
      val of = scope.get(s.qualifier).flatMap(symbols.dataType)
      operands(args)((a, _) => expr(a, Pos.Move, env))(performed(signature(s), s, cleansFor(s, of)))
      carried(args, rowEffects(signature(s)), env)
