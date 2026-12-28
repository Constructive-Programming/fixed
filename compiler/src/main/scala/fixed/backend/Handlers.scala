package fixed.backend

import fixed.ast.{Tree, Trees}
import fixed.backend.Atom.Var
import fixed.core.{SymbolId, Type, TypeF, render}
import fixed.qtt.LinearEffects
import fixed.typer.{ClauseInfo, Members}
import fixed.util.DiagCode

/** Effect operations and `handle` (slice §4.6; Rules E3.5, PR9.2): abortive operations record
  * `fx_abort` and unwind to their handler; verified linear operations call their clause closure
  * directly and receive its value, with no continuation; capturing clauses install evidence closures
  * that start a yield, whose continuation frames the driver and resume dispatchers resume.
  */
private[backend] trait Handlers:
  this: Lower =>

  private[backend] def effectId(effect: SymbolId): Atom =
    failureId(BigInt(effectCode(effect)), symbols.render(Type.TypeRef(effect, Nil)))

  /** The name of each failure id this program raises or catches, for `e.effectName()` of a suppressed failure. */
  private val failureNames = scala.collection.mutable.LinkedHashMap.empty[BigInt, String]

  /** The canonical identity ([[InstanceIds.canonical]]) of each failure id this program raises or catches, for the
    * collision checks of [[InstanceIds]]: here, and at link time across packages (`; fx.failure` lines of its IR).
    */
  private[backend] val failureKeys = scala.collection.mutable.LinkedHashMap.empty[BigInt, String]

  private def failureId(id: BigInt, name: String): Atom =
    failureNames.getOrElseUpdate(id, name)
    Atom.IntC(id, CType.Int(64, signed = true))

  /** Record `key` for `id`; a second key for one id is a collision, refused rather than a catch of the wrong instance. */
  private def keyed(id: BigInt, key: String): BigInt =
    failureKeys.get(id) match
      case Some(other) if other != key =>
        problems += problem(
          DiagCode.B005,
          fixed.util.Span.NoSpan,
          s"the effect instances `$other` and `$key` have the same run-time identity ${InstanceIds.show(id)}"
        )
      case _ => failureKeys(id) = key
    id

  /** The effect part of a failure id (`spec/effects.md` Rule E4.2): a prelude effect's symbol, the same in every
    * module the compiler builds, else derived from the effect's package-qualified name ([[InstanceIds]]), so that
    * modules compiled apart agree on it.
    */
  private def effectCode(effect: SymbolId): Long =
    if symbols.preludeName(effect).nonEmpty then effect.toInt.toLong
    else
      val key = InstanceIds.qualified(symbols, unit.packageName)(effect)
      keyed(BigInt(InstanceIds.effectCode(key)), key).toLong

  /** The run-time identity of a failure of `effect` at the `of` arguments `args` (`spec/effects.md` Rule E4.2): the
    * effect part ([[effectCode]]) in the low 32 bits, and in the high 32 bits the instance's tag, derived from the
    * canonical, package-qualified spelling of the effect and its arguments ([[InstanceIds.canonical]]: symbols, not
    * layouts, so two types of one layout get two tags, and two types of one name in two packages do too). So every
    * module compiled apart gives one instance one id, whatever it meets first; a tag that two instances would share
    * is refused here and at link time ([[keyed]]). The tag is 0, "instance not known", for an effect with no `of`
    * argument and for arguments that are not all known here (a type parameter of a version shared by its instances,
    * `--no-specialise`). The runtime's catch reads it (`fx_abort_catch`): an untagged catch takes every instance of
    * its effect, a tagged one its own instance only, and it ends the program (status 104) on an untagged failure of
    * its effect rather than guess the instance.
    */
  private[backend] def instanceId(effect: SymbolId, args: List[Type]): Atom =
    instanceTag(effect, args).fold(effectId(effect)) { tag =>
      failureId((BigInt(tag) << 32) | BigInt(effectCode(effect)), symbols.render(Type.TypeRef(effect, args)))
    }

  /** Whether `t` names no type parameter and no unsolved variable: its own instance, at every call. */
  private def closedType(t: Type): Boolean = !t.any {
    case _: TypeF.TypeVarF                                                           => true
    case TypeF.TypeRefF(sym, _) if symbols(sym).kind == fixed.core.SymKind.TypeParam => true
  }

  private def instanceTag(effect: SymbolId, args: List[Type]): Option[Long] =
    Option.when(args.nonEmpty && args.forall(closedType)) {
      val instance = Type.TypeRef(effect, args)

      /** A program's ids never leave it, so a form with no portable spelling keeps its module-local one there. */
      val key = InstanceIds.canonical(symbols, unit.packageName)(instance).getOrElse {
        if unit.packageName.isDefined then
          problems += problem(
            DiagCode.B005,
            fixed.util.Span.NoSpan,
            s"the effect instance `${symbols.render(instance)}` has no name that packages compiled apart agree on"
          )
        s"local:$instance"
      }
      val tag = InstanceIds.tag(key)
      keyed((BigInt(tag) << 32) | BigInt(effectCode(effect)), key)
      tag
    }

  /** An effect operation: abortive operations abort (`Aborts`); non-abortive operations call the
    * clause closure held in the current scope's evidence for the call site.
    */
  private[backend] def operation(s: Trees.StaticCall, effect: SymbolId, sc: Scope)(k: K): Expr =
    val name = symbols.preludeName(effect)
    val arithKind = Map("Overflow" -> 0, "DivideByZero" -> 1, "OutOfBounds" -> 2).get(name)
    if Members.abortive(symbols, effect, s.method) then
      if name == "Decode" && s.method == "invalidUtf8" then
        all(s.args.getOrElse(Nil), sc) { as =>
          val off = as.headOption.getOrElse(Atom.IntC(0, CType.Int(64, signed = false)))
          val call = Rhs.Call("fx_abort_decode", List(effectId(effect), off), runtime = true)
          Expr.Let(fresh("abort", CType.Unit), call, k(Atom.UnitC))
        }
      else
        arithKind.fold(payloadAbort(s, effect, sc)(k)) { kind =>
          val at =
            List(effectId(effect), Atom.IntC(BigInt(kind), CType.Int(32, signed = true)), Atom.StrC(position(s.span)))
          Expr.Let(fresh("abort", CType.Unit), Rhs.Call("fx_abort_arith", at, runtime = true), k(Atom.UnitC))
        }
    else
      val args = s.args.getOrElse(Nil)
      val ak = LinearEffects.argsKey(symbols, operationArgs(s, effect, sc))
      val key = evidenceKey(effect, ak, s.method)
      sc.evidence.get(key) match
        case Some(ev) =>
          if !unit.quantities.exists(_.operationLinear(effect, ak, s.method)) then markYieldClosure(ev)
          all(args, sc)(as => bind(Rhs.CallClosure(ev, as), s, sc)(k))
        case None =>
          problems += problem(
            DiagCode.B002,
            s.span,
            s"`${s.qualifier}.${s.method}`: no handler is installed for this non-abortive operation"
          )
          k(Atom.UnitC)

  /** Record the effect and its payload. The runtime keeps the payload in a pointer-sized field, so an
    * immediate or a slot travels there as its 64 bits, and the handler clause takes it back at its type
    * ([[handle]]). The payload's value witness goes with it: `ref` for a reference, the slot's own for a
    * value of parameter type, `imm8` for bits that hold no reference; the runtime releases through it a
    * payload no clause takes, such as a suppressed failure's (`docs/plans/resource-ownership.md`).
    */
  private def payloadAbort(s: Trees.StaticCall, effect: SymbolId, sc: Scope)(k: K): Expr =
    val args = s.args.getOrElse(Nil)
    all(args, sc) { as =>
      val (payload, u) = (as.headOption.getOrElse(Atom.StrC("")), fresh("abort", CType.Unit))
      val id = instanceId(effect, operationArgs(s, effect, sc))

      val source = args.headOption.map(typeOf(_, sc))

      /** A payload whose type has a release must reach a clause that runs it, never a free (Rule Q7.6.b). */
      val owned = source.exists(t => closedType(t) && needsCleanup(t))
      def abort(p: Atom, w: Atom) =
        Expr.Let(
          u,
          Rhs.Call(if owned then "fx_abort_owned" else "fx_abort", List(id, p, w), runtime = true),
          k(Atom.UnitC)
        )
      val witness = payload match
        case v: Atom.Var if v.tpe.slot                              => Core.witnessOf(v).get
        case _ if payload.tpe.flat && payload.tpe.words.sizeIs == 1 => witnessAtom(source.get)
        case _ => Atom.StaticWitness(if payload.tpe.boxed || payload.tpe.flat then "ref" else "imm8")
      if payload.tpe.boxed then abort(payload, witness)
      else if flat && payload.tpe.slot then
        val fits = fresh("w.fit", CType.Witness)
        val (there, bits) = (fresh("fitted", CType.Slot(fits.name)), fresh("payload", CType.Boxed))
        Expr.Let(
          fits,
          Rhs.Call(Accessors.fits, List(witness, one), runtime = true),
          Expr.Let(
            there,
            Rhs.Call(Accessors.fit, List(payload, witness, one), runtime = true),
            Expr.Let(bits, Rhs.Move(there), abort(bits, fits))
          )
        )
      else if payload.tpe.immediate || payload.tpe.slot || payload.tpe.flat ||
        payload.tpe == CType.Int(64, signed = false)
      then
        val bits = fresh("payload", CType.Boxed)
        Expr.Let(bits, Rhs.Move(payload), abort(bits, witness))
      else unsupported(s.span, "an abortive operation with a scalar payload", k)
    }

  /** `handle subject: clauses`. The subject runs as its own function under a `Catch` boundary; an
    * abortive clause dispatches on the runtime's abort flag, and each verified linear clause is a
    * closure installed as that operation's evidence for the subject. A capturing clause installs an
    * evidence closure that starts a yield, and the handler's driver catches it.
    */
  final private type AbortiveClauses = List[(Trees.OperationClause, Option[ClauseInfo])]
  final private type LinearClauses = List[(Trees.OperationClause, ClauseInfo)]
  final private type CapturingClauses = List[(Trees.OperationClause, ClauseInfo)]

  private def clauseAborts(c: Trees.OperationClause, effect: SymbolId): Boolean =
    Members.abortive(symbols, effect, c.op)

  private def reportB002(c: Trees.OperationClause, message: String): Unit =
    problems += problem(DiagCode.B002, c.span, message)

  /** Whether the unit is a package compiled apart, whose continuation frames are link-tagged closures. */
  private lazy val packageMode: Boolean = unit.packageName.nonEmpty
  private lazy val useEvidence: Boolean = evidenceNeeded

  /** The closure code of a package-mode continuation chain's empty sentinel: it returns the resumption argument,
    * converted to its caller's result witness. */
  private val doneCode = "fx.handler.done"

  private def ensureDone(): Unit =
    if packageMode && !fns.contains(doneCode) then
      val env: Atom.Var = Atom.Var("fx.done.env", CType.Boxed)
      val wArg: Atom.Var = Atom.Var("fx.done.w.arg", CType.Witness)
      val arg: Atom.Var = Atom.Var("fx.done.arg", CType.Slot(wArg.name))
      val wRet: Atom.Var = Atom.Var("fx.done.w.ret", CType.Witness)
      val out: Atom.Var = Atom.Var("fx.done.out", CType.Slot(wRet.name))
      fns(doneCode) = Fn(
        doneCode,
        List(env, wArg, arg, wRet),
        out.ctype,
        Expr.Let(out, Rhs.Call("fx_slot_fit", List(arg, wArg, wRet), runtime = true), Expr.Ret(out))
      )

  private[backend] def handle(h: Trees.HandleExpr, sc: Scope)(k: K): Expr =
    val arithmetic = Set("Overflow", "DivideByZero")
    arithHandled ++= h.operationClauses.flatMap(c => globals.get(c.effect).map(symbols.preludeName)).filter(arithmetic)
    val clauses = h.operationClauses.map { c =>
      val (info, effect) = clauseEffect(c)
      (c, info, effect)
    }
    val abortiveClauses: AbortiveClauses =
      clauses.collect { case (c, info, effect) if clauseAborts(c, effect) => (c, info) }
    val nonAbortive = clauses.filterNot((c, _, effect) => clauseAborts(c, effect))
    val linearClauses: LinearClauses = nonAbortive.collect {
      case (c, Some(info), _) if verifiedLinearClause(c) => (c, info)
    }
    val capturingClauses: CapturingClauses = nonAbortive.collect {
      case (c, Some(info), _) if !verifiedLinearClause(c) => (c, info)
    }
    nonAbortive.foreach { case (c, infoOpt, _) =>
      if infoOpt.isEmpty then
        reportB002(c, s"`${c.effect}.${c.op}`: a handler clause with no typer information is not supported")
    }
    if capturingClauses.nonEmpty then handleCapturing(h, sc, abortiveClauses, linearClauses, capturingClauses)(k)
    else handleDirect(h, sc, linearClauses, abortiveClauses)(k)

  /** `handle` with no capturing clause: abortive dispatch and directly-called verified linear clauses. */
  private def handleDirect(
      h: Trees.HandleExpr,
      sc: Scope,
      linearClauses: LinearClauses,
      abortiveClauses: AbortiveClauses
  )(k: K): Expr =
    val subjectType = typeOf(h.subject, sc)
    val depth = fresh("caught", CType.Int(64, signed = true))
    def finish(evMap: Map[String, Var]): Expr =
      val (code, captures) = subjectWith(h, sc, evMap, ctype(subjectType, h.span))
      val v = subjectVar(h, subjectType)
      val resultType = ctype(typeOf(h, sc), h.span)
      val returned = returnedClause(h, v, subjectType, sc, resultType)
      val normal =
        guarded(
          "fx_aborting",
          Expr.Ret(Atom.UnitC),
          returned,
          resultType
        )
      val dispatch = abortiveClauses.foldRight(normal) { case ((c, info), otherwise) =>
        abortClause(c, info, depth, sc, resultType).fold(otherwise)((caught, clause) =>
          guardedBy(caught, clause, otherwise, resultType)
        )
      }
      val handled =
        Expr.Let(v, Rhs.Catch(code, captures), bind(Rhs.If(Atom.BoolC(true), dispatch, Expr.Ret(Atom.UnitC)), h, sc)(k))
      if abortiveClauses.isEmpty then handled
      else Expr.Let(depth, Rhs.Call("fx_abort_caught_depth", Nil, runtime = true), handled)
    def install(rest: List[(Trees.OperationClause, ClauseInfo)], evMap: Map[String, Var]): Expr =
      rest match
        case Nil                   => finish(evMap)
        case (c, info) :: tailRest =>
          linearClause(c, info, sc) { ev =>
            val key = evidenceKeyFor(c, info, sc)
            install(tailRest, if evMap.contains(key) then evMap else evMap.updated(key, ev))
          }
    install(linearClauses, Map.empty)

  /** `handle` with at least one capturing clause: yield-bubbling continuation frames. */
  private def handleCapturing(
      h: Trees.HandleExpr,
      sc: Scope,
      abortiveClauses: AbortiveClauses,
      linearClauses: LinearClauses,
      capturingClauses: CapturingClauses
  )(k: K): Expr =
    val subjectType = typeOf(h.subject, sc)
    val subjectCT = ctype(subjectType, h.span)
    val resultType = ctype(typeOf(h, sc), h.span)
    val pid = fresh("prompt", CType.Int(64, signed = true))
    val evVar = fresh("ev.saved", CType.Boxed)
    val abVar = Option.when(abortiveClauses.nonEmpty)(fresh("abort.depth", CType.Int(64, signed = true)))
    val v = subjectVar(h, subjectType)
    val flatSubject = subjectCT match
      case f: CType.Flat if f.words.sizeIs > 1 => true
      case _                                   => false
    val vBox = Option.when(flatSubject)(fresh("subject.box", CType.Boxed))
    val returned = returnedClause(h, v, subjectType, sc, resultType)
    val abortEntries: List[(Rhs, Expr)] = abVar.toList.flatMap(av =>
      abortiveClauses.flatMap((c, info) => abortClause(c, info, av, sc, resultType))
    )
    val driverCode = s"handle.after.${ids.next()}"
    val kc = fresh("k", CType.Boxed)
    val snapVar = Option.when(useEvidence)(fresh("snap", CType.Boxed))
    val left = fresh("left", CType.Unit)
    val kind = unit.quantities.flatMap(_.handler(h))

    final case class Plan(
        c: Trees.OperationClause,
        info: ClauseInfo,
        opRetType: Type,
        opRetCT: CType,
        opIdx: Int,
        params: List[Var],
        types: List[Type],
        directOp: Boolean
    )
    val plans: List[Plan] = capturingClauses.zipWithIndex.map { case ((c, info), index) =>
      val (params, types) = clauseParams(c, info, sc)
      val opRetType = typeAt(info.result, sc)
      val opRetCT = ctype(opRetType, c.span)
      val cts = types.map(ctype(_, c.span))
      val direct = !packageMode &&
        (cts match
          case Nil     => true
          case List(t) => directArgType(t)
          case _       => false)
      Plan(c, info, opRetType, opRetCT, index, params, types, direct)
    }
    val siteId = nextYieldSite()
    val opRets = plans.map(_.opRetCT)
    val mono =
      if !packageMode && opRets.nonEmpty && opRets.distinct.sizeIs == 1 &&
        Yields.simpleConcrete(opRets.head) && Yields.simpleConcrete(subjectCT)
      then Some((opRets.head, subjectCT))
      else None
    val local = kind.contains(fixed.qtt.HandlerKind.CapturingLocal)
    val contextVars: List[Var] = (sc.env.values.toList ++ sc.evidence.values.toList ++ sc.rest.toList).distinct
    def directResumeOk(plan: Plan): Boolean =
      !packageMode && !kind.contains(fixed.qtt.HandlerKind.CapturingEscaping) &&
        !containsResumeInLambda(plan.c.body)
    final case class ResumeInfo(plan: Plan, name: String, k: Var, snap: Option[Var], arg: Var)
    val resumeInfos: Map[Int, ResumeInfo] = plans.flatMap { plan =>
      if directResumeOk(plan) then
        val name = s"resume.${ids.next()}"
        val k = fresh("rc.k", CType.Boxed)
        val snap = Option.when(useEvidence)(fresh("rc.snap", CType.Boxed))
        val arg = fresh("rc.arg", plan.opRetCT)
        Some(plan.opIdx -> ResumeInfo(plan, name, k, snap, arg))
      else None
    }.toMap
    final case class ClauseInfo2(plan: Plan, name: String, k: Var, snap: Option[Var])
    val clauseInfos: Map[Int, ClauseInfo2] = plans.filter(_.directOp).map { plan =>
      val name = s"clause.${ids.next()}"
      val k = fresh("clause.k", CType.Boxed)
      val snap = Option.when(useEvidence)(fresh("clause.snap", CType.Boxed))
      plan.opIdx -> ClauseInfo2(plan, name, k, snap)
    }.toMap
    yieldSites(pid.name) = YieldSite(
      siteId,
      pid.name,
      subjectCT,
      opRets,
      local && !packageMode,
      mono,
      driverCode,
      resumeInfos.values.map(_.name).toList
    )

    def directBranch(plan: Plan): Expr =
      val raw = fresh("yield.arg", CType.Int(64, signed = true))
      val info = clauseInfos.getOrElse(plan.opIdx, sys.error(s"internal: no clause code for `${plan.c.op}`"))
      val res = fresh("clause.res", resultType)
      val args = kc :: snapVar.toList ::: plan.params ::: (pid :: contextVars)
      val call = Expr.Let(res, Rhs.Call(info.name, args, runtime = false), Expr.Ret(res))
      val bound = plan.types match
        case Nil    => call
        case t :: _ => bindFromRaw(raw, ctype(t, plan.c.span), plan.params.head, call)
      Expr.Let(raw, Rhs.Call("fx_yield_arg", Nil, runtime = true), bound)

    val generalAction: Expr =
      val runner = fresh("runner", CType.Boxed)
      val res = fresh("res", resultType)
      val args = kc :: snapVar.toList
      Expr.Let(
        runner,
        Rhs.Call("fx_yield_clause", Nil, runtime = true),
        Expr.Let(res, Rhs.CallClosure(runner, args), Expr.Ret(res))
      )

    lazy val catchBranch: Expr =
      val dispatch =
        if plans.exists(_.directOp) then
          val opVar = fresh("yield.op", CType.Int(64, signed = true))
          val matched = plans.filter(_.directOp).foldRight(generalAction) { (plan, otherwise) =>
            val condition = Rhs.Prim(PrimOp.Eq, List(opVar, Atom.IntC(plan.opIdx, opVar.ctype)))
            guardedBy(condition, directBranch(plan), otherwise, resultType)
          }
          Expr.Let(opVar, Rhs.Call("fx_yield_op", Nil, runtime = true), matched)
        else generalAction
      val ended = abVar.fold(dispatch)(av =>
        Expr.Let(fresh("ended", CType.Unit), Rhs.Call("fx_abort_caught_end", List(av), runtime = true), dispatch)
      )
      val leftOut =
        if useEvidence then Expr.Let(left, Rhs.Call("fx_ev_leave", List(evVar), runtime = true), ended)
        else ended
      val withSnap = snapVar.fold(leftOut)(s =>
        Expr.Let(s, Rhs.Call("fx_ev_snapshot", Nil, runtime = true), leftOut)
      )
      Expr.Let(kc, Rhs.Call("fx_yield_take", Nil, runtime = true), withSnap)

    def leaveThen(rest: Expr): Expr =
      if useEvidence then
        Expr.Let(
          fresh("left", CType.Unit),
          Rhs.Call("fx_ev_leave", List(evVar), runtime = true),
          rest
        )
      else rest

    def assemble(bindReturned: Expr => Expr): Expr =
      val abortPath =
        val dispatch = abortEntries.foldRight(Expr.Ret(Atom.UnitC): Expr) { case ((caught, clause), otherwise) =>
          guardedBy(caught, clause, otherwise, resultType)
        }
        leaveThen(dispatch)
      val normalPath = leaveThen(bindReturned(returned))
      val elseBranch =
        guardedBy(Rhs.Call("fx_yielding", Nil, runtime = true), Expr.Ret(Atom.UnitC), normalPath, resultType)
      val yieldBranch =
        guardedBy(Rhs.Call("fx_yield_catch", List(pid), runtime = true), catchBranch, elseBranch, resultType)
      guardedBy(Rhs.Call("fx_aborting", Nil, runtime = true), abortPath, yieldBranch, resultType)

    lazy val afterTemplate = assemble(identity)
    lazy val afterFlatTemplate =
      if flatSubject then Some(assemble(r => Expr.Let(v, Rhs.Move(vBox.get), r))) else None

    def resumeBody(kChain: Var, evSnap: Option[Var], argVar: Var, opRetType: Type, span: fixed.util.Span): Expr =
      val opRetCT = ctype(opRetType, span)
      val withArg =
        if !packageMode && mono.isDefined && !flatSubject then
          Expr.Let(v, Rhs.Catch(Yields.dispatcherName(siteId), List(kChain, argVar)), afterTemplate)
        else
          val wArg = fresh("w.arg", CType.Witness)
          val slotArg = fresh("slot.arg", CType.Slot(wArg.name))
          def resumeWith(witness: Atom): Rhs =
            if packageMode then Rhs.CallClosure(kChain, List(wArg, slotArg, witness))
            else Rhs.Catch(Yields.resume, List(kChain, wArg, slotArg, witness))
          val resultExpr =
            if flatSubject then
              Expr.Let(vBox.get, resumeWith(Atom.StaticWitness("ref")), afterFlatTemplate.get)
            else Expr.Let(v, resumeWith(witnessAtom(subjectType)), afterTemplate)
          opRetCT match
            case f: CType.Flat if f.words.sizeIs > 1 =>
              val box = fresh("arg.box", CType.Boxed)
              Expr.Let(
                box,
                Rhs.Con(0, List(argVar)),
                Expr.Let(
                  wArg,
                  Rhs.Move(Atom.StaticWitness("ref")),
                  Expr.Let(slotArg, Rhs.Move(box), resultExpr)
                )
              )
            case _ =>
              Expr.Let(
                wArg,
                Rhs.Move(witnessAtom(opRetType)),
                Expr.Let(slotArg, Rhs.Move(argVar), resultExpr)
              )
      val withAb = abVar.fold(withArg)(av =>
        Expr.Let(av, Rhs.Call("fx_abort_caught_depth", Nil, runtime = true), withArg)
      )
      evSnap.fold(withAb)(snap => Expr.Let(evVar, Rhs.Call("fx_ev_restore", List(snap), runtime = true), withAb))

    def clauseBody(
        plan: Plan,
        params: List[Var],
        types: List[Type],
        actualK: Var,
        actualSnap: Option[Var]
    ): Expr =
      def body(target: CapturingResume): Expr =
        inClause(Some(target))(
          bindParams(plan.c.params, params, types, sc) { inner =>
            tailCleaned(plan.c.body, inner, Some(plan.c), None, resultType)
          }
        )
      resumeInfos.get(plan.opIdx) match
        case Some(info) =>
          body(CapturingResume.Direct(info.name, actualK :: actualSnap.toList ::: pid :: contextVars))
        case None =>
          val arg = fresh("resume.arg", plan.opRetCT)
          closure(List(arg), resumeBody(actualK, actualSnap, arg, plan.info.result, plan.c.span), resultType) { kFn =>
            body(CapturingResume.Closure(kFn))
          }

    def capturingStart(): (Var, Expr, Var) =
      if packageMode then ensureDone()
      val start = fresh("start", CType.Unit)
      val done = fresh("done", CType.Boxed)
      val put = fresh("put", CType.Unit)
      val cell = if packageMode then Rhs.Closure(doneCode, Nil) else Rhs.Con(Yields.doneTag, Nil)
      val tail =
        Expr.Let(done, cell, Expr.Let(put, Rhs.Call("fx_yield_put", List(done), runtime = true), Expr.Ret(Atom.UnitC)))
      (start, tail, put)

    def capturingEvidence(plan: Plan)(k: Var => Expr): Expr =
      if plan.directOp then
        val (start, doneBody, _) = capturingStart()
        val opAtom = Atom.IntC(plan.opIdx, CType.Int(64, signed = true))
        def afterStart(arg: Atom): Expr =
          Expr.Let(
            start,
            Rhs.Call("fx_yield_start_op", List(pid, opAtom, arg), runtime = true),
            doneBody
          )
        val body = plan.params match
          case Nil    => afterStart(Atom.IntC(0, CType.Int(64, signed = true)))
          case p :: _ => withI64(p, p.ctype)(afterStart)
        closure(plan.params, body, plan.opRetCT, handler = true)(k)
      else
        val kChain = fresh("k.chain", CType.Boxed)
        val evSnap = Option.when(useEvidence)(fresh("ev.snap", CType.Boxed))
        closure(
          plan.params,
          closure(
            kChain :: evSnap.toList,
            clauseBody(plan, plan.params, plan.types, kChain, evSnap),
            resultType
          ) { runner =>
            val (start, doneBody, _) = capturingStart()
            Expr.Let(
              start,
              Rhs.Call("fx_yield_start", List(pid, runner), runtime = true),
              doneBody
            )
          },
          plan.opRetCT,
          handler = true
        )(k)

    resumeInfos.values.foreach { info =>
      val params = info.k :: info.snap.toList ::: (pid :: contextVars) ::: List(info.arg)
      fns(info.name) = Fn(
        info.name,
        params,
        resultType,
        resumeBody(info.k, info.snap, info.arg, info.plan.info.result, info.plan.c.span)
      )
    }
    clauseInfos.values.foreach { info =>
      val plan = info.plan
      val params = info.k :: info.snap.toList ::: plan.params ::: (pid :: contextVars)
      val body = owner.withValue(info.name) {
        clauseBody(plan, plan.params, plan.types, info.k, info.snap)
      }
      fns(info.name) = Fn(info.name, params, resultType, body)
    }

    val installs: List[(Boolean, Trees.OperationClause, ClauseInfo)] =
      linearClauses.map((c, info) => (false, c, info)) ++
        capturingClauses.map((c, info) => (true, c, info))

    def driverRest(evMap: Map[String, Var]): Expr =
      val (subjectCode, subjectCaps) = subjectWith(h, sc, evMap, subjectCT)
      Expr.Let(v, Rhs.Catch(subjectCode, subjectCaps), afterTemplate)

    def installCapturing(rest: List[(Boolean, Trees.OperationClause, ClauseInfo)], evidence: Map[String, Var]): Expr =
      rest match
        case Nil                      => driverRest(evidence)
        case (isCap, c, info) :: more =>
          val key = evidenceKeyFor(c, info, sc)
          val put = (ev: Var) =>
            installCapturing(more, if evidence.contains(key) then evidence else evidence.updated(key, ev))
          if isCap then
            val plan = plans.find(_.c eq c).getOrElse(sys.error(s"internal: no plan for capturing clause `${c.op}`"))
            capturingEvidence(plan)(put)
          else linearClause(c, info, sc)(put)

    val installed = installCapturing(installs, Map.empty)
    val withAbort = abVar.fold(installed)(av =>
      Expr.Let(av, Rhs.Call("fx_abort_caught_depth", Nil, runtime = true), installed)
    )
    val driverBody = Expr.Let(
      pid,
      Rhs.Call("fx_prompt_next", Nil, runtime = true),
      if useEvidence then Expr.Let(evVar, Rhs.Call("fx_ev_now", Nil, runtime = true), withAbort) else withAbort
    )
    val driverCaps = captures(driverBody, Nil)
    fns(driverCode) = Fn(driverCode, driverCaps, resultType, driverBody)
    bind(Rhs.Call(driverCode, driverCaps, runtime = false), h, sc)(k)

  private def directArgType(t: CType): Boolean = t match
    case CType.Int(bits, _) if bits <= 64           => true
    case CType.Bool | CType.Float(_) | _: CType.Imm => true
    case _                                          => false

  private def hasResume(t: Tree): Boolean = t match
    case _: Trees.Resume => true
    case _               => false

  private def resumeCaptured(t: Tree): Boolean =
    Trees.subtrees(t).exists {
      case l: Trees.LambdaExpr => Trees.subtrees(l.body).exists(hasResume)
      case f: Trees.FnDecl     => f.body.toList.flatMap(Trees.subtrees).exists(hasResume)
      case _                   => false
    }

  private def containsResumeInLambda(t: Tree): Boolean = resumeCaptured(t)

  private def withI64(a: Atom, t: CType)(rest: Atom => Expr): Expr =
    t match
      case CType.Int(64, _) | _: CType.Imm      => rest(a)
      case CType.Int(bits, signed) if bits < 64 => widenFor(a, CType.Int(64, signed))(rest)
      case CType.Bool                           =>
        val w = fresh("op.arg.i64", CType.Int(64, signed = false))
        val rhs = Rhs.If(a, Expr.Ret(Atom.IntC(1, w.ctype)), Expr.Ret(Atom.IntC(0, w.ctype)))
        Expr.Let(w, rhs, rest(w))
      case CType.Float(_) => withRawSlot(a, "op.arg")(rest)
      case _              => rest(a)

  private def withRawSlot(a: Atom, base: String)(rest: Var => Expr): Expr =
    val w = fresh(s"$base.w", CType.Witness)
    val s = fresh(s"$base.slot", CType.Slot(w.name))
    Expr.Let(w, Rhs.Move(Atom.StaticWitness("imm8")), Expr.Let(s, Rhs.Move(a), rest(s)))

  private def bindFromRaw(raw: Var, t: CType, param: Var, body: Expr): Expr =
    t match
      case CType.Int(64, _) | _: CType.Imm =>
        Expr.Let(param, Rhs.Move(raw), body)
      case CType.Int(_, _) =>
        Expr.Let(param, Rhs.Prim(PrimOp.Widen, List(raw)), body)
      case CType.Bool =>
        Expr.Let(param, Rhs.Prim(PrimOp.Ne, List(raw, Atom.IntC(0, raw.ctype))), body)
      case CType.Float(_) => withRawSlot(raw, "raw")(s => Expr.Let(param, Rhs.Move(s), body))
      case _              => Expr.Let(param, Rhs.Move(raw), body)

  /** `rest` after abortive clause `c` takes the payloads suppressed on its caught failure from the record (Rule Q7.6.b,
    * `fx_abort_obligations`), so that ending the record frees none of them: the clause releases them where it ends,
    * normally or by an abort ([[tailCleaned]], [[releaseObligations]]), those of an instance its subject can raise by
    * their release, any other instance with a release by ending the program (`fx_obligation_orphan`), and the rest
    * by their witness. A program none of whose failures carries a mandatory payload leaves them to the record.
    */
  private def owe(c: Trees.OperationClause, sc: Scope)(rest: => Expr): Expr =
    val all = ownershipTable.toList.flatMap(_.suppressible)
    if !ownershipTable.exists(_.resourceFailures) then rest
    else
      val owed = ownershipTable.toList.flatMap(_.suppressedCleanups(c))
      def id(e: fixed.core.EffectBound) = instanceId(e.sym, e.args.map(typeAt(_, sc)))
      val base = typed(fresh("owed", i64), Type.PrimType("i64"), c.span)
      obligationPlans(base.name) = (
        owed.map((e, t) => id(e) -> typeAt(t, sc)),
        all.filterNot((e, _) => owed.exists(_._1 == e)).map((e, _) => id(e))
      )
      clauseObligations.put(c, base)
      Expr.Let(base, Rhs.Call("fx_abort_obligations", Nil, runtime = true), rest)

  /** The words of an abort payload. */
  private val one = Atom.IntC(1, CType.Int(64, signed = true))

  /** The name in a clause's scope of its snapshot of suppressed failures: no source name can be it. */
  private val snapshotName = "$suppressed"

  /** The suppressed-failure intrinsic `t` is, if it is one (`fixed.typer.Suppressed`). */
  private[backend] def suppressedIntrinsic(t: Tree): Option[String] =
    unit.resolutionOf(t).collect { case fixed.typer.Resolution.Intrinsic(n) => n }

  private val i64 = CType.Int(64, signed = true)
  private lazy val entryType: Type = Type.TypeRef(symbols.prelude("SuppressedFailure"), Nil)
  private lazy val entryListType: Type = Type.TypeRef(symbols.prelude("List"), List(entryType))
  private def variantTag(data: String, variant: String): Int =
    symbols.variantsOf(symbols.prelude(data)).indexWhere(_.name == variant)

  /** `rest` in the clause's scope; where the clause reads its caught failure's suppressed failures (`receives`), that
    * scope holds their snapshot, built before the record is released: a `List of SuppressedFailure`, one cell per
    * entry in occurrence order, each holding its own share of the payload and the tagged effect id
    * (`fx_suppressed_entry`). Every `Fail.suppressed()` of the clause is that list, so repeated reads agree, a nested
    * clause has its own, and the list is an ordinary owned value, kept or dropped as any other.
    */
  private def suppressedSnapshot(receives: Boolean, c: Trees.OperationClause, sc: Scope)(rest: Scope => Expr): Expr =
    if !receives then rest(sc)
    else
      val lt = ctype(entryListType, c.span)
      val (n, nil) = (fresh("suppressed", i64), fresh("nil", lt))
      val list = typed(fresh("suppressed", lt), entryListType, c.span)
      Expr.Let(
        n,
        Rhs.Call("fx_abort_suppressed_count", Nil, runtime = true),
        Expr.Let(
          nil,
          Rhs.Con(variantTag("List", "Nil"), Nil),
          Expr.Let(
            list,
            Rhs.Call(suppressedList(lt, c.span), List(n, nil), runtime = false),
            rest(sc.bind(snapshotName, list))
          )
        )
      )

  /** `suppressed.list(i, acc)`: entries `0` to `i - 1` of the innermost caught record consed onto `acc`, the last
    * first, by a self tail call (constant stack, Rule PR7.3).
    */
  private def suppressedList(lt: CType, span: fixed.util.Span): String =
    val name = "suppressed.list"
    instance(name) {
      val i = typed(fresh("i", i64), Type.PrimType("i64"), span)
      val acc = typed(fresh("acc", lt), entryListType, span)
      val (done, out, j) = (fresh("done", CType.Bool), fresh("out", lt), fresh("j", i64))
      val (e, cell, rec) = (fresh("entry", CType.Boxed), fresh("cell", lt), fresh("rec", lt))
      val previous = Rhs.Prim(PrimOp.Sub, List(i, Atom.IntC(1, i64)))
      val step = Expr.Let(
        j,
        previous,
        Expr.Let(
          e,
          Rhs.Call("fx_suppressed_entry", List(j), runtime = true),
          Expr.Let(
            cell,
            Rhs.Con(variantTag("List", "Cons"), List(e, acc)),
            Expr.Let(rec, Rhs.Call(name, List(j, cell), runtime = false), Expr.Ret(rec))
          )
        )
      )
      val body = Expr.Let(
        done,
        Rhs.Prim(PrimOp.Eq, List(i, Atom.IntC(0, i64))),
        Expr.Let(out, Rhs.If(done, Expr.Ret(acc), step), Expr.Ret(out))
      )
      Fn(name, List(i, acc), lt, body)
    }

  /** `Fail.suppressed()`: the snapshot of the clause the typer found it in ([[suppressedSnapshot]]). */
  private[backend] def suppressedLookup(s: Trees.StaticCall, sc: Scope)(k: K): Expr =
    val outside = "`Fail.suppressed()` in code its clause does not lower inline"
    sc.env.get(snapshotName).fold(unsupported(s.span, outside, k))(k)

  private val effectNames = "suppressed.effect"

  /** `e.effectName()` and `e.payload()` on a suppressed failure `e` (`fixed.typer.Suppressed`). */
  private[backend] def suppressedEntry(m: Trees.MethodCall, name: String, sc: Scope)(k: K): Expr =
    if name == "effectName" then
      val _ = instance(effectNames) {
        Fn(effectNames, List(fresh("id", i64)), ctype(typeOf(m, sc), m.span), Expr.Ret(Atom.StrC("")))
      }
      expr(m.receiver, sc) { r =>
        val id = fresh("effect", i64)
        Expr.Let(
          id,
          Rhs.Call("fx_suppressed_effect", List(r), runtime = true),
          bind(Rhs.Call(effectNames, List(id), runtime = false), m, sc)(k)
        )
      }
    else
      val result = typeOf(m, sc)
      dataOf(result).flatMap(_._2.headOption) match
        case Some(e) if !known(e) =>
          val at = symbols.render(e)
          unsupported(m.span, s"`payload()` at $at, whose instance code shared by its instances does not know,", k)
        case Some(e) => projection(m, e, result, sc)(k)
        case None    => unsupported(m.span, s"`payload()` as a ${symbols.render(result)}", k)

  /** `e.payload()` at `Maybe of E`: `Just` of a share of the payload where `e` is a failure of exactly the instance
    * `Fail of E` (its tagged id, never its layout), else `Nothing` (`fx_suppressed_is`, `fx_suppressed_payload`).
    */
  private def projection(m: Trees.MethodCall, e: Type, result: Type, sc: Scope)(k: K): Expr =
    val id = instanceId(symbols.prelude("Fail"), List(e))
    val (rt, ct) = (ctype(result, m.span), ctype(e, m.span))
    expr(m.receiver, sc) { r =>
      val (is, p, x) = (fresh("is", CType.Bool), fresh("payload", CType.Boxed), fresh("payload", ct))
      val (just, nothing) = (fresh("just", rt), fresh("nothing", rt))
      def justOf(v: Atom) = Expr.Let(just, Rhs.Con(variantTag("Maybe", "Just"), List(v)), Expr.Ret(just))
      val yes = Expr.Let(
        p,
        Rhs.Call("fx_suppressed_payload", List(r), runtime = true),
        if ct.boxed then justOf(p) else Expr.Let(x, Rhs.Move(p), justOf(x))
      )
      val no = Expr.Let(nothing, Rhs.Con(variantTag("Maybe", "Nothing"), Nil), Expr.Ret(nothing))
      Expr.Let(is, Rhs.Call("fx_suppressed_is", List(r, id), runtime = true), bind(Rhs.If(is, yes, no), m, sc)(k))
    }

  /** The body of `suppressed.effect`, once the program's failure ids are all known (after it is lowered). */
  private[backend] def finishSuppressed(): Unit =
    fns.get(effectNames).foreach { f =>
      List("Overflow", "DivideByZero", "Decode", "OutOfBounds").flatMap(symbols.prelude.get).foreach(effectId)
      val id = f.params.head
      val body = failureNames.toList.foldRight(Expr.Ret(Atom.StrC("an effect of other code")): Expr) {
        case ((key, name), otherwise) =>
          val (is, out) = (fresh("is", CType.Bool), fresh("name", f.ret))
          Expr.Let(
            is,
            Rhs.Prim(PrimOp.Eq, List(id, Atom.IntC(key, i64))),
            Expr.Let(out, Rhs.If(is, Expr.Ret(Atom.StrC(name)), otherwise), Expr.Ret(out))
          )
      }
      fns(effectNames) = f.copy(body = body)
    }

  /** The closure of a verified linear operation clause: its parameters are the operation's
    * arguments; its body returns the value of the clause's direct tail `resume`.
    */
  private def linearClause(c: Trees.OperationClause, info: ClauseInfo, sc: Scope)(k: Var => Expr): Expr =
    val (vs, ts) = clauseParams(c, info, sc)
    val ret = typeAt(info.result, sc)
    closure(
      vs,
      inLinearClause.withValue(true)(inCapturingClause.withValue(None)(
        bindParams(c.params, vs, ts, sc)(inner => tail(c.body, inner))
      )),
      ctype(ret, c.span),
      handler = true
    )(k)

  /** The variable bound to a `handle`'s subject result. */
  private def subjectVar(h: Trees.HandleExpr, subjectType: Type): Var =
    named(h.returnClause.map(_.param), "subject", subjectType, h.span)

  /** The result of a `handle` after its subject returns normally. */
  private def returnedClause(h: Trees.HandleExpr, v: Var, subjectType: Type, sc: Scope, resultType: CType): Expr =
    h.returnClause.fold(Expr.Ret(v): Expr)(rc => returnBinding(rc, v, subjectType, sc, resultType))

  /** The subject function of a `handle` under the evidence `evMap`, its capture list, added to `fns`. */
  private def subjectWith(
      h: Trees.HandleExpr,
      sc: Scope,
      evMap: Map[String, Var],
      subjectCT: CType
  ): (String, List[Var]) =
    defineSubject(h, sc.copy(evidence = (sc.evidence -- evMap.keySet) ++ evMap), subjectCT)

  /** The subject function of a `handle`, its capture list, added to `fns`. */
  private def defineSubject(
      h: Trees.HandleExpr,
      subjectScope: Scope,
      subjectCT: CType
  ): (String, List[Var]) =
    val code = s"handle.${ids.next()}"
    val body = owner.withValue(code)(tail(h.subject, subjectScope))
    val caps = this.captures(body, Nil)
    fns(code) = Fn(code, caps, subjectCT, body)
    (code, caps)

  /** The evidence key of clause `c` at `sc`'s types. */
  private def evidenceKeyFor(c: Trees.OperationClause, info: ClauseInfo, sc: Scope): String =
    val args = concreteTypes(info.args, sc)
    evidenceKey(info.effect, LinearEffects.argsKey(symbols, args), c.op)

  /** Bind a `return` clause's parameter to the subject's result. */
  private def returnBinding(
      rc: Trees.ReturnClause,
      v: Var,
      subjectType: Type,
      sc: Scope,
      resultType: CType
  ): Expr =
    def body(cs: Scope) = tailCleaned(rc.body, cs, Some(rc), None, resultType)
    inLinearClause.withValue(false)(inCapturingClause.withValue(None)(
      rc.param match
        case p: Trees.WildcardPat if dropsPart(p, subjectType, sc) =>
          droppedValue(v, subjectType, sc, p.span)(body(sc))
        case p => bindPattern(p, Scrutinee(v, subjectType), sc)(body)
    ))

  /** The parameters of a clause and their types. */
  private def clauseParams(c: Trees.OperationClause, info: ClauseInfo, sc: Scope): (List[Var], List[Type]) =
    val types = info.paramTypes.map(t => typeAt(t, sc))
    val params = c.params.zip(types).map { (p, t) =>
      val base = p match
        case Trees.BinderPat(n, _) => n
        case _                     => "p"
      typed(fresh(base, ctype(t, p.span)), t, p.span)
    }
    (params, types)

  /** Bind each clause parameter pattern to its closure parameter. */
  private def bindParams(ps: List[Tree], vs: List[Var], ts: List[Type], scope: Scope)(rest: Scope => Expr): Expr =
    (ps, vs, ts) match
      case (p :: ps1, v :: vs1, t :: ts1) =>
        bindPattern(p, Scrutinee(v, t), scope) { inner => bindParams(ps1, vs1, ts1, inner)(rest) }
      case _ => rest(scope)

  /** The abort catch and dispatch clause of an abortive operation clause, if its effect and instance are known. */
  private def abortClause(
      c: Trees.OperationClause,
      info: Option[ClauseInfo],
      depth: Var,
      sc: Scope,
      resultType: CType
  ): Option[(Rhs, Expr)] =
    val picked = info.filter(_.picked).map(i => concreteTypes(i.args, sc))
    globals.get(c.effect) match
      case Some(effect) if picked.exists(as => instanceTag(effect, as).isEmpty) =>
        problems += problem(
          DiagCode.B005,
          c.span,
          "a clause that picks an effect instance whose type is not known here is not supported by the backend slice yet"
        )
        None
      case Some(effect) =>
        val id = picked.fold(effectId(effect))(instanceId(effect, _))
        val caught = Rhs.Call("fx_abort_catch", List(id, depth), runtime = true)
        val payload = c.params.headOption match
          case Some(p @ Trees.BinderPat(_, _)) if ctype(typeOf(p, sc), p.span).boxed =>
            named(Some(p), "payload", typeOf(p, sc), p.span)
          case _ => fresh("payload", CType.Boxed)

        /** The clause owns the payload: what its binders still hold at its end is cleaned there, also when the body
          * aborts ([[tailCleaned]], the analysis's exit plan for the clause).
          */
        def body(cs: Scope) = inLinearClause.withValue(false)(inCapturingClause.withValue(None)(
          tailCleaned(c.body, cs, Some(c), None, resultType)
        ))
        def bound(p: Tree, cs: Scope) =
          val (pt, ct) = (typeOf(p, sc), ctype(typeOf(p, sc), p.span))
          def bind(vv: Var) = p match
            case _: Trees.WildcardPat if dropsPart(p, pt, cs) => droppedValue(vv, pt, cs, p.span)(body(cs))
            case _                                            => bindPattern(p, Scrutinee(vv, pt), cs)(body)
          if ct.boxed then bind(payload)
          else if flat && ct.slot then
            val w = witnessAtom(pt)
            val fits = fresh("w.fit", CType.Witness)
            val (there, x) = (fresh("fitted", CType.Slot(fits.name)), fresh("caught", ct))
            Expr.Let(
              fits,
              Rhs.Call(Accessors.fits, List(w, one), runtime = true),
              Expr.Let(there, Rhs.Move(payload), Expr.Let(x, Accessors.unfit(there, w, 1), bind(x)))
            )
          else
            val x = fresh("caught", ct)
            Expr.Let(x, Rhs.Move(payload), bind(x))

        /** The clause takes the payload and, if it reads them, a snapshot of the suppressed failures
          * ([[suppressedSnapshot]]), then releases the caught failure's record: what its parameter did not take and
          * the suppressed failures (`fx_abort_caught_end`). So the record never outlives the clause's entry, and
          * an abort in the clause, or a nested clause, finds nothing of it left. A clause left by an abort before
          * it is released by the next catch or clause end below it.
          */
        val ended = fresh("ended", CType.Unit)
        def end(rest: Expr) = Expr.Let(ended, Rhs.Call("fx_abort_caught_end", List(depth), runtime = true), rest)
        val receives = info.exists(_.receives)
        val clause = c.params.headOption.fold(suppressedSnapshot(receives, c, sc)(cs => owe(c, cs)(end(body(cs))))) {
          p =>
            Expr.Let(
              payload,
              Rhs.Call("fx_abort_payload", Nil, runtime = true),
              suppressedSnapshot(receives, c, sc)(cs => owe(c, cs)(end(bound(p, cs))))
            )
        }
        Some(caught -> clause)
      case None =>
        problems += problem(
          DiagCode.B005,
          c.span,
          s"effect `${c.effect}` is not supported by the backend slice yet"
        )
        None

  /** A variable for a value a clause binds whole: named as its pattern names it, so that a message about it does, else
    * `base`. Its type is for messages only (`fipTypes`): in `types`, demand inference would pair a constructor with the
    * cell of a subject that aborted, which is null.
    */
  private def named(p: Option[Tree], base: String, t: fixed.core.Type, span: fixed.util.Span): Atom.Var =
    p match
      case Some(Trees.BinderPat(n, at)) =>
        val x = fresh(n, ctype(t, at))
        fipTypes(x.name) = t
        x
      case _ => fresh(base, ctype(t, span))

  private def guarded(test: String, yes: Expr, no: Expr, rt: CType): Expr =
    guardedBy(Rhs.Call(test, Nil, runtime = true), yes, no, rt)

  private def guardedBy(test: Rhs, yes: Expr, no: Expr, rt: CType): Expr =
    val (flag, out) = (fresh("flag", CType.Bool), fresh("out", rt))
    Expr.Let(flag, test, Expr.Let(out, Rhs.If(flag, yes, no), Expr.Ret(out)))
