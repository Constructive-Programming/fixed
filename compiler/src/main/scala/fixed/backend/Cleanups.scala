package fixed.backend

import scala.collection.mutable

import fixed.ast.Tree
import fixed.ast.Trees.FnDecl
import fixed.backend.Atom.Var
import fixed.core.{EffectBound, EffectRow, SymbolId, Type, render}
import fixed.diagnostics.DiagCode
import fixed.qtt.{LinearEffects, Ownership, OwnershipTable}
import fixed.source.Span
import fixed.typer.{Members, Resources}

/** Executable resource cleanup (`docs/plans/resource-ownership.md`, item 52), in every build mode.
  *
  * `Cleanup of T` in a row is one hidden evidence parameter, a closure `(x) -> ()` that runs the cleanup of a value
  * of `T` ([[evidenceOperations]] gives the effect the one operation `cleanup`). The baseline version of a generic
  * function therefore cleans a `T` without knowing it, and a clone receives the same closure. A call whose
  * instantiated row holds `Cleanup of X` for an `X` the caller has no evidence for builds the closure from `X`
  * ([[withCleanupEvidence]]): a type satisfying `Resource` runs its `release` body; a data type or tuple with fields
  * that need cleanup runs a structural closure over its variants, recursive through itself for recursive fields
  * (`List of H`); a type parameter forwards the caller's own evidence; any other type gets a no-op.
  *
  * Which values are cleaned, and where, comes from the ownership analysis's table (`fixed.qtt.OwnershipTable`: exit,
  * discard and branch cleanups) when the unit went through it, else from a conservative local plan that never cleans a value the code names again (so it cannot clean twice,
  * and may miss a cleanup the analysis would add): an owning (`consume`) parameter the body never names, a `let`
  * binding the rest of its block never names, a `let _ = e` and a discarded statement. Transfers (a value returned,
  * passed on or stored) and borrows are never cleaned. Cleanup runs on normal exit, in reverse acquisition order.
  * This trait builds the cleanups; [[CleanupPlacement]] places them.
  */
private[backend] trait Cleanups:
  this: Lower =>

  /** The structural closures being built, by type, for the recursive fields of their own types. */
  private[backend] type Underway = Map[Type, Var]

  private[backend] lazy val cleanupEffect: Option[SymbolId] = symbols.prelude.get("Cleanup")

  /** In a closed executable with no Resource satisfaction, every instantiated cleanup is a no-op. Keep the open ABI
    * for library roots and dependencies, even if no local declaration can release.
    */
  private lazy val canRelease =
    unit.externalModules.nonEmpty || roots.exists(_ != "main") || unit.items.exists {
      case f: FnDecl => f.isPublic
      case _         => false
    } || Resources.resourceCap(symbols).exists(Resources.hasSatisfaction(symbols, _))

  private[backend] lazy val releaseMember: Option[SymbolId] =
    symbols.preludeMember("Resource", "release").map(_.id)

  /** Package releases are roots even when no local function ever cleans this type. */
  private[backend] def releaseRoot(name: String): Unit =
    val data = symbols.scopeFor(false)(name.stripPrefix(Cleanups.releasePrefix))
    val body = releaseMember.flatMap(satisfactionBody(Type.TypeRef(data, Nil), _, ownParams(data), Nil))
    if !body.contains(name) then report(s"missing exported release for `${symbols(data).name}`")

  private def importedRelease(t: Type): Option[(String, List[Type], List[Type])] =
    for
      (data, args) <- dataOf(t)
      pkg <- symbols.ownerPackage(data)
      if Resources.releaseRow(symbols, data, args).isDefined
    yield (s"$pkg::${Cleanups.releasePrefix}${symbols(data).name}", ownParams(data), args)

  private[backend] def isImportedRelease(member: SymbolId, t: Type): Boolean =
    releaseMember.contains(unit.identity(member)) && importedRelease(t).isDefined

  private[backend] def isCleanupEffect(effect: SymbolId): Boolean = cleanupEffect.contains(effect)

  /** The evidence key of `Cleanup of t`, matching [[evidenceSlots]]. */
  private[backend] def cleanupKey(t: Type): Option[String] =
    cleanupEffect.map(e => evidenceKey(e, LinearEffects.argsKey(symbols, List(t)), "cleanup"))

  /** Whether `t` has a `satisfies Resource` body for `release`. */
  private def released(t: Type): Boolean = releaseMember.exists(hasBody(t, _, fromPrelude = false))

  /** Walking substituted fields here can diverge before encountering a stored resource. A type parameter without a
    * symbol ([[Generated.R]], an implicit one) counts as a declared one.
    */
  private lazy val requiresCleanup: Type => Boolean =
    val (required, declared) =
      (Ownership.cleanupRequired(symbols, represent(_)), ownParams(symbols.prelude("List")).head)
    t =>
      val unnamed = typeParamsIn(t).collect { case p: Type.TypeVar => p -> declared }
      required(if unnamed.isEmpty then t else Members.replaced(t, unnamed.toMap))

  private[backend] def needsCleanup(t: Type): Boolean =
    canRelease && releaseMember.isDefined && (isTypeParam(t) || released(t) || requiresCleanup(t))

  /** Whether `sc` can clean a value of `t`: a type parameter needs its `Cleanup` evidence in scope. */
  private[backend] def cleanable(t: Type, sc: Scope): Boolean =
    needsCleanup(t) && (!isTypeParam(t) || cleanupKey(t).exists(sc.evidence.contains))

  /** The entries of release row `row`, if any, as a row. */
  private def rowEffects(row: Option[Type]): EffectRow =
    row.fold(EffectRow.empty)(r => EffectRow(Resources.rowEntries(symbols, r)))

  /** `t` with every variable the typer solved or defaulted at its end. */
  private[backend] def zonked(t: Type): Type = unit.typing.fold(t)(_.unifier.zonk(t))

  /** The row of `member`'s body on a value of `t` when `member` is `Resource.release`: the effects of `t`'s
    * satisfaction (`Resource of E`), whose non-abortive operations the body takes evidence for; else empty.
    */
  private[backend] def releaseRowOf(member: SymbolId, t: Type): EffectRow =
    if !releaseMember.contains(member) then EffectRow.empty
    else rowEffects(dataOf(t).flatMap((d, args) => Resources.releaseRow(symbols, d, args)))

  /** Whether `sc` lacks evidence for an operation of the release row of `t`. */
  private def releaseEvidenceMissing(t: Type, sc: Scope): Boolean =
    releaseMember.exists(rel =>
      evidenceSlots(releaseRowOf(rel, t), sc).exists(slot => !sc.evidence.contains(slot.key) && !buildable(slot, sc))
    )

  /** Whether the release can build `slot`'s evidence itself ([[withCleanupEvidence]]): a `Cleanup of X` whose `X` is
    * not a type parameter, or one whose evidence `sc` holds.
    */
  private def buildable(slot: EvidenceSlot, sc: Scope): Boolean =
    isCleanupEffect(slot.effect) && slot.args.headOption.exists(x => !isTypeParam(x) || cleanable(x, sc))

  /** The evidence arguments of `t`'s release row, with its `Cleanup of X` closures built here first. */
  private def releaseEvidence(t: Type, sc: Scope, at: Span, building: Underway)(k: List[Atom] => Expr): Expr =
    val row = releaseRowOf(releaseMember.get, t)
    withCleanupEvidence(row, sc, at, building)(scc => k(evidenceArgs(row, scc, at)))

  /** Whether `member` on `receiver` is an explicit `release` whose source type is a type parameter with an open
    * `Resource of E` bound ([[Resources.openReleaseBound]]); read before substitution, so a clone takes the same path.
    */
  private[backend] def openRelease(member: SymbolId, receiver: Tree): Boolean =
    releaseMember.contains(member) && unit.typeOf(receiver).map(zonked).exists {
      case Type.TypeRef(tp, Nil) => Resources.openReleaseBound(symbols, tp)
      case _                     => false
    }

  /** The row a `release` through a capability table on a value of `t` passes evidence for: the satisfaction's row
    * ([[releaseRowOf]]) at a data type; at a type parameter, the `E` of its `Resource of E` bound, which the typer
    * makes equal to the satisfying type's row, so every entry of the table takes the same evidence (resource
    * ownership, item 52). Empty for another member.
    */
  private[backend] def tableReleaseRow(member: SymbolId, t: Type): EffectRow =
    if !releaseMember.contains(member) || !isTypeParam(t) then releaseRowOf(member, t)
    else rowEffects(Resources.boundReleaseRow(symbols, boundRefs(t)))

  /** Whether row `fx` writes `Cleanup of tp`. */
  private def writes(fx: EffectRow, tp: SymbolId): Boolean =
    fx.effects.exists(e => isCleanupEffect(e.sym) && e.args == List(Type.TypeRef(tp, Nil)))

  /** Row `fx` with a `Cleanup of X` appended for each `X` of `extra`, in order, where a value can be released. */
  private def withCleanups(fx: EffectRow)(extra: => List[Type]): EffectRow =
    cleanupEffect.filter(_ => canRelease) match
      case Some(c) =>
        extra match
          case Nil => fx
          case xs  => EffectRow(fx.effects ++ xs.map(x => EffectBound(c, List(x))))
      case None => fx

  /** Function `id`'s row `fx` with the `Cleanup of T` the analysis inferred and the row does not write, appended in
    * the order of the function's type parameters: its baseline version takes their evidence too.
    */
  private[backend] def inferredRow(fx: EffectRow, id: SymbolId): EffectRow =
    withCleanups(fx)(
      ownershipTable.flatMap(_.summaryOf(id)).toList.flatMap(_.cleanupTypeParams).filterNot(writes(fx, _))
        .map(Type.TypeRef(_, Nil))
    )

  /** The instantiated row `fx` of the callee at call `at`, with the inferred `Cleanup of X` it takes ([[inferredRow]])
    * at the call's instantiation, as the analysis records it, in the same order. For a call that it does not record, of
    * top-level `callee` through `ref`, they are those that `callee` takes.
    */
  private[backend] def callRow(fx: EffectRow, at: Tree, sc: Scope, callee: Option[(SymbolId, Tree)] = None): EffectRow =
    withCleanups(fx)(
      ownershipTable.toList.flatMap { t =>
        val inferred = callee.toList.flatMap { (id, ref) =>
          val sigma = solvedAt(id, ref, sc)
          t.summaryOf(id).toList.flatMap(_.cleanupTypeParams).map(p => p -> sigma(p))
        }
        Some(t.callCleanup(at).map((p, it, _) => p -> typeAt(zonked(it), sc))).filter(_.nonEmpty).getOrElse(inferred)
      }.filterNot((p, _) => writes(effectRow(symbols(symbols(p).owner).info), p)).map(_._2)
    )

  /** Bind a closure for each `Cleanup of X` slot of `fx` that `sc` holds no evidence for, then continue in the scope
    * that holds them.
    */
  private[backend] def withCleanupEvidence(fx: EffectRow, sc: Scope, at: Span, building: Underway = Map.empty)(
      k: Scope => Expr
  ): Expr =
    val missing = evidenceSlots(fx, sc).filter(s => isCleanupEffect(s.effect) && !sc.evidence.contains(s.key))
    missing.foldRight(k) { (slot, rest) => (s: Scope) =>
      val t = slot.args.headOption.getOrElse(Type.UnitType)
      val held = (c: Var) => rest(s.copy(evidence = s.evidence.updated(slot.key, c)))

      /** A type whose structural closure is being built (`Node` holding `H of Node`) cleans by that closure. */
      if building.contains(t) then held(building(t))
      else if tooDeep(t) then
        /** A release row that grows its `Cleanup of X` argument at each level would build closures without end. */
        unsupportedThen(
          at,
          s"cleanup evidence nested deeper than $maxReleaseDepth levels",
          held(Atom.Var("unbuilt", CType.Boxed))
        )
      else cleanupClosure(t, s, at, building)(held)
    }(sc)

  /** Which of the types that a version of a member is built at it takes the evidence `Cleanup` of ([[memberEvidence]]):
    * places among the member's own type parameters, or among the arguments and the result of a derived member.
    */
  private val memberCleanups = mutable.Map.empty[String, List[Int]]

  /** The evidence parameters of version `f` of a member at `types`, after its witnesses and tables: one for each type
    * that needs a cleanup, under its key. A capability writes no `Cleanup of T` for a type parameter `T` of its
    * member's own, so every version takes it, whether or not its body cleans one (`spec/compilation_model.md` CM4.3).
    */
  private[backend] def cleanupParams(f: String, types: List[Type]): List[(String, Var)] =
    val taken = types.zipWithIndex.filter((t, _) => !isRow(t) && needsCleanup(t))
    if taken.nonEmpty then memberCleanups(f) = taken.map(_._2)
    taken.flatMap((t, _) => cleanupSlot(t)).map(slot => slot.key -> evidenceVar(slot))

  /** How many evidence parameters version `f` of a member takes ([[cleanupParams]]). */
  private[backend] def cleanupCount(f: String): Int = memberCleanups.get(f).fold(0)(_.size)

  private def cleanupSlot(t: Type): Option[EvidenceSlot] =
    for
      e <- cleanupEffect
      key <- cleanupKey(t)
    yield EvidenceSlot(key, e, List(t), "cleanup")

  /** The evidence that version `f` of a member takes, called at `types` ([[cleanupParams]]). */
  private[backend] def memberEvidence(f: String, types: List[Type], sc: Scope, at: Span): (List[Atom] => Expr) => Expr =
    cleanupsOf(memberCleanups.getOrElse(f, Nil).map(types), sc, at)

  /** A closure that cleans a value, for each of `types`: one that does nothing where `sc` cannot clean such a value, as
    * the analysis then shows that none is cleaned.
    */
  private[backend] def cleanupsOf(types: List[Type], sc: Scope, at: Span)(k: List[Atom] => Expr): Expr =
    types match
      case Nil       => k(Nil)
      case t :: more =>
        val next = (c: Atom) => cleanupsOf(more, sc, at)(cs => k(c :: cs))
        if needsCleanup(t) && evidenced(t, sc) then
          val row = EffectRow(cleanupEffect.toList.map(EffectBound(_, List(t))))
          withCleanupEvidence(row, sc, at)(held => next(held.evidence(cleanupKey(t).get)))
        else closure(List(typed(fresh("owned", ctype(t, at)), t, at)), Expr.Ret(Atom.UnitC), CType.Unit)(next)

  /** Whether `sc` holds the evidence that cleaning a `t` needs, as [[cleanupValue]] does it. */
  private def evidenced(t: Type, sc: Scope, seen: Set[Type] = Set.empty): Boolean =
    seen(t) || !needsCleanup(t) || cleanupKey(t).exists(sc.evidence.contains) || !isTypeParam(t) && (
      if released(t) || importedRelease(t).isDefined then !releaseEvidenceMissing(t, sc)
      else
        dataOf(t).exists((d, args) =>
          symbols.variantsOf(d).forall(v => fieldTypes(d, args, v.id).forall(evidenced(_, sc, seen + t)))
        )
    )

  private val maxReleaseDepth = 16

  private def tooDeep(t: Type, remaining: Int = maxReleaseDepth): Boolean =
    remaining == 0 || t.children.exists(tooDeep(_, remaining - 1))

  /** A release may request its own cleanup evidence, directly or through another release. Bind the closure
    * before lowering its body so that such a request uses the current closure.
    */
  private def cleanupClosure(t: Type, sc: Scope, at: Span, building: Underway)(k: Var => Expr): Expr =
    val x = typed(fresh("owned", ctype(t, at)), t, at)
    val recursive =
      for
        rel <- releaseMember
        if releaseRowOf(rel, t).effects.exists(e => isCleanupEffect(e.sym))
        key <- cleanupKey(t)
      yield key -> fresh("cleanup", CType.Boxed)
    val inner = recursive.fold(sc)(binding => sc.copy(evidence = sc.evidence + binding))
    closure(
      List(x),
      cleanupValue(x, t, inner, at, building)(Expr.Ret(Atom.UnitC)),
      CType.Unit,
      self = recursive.map(_._2),
      diag = Some(s"cleanup @ ${diagLocation(at)}")
    )(k)

  /** The payloads suppressed on the failure an abortive clause caught, which it owns (Rule Q7.6.b): by the variable
    * holding the last of those failures, the instances the clause releases with their payload types (tagged ids), and
    * the other instances of the program whose payloads need a release.
    */
  private[backend] val obligationPlans = mutable.Map.empty[String, (List[(Atom, Type)], List[Atom])]

  private[backend] def obligation(a: Atom): Boolean = a match
    case v: Var => obligationPlans.contains(v.name)
    case _      => false

  /** The table of the ownership analysis, when the unit went through the quantity phase. */
  private[backend] lazy val ownershipTable: Option[OwnershipTable] =
    Option.when(unit.quantities.isDefined)(OwnershipTable.of(unit))

  /** Release the suppressed payloads the clause of `base` owns ([[obligationPlans]]), the last suppressed first, each
    * once and each attempted whatever the others do: a failure of one is kept and the
    * later ones are attached to it as suppressed, as for the fields of a value ([[structural]]). Entered with no abort
    * pending ([[cleanupGuarded]]), by a closure that calls itself for the rest, so that the payloads its own releases
    * suppress go on with the outgoing failure, to the clause that receives it.
    */
  private def releaseObligations(base: Var, sc: Scope, at: Span)(rest: Expr): Expr =
    val (owed, orphans) = obligationPlans(base.name)
    val b = typed(fresh("owed", base.ctype), entryType, at)
    val before = typed(fresh("owed", base.ctype), entryType, at)
    val self = fresh("release", CType.Boxed)
    def unit(rhs: Rhs, next: Expr) = Expr.Let(fresh("rt", CType.Unit), rhs, next)
    def test(id: Atom, yes: Expr, no: Expr): Expr =
      val (is, out) = (fresh("is", CType.Bool), fresh("res", CType.Unit))
      Expr.Let(
        is,
        Rhs.Call("fx_suppressed_is", List(b, id), runtime = true),
        Expr.Let(out, Rhs.If(is, yes, no), Expr.Ret(out))
      )
    def take(t: Type): Expr =
      val x = typed(fresh("owed", ctype(t, at)), t, at)
      received(x, t, Rhs.Call("fx_suppressed_payload", List(b), runtime = true))(
        cleanupValue(x, t, sc, at)(Expr.Ret(Atom.UnitC))
      )
    val dropped = unit(Rhs.Call("fx_suppressed_plain", List(b), runtime = true), Expr.Ret(Atom.UnitC))
    val orphan = unit(Rhs.Call("fx_suppressed_orphan", Nil, runtime = true), Expr.Ret(Atom.UnitC))
    val one = owed.foldRight(orphans.foldRight(dropped)((id, no) => test(id, orphan, no)))((o, no) =>
      test(o._1, take(o._2), no)
    )
    val step =
      caught(CType.Unit)(_ => one)(_ =>
        setAside(k =>
          Expr.Let(
            before,
            Rhs.Call("fx_suppressed_next", List(b), runtime = true),
            unit(Rhs.CallClosure(self, List(before)), k(Atom.UnitC))
          )
        )(Expr.Ret(Atom.UnitC))
      )
    val more = fresh("more", CType.Bool)
    val res = fresh("res", CType.Unit)
    val body = Expr.Let(
      more,
      Rhs.Call("fx_suppressed_any", List(b), runtime = true),
      Expr.Let(res, Rhs.If(more, step, Expr.Ret(Atom.UnitC)), Expr.Ret(res))
    )
    closure(List(b), body, CType.Unit, self = Some(self), diag = Some(s"suppressed payloads @ ${diagLocation(at)}"))(
      c =>
        Expr.Let(fresh("cleaned", CType.Unit), Rhs.CallClosure(c, List(base)), rest)
    )

  /** Clean `a`, of type `t`, then `rest`. `building` holds the structural closures being built ([[Underway]]). */
  private[backend] def cleanupValue(a: Atom, t: Type, sc: Scope, at: Span, building: Underway = Map.empty)(
      rest: Expr
  ): Expr =
    def call(rhs: Rhs) = Expr.Let(fresh("cleaned", CType.Unit), rhs, rest)
    def byEvidence(missing: => String) = cleanupKey(t).flatMap(sc.evidence.get) match
      case Some(ev) => call(Rhs.CallClosure(ev, List(a)))
      case None     =>
        problems += problem(DiagCode.B002, at, missing)
        rest
    def release(f: String, ws: List[Atom]) =
      releaseEvidence(t, sc, at, building)(ev => call(Rhs.Call(f, ws ++ ev :+ a, runtime = false)))
    lazy val external = importedRelease(t)
    a match
      case v: Var if obligationPlans.contains(v.name) => releaseObligations(v, sc, at)(rest)
      case _ if !needsCleanup(t)                      => rest
      case _ if building.contains(t)                  => call(Rhs.CallClosure(building(t), List(a)))
      case _ if isTypeParam(t)                        =>
        byEvidence(s"no `Cleanup of ${symbols.render(t)}` evidence is available to clean an owned value")
      case _ if (released(t) || external.isDefined) && releaseEvidenceMissing(t, sc) =>
        /** A clone of generic code at a concrete `X` holds the caller's `Cleanup of X` closure but, for an open row
          * (`T is Resource of E`), not the release row's evidence: the closure carries it.
          */
        byEvidence(s"no evidence is available to release ${symbols.render(t)}")
      case _ if external.isDefined =>
        val (name, own, args) = external.get
        val open = dataOf(t).exists((d, _) => flat && openData(Type.TypeRef(d, own)).isDefined)
        val passed = (v: Atom) =>
          releaseEvidence(t, sc, at, building)(ev =>
            call(Rhs.Call(name, hiddenAt(bodyHidden(own), own, args) ++ ev :+ v, runtime = true))
          )

        /** The package knows no argument of the type, so it takes a value in a slot. */
        if open && !a.tpe.slot then
          val w = fresh("w", CType.Witness)
          val s = fresh("slot", CType.Slot(w.name))
          Expr.Let(w, Rhs.Move(witnessAtom(t)), Expr.Let(s, Rhs.Move(a), passed(s)))
        else passed(a)
      case _ if released(t) =>
        (dataOf(t), releaseMember) match
          case (Some((d, dargs)), Some(rel)) =>
            val (f, ws) = member(d, dargs, None, releaseAbortsAtParam(d))(dataBody(rel)(d, _, _))
            release(f, ws)
          case (_, Some(rel)) =>
            directBody(t, rel, Nil, Type.UnitType) match
              case Some((f, ws)) => release(f, ws)
              case None          => unsupportedThen(at, s"the cleanup of ${symbols.render(t)}", rest)
          case _ => rest
      case _ => structural(t, sc, at, building)(c => call(Rhs.CallClosure(c, List(a))))

  /** What is left of `budget` after one unit per node of `t`, negative once spent: the counting stops there. */
  private def budgetLeft(t: Type, budget: Int): Int =
    t.children.foldLeft(budget - 1)((left, c) => if left < 0 then left else budgetLeft(c, left))

  /** A closure cleaning a value of data type or tuple `t` field by field, in reverse field order, calling itself for
    * a field of type `t`. Every field is attempted even when an earlier one fails ([[cleanupGuarded]]): the first
    * failure leaves the closure, with the later ones attached to it as suppressed. Exact recursive edges have already
    * reused their closure in [[cleanupValue]]; a changing instantiation can instead generate infinitely many distinct
    * closures, with exponentially growing field types, so both are bounded before instantiating the next layer.
    */
  private def structural(t: Type, sc: Scope, at: Span, outer: Underway)(k: Var => Expr): Expr =
    if outer.size >= 64 || budgetLeft(t, 4096) < 0 then
      unsupportedThen(at, "structural cleanup beyond the recursive type expansion limit", Expr.Ret(Atom.UnitC))
    else
      dataOf(t) match
        case None => unsupportedThen(at, s"the cleanup of ${symbols.render(t)}", k(fresh("none", CType.Boxed)))
        case Some((d, args)) =>
          val x = typed(fresh("owned", ctype(t, at)), t, at)
          val self = fresh("cleanup", CType.Boxed)
          val inner = outer.updated(t, self)
          val body =
            val branches = perVariant(d, args, x, at) { (_, loaded) =>
              loaded.filter((ft, _) => needsCleanup(ft)).reverse match
                case Nil                  => Expr.Ret(Atom.UnitC)
                case (ft, v) :: Nil       => cleanupValue(v, ft, sc, at, inner)(Expr.Ret(Atom.UnitC))
                case (ft, v) :: following =>
                  /** A cleanup closure is entered with no abort pending, so the first field (the tail of a `Cons`)
                    * needs no suspension, only a boundary: the kept failures stay one deep however long the list.
                    */
                  caught(CType.Unit)(k => cleanupValue(v, ft, sc, at, inner)(k(Atom.UnitC)))(_ =>
                    cleanupGuarded(following.reverse.map(_.swap), sc, at, inner)(Expr.Ret(Atom.UnitC))
                  )
            }
            switch(x, branches, CType.Unit)
          closure(
            List(x),
            body,
            CType.Unit,
            self = Some(self),
            diag = Some(s"cleanup of ${symbols.render(t)} @ ${diagLocation(at)}")
          )(k)

  /** Lower `body` as its own function under a `Catch` boundary, as a `handle` subject is: an abort inside it returns
    * here with a zero of `rt`, so that the cleanup after it still runs.
    */
  private[backend] def caught(rt: CType)(body: K => Expr)(after: Var => Expr): Expr =
    val code = s"${Cleanups.protect}${ids.next()}"
    val lowered = owner.withValue(code)(body(Expr.Ret(_)))
    val params = captures(lowered, Nil)
    fns(code) = Fn(code, params, rt, lowered)
    val r = fresh("protected", rt)
    Expr.Let(r, Rhs.Catch(code, params), after(r))

  /** Test for an abort that a cleanup kept aside and is pending again ([[Cleanups.rejoin]]), then `rest`. */
  private[backend] def rejoin(rest: Expr): Expr =
    Expr.Let(fresh("rt", CType.Unit), Rhs.Call(Cleanups.rejoin, Nil, runtime = true), rest)

  /** `cleanup`, [[caught]], with a pending failure kept aside, then `rest`. The first failure
    * wins: the runtime suppresses on it the one the cleanup let escape (`fx_abort_resume`).
    */
  private def setAside(cleanup: K => Expr)(rest: Expr): Expr =
    aside(after => caught(CType.Unit)(cleanup)(_ => after))(rest)

  /** `code`, given what follows it, with a pending failure kept aside, then `rest`. */
  private[backend] def aside(code: Expr => Expr)(rest: Expr): Expr =
    val kept = fresh("kept", CType.Boxed)
    val resumed =
      Expr.Let(fresh("rt", CType.Unit), Rhs.Call(Cleanups.resume, List(kept), runtime = true), rest)
    Expr.Let(kept, Rhs.Call(Cleanups.suspend, Nil, runtime = true), code(resumed))

  /** Clean `acquired` (in acquisition order), last first, each attempted once whatever the others do: with a pending
    * abort kept aside, and as its own function under `Catch`, so that a failing cleanup neither stops the next one nor
    * replaces the pending abort. The first failure wins; the runtime attaches each later one to it as suppressed, in
    * occurrence order (`fx_abort_resume`). `building`: as for [[cleanupValue]], inside a structural closure.
    */
  private[backend] def cleanupGuarded(
      acquired: List[(Atom, Type)],
      sc: Scope,
      at: Span,
      building: Underway = Map.empty
  )(
      after: Expr
  ): Expr =
    acquired.reverse.foldRight(after) { case ((a, t), acc) =>
      setAside(k => cleanupValue(a, t, sc, at, building)(k(Atom.UnitC)))(acc)
    }

object Cleanups:
  val releasePrefix = "$release$"

  /** What the name of code begins with that runs under a boundary for the cleanups after it ([[Cleanups.caught]]). */
  val protect = "protect."

  /** An owner bound to `v`, of type `t`, introduced by `binder`, that the code moves at `sites` (identifiers, or field
    * selections that move one part) and not before: until then an abort cleans what it still owns
    * ([[CleanupPlacement.untilMoved]]).
    */
  final case class Pending(binder: Tree, sites: List[Tree], v: Atom, t: Type)

  /** One value that a receiver of several takes ([[CleanupPlacement.inTurn]]), of type `tpe`, made by `make` at `at`.
    * `waits`: it needs a cleanup until the receiver has it. `quiet`: making it aborts nowhere. `takes`: the waiting value
    * that making it hands over.
    */
  final case class Step(
      tpe: Type,
      at: Span,
      make: (Atom => Expr) => Expr,
      waits: Boolean = false,
      quiet: Boolean = false,
      takes: Option[Atom] = None
  )

  /** The boundary a call or operator that moves an earlier owner puts around the call alone, after its operands:
    * `late`, the pending owners acquired after the moved one and live across the call, cleaned if the callee aborts.
    * The operands' own boundaries clean them, before the moved owner, if an operand aborts. `rt`: the call's Core
    * type. Placed once, by identity ([[CleanupPlacement.protectedArgs]]).
    */
  final class AtCall(val late: List[Pending], val rt: CType, val at: Span)

  val suspend = "fx_abort_suspend"
  val resume = "fx_abort_resume"

  /** A no-op after which [[Aborts]] tests for an abort, as after a call: one a cleanup kept aside is pending again. */
  val rejoin = "fx_abort_rejoin"
