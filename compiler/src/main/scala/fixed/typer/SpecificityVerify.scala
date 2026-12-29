package fixed.typer

import java.util.concurrent.ConcurrentHashMap

import fixed.CompilationUnit
import fixed.ast.*
import fixed.backend.{EffectfulConstants, StagedConstants}
import fixed.core.*
import fixed.parsing.Parser
import fixed.prover.{Obligation, Props, PropsLock, Result}
import fixed.qtt.QuantityPhase
import fixed.util.{ArtifactJson, SourceFile, TextEdit}

/** Isolated verification of `W119` parameter-specificity candidates (`docs/plans/parameter-specificity.md` §2).
  *
  * Each candidate signature edit is applied to an in-memory scratch copy of the unit and compiled through parsing,
  * typing, totality, props, quantities and ownership with no disk writes, lock updates or state shared back to the
  * real compilation.
  */
private[typer] object SpecificityVerify:

  /** Maximum number of isolated candidate verifications per compilation unit. */
  val maxVerificationsPerUnit: Int = 32

  private val maxCacheEntries = 2048
  private val cache = ConcurrentHashMap[String, java.lang.Boolean]()

  /** Apply non-overlapping `edits` to `content`, returning the rewritten text. */
  def applyEdits(content: String, edits: List[TextEdit]): Option[String] =
    val ordered = edits.sortBy(_.span.start)
    val valid = ordered.forall(e => e.span.start >= 0 && e.span.end <= content.length) &&
      ordered.zip(ordered.drop(1)).forall((a, b) => a.span.end <= b.span.start)
    Option.when(valid) {
      ordered.reverse.foldLeft(content) { (acc, e) =>
        acc.substring(0, e.span.start) + e.replacement + acc.substring(e.span.end)
      }
    }

  /** Whether applying `edits` to `fn` in `orig` preserves typing, callers, resolutions, effects, totality, props,
    * quantities and ownership. Only standalone files can reuse a cached result. A caller or capability
    * implementation in a sibling file or dependency can change while the edited file stays identical.
    */
  def verify(orig: CompilationUnit, fn: Trees.FnDecl, edits: List[TextEdit]): Boolean =
    val targetFile = fn.span.file.getOrElse(orig.source)
    applyEdits(targetFile.content, edits).exists { edited =>
      if orig.packageName.nonEmpty || orig.externalModules.nonEmpty || orig.items.exists(_.span.file.isDefined) then
        runTrial(orig, targetFile, fn, edited)
      else
        val key = ArtifactJson.sha256(
          s"${targetFile.path}|${fn.name}|${orig.proverSteps}|${orig.constantSteps}|${orig.requireProved}|${targetFile.content}|$edited"
        )
        Option(cache.get(key)) match
          case Some(cached) => cached.booleanValue
          case None         =>
            val ok = runTrial(orig, targetFile, fn, edited)
            if cache.size < maxCacheEntries then
              val _ = cache.put(key, java.lang.Boolean.valueOf(ok))
            ok
    }

  private def runTrial(orig: CompilationUnit, targetFile: SourceFile, fn: Trees.FnDecl, edited: String): Boolean =
    parseScratch(orig, targetFile, edited).exists { (scratchSource, scratchTree) =>
      val goalMap = orig.goals.toMap
      val scratchProver: (Obligation, Long) => Result = (ob, budget) =>
        goalMap.get(PropsLock.key(ob)).filter(_.steps <= budget).getOrElse(orig.prover(ob, budget))
      val start = CompilationUnit(
        source = scratchSource,
        tree = Some(scratchTree),
        proverSteps = orig.proverSteps,
        constantSteps = orig.constantSteps,
        requireProved = orig.requireProved,
        noPropCache = true,
        prover = scratchProver,
        externalModules = orig.externalModules,
        packageName = orig.packageName,
        externalNeeds = orig.externalNeeds,
        parameterSpecificity = SpecificityMode.Off
      )
      val trial = List(StagedConstants, TyperPhase, Props, QuantityPhase, EffectfulConstants).foldLeft(start)((u, p) =>
        if u.hasErrors then u else p.run(u)
      )
      !trial.hasErrors && checkEquivalence(orig, trial, fn.name)
    }

  private def parseScratch(
      orig: CompilationUnit,
      targetFile: SourceFile,
      edited: String
  ): Option[(SourceFile, Trees.CompilationUnit)] =
    val multiFile = orig.items.exists(_.span.file.isDefined)
    if !multiFile then
      val sf = new SourceFile("<specificity-check>", edited, library = false, tagged = false)
      val parsed = Parser.parse(sf)
      Option.when(!parsed.diagnostics.exists(_.isError)) {
        val cu = parsed.tree match
          case c: Trees.CompilationUnit => c
          case other                    => Trees.CompilationUnit(List(other), other.span)
        (sf, cu)
      }
    else
      val files = orig.items.flatMap(_.span.file).distinctBy(_.path)
      val parsed = files.map { sf =>
        val content = if sf.path == targetFile.path then edited else sf.content
        val copy = new SourceFile(s"<specificity>/${sf.path}", content, library = false, tagged = true)
        Parser.parse(copy)
      }
      Option.when(parsed.forall(r => !r.diagnostics.exists(_.isError))) {
        val merged = parsed.flatMap { r =>
          r.tree match
            case Trees.CompilationUnit(items, _) => items
            case other                           => List(other)
        }
        val anchor = new SourceFile("<specificity-check>", edited, library = false, tagged = true)
        (anchor, Trees.CompilationUnit(merged, fixed.util.Span.NoSpan))
      }

  private def checkEquivalence(orig: CompilationUnit, trial: CompilationUnit, targetName: String): Boolean =
    (orig.typing, trial.typing, orig.quantities, trial.quantities) match
      case (Some(os), Some(ts), Some(oq), Some(tq)) =>
        noNewWarnings(orig, trial) &&
        sameProps(orig, trial) &&
        sameFunctions(orig, trial, os, ts, oq, tq, targetName)
      case _ => false

  private def noNewWarnings(orig: CompilationUnit, trial: CompilationUnit): Boolean =
    def counts(u: CompilationUnit) =
      u.diagnostics.filterNot(_.isError).groupMapReduce(d => (d.code, d.message))(_ => 1)(_ + _)
    val origCounts = counts(orig)
    counts(trial).forall((k, n) => n <= origCounts.getOrElse(k, 0))

  private def sameProps(orig: CompilationUnit, trial: CompilationUnit): Boolean =
    orig.props.map(v => (v.name, v.status)) == trial.props.map(v => (v.name, v.status))

  private def sameFunctions(
      orig: CompilationUnit,
      trial: CompilationUnit,
      os: TyperState,
      ts: TyperState,
      oq: fixed.qtt.QuantityTable,
      tq: fixed.qtt.QuantityTable,
      targetName: String
  ): Boolean =
    val origFns = orig.items.collect { case f: Trees.FnDecl => f.name -> f }.toMap
    val trialFns = trial.items.collect { case f: Trees.FnDecl => f.name -> f }.toMap
    origFns.keySet == trialFns.keySet &&
    origFns.forall { (name, ofn) =>
      val tfn = trialFns(name)
      val oId = os.symbols.scope.get(name)
      val tId = ts.symbols.scope.get(name)
      (oId, tId) match
        case (Some(oi), Some(ti)) =>
          val rowOk = visibleEffects(os.symbols, oi) == visibleEffects(ts.symbols, ti)
          val bodyOk = (ofn.body, tfn.body) match
            case (Some(ob), Some(tb)) if name == targetName =>
              matchTrees(os, ts, oq, tq, ob, tb, isTarget = true)
            case (Some(ob), Some(tb)) =>
              matchTrees(os, ts, oq, tq, ob, tb, isTarget = false)
            case (None, None) => true
            case _            => false
          val ownOk = sameOwnership(os.symbols, ts.symbols, oq.ownership, tq.ownership, oi, ti, name == targetName)
          val instOk = name != targetName || instantiatesOriginal(os, ts, oi, ti)
          rowOk && bodyOk && ownOk && instOk
        case _ => false
    }

  private def visibleEffects(symbols: SymbolTable, fnId: SymbolId): List[String] =
    val ownParams = symbols.typeParamsOf(fnId).toSet
    val cleanup = Resources.cleanupEffect(symbols)
    symbols(fnId).info.writtenFunction match
      case Type.ArrowType(_, _, fx) =>
        symbols.writtenRow(fx).filterNot(e =>
          cleanup.contains(e.sym) && e.args.exists {
            case Type.TypeRef(p, Nil) => ownParams.contains(p)
            case _                    => false
          }
        ).map(renderEffect(symbols, _)).sorted
      case _ => Nil

  private def renderEffect(symbols: SymbolTable, e: EffectBound): String =
    if e.args.isEmpty then symbols(e.sym).name
    else s"${symbols(e.sym).name}(${e.args.map(symbols.render).mkString(", ")})"

  private def sameOwnership(
      os: SymbolTable,
      ts: SymbolTable,
      oo: fixed.qtt.OwnershipTable,
      to: fixed.qtt.OwnershipTable,
      oi: SymbolId,
      ti: SymbolId,
      isTarget: Boolean
  ): Boolean =
    (oo.summaryOf(oi), to.summaryOf(ti)) match
      case (Some(a), Some(b)) =>
        val effectsMatch = a.cleanupEffects.map(renderEffect(os, _)).sorted ==
          b.cleanupEffects.map(renderEffect(ts, _)).sorted
        val suppressedMatch = a.suppresses.map((e, t) => (renderEffect(os, e), os.render(t))).sorted ==
          b.suppresses.map((e, t) => (renderEffect(ts, e), ts.render(t))).sorted
        if isTarget then effectsMatch && suppressedMatch
        else effectsMatch && suppressedMatch && a.returnsOwned == b.returnsOwned && a.params == b.params
      case (None, None) => true
      case _            => false

  private def matchTrees(
      os: TyperState,
      ts: TyperState,
      oq: fixed.qtt.QuantityTable,
      tq: fixed.qtt.QuantityTable,
      a: Tree,
      b: Tree,
      isTarget: Boolean
  ): Boolean =
    if a.getClass != b.getClass then false
    else
      val resolutionOk = sameResolution(os, ts, os.types.resolution(a), ts.types.resolution(b))
      val typeOk =
        if !isTarget then sameType(os, ts, a, b)
        else
          a match
            case _: (Trees.IntLit | Trees.FloatLit) => sameType(os, ts, a, b)
            case _                                  => true
      val handlerOk = (a, b) match
        case (ha: Trees.HandleExpr, hb: Trees.HandleExpr)           => oq.handler(ha) == tq.handler(hb)
        case (ca: Trees.OperationClause, cb: Trees.OperationClause) => oq.clauseVerified(ca) == tq.clauseVerified(cb)
        case _                                                      => true
      val ac = Trees.children(a)
      val bc = Trees.children(b)
      resolutionOk && typeOk && handlerOk && ac.size == bc.size &&
      ac.lazyZip(bc).forall((x, y) => matchTrees(os, ts, oq, tq, x, y, isTarget))

  private def sameType(os: TyperState, ts: TyperState, a: Tree, b: Tree): Boolean =
    (os.typeOf(a), ts.typeOf(b)) match
      case (Some(ta), Some(tb)) => canonicalType(os.symbols, ta) == canonicalType(ts.symbols, tb)
      case (None, None)         => true
      case _                    => false

  /** Canonical string of `t` with capability alias sums expanded and deduplicated so `is Image` and
    * `is Image + RandomAccess of (f32, u64)` compare equal when `Image` already includes `RandomAccess`.
    */
  private def canonicalType(symbols: SymbolTable, t: Type): String =
    def go(u: Type): Type = u match
      case Type.IsBound(bs) =>
        val expanded = Members.expandAliases(symbols, bs).map(go)
        val unique = expanded.distinctBy(symbols.render).sortBy(symbols.render)
        Type.IsBound(unique)
      case Type.TypeRef(id, Nil) if symbols(id).kind == SymKind.TypeParam && symbols(id).name.startsWith("is ") =>
        go(symbols(id).info)
      case other => other.mapChildren(go)
    symbols.render(go(t))

  private def sameResolution(
      os: TyperState,
      ts: TyperState,
      ra: Option[Resolution],
      rb: Option[Resolution]
  ): Boolean =
    (ra, rb) match
      case (None, None)                                                     => true
      case (Some(Resolution.Arith(o1, z1)), Some(Resolution.Arith(o2, z2))) => o1 == o2 && z1 == z2
      case (Some(Resolution.Field(v1, i1)), Some(Resolution.Field(v2, i2))) =>
        i1 == i2 && os.symbols(v1).name == ts.symbols(v2).name
      case (Some(Resolution.DerivedFold(d1, p1)), Some(Resolution.DerivedFold(d2, p2))) =>
        p1 == p2 && os.symbols(d1).name == ts.symbols(d2).name
      case (Some(Resolution.NestedFn(f1)), Some(Resolution.NestedFn(f2))) =>
        os.symbols(f1).name == ts.symbols(f2).name
      case (Some(Resolution.Intrinsic(n1)), Some(Resolution.Intrinsic(n2)))       => n1 == n2
      case (Some(Resolution.UnprovedUnfold), Some(Resolution.UnprovedUnfold))     => true
      case (Some(Resolution.CapMember(_, m1)), Some(Resolution.CapMember(_, m2))) =>
        val r1 = os.members.identity(m1)
        val r2 = ts.members.identity(m2)
        val (d1, d2) = (os.symbols(r1), ts.symbols(r2))
        val (c1, c2) = (os.symbols(d1.owner), ts.symbols(d2.owner))
        d1.name == d2.name && c1.name == c2.name &&
        os.symbols.preludeName(d1.owner) == ts.symbols.preludeName(d2.owner)
      case _ => false

  /** Verify that instantiating `ti` at `oi`'s original parameter types satisfies every bound and yields `oi`'s
    * original return type.
    */
  private def instantiatesOriginal(
      os: TyperState,
      ts: TyperState,
      oi: SymbolId,
      ti: SymbolId
  ): Boolean =
    (os.symbols(oi).info.writtenFunction, ts.symbols(ti).info.writtenFunction) match
      case (Type.ArrowType(oLhs, oRhs, _), Type.ArrowType(_, _, _)) =>
        val (ts1, inst) = Members.instantiate(
          ts,
          ts.symbols(ti).info.writtenFunction,
          Members.Subst(scala.collection.immutable.IntMap.empty, Set(ti))
        )
        inst match
          case Type.ArrowType(tLhs, tRhs, _) =>
            val oParams = Members.params(oLhs)
            val tParams = Members.params(tLhs)
            oParams.size == tParams.size && {
              val mapped = oParams.map(mapType(os.symbols, ts1.symbols, _))
              if mapped.exists(_.isEmpty) then true
              else
                val unified = tParams.zip(mapped.flatten).foldLeft(Option(ts1)) {
                  case (Some(st), (tp, op)) => st.tryUnify(tp, op)
                  case (None, _)            => None
                }
                unified.exists { st =>
                  val expectedRet = os.symbols.render(oRhs)
                  val actualRet = st.symbols.render(st.unifier.zonk(tRhs))
                  expectedRet == actualRet ||
                  mapType(os.symbols, st.symbols, oRhs).exists(st.tryUnify(tRhs, _).isDefined)
                }
            }
          case _ => false
      case _ => false

  private def mapType(from: SymbolTable, to: SymbolTable, t: Type): Option[Type] =
    t match
      case p: Type.PrimType   => Some(p)
      case Type.UnitType      => Some(Type.UnitType)
      case Type.NeverType     => Some(Type.NeverType)
      case Type.TupleType(es) => sequence(es.map(mapType(from, to, _))).map(Type.TupleType(_))
      case Type.IsBound(bs)   => sequence(bs.map(mapType(from, to, _))).map(Type.IsBound(_))
      case Type.TypeRef(id, args) if from(id).kind == SymKind.TypeParam =>
        Some(Type.IsBound(Members.expandAliases(from, Members.boundsOf(from, id))))
          .flatMap(mapType(from, to, _))
      case Type.TypeRef(id, args)       => mapNamed(from, to, id, args)(Type.TypeRef(_, _))
      case Type.CapRef(id, args, names) => mapNamed(from, to, id, args)(Type.CapRef(_, _, names))
      case _                            => None

  private def mapNamed(from: SymbolTable, to: SymbolTable, id: SymbolId, args: List[Type])(
      build: (SymbolId, List[Type]) => Type
  ): Option[Type] =
    val name = from(id).name
    for
      tid <- to.scope.get(name).orElse(to.prelude.get(name.stripPrefix("prelude.")))
      mArgs <- sequence(args.map(mapType(from, to, _)))
    yield build(tid, mArgs)

  private def sequence[A](xs: List[Option[A]]): Option[List[A]] =
    xs.foldRight(Option(List.empty[A])) { (opt, acc) =>
      for
        h <- opt
        t <- acc
      yield h :: t
    }
