package fixed.specificity

import fixed.ast.*
import fixed.core.*
import fixed.diagnostics.{DiagCode, Diagnostic, Severity, TextEdit}
import fixed.qtt.Quantified
import fixed.source.{SourceFile, Span}
import fixed.typer.*

/** Policy controlling advisory `W119` parameter-specificity diagnostics. */
enum SpecificityMode:
  case Off, Default, All

/** Advisory `W119` parameter-specificity analysis (`docs/plans/parameter-specificity.md`).
  *
  * Runs after typing, totality, props and ownership checks succeed, proposes verified more general
  * signatures for overly specific parameters (unused capabilities in intersections and primitives
  * used solely through capability members), and never alters the real compilation state.
  */
object ParameterSpecificity:

  private val layoutCaps = Set("LittleEndian")

  def apply(unit: Quantified, mode: SpecificityMode, trials: Trials): List[Diagnostic] =
    if mode == SpecificityMode.Off || unit.hasErrors || unit.diagnostics.exists(_.code == DiagCode.T005) then Nil
    else
      unit.typing.filter(_ => unit.quantities.isDefined).toList
        .flatMap(analyzeUnit(unit, _, mode, trials)).sortBy(_.span.start)

  final private[specificity] case class FnTarget(
      src: SourceFile,
      mode: SpecificityMode,
      state: TyperState,
      fn: Trees.FnDecl,
      fnId: SymbolId,
      isSelfRec: Boolean
  ):
    def valueParams: List[Denotation] =
      state.symbols.membersOf(fnId).filter(_.kind == SymKind.ValueParam).toList

  private[specificity] object CallSite:
    def unapply(t: Tree): Option[(Tree, List[Tree])] = t match
      case Trees.Apply(callee, args, _) => Some((callee, args))
      case Trees.Pipe(lhs, rhs, _)      =>
        rhs match
          case Trees.Apply(c, as, _) => Some((c, lhs :: as))
          case other                 => Some((other, List(lhs)))
      case _ => None

  final private[specificity] case class CandidateGroup(
      paramIndices: List[Int],
      primarySpan: Span,
      origTypeLabel: String,
      neededLabel: String,
      reason: String,
      edits: List[TextEdit]
  )

  final private case class CallInfo(externalCalls: Map[SymbolId, Int], escaping: Set[SymbolId])

  private def analyzeUnit(
      unit: Quantified,
      state: TyperState,
      mode: SpecificityMode,
      trials: Trials
  ): List[Diagnostic] =
    val topFns = unit.items.collect { case f: Trees.FnDecl => f }
    val fnByName = topFns.flatMap(f =>
      state.symbols.scope.get(f.name).filter(state.symbols(_).kind == SymKind.Fn).map(id => f.name -> id)
    ).toMap
    val mutualRec = mutuallyRecursive(state.calls, fnByName.values.toSet)
    val callInfo = scanCalls(unit.items, fnByName)
    val (_, diags) = topFns.foldLeft((0, List.empty[Diagnostic])) { case ((spent, acc), fn) =>
      if spent >= SpecificityVerify.maxVerificationsPerUnit then (spent, acc)
      else
        fnByName.get(fn.name) match
          case Some(fnId) if eligible(mode, fn, fnId, mutualRec, callInfo) =>
            val target = FnTarget(
              fn.span.file.getOrElse(unit.source),
              mode,
              state,
              fn,
              fnId,
              state.calls.contains(fnId -> fnId)
            )
            val groups = intersectionGroups(target) ++ SpecificityFlow.primitiveGroups(target)
            val (nextSpent, verified) = groups.foldLeft((spent, List.empty[Diagnostic])) {
              case ((used, found), g) =>
                if used >= SpecificityVerify.maxVerificationsPerUnit then (used, found)
                else if SpecificityVerify.verify(unit, fn, g.edits, trials) then
                  (used + 1, buildDiagnostic(unit, fn, g) :: found)
                else (used + 1, found)
            }
            (nextSpent, acc ++ verified.reverse)
          case _ => (spent, acc)
    }
    diags

  private def eligible(
      mode: SpecificityMode,
      fn: Trees.FnDecl,
      fnId: SymbolId,
      mutualRec: Set[SymbolId],
      callInfo: CallInfo
  ): Boolean =
    val generatesCap = fn.returnType.exists { case _: Trees.CapType => true; case _ => false }
    val hasBasicShape =
      fn.body.isDefined && fn.returnType.isDefined && fn.params.nonEmpty && !fn.isConstant && fn.fip.isEmpty &&
        fn.name != "main" && fn.span != Span.NoSpan && !fn.span.file.exists(_.library) && !generatesCap &&
        fn.params.forall(p => p.default.isEmpty && !p.binding.isConsume)
    val allowedVisibility = mode == SpecificityMode.All || !fn.isPublic
    val hasKnownCaller =
      mode == SpecificityMode.All || callInfo.externalCalls.getOrElse(fnId, 0) > 0
    hasBasicShape && allowedVisibility && hasKnownCaller && !mutualRec(fnId) && !callInfo.escaping(fnId)

  private def mutuallyRecursive(calls: Set[(SymbolId, SymbolId)], topIds: Set[SymbolId]): Set[SymbolId] =
    val edges = calls.filter((a, b) => topIds(a) && topIds(b)).groupMap(_._1)(_._2)
    def reaches(start: SymbolId): Set[SymbolId] =
      @scala.annotation.tailrec
      def loop(work: List[SymbolId], seen: Set[SymbolId]): Set[SymbolId] =
        work match
          case Nil       => seen
          case h :: tail =>
            val next = edges.getOrElse(h, Set.empty).filterNot(seen)
            loop(next.toList ++ tail, seen ++ next)
      loop(edges.getOrElse(start, Set.empty).toList, Set.empty)
    topIds.filter(a => reaches(a).exists(b => b != a && reaches(b).contains(a)))

  private def scanCalls(items: List[Tree], fnByName: Map[String, SymbolId]): CallInfo =
    def recordCall(info: CallInfo, owner: Option[SymbolId], callee: SymbolId): CallInfo =
      if owner.contains(callee) then info
      else info.copy(externalCalls = info.externalCalls.updated(callee, info.externalCalls.getOrElse(callee, 0) + 1))

    def walkCallee(callee: Tree, shadowed: Set[String], owner: Option[SymbolId], info: CallInfo): CallInfo =
      Trees.bare(callee) match
        case Trees.Ident(n, _) if !shadowed(n) && fnByName.contains(n) => recordCall(info, owner, fnByName(n))
        case other                                                     => walk(other, shadowed, owner, info)

    def walk(t: Tree, shadowed: Set[String], owner: Option[SymbolId], info: CallInfo): CallInfo =
      t match
        case CallSite(callee, args) =>
          args.foldLeft(walkCallee(callee, shadowed, owner, info))((acc, a) => walk(a, shadowed, owner, acc))
        case Trees.Ident(n, _) if !shadowed(n) && fnByName.contains(n) =>
          info.copy(escaping = info.escaping + fnByName(n))
        case b: Trees.Block      => walkStmts(b.stmts, shadowed, owner, info)
        case d: Trees.DoExpr     => walkStmts(d.stmts, shadowed, owner, info)
        case l: Trees.LambdaExpr => walk(l.body, shadowed ++ l.params.map(_.name), owner, info)
        case f: Trees.FnDecl     =>
          val innerOwner = if owner.isEmpty then fnByName.get(f.name) else owner
          f.body.fold(info)(walk(_, shadowed ++ f.params.map(_.name), innerOwner, info))
        case m: Trees.MatchExpr =>
          val i1 = walk(m.scrutinee, shadowed, owner, info)
          m.cases.foldLeft(i1) { (acc, c) =>
            val bound = shadowed ++ patternBinders(c.pattern)
            walk(c.body, bound, owner, c.guard.fold(acc)(walk(_, bound, owner, acc)))
          }
        case h: Trees.HandleExpr =>
          val i1 = walk(h.subject, shadowed, owner, info)
          val i2 = h.operationClauses.foldLeft(i1)((acc, c) =>
            walk(c.body, shadowed ++ c.params.flatMap(patternBinders), owner, acc)
          )
          h.returnClause.fold(i2)(r => walk(r.body, shadowed ++ patternBinders(r.param), owner, i2))
        case other => Trees.children(other).foldLeft(info)((acc, c) => walk(c, shadowed, owner, acc))

    def walkStmts(stmts: List[Tree], shadowed: Set[String], owner: Option[SymbolId], info: CallInfo): CallInfo =
      stmts match
        case Nil                        => info
        case (l: Trees.LetExpr) :: rest =>
          walkStmts(rest, shadowed ++ patternBinders(l.pattern), owner, walk(l.init, shadowed, owner, info))
        case (d: Trees.DoBind) :: rest =>
          walkStmts(rest, shadowed ++ patternBinders(d.pattern), owner, walk(d.expr, shadowed, owner, info))
        case (f: Trees.FnDecl) :: rest =>
          val nextShadow = shadowed + f.name
          walkStmts(rest, nextShadow, owner, walk(f, nextShadow, owner, info))
        case h :: rest =>
          walkStmts(rest, shadowed, owner, walk(h, shadowed, owner, info))

    items.foldLeft(CallInfo(Map.empty, Set.empty))((acc, item) => walk(item, Set.empty, None, acc))

  private[specificity] def resolveTopFn(
      symbols: SymbolTable,
      callee: Tree,
      shadowed: String => Boolean
  ): Option[SymbolId] =
    Trees.bare(callee) match
      case Trees.Ident(name, _) if !shadowed(name) => symbols.scope.get(name).filter(symbols(_).kind == SymKind.Fn)
      case _                                       => None

  private[specificity] def isSameParamIdent(fn: Trees.FnDecl, arg: Tree, idx: Int): Boolean =
    idx < fn.params.size &&
      (Trees.bare(arg) match
        case Trees.Ident(n, _) => n == fn.params(idx).name
        case _                 => false)

  private[specificity] def boundCapIds(state: TyperState, tp: SymbolId): List[SymbolId] =
    Members.expandAliases(state.symbols, Members.boundsOf(state, tp)).collect { case Type.CapRef(c, _, _) => c }

  private[specificity] def patternBinders(p: Tree): Set[String] =
    p match
      case Trees.BinderPat(n, _)                   => Set(n)
      case Trees.TuplePat(es, _)                   => es.flatMap(patternBinders).toSet
      case Trees.DataVariantPat(_, _, fs, _)       => fs.toList.flatten.flatMap(patternBinders).toSet
      case Trees.StructDestructurePat(_, fs, _, _) => fs.flatMap(f => patternBinders(f._2)).toSet
      case Trees.OrPat(l, r, _)                    => patternBinders(l) ++ patternBinders(r)
      case _                                       => Set.empty

  /** Rule 1: detect unused capabilities in intersection bounds (expanding aliases for analysis only). */
  private def intersectionGroups(target: FnTarget): List[CandidateGroup] =
    val symbols = target.state.symbols
    val paramSyms = target.valueParams
    val byTp = paramSyms.zipWithIndex.flatMap { (ps, idx) =>
      ps.info match
        case Type.TypeRef(tp, Nil) if symbols(tp).kind == SymKind.TypeParam => Some(tp -> (ps.id, idx))
        case _                                                              => None
    }.groupMap(_._1)(_._2)

    val orderedTps = paramSyms.flatMap { ps =>
      ps.info match
        case Type.TypeRef(tp, Nil) if byTp.contains(tp) => Some(tp)
        case _                                          => None
    }.distinct

    orderedTps.flatMap { tp =>
      val members = byTp(tp)
      val paramIndices = members.map(_._2)
      val paramIds = members.map(_._1).toSet
      val summands = Members.expandAliases(symbols, Members.boundsOf(target.state, tp))
      val capSummands = summands.collect { case c: Type.CapRef => c }
      val refSummands = summands.collect { case r: Type.RefinementType => r }
      val allSimple = summands.sizeIs >= 2 && capSummands.size + refSummands.size == summands.size &&
        capSummands.forall(_.names.isEmpty)
      val isExternalFormat =
        target.mode != SpecificityMode.All && capSummands.exists(c => layoutCaps(symbols.preludeName(c.sym)))
      if !allSimple || isExternalFormat || (target.isSelfRec && !selfCallsKeepParams(target.fn, paramIndices)) then None
      else
        val usage = collectIntersectionUsage(target, tp, paramIds)
        if usage.pinned || (usage.usedCaps.isEmpty && usage.usedMethods.isEmpty) then None
        else
          val kept = selectKeptSummands(target.state, capSummands, refSummands, usage.usedCaps)
          val dropped = capSummands.filterNot(kept.contains)
          if dropped.isEmpty || kept.isEmpty || !kept.forall(nameable(symbols, _)) then None
          else
            val keptCapsStr = kept.map(renderTypeForSource(symbols, _)).mkString(" + ")
            val isAnon = symbols(tp).name.startsWith("is ")
            val targetParam =
              if isAnon then Some(target.fn.params(paramIndices.head))
              else
                paramIndices.map(target.fn.params).find(_.typeAnn match {
                  case _: Trees.NamedAlias => true; case _ => false
                })
            targetParam.map { tpParam =>
              val cleanSpan = trimmedTypeSpan(target.src, tpParam.typeAnn.span)
              val replacement = if isAnon then s"is $keptCapsStr" else s"${symbols(tp).name} is $keptCapsStr"
              val droppedStr = dropped.map(renderTypeForSource(symbols, _)).mkString(" + ")
              val reason =
                if usage.usedMethods.nonEmpty then
                  s"only uses ${formatWordList(usage.usedMethods)}; $droppedStr is unused"
                else s"$droppedStr is unused"
              CandidateGroup(
                paramIndices = paramIndices,
                primarySpan = cleanSpan,
                origTypeLabel = rawTypeText(target.src, cleanSpan, tpParam.typeAnn),
                neededLabel = keptCapsStr,
                reason = reason,
                edits = List(TextEdit(cleanSpan, replacement))
              )
            }
    }

  final private case class InterUsage(usedCaps: Set[SymbolId], usedMethods: List[String], pinned: Boolean)

  private def collectIntersectionUsage(
      target: FnTarget,
      tp: SymbolId,
      paramIds: Set[SymbolId]
  ): InterUsage =
    val state = target.state
    val symbols = state.symbols
    val tpType = Type.TypeRef(tp, Nil)
    val refCaps = refinementRequiredCaps(state, target.fnId, paramIds)
    def addOp(cap: Option[SymbolId], acc: InterUsage) =
      cap.fold(acc.copy(pinned = true))(c => acc.copy(usedCaps = acc.usedCaps + c))

    target.fn.body.toList.flatMap(Trees.subtrees).foldLeft(InterUsage(refCaps, Nil, pinned = false)) { (acc, tree) =>
      if acc.pinned then acc
      else
        tree match
          case Trees.Ascribed(e, tpe, _)
              if !(tpe match { case _: (Trees.Lane | Trees.Built) => true; case _ => false }) &&
                state.typeOf(e).contains(tpType) =>
            acc.copy(pinned = true)
          case m: Trees.MethodCall if state.typeOf(m.receiver).contains(tpType) =>
            recordCapResolution(state, m, acc)
          case s: Trees.StaticCall =>
            state.types.qualified(s) match
              case Some(mc) if state.typeOf(mc.receiver).contains(tpType) => recordCapResolution(state, s, acc)
              case None if state.staticSelf(s).contains(tpType)           => recordCapResolution(state, s, acc)
              case _                                                      => acc
          case Trees.BinOp(op, l, r, _) if state.typeOf(l).contains(tpType) || state.typeOf(r).contains(tpType) =>
            addOp(binOpCap(symbols, op), acc)
          case Trees.UnaryOp(op, a, _) if state.typeOf(a).contains(tpType) =>
            addOp(unaryOpCap(symbols, op), acc)
          case CallSite(callee, args) =>
            checkCallArgs(target, callee, args, tpType, acc)
          case _ => acc
    }

  private def recordCapResolution(state: TyperState, call: Tree, acc: InterUsage): InterUsage =
    state.types.resolution(call) match
      case Some(Resolution.CapMember(_, memberId)) =>
        val root = state.members.identity(memberId)
        val cap = state.symbols(root).owner
        val mName = state.symbols(root).name
        val methods = if acc.usedMethods.contains(mName) then acc.usedMethods else acc.usedMethods :+ mName
        acc.copy(usedCaps = acc.usedCaps + cap, usedMethods = methods)
      case _ => acc.copy(pinned = true)

  private def checkCallArgs(
      target: FnTarget,
      callee: Tree,
      args: List[Tree],
      tpType: Type,
      acc: InterUsage
  ): InterUsage =
    val state = target.state
    val matchingPositions = args.zipWithIndex.filter((a, _) => state.typeOf(a).contains(tpType))
    if matchingPositions.isEmpty then acc
    else
      val symbols = state.symbols
      resolveTopFn(symbols, callee, _ => false) match
        case Some(cid) if cid == target.fnId =>
          if matchingPositions.forall((a, i) => isSameParamIdent(target.fn, a, i)) then acc
          else acc.copy(pinned = true)
        case Some(cid) if symbols.preludeName(cid) == "inspect" => acc
        case Some(cid)                                          =>
          val cParams = Members.paramTypes(symbols(cid).info)
          matchingPositions.foldLeft(acc) { case (cur, (_, idx)) =>
            if cur.pinned then cur
            else
              cParams.lift(idx) match
                case Some(Type.TypeRef(cp, Nil)) if symbols(cp).kind == SymKind.TypeParam =>
                  cur.copy(usedCaps = cur.usedCaps ++ boundCapIds(state, cp))
                case _ => cur.copy(pinned = true)
          }
        case None => acc.copy(pinned = true)

  private def refinementRequiredCaps(state: TyperState, fnId: SymbolId, paramIds: Set[SymbolId]): Set[SymbolId] =
    val symbols = state.symbols
    val holders = fnId :: symbols.membersOf(fnId).filter(_.kind == SymKind.ValueParam).map(_.id).toList
    holders.flatMap(symbols.refinementsOf).flatMap { r =>
      val genParams = Members.paramTypes(symbols(r.generator).info)
      r.valueArgs.zip(genParams).collect {
        case (SymbolicTerm.BoundVar(sym), Type.TypeRef(cp, Nil))
            if paramIds(sym) && symbols(cp).kind == SymKind.TypeParam =>
          boundCapIds(state, cp)
      }.flatten
    }.toSet

  private def selectKeptSummands(
      state: TyperState,
      capSummands: List[Type.CapRef],
      refSummands: List[Type.RefinementType],
      usedCaps: Set[SymbolId]
  ): List[Type] =
    val symbols = state.symbols
    val resourceCap = Resources.resourceCap(symbols)
    def reachesResource(c: SymbolId) = resourceCap.exists(r => state.members.closure(c).contains(r.toInt))
    def isMarker(c: SymbolId) = MemberTables.methods(symbols, c).isEmpty
    val markers =
      capSummands.filter(c => isMarker(c.sym) && usedCaps.exists(u => state.members.closure(c.sym).contains(u.toInt)))
    val resources = capSummands.filter(c => reachesResource(c.sym))
    val direct = capSummands.filter(c => usedCaps.contains(c.sym))
    val base = (markers ++ resources ++ direct).distinct
    val uncovered = usedCaps.filterNot(u => base.exists(c => state.members.closure(c.sym).contains(u.toInt)))
    val extra = uncovered.toList.flatMap(u => capSummands.filter(c => state.members.closure(c.sym).contains(u.toInt)))
    val chosen = (base ++ extra).toSet
    capSummands.filter(chosen) ++ refSummands

  private def binOpCap(symbols: SymbolTable, op: Trees.BinOperator): Option[SymbolId] =
    import Trees.BinOperator.*
    val name = op match
      case Add | Sub | Mul | Div | Mod => "Numeric"
      case Eq | Neq                    => "Eq"
      case Lt | Gt                     => "StrictPartialOrd"
      case Le | Ge                     => "PartialOrd"
      case And | Or                    => "Boolean"
    symbols.prelude.get(name)

  private def unaryOpCap(symbols: SymbolTable, op: Trees.UnaryOperator): Option[SymbolId] =
    val name = op match
      case Trees.UnaryOperator.Neg => "Numeric"
      case Trees.UnaryOperator.Not => "Boolean"
    symbols.prelude.get(name)

  private[specificity] def selfCallsKeepParams(fn: Trees.FnDecl, paramIndices: List[Int]): Boolean =
    val indexSet = paramIndices.toSet
    fn.body.toList.flatMap(Trees.subtrees).forall {
      case Trees.Apply(callee, args, _) =>
        Trees.bare(callee) match
          case Trees.Ident(name, _) if name == fn.name =>
            indexSet.forall(i => args.lift(i).exists(isSameParamIdent(fn, _, i)))
          case _ => true
      case _ => true
    }

  private[specificity] def nameable(symbols: SymbolTable, t: Type): Boolean =
    t match
      case Type.CapRef(sym, args, names) =>
        names.isEmpty && symbols.scope.get(symbols(sym).name).contains(sym) && args.forall(nameable(symbols, _))
      case Type.TypeRef(sym, args) =>
        (symbols(sym).kind == SymKind.TypeParam || symbols.scope.get(symbols(sym).name).contains(sym)) &&
        args.forall(nameable(symbols, _))
      case _: Type.PrimType | Type.UnitType | Type.NeverType => true
      case Type.TupleType(es)                                => es.forall(nameable(symbols, _))
      case Type.IsBound(bs)                                  => bs.forall(nameable(symbols, _))
      case _: Type.RefinementType                            => true
      case _                                                 => false

  private[specificity] def renderTypeForSource(symbols: SymbolTable, t: Type): String =
    def renderArgs(as: List[Type]): String = as match
      case Nil      => ""
      case a :: Nil =>
        val rendered = renderTypeForSource(symbols, a)
        if rendered.exists(ch => ch == ' ' || ch == '+' || ch == '>') then s" of ($rendered)"
        else s" of $rendered"
      case many => many.map(renderTypeForSource(symbols, _)).mkString(" of (", ", ", ")")
    t match
      case Type.CapRef(sym, args, _) => symbols(sym).name + renderArgs(args)
      case Type.TypeRef(sym, args)   => symbols(sym).name + renderArgs(args)
      case Type.TupleType(es)        => es.map(renderTypeForSource(symbols, _)).mkString("(", ", ", ")")
      case Type.IsBound(bs)          => bs.map(renderTypeForSource(symbols, _)).mkString("is ", " + ", "")
      case other                     => symbols.render(other)

  /** Trim parser lookahead punctuation (trailing `,`, `)`, `=`, comments, whitespace) from a type span. */
  private[specificity] def trimmedTypeSpan(src: SourceFile, span: Span): Span =
    val limit = span.end.min(src.length)
    @scala.annotation.tailrec
    def scan(i: Int, depth: Int, lastTokenEnd: Int): Int =
      if i >= limit then lastTokenEnd
      else
        val ch = src.content.charAt(i)
        if ch == '(' || ch == '{' then scan(i + 1, depth + 1, i + 1)
        else if ch == ')' || ch == '}' then
          if depth > 0 then scan(i + 1, depth - 1, i + 1)
          else lastTokenEnd
        else if depth == 0 && (ch == ',' || ch == '=') then lastTokenEnd
        else if ch == '/' && i + 1 < limit && src.content.charAt(i + 1) == '/' then
          val nl = src.content.indexOf('\n', i + 2)
          if nl < 0 || nl >= limit then lastTokenEnd else scan(nl + 1, depth, lastTokenEnd)
        else if ch.isWhitespace then scan(i + 1, depth, lastTokenEnd)
        else scan(i + 1, depth, i + 1)
    val end = scan(span.start, 0, span.start).max(span.start)
    Span(span.start, end, span.file)

  private def rawTypeText(src: SourceFile, span: Span, typeTree: Tree): String =
    if span.end <= src.length && span.length > 0 then
      src.slice(span.start, span.end).replaceAll("\\s+", " ").trim
    else
      typeTree match
        case Trees.TypeRef(n, None, _) => n
        case Trees.PrimitiveType(n, _) => n
        case Trees.NamedAlias(n, _, _) => n
        case _                         => "its declared type"

  private def buildDiagnostic(unit: Quantified, fn: Trees.FnDecl, g: CandidateGroup): Diagnostic =
    val src = fn.span.file.getOrElse(unit.source)
    val paramNames = formatWordList(g.paramIndices.map(fn.params(_).name))
    val origLabel =
      if g.primarySpan.end <= src.length then
        src.slice(g.primarySpan.start, g.primarySpan.end).replaceAll("\\s+", " ").trim
      else g.origTypeLabel
    val msg = s"${fn.name} fixes $paramNames to $origLabel but only requires ${g.neededLabel}"
    val suggestedSig = renderSuggestedHeader(src, fn, g.edits)
    val hint = s"${g.reason}\nsuggested signature\n$suggestedSig"
    Diagnostic(Severity.Warning, DiagCode.W119, g.primarySpan, msg, Some(hint), g.edits)

  private def renderSuggestedHeader(src: SourceFile, fn: Trees.FnDecl, edits: List[TextEdit]): String =
    val bodyStart = fn.body.map(_.span.start).getOrElse(fn.span.end)
    val rawSlice = src.slice(fn.span.start, bodyStart)
    val headerEnd = rawSlice.lastIndexOf('=') match
      case i if i > 0 => fn.span.start + i
      case _          => bodyStart
    val rawHeader = src.slice(fn.span.start, headerEnd)
    val relEdits =
      edits.map(e => TextEdit(Span(e.span.start - fn.span.start, e.span.end - fn.span.start), e.replacement))
    SpecificityVerify.applyEdits(rawHeader, relEdits).getOrElse(rawHeader).trim

  private[specificity] def formatWordList(words: List[String]): String =
    words.reverse match
      case Nil          => ""
      case List(a)      => a
      case last :: init => s"${init.reverse.mkString(", ")} and $last"
