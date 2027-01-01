package fixed.qtt

import fixed.ast.{ResumptionKind, Tree, Trees}
import fixed.core.*
import fixed.diagnostics.*
import fixed.source.Span
import fixed.typer.{
  ClauseInfo, MemberBodies, Members, OperationCall, Ranges, Resolution, Satisfaction, Stdlib, TyperPhase, TyperState,
  Unfolding
}

import LinearSupport.{isInt, patternNames, shadowNames}

final private class LinearChecker(unit: Quantified, symbols: SymbolTable, typing: TyperState):
  import LinearEffects.OpKey

  private val declaredLinear: Set[SymbolId] = LinearEffects.declaredLinear(unit, symbols)
  private val contracts: Map[(SymbolId, String), ResumptionKind] =
    LinearEffects.declaredContracts(unit, symbols)
  private val diags = scala.collection.mutable.ArrayBuffer.empty[Diagnostic]
  private val inferredOps = scala.collection.mutable.Set.empty[OpKey]

  /** The operations with a clause that is not a direct tail resume: another clause of theirs says nothing of these. */
  private val generalOps = scala.collection.mutable.Set.empty[(SymbolId, String)]
  private val verifiedClauses = java.util.IdentityHashMap[Tree, java.lang.Boolean]()
  private val excludedCache = java.util.IdentityHashMap[Tree, java.lang.Boolean]()
  private val summaries = new LinearSummaryEngine

  private lazy val factsLane: Span => Boolean =
    val props = unit.props
    span => props.exists(p => p.span == span && p.status.counts)

  private val operationCalls = java.util.IdentityHashMap[Trees.StaticCall, OperationCall]()
  typing.operations.foreach(o => operationCalls.put(o.call, o): Unit)

  private val declsById: Map[SymbolId, Trees.FnDecl] = Stdlib.functions(unit.tree, symbols)

  /** Effect instances with an abortive operation: a call in their row may transfer control out. */
  private val abortiveEffects: Set[SymbolId] =
    symbols.denotations.collect {
      case d if d.kind == SymKind.Effect && actions(d.id).exists(Members.abortive(symbols, d.id, _)) => d.id
    }.toSet

  private def actions(effect: SymbolId): List[String] =
    symbols.membersOf(effect).filter(_.kind == SymKind.Operation).map(_.name).toList

  private def nonAbortiveActions(effect: SymbolId): List[String] =
    actions(effect).filterNot(Members.abortive(symbols, effect, _))

  private def effectName(e: EffectBound): String =
    symbols.render(Type.TypeRef(e.sym, e.args))

  private def pathExcluded(t: Tree): Boolean =
    Option(excludedCache.get(t)).map(_.booleanValue).getOrElse {
      val ex = unit.typing.exists(s =>
        s.contextOf(t).exists(ctx => Ranges.pathUnreachable(unit, s, ctx, t.span, factsLane))
      )
      excludedCache.put(t, ex): Unit
      ex
    }

  private def zonk(t: Type): Type = typing.unifier.zonk(t)

  private def effectArgs(e: EffectBound): List[Type] = e.args.map(zonk)

  private def argsKey(args: List[Type]): String = LinearEffects.argsKey(symbols, args)

  private def opKey(info: ClauseInfo): OpKey =
    LinearEffects.key(info.effect, argsKey(info.args.map(zonk)), info.op)

  private def opKey(call: OperationCall): Option[OpKey] =
    val present = call.signature match
      case Type.ArrowType(_, _, fx) => fx.effects.exists(_.sym == call.effect)
      case _                        => false
    Option.when(present) {
      val args = LinearEffects.effectArgsOf(call.signature, call.effect)
      LinearEffects.key(call.effect, argsKey(args.map(zonk)), call.call.method)
    }

  /** A declared linear operation has a public contract (Rule E3.5.c); an ordinary one is usable
    * before a resume only under evidence this expression lexically carries (Rule E3.5.b).
    */
  private def declaredLinearOp(effect: SymbolId, op: String): Boolean =
    declaredLinear.contains(effect) || contracts.get((effect, op)).contains(ResumptionKind.Linear)

  private def opSafe(key: OpKey, ctx: Ctx): Boolean =
    declaredLinearOp(key._1, key._3) || ctx.evidence.contains(key)

  private def rowIssues(fx: EffectRow, at: Span, ctx: Ctx): List[Issue] =
    /** The functions that an unnamed row variable speaks of are arguments, looked at where they are given. */
    symbols.writtenRow(fx).flatMap { e =>
      val name = effectName(e)
      if symbols(e.sym).kind == SymKind.TypeParam then
        List(Issue(at, s"has an unresolved general effect `$name`"))
      else if symbols.prelude.getOrElse("Diverge", SymbolId(-1)) == e.sym then
        List(Issue(at, "may diverge (`Diverge`)"))
      else
        val abortive = abortiveEffects.contains(e.sym)
        val abortIssue =
          if abortive && !ctx.abortive.contains(e.sym) then List(Issue(at, s"has residual abortive effect `$name`"))
          else Nil
        val nonAbortive = nonAbortiveActions(e.sym)
        val unresolved =
          if nonAbortive.isEmpty then Nil
          else
            val ak = argsKey(effectArgs(e))
            val bad = nonAbortive.filterNot(op => opSafe(LinearEffects.key(e.sym, ak, op), ctx))
            if bad.isEmpty then Nil
            else List(Issue(at, s"has unresolved general effect `$name` (operation `${bad.head}`)"))
        abortIssue ++ unresolved
    }

  private def arrowOf(t: Tree): Option[Type.ArrowType] =
    unit.typeOf(t).map(_.function) match
      case Some(a: Type.ArrowType) => Some(a)
      case _                       => None

  private def callRowIssues(callee: Tree, at: Span, ctx: Ctx): List[Issue] =
    arrowOf(callee).fold(List.empty[Issue])(a => rowIssues(a.fx, at, ctx))

  private def typeRow(t: Type, at: Span, ctx: Ctx): List[Issue] = t.writtenFunction match
    case Type.ArrowType(_, _, fx) => rowIssues(fx, at, ctx)
    case _                        => Nil

  private def isFloat(t: Type): Boolean = zonk(t) match
    case Type.PrimType(n) => Set("f32", "f64")(n)
    case _                => false

  private def preludeFn(name: String): Option[SymbolId] =
    symbols.prelude.get(name)

  private def topVal(name: String, prelude: Boolean): Set[Target] =
    symbols.scopeFor(prelude).get(name).filter(symbols(_).kind == SymKind.Fn)
      .map(id => Set[Target](FnTarget(id, prelude))).getOrElse(Set(UnknownTarget))

  private def valOf(t: Tree, ctx: Ctx): Set[Target] =
    Trees.bare(t) match
      case l: Trees.LambdaExpr =>
        summaries.registerClosure(l, ctx.env, ctx.session)
      case Trees.Ident(n, _) =>
        ctx.env.get(n).getOrElse(topVal(n, ctx.prelude))
      case _ => Set(UnknownTarget)

  private def letCtx(l: Trees.LetExpr, ctx: Ctx): Ctx =
    val names = patternNames(l.pattern)
    if names.size == 1 then ctx.copy(env = ctx.env.updated(names.head, valOf(l.init, ctx)))
    else shadowNames(ctx, names)

  private def withSelf(f: Trees.FnDecl, env: Map[String, Set[Target]]): Map[String, Set[Target]] =
    env.updated(f.name, Set[Target](ClosureTarget(summaries.treeId(f))))

  private def stmtEnv(stmts: List[Tree], ctx: Ctx): (List[Issue], Ctx) =
    stmts.foldLeft((List.empty[Issue], ctx)) { case ((issues, c), stmt) =>
      stmt match
        case l: Trees.LetExpr =>
          val here = safeExpr(l.init, c)
          (issues ++ here, letCtx(l, c))
        case f: Trees.FnDecl =>
          val v = summaries.registerClosure(f, withSelf(f, c.env), c.session)
          (issues, c.copy(env = c.env.updated(f.name, v)))
        case Trees.DoBind(p, e, _) =>
          val here = safeExpr(e, c)
          (issues ++ here, shadowNames(c, patternNames(p)))
        case other =>
          (issues ++ safeExpr(other, c), c)
    }

  private def safeNoResume(t: Tree, ctx: Ctx): List[Issue] = safeExpr(t, ctx)

  /** The issues of the member that numeric literal `l` calls at the type `tpe`, which is no primitive one. */
  private def literalIssues(l: Tree, tpe: Type, ctx: Ctx): List[Issue] =
    for
      call <- MemberBodies.literal(l).toList
      cap <- symbols.prelude.get(call.cap).toList
      m <- symbols.membersOf(cap).find(_.name == call.member).toList
      issue <- typeRow(symbols(m.id).info, l.span, ctx) ++ methodBodyIssues(tpe, cap, m.id, Nil, ctx, l.span)
    yield issue

  private def safeExpr(t: Tree, ctx: Ctx): List[Issue] =
    t match
      case l: Trees.IntLit =>
        val tpe = zonk(unit.typeOf(l).getOrElse(Type.UnitType))
        if isInt(tpe, zonk) then
          tpe match
            case Type.PrimType(n) =>
              val (bits, signed) = n match
                case "i8"  => (8, true)
                case "i16" => (16, true)
                case "i32" => (32, true)
                case "i64" => (64, true)
                case "u8"  => (8, false)
                case "u16" => (16, false)
                case "u32" => (32, false)
                case _     => (64, false)
              val fits = if signed then l.value >= -(BigInt(1) << (bits - 1)) && l.value < (BigInt(1) << (bits - 1))
              else l.value >= 0 && l.value < (BigInt(1) << bits)
              checkedIssues(l, ctx, overflow = !fits, zero = false)
            case _ => Nil
        else if tpe == Type.UnitType || tpe == Type.NeverType then Nil
        else if isFloat(tpe) then Nil
        else literalIssues(l, tpe, ctx)
      case l: Trees.FloatLit =>
        val tpe = zonk(unit.typeOf(l).getOrElse(Type.UnitType))
        if isFloat(tpe) then Nil else literalIssues(l, tpe, ctx)
      case _: (Trees.StringLit | Trees.CharLit | Trees.BoolLit | Trees.UnitLit) => Nil
      case _: Trees.Ident                                                       => Nil
      case Trees.Ascribed(e, _, _)                                              => safeExpr(e, ctx)
      case Trees.TupleExpr(es, _)                                               => es.flatMap(safeExpr(_, ctx))
      case Trees.ListExpr(es, _)                                                => es.flatMap(safeExpr(_, ctx))
      case Trees.StructLit(_, fs, _) => fs.flatMap((_, e) => safeExpr(e, ctx))
      case Trees.Block(stmts, _)     =>
        val (here, _) = stmtEnv(stmts, ctx)
        here
      case l: Trees.LetExpr =>
        safeExpr(l.init, ctx)
      case Trees.DoExpr(stmts, _) =>
        val (here, _) = stmtEnv(stmts, ctx)
        here
      case Trees.IfExpr(c, a, b, _) =>
        safeExpr(c, ctx) ++
          (if pathExcluded(a) then Nil else safeExpr(a, ctx)) ++
          (if pathExcluded(b) then Nil else safeExpr(b, ctx))
      case m: Trees.MatchExpr =>
        safeExpr(m.scrutinee, ctx) ++ m.cases.flatMap { c =>
          val cc = shadowNames(ctx, patternNames(c.pattern))
          c.guard.toList.flatMap(safeExpr(_, cc)) ++
            (if pathExcluded(c.body) then Nil else safeExpr(c.body, cc))
        }
      case _: Trees.LambdaExpr   => Nil
      case Trees.Resume(_, span) =>
        List(Issue(span, "resumes before the clause's tail position"))
      case u: Trees.Unreachable =>
        if pathExcluded(u) then Nil else List(Issue(u.span, "may panic (`unreachable`)"))
      case h: Trees.HandleExpr => safeHandle(h, ctx)
      case _: Trees.FnDecl     => Nil
      case a: Trees.Apply      => safeApply(a.fn, a.args, a, ctx)
      case p: Trees.Pipe       =>
        val (fn, args) = p.rhs match
          case Trees.Apply(f, as, _) => (f, p.lhs :: as)
          case other                 => (other, List(p.lhs))
        safeApply(fn, args, p, ctx)
      case m: Trees.MethodCall => safeMethod(m, ctx)
      case s: Trees.StaticCall => safeStatic(s, ctx)
      case b: Trees.BinOp      => safeBinOp(b, ctx)
      case u: Trees.UnaryOp    => safeUnaryOp(u, ctx)
      case other               => Trees.children(other).flatMap(safeExpr(_, ctx))

  private def safeBinOp(b: Trees.BinOp, ctx: Ctx): List[Issue] =
    import Trees.BinOperator.*
    val operands = safeExpr(b.lhs, ctx) ++ safeExpr(b.rhs, ctx)
    if b.op == And || b.op == Or then operands
    else
      val tpe = zonk(unit.typeOf(b.lhs).getOrElse(Type.UnitType))
      val method = b.op match
        case Eq | Neq => Some(("Eq", "eq"))
        case Lt | Gt  => Some(("StrictPartialOrd", "lt"))
        case Le | Ge  => Some(("PartialOrd", "le"))
        case op       => MemberBodies.operators.get(op).map("Numeric" -> _)
      val checks =
        if isInt(tpe, zonk) && Set(Add, Sub, Mul, Div, Mod)(b.op) then
          val recorded = unit.resolutionOf(b).collect { case Resolution.Arith(o, z) => (o, z) }
          val (overflow, zero) = recorded.getOrElse((true, Set(Div, Mod)(b.op)))
          checkedIssues(b, ctx, overflow, zero)
        else if isFloat(tpe) then Nil
        else
          method.toList.flatMap { (capName, memberName) =>
            val cap = symbols.prelude(capName)
            val mid = symbols.membersOf(cap).find(_.name == memberName).map(_.id)
            mid.toList.flatMap { m =>
              val row = typeRow(symbols(m).info, b.span, ctx)
              val body = operatorBodyIssues(tpe, cap, m, capName, memberName, ctx, b.span)
              row ++ body
            }
          }
      operands ++ checks

  private def safeUnaryOp(u: Trees.UnaryOp, ctx: Ctx): List[Issue] =
    val operand = safeExpr(u.operand, ctx)
    val tpe = zonk(unit.typeOf(u.operand).getOrElse(Type.UnitType))
    if u.op == Trees.UnaryOperator.Not then operand
    else if isInt(tpe, zonk) then
      val overflow = unit.resolutionOf(u) match
        case Some(Resolution.Arith(o, _)) => o
        case _                            => true
      operand ++ checkedIssues(u, ctx, overflow, zero = false)
    else if MemberBodies.literal(u).isDefined then operand
    else
      val cap = symbols.prelude("Numeric")
      val mid = symbols.membersOf(cap).find(_.name == "negate").map(_.id)
      val row = mid.toList.flatMap(m => typeRow(symbols(m).info, u.span, ctx))
      val body = mid.toList.flatMap(m => methodBodyIssues(tpe, cap, m, Nil, ctx, u.span))
      operand ++ row ++ body

  private def checkedIssues(t: Tree, ctx: Ctx, overflow: Boolean, zero: Boolean): List[Issue] =
    if pathExcluded(t) then Nil
    else
      List(
        Option.when(overflow)("Overflow"),
        Option.when(zero)("DivideByZero")
      ).flatten.flatMap { name =>
        preludeFn(name).filterNot(ctx.abortive.contains).map { _ =>
          Issue(t.span, s"may abort with effect `$name`")
        }
      }

  private def safeApply(fn: Tree, args: List[Tree], at: Tree, ctx: Ctx): List[Issue] =
    val calleeIssues = safeExpr(fn, ctx)
    val argIssues = args.flatMap(safeExpr(_, ctx))
    val row = callRowIssues(fn, at.span, ctx)
    val actuals = args.map(a => valOf(a, ctx))
    val targets = valOf(fn, ctx)
    val bodyIssues = targets.toList.flatMap {
      case FnTarget(id, prelude) => analyzeTop(id, prelude, ctx, actuals)
      case ClosureTarget(id)     => analyzeClosure(id, ctx, actuals, fn.span)
      case UnknownTarget         => List(Issue(fn.span, "calls an unknown callback or function value"))
    }
    calleeIssues ++ argIssues ++ row ++ bodyIssues

  private def safeCallbackArg(arg: Tree, ctx: Ctx): List[Issue] =
    val row = callRowIssues(arg, arg.span, ctx)
    val targets = valOf(arg, ctx)
    val body = targets.toList.flatMap {
      case FnTarget(id, prelude) => analyzeTop(id, prelude, ctx, Nil)
      case ClosureTarget(id)     => analyzeClosure(id, ctx, Nil, arg.span)
      case UnknownTarget         => List(Issue(arg.span, "invokes an unknown callback"))
    }
    row ++ body

  private def analyzeTop(
      id: SymbolId,
      prelude: Boolean,
      ctx: Ctx,
      actuals: List[Set[Target]]
  ): List[Issue] =
    declsById.get(id) match
      case None       => Nil
      case Some(decl) =>
        if prelude then Nil
        else analyzeDecl(decl, ctx, actuals)

  private def analyzeClosure(
      id: Int,
      ctx: Ctx,
      actuals: List[Set[Target]],
      at: Span
  ): List[Issue] =
    summaries.treeOf(id) match
      case decl: Trees.FnDecl    => analyzeDecl(decl, ctx, actuals)
      case lam: Trees.LambdaExpr => analyzeLambda(lam, ctx, actuals)
      case _                     => List(Issue(at, "calls an unresolved closure"))

  private def paramBindings(names: List[String], actuals: List[Set[Target]]): List[(String, Set[Target])] =
    names.zipWithIndex.map { (name, i) =>
      name -> actuals.lift(i).getOrElse(Set(UnknownTarget))
    }

  private def summarize(
      key: StateKey,
      bindings: List[(String, Set[Target])],
      body: Tree,
      at: Span,
      ctx: Ctx,
      captures: Boolean
  ): List[Issue] =
    summaries.enterState(key, bindings, ctx.session, at) { state =>
      val env =
        (if captures then summaries.captureSnapshot(ctx.session, key.tree) else Map.empty[String, Set[Target]]) ++
          summaries.bindingSnapshot(state)
      val inner =
        Ctx(env, prelude = key.prelude, evidence = key.evidence, abortive = key.abortive, session = ctx.session)
      safeExpr(body, inner)
    }

  private def analyzeDecl(
      decl: Trees.FnDecl,
      ctx: Ctx,
      actuals: List[Set[Target]]
  ): List[Issue] =
    decl.body match
      case None       => Nil
      case Some(body) =>
        val key = StateKey(summaries.treeId(decl), ctx.evidence, ctx.abortive, prelude = false)
        summarize(key, paramBindings(decl.params.map(_.name), actuals), body, body.span, ctx, captures = true)

  private def analyzeLambda(
      lam: Trees.LambdaExpr,
      ctx: Ctx,
      callbacks: List[Set[Target]]
  ): List[Issue] =
    val key = StateKey(summaries.treeId(lam), ctx.evidence, ctx.abortive, ctx.prelude)
    summarize(key, paramBindings(lam.params.map(_.name), callbacks), lam.body, lam.span, ctx, captures = true)

  private def clauseIssues(
      c: Trees.OperationClause,
      info: ClauseInfo,
      ctx: Ctx,
      fresh: Boolean
  ): List[Issue] =
    val cc0 = shadowNames(ctx, c.params.flatMap(patternNames))
    val cc = if fresh then summaries.freshClauseCtx(cc0) else cc0
    val check = () =>
      if Members.abortive(symbols, info.effect, info.op) then safeExpr(c.body, cc)
      else clauseBodyIssues(c.body, cc)
    if fresh then summaries.runFixpoint(cc.session, c.body.span)(check())
    else check()

  private def handleEvidence(
      h: Trees.HandleExpr,
      ctx: Ctx,
      fresh: Boolean
  ): (List[(Trees.OperationClause, ClauseInfo, List[Issue])], Ctx) =
    val infos = h.operationClauses.flatMap(c => typing.types.clauseOf(c).map(c -> _))
    val results = infos.map { (c, info) => (c, info, clauseIssues(c, info, ctx, fresh)) }
    val ev = results.foldLeft(ctx.evidence) { (acc, result) =>
      val (_, info, issues) = result
      if !Members.abortive(symbols, info.effect, info.op) && issues.isEmpty then
        acc + LinearEffects.key(info.effect, argsKey(info.args.map(zonk)), info.op)
      else acc
    }
    val ab = results
      .filter((_, info, _) => Members.abortive(symbols, info.effect, info.op))
      .groupBy((_, info, _) => info.effect)
      .collect { case (effect, cs) if cs.forall((_, _, issues) => issues.isEmpty) => effect }
      .toSet ++ ctx.abortive
    (results, ctx.copy(evidence = ev, abortive = ab))

  private def safeHandle(h: Trees.HandleExpr, ctx: Ctx): List[Issue] =
    val (clauseResults, subjectCtx) = handleEvidence(h, ctx, fresh = false)
    val clauseProblems = clauseResults.flatMap { (c, info, issues) =>
      if Members.abortive(symbols, info.effect, info.op) then
        val token = Issue.HandlerToken(info.effect, info.op, c.span.start, c.span.end)
        val prefix = s"locally handled `${symbols(info.effect).name}.${info.op}` clause "
        issues.map(_.inLocalHandler(token, prefix))
      else if issues.isEmpty then Nil
      else
        List(Issue(
          c.body.span,
          s"locally handled `${symbols(info.effect).name}.${info.op}` clause does not return directly"
        ))
    }
    val returnIssues = h.returnClause.toList.flatMap { rc =>
      safeExpr(rc.body, shadowNames(ctx, patternNames(rc.param)))
    }
    val subjectIssues = safeExpr(h.subject, subjectCtx)
    val never = unit.typeOf(h).contains(Type.NeverType)
    clauseProblems ++ returnIssues ++ subjectIssues ++
      Option.when(never)(Issue(h.span, "local handler may not return normally"))

  private def clauseBodyIssues(body: Tree, ctx: Ctx): List[Issue] =
    capturesContinuation(body) ++ tailClause(body, ctx)

  private def capturesContinuation(body: Tree): List[Issue] =
    def scan(t: Tree, inClosure: Boolean): List[Issue] =
      t match
        case Trees.Resume(_, span) =>
          if inClosure then List(Issue(span, "captures the continuation in a closure or local function")) else Nil
        case l: Trees.LambdaExpr => scan(l.body, inClosure = true)
        case f: Trees.FnDecl     => f.body.toList.flatMap(scan(_, inClosure = true))
        case h: Trees.HandleExpr => scan(h.subject, inClosure)
        case other               => Trees.children(other).flatMap(scan(_, inClosure))
    scan(body, inClosure = false)

  private def tailClause(t: Tree, ctx: Ctx): List[Issue] =
    t match
      case Trees.Resume(v, _) =>
        v.toList.flatMap(safeNoResume(_, ctx))
      case Trees.Block(stmts, span)  => tailBlock(stmts, span, ctx)
      case Trees.DoExpr(stmts, span) => tailBlock(stmts, span, ctx)
      case Trees.IfExpr(c, a, b, _)  =>
        val cond = safeNoResume(c, ctx)
        val thenIssues = if pathExcluded(a) then Nil else tailClause(a, ctx)
        val elseIssues = if pathExcluded(b) then Nil else tailClause(b, ctx)
        cond ++ thenIssues ++ elseIssues
      case Trees.MatchExpr(s, cs, _) =>
        val scrutType = unit.typeOf(s).getOrElse(Type.UnitType)
        safeNoResume(s, ctx) ++ tailCases(cs, scrutType, ctx)
      case Trees.Ascribed(e, _, _) => tailClause(e, ctx)
      case other                   => List(Issue(other.span, "does not end in a direct `resume`"))

  private def tailBlock(stmts: List[Tree], span: Span, ctx: Ctx): List[Issue] =
    if stmts.isEmpty then List(Issue(span, "does not end in a direct `resume`"))
    else
      val (issues, envCtx) = stmtEnv(stmts.init, ctx)
      issues ++ tailClause(stmts.last, envCtx)

  private def tailCases(cases: List[Trees.MatchCase], scrutType: Type, ctx: Ctx): List[Issue] =
    cases match
      case Nil       => Nil
      case c :: rest =>
        val cc = shadowNames(ctx, patternNames(c.pattern))
        val guardIssues = c.guard.toList.flatMap(safeNoResume(_, cc))
        val bodyIssues = if pathExcluded(c.body) then Nil else tailClause(c.body, cc)
        val irrefutable = c.guard.isEmpty && isIrrefutable(c.pattern, scrutType)
        val restIssues =
          if irrefutable then Nil
          else if c.guard.isDefined && rest.isEmpty then
            List(Issue(c.guard.map(_.span).getOrElse(c.span), "a false guard falls through without a tail `resume`"))
          else tailCases(rest, scrutType, ctx)
        guardIssues ++ bodyIssues ++ restIssues

  private def dataOfType(t: Type): Option[SymbolId] =
    val z = zonk(t)
    z match
      case Type.TypeRef(id, _) if symbols(id).kind == SymKind.Data => Some(id)
      case _                                                       => None

  private def isIrrefutable(pat: Tree, t: Type): Boolean = pat match
    case _: Trees.WildcardPat | _: Trees.BinderPat => true
    case Trees.OrPat(left, right, _)               =>
      val leftOk = isIrrefutable(left, t)
      leftOk || isIrrefutable(right, t)
    case Trees.TuplePat(es, _)                       => es.forall(isIrrefutable(_, Type.UnitType))
    case Trees.DataVariantPat(_, variant, fields, _) =>
      dataOfType(t).exists { d =>
        val vs = symbols.variantsOf(d).toList
        vs.size == 1 && vs.exists(_.name == variant) &&
        fields.getOrElse(Nil).forall(isIrrefutable(_, Type.UnitType))
      }
    case Trees.StructDestructurePat(_, fs, _, _) =>
      fs.forall((_, p) => isIrrefutable(p, Type.UnitType)) &&
      dataOfType(t).exists(d => symbols.variantsOf(d).size == 1)
    case _ => false

  /** The key of a concrete receiver/owner type for satisfaction and default bodies. */
  private def typeKey(t: Type): Option[String] = zonk(t) match
    case Type.TypeRef(id, _) if symbols(id).kind == SymKind.Data => Some("D:" + id.toInt)
    case Type.PrimType(n)                                        => Some("P:" + n)
    case _                                                       => None

  private def declTypeKey(typeName: String, prelude: Boolean): Option[String] =
    symbols.scopeFor(prelude).get(typeName) match
      case Some(id) if symbols(id).kind == SymKind.Data => Some("D:" + id.toInt)
      case _ => Option.when(Satisfaction.primitives(typeName))("P:" + typeName)

  private def mergeBodies[K](entries: List[(K, MethodBody)]): Map[K, MethodBody] =
    entries.groupMapReduce(_._1)(_._2)((a, b) => if a.prelude && !b.prelude then b else a)

  private lazy val methodBodies: Map[(String, SymbolId), MethodBody] =
    val sources = List(unit.items -> false, TyperPhase.preludeSatisfactions -> true)
    val entries =
      for
        (items, prelude) <- sources
        case d @ Trees.SatisfiesDecl(_, capRef, mappings, _) <- items
        capName <- (capRef match
          case r: Trees.NamedRef => Some(r.name)
          case _                 => None
        ).toList
        cap <- symbols.scopeFor(prelude).get(capName).flatMap(symbols.capability).toList
        fn <- mappings.collect { case f: Trees.FnLike if f.body.isDefined => f }
        entry <- typing.members.definedBy(cap, fixed.typer.MemberTables.kindOf(fn), fn.name).take(1)
        typeK <- declTypeKey(d.typeName, prelude).toList
      yield (typeK, unit.identity(entry.member.id)) -> MethodBody(fn, prelude, default = false)
    mergeBodies(entries)

  private lazy val defaults: Map[SymbolId, MethodBody] =
    val entries =
      for
        (items, prelude) <- List(unit.items -> false, Stdlib.prelude -> true)
        case d: Trees.CapDecl <- items
        cap <- symbols.scopeFor(prelude).get(d.name).filter(symbols(_).kind == SymKind.Cap).toList
        fn <- d.body.collect { case f: Trees.FnLike if f.body.isDefined => f }
        m <- fixed.typer.MemberTables.defined(symbols, cap, fn).toList
      yield unit.identity(m.id) -> MethodBody(fn, prelude, default = true)
    mergeBodies(entries)

  private def methodFor(t: Type, mid: SymbolId): Option[MethodBody] =
    typeKey(t).flatMap(k => methodBodies.get((k, mid))).orElse(defaults.get(mid))

  private def bodyFor(t: Type, member: SymbolId): Option[MethodBody] =
    methodFor(t, unit.identity(member)).orElse(defaults.get(member))

  private def analyzeMethodFn(fn: Trees.FnLike, actuals: List[Set[Target]], ctx: Ctx): List[Issue] =
    fn.body match
      case None       => Nil
      case Some(body) =>
        val selfVal = actuals.headOption.getOrElse(Set(UnknownTarget))
        val all = if fn.params.exists(_.name == "self") then actuals else actuals.drop(1)
        val bindings0 = scala.collection.mutable.LinkedHashMap.empty[String, Set[Target]]
        bindings0.update("self", selfVal)
        fn.params.zipWithIndex.foreach { (p, i) =>
          bindings0.update(p.name, all.lift(i).getOrElse(Set(UnknownTarget)))
        }
        val key = StateKey(summaries.treeId(fn), ctx.evidence, ctx.abortive, ctx.prelude)
        summarize(key, bindings0.toList, body, body.span, ctx, captures = false)

  private def preludeMember(capName: String, memberName: String): Option[(SymbolId, SymbolId)] =
    for
      cap <- symbols.prelude.get(capName)
      m <- symbols.membersOf(cap).find(_.name == memberName)
    yield (cap, m.id)

  private def isBuiltinType(t: Type): Boolean = zonk(t) match
    case Type.PrimType(n)       => Satisfaction.primitives(n)
    case Type.TypeRef(id, args) => args.isEmpty && symbols.builtinData(id)
    case Type.UnitType          => true
    case _                      => false

  private def derivedFieldIssues(
      t: Type,
      capId: SymbolId,
      memberId: SymbolId,
      ctx: Ctx,
      at: Span,
      visited: Set[SymbolId]
  ): List[Issue] =
    zonk(t) match
      case Type.TypeRef(data, args) if symbols(data).kind == SymKind.Data =>
        if visited(data) then Nil
        else
          symbols.partsOf(data, args).flatMap(fieldMethodIssues(_, capId, memberId, ctx, at, visited + data))
      case Type.TupleType(elems) =>
        elems.flatMap(et => fieldMethodIssues(et, capId, memberId, ctx, at, visited))
      case _ => Nil

  private def fieldMethodIssues(
      fieldType: Type,
      capability: SymbolId,
      member: SymbolId,
      context: Ctx,
      position: Span,
      seen: Set[SymbolId]
  ): List[Issue] =
    val fz = zonk(fieldType)
    val mid = unit.identity(member)
    val body = methodFor(fz, mid)
    body match
      case Some(b) =>
        if b.prelude then Nil else analyzeMethodFn(b.fn, Nil, context)
      case None =>
        if isBuiltinType(fz) then Nil
        else
          fz match
            case Type.TupleType(_) => derivedFieldIssues(fz, capability, member, context, position, seen)
            case Type.TypeRef(id, _) if symbols(id).kind == SymKind.Data =>
              derivedFieldIssues(fz, capability, member, context, position, seen)
            case _ =>
              List(Issue(
                position,
                s"an inferred implementation of `${symbols(capability).name}.${symbols(member).name}` on ${symbols.render(fz)} cannot be verified"
              ))

  private val dataFieldCaps = Set("Show", "Eq", "StrictPartialOrd", "PartialOrd", "Ord", "Clone", "Substitutive")
  private val abstractCaps =
    Set("Folding", "Functor", "Sequencing", "Filtering", "Optional", "Result", "Ordering", "Boolean", "BitComposition")
  private val primitiveCaps = Set(
    "Numeric",
    "Eq",
    "StrictPartialOrd",
    "PartialOrd",
    "Ord",
    "Show",
    "Clone",
    "Boolean",
    "Sequencing",
    "Substitutive",
    "Float",
    "Text",
    "Bits",
    "SignedBits",
    "BitSize",
    "BitComposition",
    "BitRotation"
  )

  private def fallbackMethodIssues(
      t: Type,
      capId: SymbolId,
      memberId: SymbolId,
      ctx: Ctx,
      at: Span
  ): List[Issue] =
    val capName = symbols.preludeName(capId)
    val memberName = symbols(memberId).name
    val tz = zonk(t)
    val named = s"calls `${symbols(capId).name}.$memberName`"
    def failure(reason: String): List[Issue] = List(Issue(at, s"$named $reason"))
    tz match
      case Type.TypeRef(id, _) if symbols(id).kind == SymKind.Data =>
        if dataFieldCaps(capName) then derivedFieldIssues(tz, capId, memberId, ctx, at, Set.empty)
        else if fixed.typer.Satisfaction.providedOnData(symbols, Some(id), capName) then Nil
        else if abstractCaps(capName) then Nil
        else failure(s"on ${symbols.render(tz)} through an implementation that cannot be verified")
      case Type.TypeRef(id, _) if symbols(id).kind == SymKind.TypeParam =>
        failure(s"through an unknown implementation on ${symbols.render(tz)}")
      case Type.PrimType(_) =>
        if primitiveCaps(capName) then Nil
        else failure(s"on ${symbols.render(tz)} without a verified body")
      case Type.TupleType(_) =>
        if dataFieldCaps(capName) then derivedFieldIssues(tz, capId, memberId, ctx, at, Set.empty)
        else failure(s"on ${symbols.render(tz)} without a verified body")
      case Type.UnitType => Nil
      case _             => failure(s"through an unknown implementation on ${symbols.render(tz)}")

  private def methodBodyIssues(
      t: Type,
      capId: SymbolId,
      memberId: SymbolId,
      actuals: List[Set[Target]],
      ctx: Ctx,
      at: Span
  ): List[Issue] =
    bodyFor(t, memberId) match
      case Some(b) if !b.prelude => analyzeMethodFn(b.fn, actuals, ctx)
      case Some(_)               => Nil
      case None                  => fallbackMethodIssues(t, capId, memberId, ctx, at)

  private def operatorBodyIssues(
      tpe: Type,
      capId: SymbolId,
      memberId: SymbolId,
      capName: String,
      memberName: String,
      ctx: Ctx,
      at: Span
  ): List[Issue] =
    val tz = zonk(tpe)
    def direct(member: SymbolId, actuals: List[Set[Target]]): Option[List[Issue]] =
      bodyFor(tz, member).filterNot(_.prelude).map(b => analyzeMethodFn(b.fn, actuals, ctx))
    def anyBody(memberName: String): Option[List[Issue]] =
      preludeMember(capName, memberName).flatMap((_, m) => direct(m, Nil))
    def derived(): List[Issue] =
      tz match
        case Type.TypeRef(id, _) if symbols(id).kind == SymKind.Data =>
          fallbackMethodIssues(tz, capId, memberId, ctx, at)
        case Type.TupleType(_) => fallbackMethodIssues(tz, capId, memberId, ctx, at)
        case _                 => Nil
    val byOrd = preludeMember("Ord", "compare").flatMap((_, m) => direct(m, Nil))
    memberName match
      case "eq" => anyBody("eq").getOrElse(derived())
      case "lt" => anyBody("lt").orElse(byOrd).getOrElse(derived())
      case "le" =>
        anyBody("le")
          .orElse(preludeMember("StrictPartialOrd", "lt").flatMap((_, m) => direct(m, Nil)))
          .orElse(byOrd)
          .getOrElse(derived())
      case _ => methodBodyIssues(tz, capId, memberId, Nil, ctx, at)

  private def isArrowType(t: Tree): Boolean =
    unit.typeOf(t).exists(t =>
      zonk(t).function match
        case _: Type.ArrowType => true
        case _                 => false
    )

  private def safeMethod(m: Trees.MethodCall, ctx: Ctx): List[Issue] =
    val recvIssues = safeExpr(m.receiver, ctx)
    val args = m.args.getOrElse(Nil)
    val argIssues = args.flatMap(safeExpr(_, ctx))
    val recvType = zonk(unit.typeOf(m.receiver).getOrElse(Type.UnitType))
    val res = unit.resolutionOf(m)
    val extra = res match
      case Some(Resolution.Field(_, _))       => Nil
      case Some(Resolution.Intrinsic(_))      => Nil
      case Some(Resolution.Observe(_, _))     => List(Issue(m.span, s"observes codata by `${m.method}`"))
      case Some(Resolution.DerivedFold(_, _)) =>
        args.filter(isArrowType).flatMap(safeCallbackArg(_, ctx))
      case Some(Resolution.CapMember(cap, member)) =>
        val row = typeRow(symbols(member).info, m.span, ctx)
        val actuals = valOf(m.receiver, ctx) :: args.map(a => valOf(a, ctx))
        val body = methodBodyIssues(recvType, cap, member, actuals, ctx, m.span)
        val callbacks =
          val capName = symbols.preludeName(cap)
          val known =
            Set(
              "Folding",
              "Functor",
              "Filtering",
              "Optional",
              "Result",
              "Ordering",
              "Boolean",
              "BitComposition"
            )(capName)
          if body.nonEmpty || !known then Nil
          else args.filter(isArrowType).flatMap(safeCallbackArg(_, ctx))
        row ++ body ++ callbacks
      case Some(Resolution.NestedFn(_)) | Some(Resolution.Arith(_, _)) | Some(Resolution.UnprovedUnfold) =>
        List(Issue(m.span, s"unresolved member call `${m.method}`"))
      case None =>
        val single = dataOfType(recvType).exists { d =>
          val vs = symbols.variantsOf(d).toList
          vs.size == 1 && symbols.fieldsOf(vs.head.id).exists(_.name == m.method)
        }
        if single then Nil else List(Issue(m.span, s"unresolved member call `${m.method}`"))
    recvIssues ++ argIssues ++ extra

  private def safeStatic(s: Trees.StaticCall, ctx: Ctx): List[Issue] =
    val args = s.args.getOrElse(Nil)
    val argIssues = args.flatMap(safeExpr(_, ctx))
    val op = Option(operationCalls.get(s))
    val opIssues = op match
      case Some(oc) =>
        val key = opKey(oc)
        if Members.abortive(symbols, oc.effect, s.method) then
          if ctx.abortive.contains(oc.effect) then Nil
          else List(Issue(s.span, s"has residual abortive effect `${symbols(oc.effect).name}`"))
        else
          key match
            case Some(k) if opSafe(k, ctx) => Nil
            case _ => List(Issue(s.span, s"unresolved effect operation `${s.qualifier}.${s.method}`"))
      case None => Nil
    val staticOwner = symbols.scopeFor(ctx.prelude).get(s.qualifier)
    val isData = staticOwner.exists(symbols(_).kind == SymKind.Data)
    val unfoldIssues =
      Unfolding.layered(s.method).fold(Nil) { layered =>
        val cb = args.lift(layered.step)
        val diverge =
          if unit.resolutionOf(s).contains(Resolution.UnprovedUnfold) then
            List(Issue(s.span, "may diverge (`unfold` termination not established)"))
          else Nil
        diverge ++ cb.toList.flatMap(safeCallbackArg(_, ctx))
      }
    val impossible = !pathExcluded(s) && isImpossibleConstructor(s, staticOwner, ctx)
    val panicIssues =
      if impossible then List(Issue(s.span, "may panic (impossible constructor)")) else Nil
    val res = unit.resolutionOf(s)
    val rowAndBody = res match
      case Some(Resolution.CapMember(cap, member)) =>
        val memberInfo = symbols(member).info
        val row = typeRow(memberInfo, s.span, ctx)
        val ownerType = staticOwner.filter(symbols(_).kind == SymKind.Data).map(id => Type.TypeRef(id, Nil))
          .orElse(if isData then Some(Type.TypeRef(staticOwner.get, Nil)) else None)
          .orElse(Option.when(Satisfaction.primitives(s.qualifier))(Type.PrimType(s.qualifier)))
          .orElse(Option.when(staticOwner.isEmpty)(zonk(unit.typeOf(s).getOrElse(Type.UnitType))))
          .getOrElse(zonk(unit.typeOf(s).getOrElse(Type.UnitType)))
        val constructor =
          staticOwner.exists(cap => symbols.constructorsOf(cap, s.method).nonEmpty) ||
            (staticOwner.exists(cap => symbols(cap).kind == SymKind.Cap) &&
              dataOfType(unit.typeOf(s).getOrElse(Type.UnitType)).exists(d =>
                symbols.variantsOf(d).exists(_.name == s.method)
              )) ||
            isData && symbols.variantsOf(staticOwner.get).exists(_.name == s.method)
        val actuals = Set(UnknownTarget) :: args.map(a => valOf(a, ctx))
        val body =
          if impossible || constructor then Nil
          else methodBodyIssues(ownerType, cap, member, actuals, ctx, s.span)
        row ++ body
      case _ => Nil
    val decodeIssues =
      if isData && s.qualifier == "String" && s.method == "fromUtf8" &&
        !unit.typing.exists(_.types.readOf(s).isDefined) &&
        !preludeFn("Decode").exists(ctx.abortive.contains)
      then List(Issue(s.span, "has residual abortive effect `Decode`"))
      else Nil
    argIssues ++ opIssues ++ unfoldIssues ++ panicIssues ++ rowAndBody ++ decodeIssues

  private def isImpossibleConstructor(s: Trees.StaticCall, owner: Option[SymbolId], ctx: Ctx): Boolean =
    val impossible = LinearEffects.impossibleConstructors(unit, symbols)
    val byResult = dataOfType(unit.typeOf(s).getOrElse(Type.UnitType)).exists { d =>
      val cap = owner.filter(symbols(_).kind == SymKind.Cap)
        .orElse(unit.resolutionOf(s).collect { case Resolution.CapMember(c, _) => c })
      cap.exists(c => impossible.contains((d, c, s.method)))
    }
    val byOwner = (owner, unit.resolutionOf(s)) match
      case (Some(d), Some(Resolution.CapMember(cap, _))) if symbols(d).kind == SymKind.Data =>
        impossible.contains((d, cap, s.method))
      case _ => false
    val _ = ctx
    byResult || byOwner

  private def verifyAndWalkHandle(h: Trees.HandleExpr, ctx: Ctx): Ctx =
    val (results, subjectCtx) = handleEvidence(h, ctx, fresh = true)
    results.foreach { (c, info, issues) =>
      val abortive = Members.abortive(symbols, info.effect, info.op)
      val linearOp = declaredLinearOp(info.effect, info.op)
      if abortive then verifiedClauses.put(c, false): Unit
      else
        verifiedClauses.put(c, issues.isEmpty): Unit
        if issues.nonEmpty then generalOps += ((info.effect, info.op))
        else if !linearOp then inferredOps += opKey(info)
        if linearOp && issues.nonEmpty then report(c, info, issues)
    }
    h.operationClauses.foreach { c =>
      typing.types.clauseOf(c).foreach { _ =>
        val cc = shadowNames(ctx, c.params.flatMap(patternNames))
        walk(c.body, cc)
      }
    }
    h.returnClause.foreach(rc => walk(rc.body, shadowNames(ctx, patternNames(rc.param))))
    walk(h.subject, subjectCtx)
    subjectCtx

  private def walk(t: Tree, ctx: Ctx): Unit =
    t match
      case f: Trees.FnLike =>
        val names = "self" :: f.params.map(_.name)
        val env = ctx.env ++ names.map(_ -> Set(UnknownTarget))
        f.body.foreach(walk(_, ctx.copy(env = env)))
      case l: Trees.LambdaExpr =>
        val env = ctx.env ++ l.params.map(_.name).map(_ -> Set(UnknownTarget))
        walk(l.body, ctx.copy(env = env))
      case Trees.Block(stmts, _) =>
        def loop(rest: List[Tree], cur: Ctx): Unit = rest match
          case Nil        => ()
          case st :: tail =>
            val next = st match
              case l: Trees.LetExpr =>
                walk(st, cur)
                letCtx(l, cur)
              case f: Trees.FnDecl =>
                val envWithSelf = withSelf(f, cur.env)
                walk(f, cur.copy(env = envWithSelf))
                cur.copy(env = cur.env.updated(f.name, summaries.registerClosure(f, envWithSelf, cur.session)))
              case other =>
                walk(other, cur)
                cur
            loop(tail, next)
        loop(stmts, ctx)
      case h: Trees.HandleExpr =>
        val _ = verifyAndWalkHandle(h, ctx)
      case m: Trees.MatchExpr =>
        walk(m.scrutinee, ctx)
        m.cases.foreach { c =>
          val cc = shadowNames(ctx, patternNames(c.pattern))
          c.guard.foreach(walk(_, cc))
          walk(c.body, cc)
        }
      case other => Trees.children(other).foreach(walk(_, ctx))

  def run(): LinearResult =
    checkDeclarations()
    unit.items.foreach(walk(_, Ctx(Map.empty, prelude = false)))
    val inferred = inferredOps.filterNot((effect, _, op) => generalOps((effect, op))).toSet
    LinearResult(diags.toList, declaredLinear, inferred, verifiedClauses)

  private def checkDeclarations(): Unit =
    LinearEffects.declarationProblems(unit, symbols).foreach { (at, message) =>
      diags += Diagnostic(Severity.Error, DiagCode.E083, at, message)
    }

  private def report(c: Trees.OperationClause, info: ClauseInfo, issues: List[Issue]): Unit =
    val _ = c
    val effect = symbols(info.effect).name
    issues.distinctBy(i => (i.span.start, i.span.end, i.what)).foreach { i =>
      diags += Diagnostic(
        Severity.Error,
        DiagCode.E083,
        i.span,
        s"linear operation `$effect.${info.op}`: ${i.what}",
        Some(
          "end every path in a direct `resume(value)` before any effect, call or panic; otherwise declare an ordinary or affine effect"
        )
      )
    }
