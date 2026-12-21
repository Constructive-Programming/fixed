package fixed.typer

import scala.annotation.tailrec
import scala.collection.mutable.{HashSet, ListBuffer}

import fixed.CompilationUnit
import fixed.ast.*
import fixed.ast.Trees.*
import fixed.core.{EffectBound as CoreEffectBound, SymKind, SymbolId, Type, render}
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** Rule E5.5.b: a closure that captured the evidence of a handler must not outlive that handler's
  * installation. The typer records each capture where the value met a type that does not name the
  * effect (Rule E7.8); this phase treats the `handle` as a region and asks whether the value, or a
  * value that contains it, flows out of it.
  *
  * The check follows aliases, nested closures, containers, call results, local functions and
  * operation arguments, and treats an operation of an effect handled outside the region as a way
  * out (Rule E5.5.b). A capture made where no handler is in scope takes its evidence from the
  * enclosing function's or lambda's own row: each definition is summarized by which ambient
  * effects its result carries and which it forwards to operations, and a call under a handler
  * applies that summary. A call whose body is unavailable is read from its signature: a parameter
  * of unannotated function type can leave through a result that can hold a function, or through an
  * operation its row allows and that takes a function.
  */
object ConfinementPhase extends fixed.core.Phase:
  def run(unit: CompilationUnit): CompilationUnit =
    unit.typing.fold(unit)(typing => unit.report(Confinement(unit, typing).run()))

final private class Confinement(unit: CompilationUnit, typing: TyperState):
  private val symbols = typing.symbols
  private val unifier = typing.unifier

  /** The captures the typer recorded, by handler (tree identity). */
  private val captures: java.util.IdentityHashMap[HandleExpr, List[CaptureEvent]] =
    val map = new java.util.IdentityHashMap[HandleExpr, List[CaptureEvent]]()
    typing.captures.foreach { e =>
      val old = Option(map.get(e.handler)).getOrElse(Nil)
      map.put(e.handler, e :: old)
    }
    map

  /** The effects each handler names, by handler (tree identity). */
  private val handled: java.util.IdentityHashMap[HandleExpr, List[SymbolId]] =
    val map = new java.util.IdentityHashMap[HandleExpr, List[SymbolId]]()
    typing.handlerEffects.foreach((h, effects) => if !map.containsKey(h) then map.put(h, effects): Unit)
    map

  /** The operation calls the typer resolved, by call (tree identity). */
  private val operations: java.util.IdentityHashMap[StaticCall, OperationCall] =
    val map = new java.util.IdentityHashMap[StaticCall, OperationCall]()
    typing.operations.foreach(o => map.put(o.call, o))
    map

  /** The effects each value captured where no handler was in scope, by value (tree identity). */
  private val ambientAt: java.util.IdentityHashMap[Tree, Set[SymbolId]] =
    val map = new java.util.IdentityHashMap[Tree, Set[SymbolId]]()
    typing.ambientCaptures.foreach { e =>
      if !e.span.file.exists(_.library) then
        map.put(e.value, Option(map.get(e.value)).getOrElse(Set.empty) + e.effect.sym): Unit
    }
    map

  private val topDefs: Map[String, Tree] =
    unit.items.collect { case f: FnDecl => f.name -> f }.toMap

  /** Every function and lambda of the unit, in tree order. */
  private val definitions: List[Tree] =
    val buf = ListBuffer.empty[Tree]
    def collect(t: Tree): Unit =
      t match
        case f: FnDecl =>
          buf += f
          f.params.foreach(collect)
          f.body.foreach(collect)
        case l: LambdaExpr =>
          buf += l
          l.params.foreach(collect)
          collect(l.body)
        case other => Trees.children(other).foreach(collect)
    unit.items.foreach(collect)
    buf.toList

  /** What each definition may carry into its result and forward to operations, by definition. */
  private val summaries = new java.util.IdentityHashMap[Tree, Summary]()

  private val diags = ListBuffer.empty[Diagnostic]
  private val seen = HashSet.empty[(Int, Int, Int)]

  /** What an expression's value carries, what it lets out of the region besides its value, and
    * which effects' handler clauses may receive the value as an operation argument.
    */
  final private case class Flow(carries: Boolean, leaks: Boolean, delivered: Set[SymbolId])

  /** The bindings that carry the captured value, the effects handled inside the region, the
    * captured value itself, and the boundary options.
    */
  final private case class Ctx(
      env: Map[String, Boolean],
      region: Set[SymbolId],
      taint: Tree,
      boundary: Boundary = Boundary()
  )

  /** What a boundary check injects at its call: operation deliveries, and whether the call's own
    * value carries the taint (it does not when only an operation argument does).
    */
  final private case class Boundary(
      deliveries: List[(Tree, Set[SymbolId])] = Nil,
      carryTaint: Boolean = true
  )

  /** An ambient effect a value carries, and the operations an effect's evidence is forwarded to. */
  final private case class Summary(result: Set[SymbolId], forwards: Set[(SymbolId, SymbolId)])

  private val emptySummary = Summary(Set.empty, Set.empty)

  /** The carried effects of a value, and the (carried, operation) pairs its evaluation forwards. */
  final private case class DefFlow(carries: Set[SymbolId], forwards: Set[(SymbolId, SymbolId)])

  private val defFlowNone = DefFlow(Set.empty, Set.empty)

  /** The bindings and definitions visible at a point of a definition's body. */
  final private case class DefCtx(env: Map[String, Set[SymbolId]], defs: Map[String, Tree])

  /** The definitions visible at a point of a definition's body, and the enclosing handlers. */
  final private case class WalkCtx(defs: Map[String, Tree], active: List[HandleExpr])

  private val none = Flow(false, false, Set.empty)

  /** The context where the binders `names` carry the taint when `carried`, and shadow it otherwise. */
  private def bindCarried(ctx: Ctx, names: List[String], carried: Boolean): Ctx =
    if carried then ctx.copy(env = ctx.env ++ names.map(_ -> true)) else ctx.copy(env = ctx.env -- names)

  /** The context where local function `name` carries the taint when its body mentions it. */
  private def bindFn(ctx: Ctx, name: String, captures: Boolean): Ctx =
    if captures then ctx.copy(env = ctx.env + (name -> true)) else ctx.copy(env = ctx.env - name)

  /** The context of local `f`'s body, whose parameters shadow outer names. */
  private def fnBody(ctx: Ctx, f: FnDecl): Ctx = ctx.copy(env = ctx.env -- f.params.map(_.name))

  /** Whether local `f`'s body mentions the taint, so `f` captures it. */
  private def fnMentions(ctx: Ctx, f: FnDecl): Boolean = f.body.exists(mentions(_, fnBody(ctx, f)))

  def run(): List[Diagnostic] =
    computeSummaries(definitions.size + 2)
    val groups = captures
      .entrySet()
      .toArray(Array.empty[java.util.Map.Entry[HandleExpr, List[CaptureEvent]]])
      .toList
      .sortBy(_.getKey.span.start)
    groups.foreach { entry =>
      val h = entry.getKey
      if !h.span.file.exists(_.library) then
        entry.getValue.sortBy(_.span.start).foreach { e =>
          val key = (System.identityHashCode(e.value), e.effect.sym.toInt, System.identityHashCode(h))
          if escapes(h, e.value) && seen.add(key) then diags += diagnostic(e.span, e.effect, Some(e.expected))
        }
    }
    boundaryAll()
    diags.toList

  private def diagnostic(span: Span, effect: CoreEffectBound, expected: Option[Type]): Diagnostic =
    val name = symbols.render(Type.TypeRef(effect.sym, effect.args))
    val hint = expected match
      case Some(t: Type.ArrowType) =>
        s"write the row in the type where the closure is stored: `${symbols.render(t)} with $name`"
      case _ =>
        s"write the row in the type where the closure is stored, or keep the closure inside the handler of `$name`"
    Diagnostic(Severity.Error, DiagCode.E085, span, s"closure outlives the handler of `$name`", Some(hint))

  private def effectsOf(h: HandleExpr): List[SymbolId] = Option(handled.get(h)).getOrElse(Nil)

  /** Does the value `taint` leave the handler's region: through its result, its return clause, an
    * operation of an effect handled outside it, or a clause body that forwards it?
    */
  private def escapes(h: HandleExpr, taint: Tree, boundary: Boundary = Boundary()): Boolean =
    val ctx = Ctx(Map.empty, effectsOf(h).toSet, taint, boundary)
    val subject = flow(h.subject, ctx)
    val (ret, clauses) = clauseFlows(h, subject, ctx.copy(region = Set.empty))
    subject.carries || subject.leaks || ret.carries || ret.leaks || clauses.exists(f => f.carries || f.leaks)

  /** The return clause and the operation clauses, with their parameters bound to what the subject
    * returns or delivers to their operations.
    */
  private def clauseFlows(h: HandleExpr, subject: Flow, ctx: Ctx): (Flow, List[Flow]) =
    val ret = h.returnClause.map { rc =>
      flow(rc.body, ctx.copy(env = ctx.env ++ binderNames(rc.param).map(_ -> subject.carries)))
    }.getOrElse(none)
    val clauses = h.operationClauses.map { c =>
      val receives = clauseReceives(h, c, subject.delivered)
      flow(c.body, ctx.copy(env = ctx.env ++ c.params.flatMap(binderNames).map(_ -> receives)))
    }
    (ret, clauses)

  /** What `t` carries and lets out of the region. */
  private def flow(t: Tree, ctx: Ctx): Flow =
    val base = t match
      case Ident(n, _)   => Flow(ctx.env.getOrElse(n, false), false, Set.empty)
      case l: LambdaExpr =>
        val inner = ctx.copy(env = ctx.env -- l.params.map(_.name))
        val body = flow(l.body, inner)
        Flow(mentions(l.body, inner), body.leaks, body.delivered)
      case Block(stmts, _)    => blockFlow(stmts, ctx)
      case DoExpr(stmts, _)   => doFlow(stmts, ctx)
      case IfExpr(c, a, b, _) =>
        val fc = flow(c, ctx)
        val fa = flow(a, ctx)
        val fb = flow(b, ctx)
        Flow(fa.carries || fb.carries, fc.leaks || fa.leaks || fb.leaks, fc.delivered ++ fa.delivered ++ fb.delivered)
      case _: Apply | _: Pipe | _: MethodCall | _: StaticCall => dispatch(t, ctx, applyFlow, callFlow)
      case m: MatchExpr                                       => matchFlow(m, ctx)
      case h: HandleExpr                                      => handleFlow(h, ctx)
      case Resume(v, _)                                       =>
        val f = v.fold(none)(flow(_, ctx))
        Flow(f.carries && unit.typeOf(t).exists(holdsFunction), f.leaks, f.delivered)
      case Ascribed(e, _, _) => flow(e, ctx)
      case other             =>
        val fs = Trees.children(other).map(flow(_, ctx))
        Flow(
          fs.exists(_.carries) && unit.typeOf(other).exists(holdsFunction),
          fs.exists(_.leaks),
          fs.flatMap(_.delivered).toSet
        )
    val extra = ctx.boundary.deliveries.collect { case (d, es) if d eq t => es }.flatten.toSet
    val delivered = base.delivered ++ extra
    if t eq ctx.taint then Flow(carries = ctx.boundary.carryTaint, leaks = base.leaks, delivered = delivered)
    else Flow(base.carries, base.leaks, delivered)

  private def blockFlow(stmts: List[Tree], ctx: Ctx): Flow =
    stmts match
      case Nil                  => none
      case (l: LetExpr) :: rest =>
        val init = flow(l.init, ctx)
        val r = blockFlow(rest, bindCarried(ctx, binderNames(l.pattern), init.carries))
        Flow(r.carries, init.leaks || r.leaks, init.delivered ++ r.delivered)
      case (f: FnDecl) :: rest =>
        val body = f.body.map(flow(_, fnBody(ctx, f))).getOrElse(none)
        val r = blockFlow(rest, bindFn(ctx, f.name, fnMentions(ctx, f)))
        Flow(r.carries, body.leaks || r.leaks, body.delivered ++ r.delivered)
      case e :: rest =>
        val f = flow(e, ctx)
        if rest.isEmpty then f
        else
          val r = blockFlow(rest, ctx)
          Flow(r.carries, f.leaks || r.leaks, f.delivered ++ r.delivered)

  private def doFlow(stmts: List[Tree], ctx: Ctx): Flow =
    stmts match
      case DoBind(p, e, _) :: rest =>
        val f = flow(e, ctx)
        val r = blockFlow(rest, bindCarried(ctx, binderNames(p), f.carries))
        Flow(r.carries, f.leaks || r.leaks, f.delivered ++ r.delivered)
      case other => blockFlow(other, ctx)

  /** A match consumes its scrutinee: its result carries only what an arm returns. The scrutinee's
    * value may still reach a case binder, which carries it into that arm.
    */
  private def matchFlow(m: MatchExpr, ctx: Ctx): Flow =
    val s = flow(m.scrutinee, ctx)
    val cases = m.cases.map { c =>
      val names = Patterns.alternatives(c.pattern).flatMap(binderNames).distinct
      val inner = bindCarried(ctx, names, s.carries)
      val g = c.guard.map(flow(_, inner)).getOrElse(none)
      val b = flow(c.body, inner)
      Flow(b.carries, g.leaks || b.leaks, g.delivered ++ b.delivered)
    }
    Flow(
      cases.exists(_.carries),
      s.leaks || cases.exists(_.leaks),
      s.delivered ++ cases.flatMap(_.delivered).toSet
    )

  /** A nested handler: its own effects are handled inside the region, so an operation of theirs
    * does not leave it; a value the subject delivers to one of its operations reaches that
    * clause's parameters, which may forward it.
    */
  private def handleFlow(h: HandleExpr, ctx: Ctx): Flow =
    val own = effectsOf(h).toSet
    val inner = ctx.copy(region = ctx.region ++ own)
    val subject = flow(h.subject, inner)
    val (ret, clauses) = clauseFlows(h, subject, ctx)
    Flow(
      subject.carries || ret.carries || clauses.exists(_.carries),
      subject.leaks || ret.leaks || clauses.exists(_.leaks),
      (subject.delivered ++ ret.delivered ++ clauses.flatMap(_.delivered).toSet) -- own
    )

  private def clauseReceives(h: HandleExpr, c: OperationClause, delivered: Set[SymbolId]): Boolean =
    effectsOf(h).exists(e => symbols(e).name == c.effect) &&
      delivered.exists(e => symbols(e).name == c.effect)

  /** The flow of each argument, and whether a value of the call's result type can hold the taint. */
  private def argumentFlows(args: List[Tree], ctx: Ctx): List[Flow] = args.map(flow(_, ctx))

  private def resultCarries(call: Tree, carrying: Boolean): Boolean =
    carrying && unit.typeOf(call).exists(holdsFunction)

  /** The taint an argument reaches inside a callee whose row `row` the region handles, and whether
    * it leaves the region through an operation of an effect the region does not handle.
    */
  private def through(row: List[CoreEffectBound], carrying: Boolean, ctx: Ctx): (Set[SymbolId], Boolean) =
    if !carrying then (Set.empty, false)
    else
      val functions = row.filter(effectTakesFunction)
      val delivered = functions.map(_.sym).filter(ctx.region.contains).toSet
      (delivered, functions.exists(e => !ctx.region.contains(e.sym)))

  private def applyFlow(call: Tree, f: Tree, args: List[Tree], ctx: Ctx): Flow =
    val callee = flow(f, ctx)
    val argFlows = argumentFlows(args, ctx)
    val carrying = callee.carries || argFlows.exists(_.carries)
    val (delivered, outside) = through(rowEffects(unit.typeOf(f)), carrying, ctx)
    val rowLeak = Trees.bare(f) match
      case _: LambdaExpr => false
      case _             => outside
    Flow(
      resultCarries(call, carrying),
      callee.leaks || argFlows.exists(_.leaks) || rowLeak,
      callee.delivered ++ argFlows.flatMap(_.delivered).toSet ++ delivered
    )

  private def callFlow(call: Tree, receiver: Option[Tree], args: List[Tree], ctx: Ctx): Flow =
    val recv = receiver.map(flow(_, ctx)).getOrElse(none)
    val argFlows = argumentFlows(args, ctx)
    val carrying = recv.carries || argFlows.exists(_.carries)
    val (delivered, outside) = operationOf(call) match
      case Some(o) =>
        val leaks = carrying && !ctx.region.contains(o.effect)
        (if carrying then Set(o.effect) else Set.empty, leaks)
      case None => through(rowEffects(calleeType(call)), carrying, ctx)
    Flow(
      resultCarries(call, carrying),
      recv.leaks || argFlows.exists(_.leaks) || outside,
      recv.delivered ++ argFlows.flatMap(_.delivered).toSet ++ delivered
    )

  private def operationOf(call: Tree): Option[OperationCall] =
    call match
      case s: StaticCall => Option(operations.get(s))
      case _             => None

  private def calleeType(call: Tree): Option[Type] =
    val member = typing.types.resolution(call).collect { case Resolution.CapMember(_, id) => symbols(id).info }
    call match
      case s: StaticCall => Option(operations.get(s)).map(_.signature).orElse(member)
      case _             => member

  /** The effects of the callee's row: an effect there is supplied by the caller's evidence. */
  private def calleeRow(call: Tree): List[CoreEffectBound] =
    call match
      case Apply(f, _, _)             => rowEffects(unit.typeOf(f))
      case Pipe(_, Apply(f, _, _), _) => rowEffects(unit.typeOf(f))
      case Pipe(_, f, _)              => rowEffects(unit.typeOf(f))
      case _                          => rowEffects(calleeType(call))

  private def rowEffects(t: Option[Type]): List[CoreEffectBound] =
    t.toList.flatMap { x =>
      unifier.zonk(x) match
        case Type.ArrowType(_, _, fx) => fx.effects
        case _                        => Nil
    }

  private def effectTakesFunction(effect: CoreEffectBound): Boolean =
    val subst = symbols.typeParamsOf(effect.sym).zip(effect.args).toMap
    symbols.membersOf(effect.sym).filter(_.kind == SymKind.Operation).exists { op =>
      op.info match
        case Type.ArrowType(lhs, _, _) => Members.params(lhs).map(_.substituted(subst)).exists(holdsFunction)
        case _                         => false
    }

  /** Rule CM4.6's containment test for a function value: can a value of type `t` hold one? */
  private def holdsFunction(t: Type): Boolean = containsFunction(t, Set.empty)

  /** `seen` stops a recursive data type; its arguments are still read at a revisit, and a type
    * argument that can hold a function makes the value able to.
    */
  private def containsFunction(t0: Type, seen: Set[SymbolId]): Boolean =
    unifier.zonk(t0) match
      case _: Type.ArrowType | _: Type.TypeVar | _: Type.AppliedVar => true
      case Type.TupleType(items)                                    => items.exists(containsFunction(_, seen))
      case Type.IsBound(bounds)                                     => bounds.exists(containsFunction(_, seen))
      case Type.TypeRef(sym, args)                                  =>
        symbols(sym).kind match
          case SymKind.Data =>
            val subst = symbols.typeParamsOf(sym).zip(args).toMap
            args.exists(containsFunction(_, seen)) ||
            (!seen.contains(sym) && symbols.variantsOf(sym).exists { v =>
              symbols.fieldsOf(v.id).exists(f => containsFunction(f.info.substituted(subst), seen + sym))
            })
          case SymKind.TypeParam => true
          case _                 => args.exists(containsFunction(_, seen))
      case Type.CapRef(_, args) => args.exists(containsFunction(_, seen))
      case other                => other.children.exists(containsFunction(_, seen))

  private def binderNames(p: Tree): List[String] =
    p match
      case BinderPat(n, _) => List(n)
      case other           => Trees.children(other).flatMap(binderNames).distinct

  /** Whether `t` mentions the tainted value, which a closure would then capture. */
  private def mentions(t: Tree, ctx: Ctx): Boolean =
    if t eq ctx.taint then true
    else
      t match
        case Ident(n, _)      => ctx.env.getOrElse(n, false)
        case l: LambdaExpr    => mentions(l.body, ctx.copy(env = ctx.env -- l.params.map(_.name)))
        case Block(stmts, _)  => mentionsBlock(stmts, ctx)
        case DoExpr(stmts, _) => mentionsDo(stmts, ctx)
        case h: HandleExpr    =>
          mentions(h.subject, ctx) ||
          h.returnClause.exists(rc => mentions(rc.body, ctx.copy(env = ctx.env -- binderNames(rc.param)))) ||
          h.operationClauses.exists(c => mentions(c.body, ctx.copy(env = ctx.env -- c.params.flatMap(binderNames))))
        case m: MatchExpr =>
          mentions(m.scrutinee, ctx) ||
          m.cases.exists(c => c.guard.exists(mentions(_, ctx)) || mentions(c.body, ctx))
        case other => Trees.children(other).exists(mentions(_, ctx))

  private def mentionsBlock(stmts: List[Tree], ctx: Ctx): Boolean =
    stmts match
      case Nil                  => false
      case (l: LetExpr) :: rest =>
        val m = mentions(l.init, ctx)
        m || mentionsBlock(rest, bindCarried(ctx, binderNames(l.pattern), m))
      case (f: FnDecl) :: rest =>
        val m = fnMentions(ctx, f)
        m || mentionsBlock(rest, bindFn(ctx, f.name, m))
      case e :: rest => mentions(e, ctx) || mentionsBlock(rest, ctx)

  private def mentionsDo(stmts: List[Tree], ctx: Ctx): Boolean =
    stmts match
      case DoBind(p, e, _) :: rest =>
        val m = mentions(e, ctx)
        m || mentionsBlock(rest, bindCarried(ctx, binderNames(p), m))
      case other => mentionsBlock(other, ctx)

  private def summaryOf(d: Tree): Summary = Option(summaries.get(d)).getOrElse(emptySummary)

  /** Iterate the definitions to a fixpoint: a summary grows through calls to definitions whose
    * own summaries are not computed yet. The sets are finite, so `definitions.size` rounds suffice.
    */
  @tailrec
  private def computeSummaries(left: Int): Unit =
    if left > 0 then
      val changed = definitions.foldLeft(false) { (ch, d) =>
        val next = analyzeDefinition(d)
        if next == summaryOf(d) then ch
        else
          summaries.put(d, next)
          true
      }
      if changed then computeSummaries(left - 1)

  private def analyzeDefinition(d: Tree): Summary =
    val (body, params, defs) = d match
      case f: FnDecl     => (f.body, f.params.map(_.name), topDefs + (f.name -> f))
      case l: LambdaExpr => (Some(l.body), l.params.map(_.name), topDefs)
      case _             => (None, Nil, topDefs)
    val ctx = DefCtx(params.map(_ -> Set.empty[SymbolId]).toMap, defs -- params)
    body.map(flow2(_, ctx)).getOrElse(defFlowNone) match
      case DefFlow(carries, forwards) => Summary(carries, forwards)

  /** What a definition's body carries into its result and forwards to operations. The environment
    * holds the parameter bindings (empty: their carries are the caller's) and `defs` the known
    * callees; a call to an unknown callee falls back to its signature.
    */
  private def flow2(t: Tree, ctx: DefCtx): DefFlow =
    val base = t match
      case Ident(n, _)   => DefFlow(ctx.env.getOrElse(n, Set.empty), Set.empty)
      case l: LambdaExpr =>
        DefFlow(usedEffects(l.body, ctx.env -- l.params.map(_.name)), Set.empty)
      case Block(stmts, _)    => blockFlow2(stmts, ctx)
      case DoExpr(stmts, _)   => doFlow2(stmts, ctx)
      case IfExpr(c, a, b, _) =>
        val fc = flow2(c, ctx)
        val fa = flow2(a, ctx)
        val fb = flow2(b, ctx)
        DefFlow(fa.carries ++ fb.carries, fc.forwards ++ fa.forwards ++ fb.forwards)
      case m: MatchExpr                                       => matchFlow2(m, ctx)
      case h: HandleExpr                                      => handleFlow2(h, ctx)
      case _: Apply | _: Pipe | _: MethodCall | _: StaticCall => dispatch(t, ctx, applyFlow2, memberFlow2)
      case Resume(v, _)                                       =>
        val f = v.fold(defFlowNone)(flow2(_, ctx))
        DefFlow(if unit.typeOf(t).exists(holdsFunction) then f.carries else Set.empty, f.forwards)
      case Ascribed(e, _, _) => flow2(e, ctx)
      case other             =>
        val fs = Trees.children(other).map(flow2(_, ctx))
        val carries = fs.flatMap(_.carries).toSet
        DefFlow(if unit.typeOf(other).exists(holdsFunction) then carries else Set.empty, fs.flatMap(_.forwards).toSet)
    val amb = ambientOf(t)
    if amb.isEmpty then base else DefFlow(base.carries ++ amb, base.forwards)

  private def bindDef(defs: Map[String, Tree], p: Tree, init: Tree, names: List[String]): Map[String, Tree] =
    p match
      case BinderPat(n, _) => definitionOf(init, defs).fold(defs - n)(d => defs + (n -> d))
      case _               => defs -- names

  private def bindThen(ctx: DefCtx, p: Tree, init: Tree, names: List[String], carries: Set[SymbolId]): DefCtx =
    ctx.copy(env = ctx.env ++ names.map(_ -> carries), defs = bindDef(ctx.defs, p, init, names))

  /** Route a call tree to the apply or member flow of the analysis in use. */
  private def dispatch[C, R](
      t: Tree,
      ctx: C,
      apply: (Tree, Tree, List[Tree], C) => R,
      member: (Tree, Option[Tree], List[Tree], C) => R
  ): R =
    t match
      case Apply(f, args, _)           => apply(t, f, args, ctx)
      case Pipe(l, Apply(f, as, _), _) => apply(t, f, l :: as, ctx)
      case Pipe(l, f, _)               => apply(t, f, List(l), ctx)
      case m: MethodCall               => member(t, Some(m.receiver), m.args.getOrElse(Nil), ctx)
      case s: StaticCall               => member(t, None, s.args.getOrElse(Nil), ctx)
      case _                           => member(t, None, Nil, ctx)

  private def blockFlow2(stmts: List[Tree], ctx: DefCtx): DefFlow =
    stmts match
      case Nil                  => defFlowNone
      case (l: LetExpr) :: rest =>
        val init = flow2(l.init, ctx)
        val names = binderNames(l.pattern)
        val r = blockFlow2(rest, bindThen(ctx, l.pattern, l.init, names, init.carries))
        DefFlow(r.carries, init.forwards ++ r.forwards)
      case (f: FnDecl) :: rest =>
        val free = f.body.map(usedEffects(_, ctx.env -- f.params.map(_.name))).getOrElse(Set.empty)
        val inner = ctx.copy(env = ctx.env + (f.name -> free), defs = ctx.defs + (f.name -> f))
        blockFlow2(rest, inner)
      case e :: rest =>
        val f = flow2(e, ctx)
        if rest.isEmpty then f
        else
          val r = blockFlow2(rest, ctx)
          DefFlow(r.carries, f.forwards ++ r.forwards)

  private def doFlow2(stmts: List[Tree], ctx: DefCtx): DefFlow =
    stmts match
      case DoBind(p, e, _) :: rest =>
        val f = flow2(e, ctx)
        val names = binderNames(p)
        val r = blockFlow2(rest, bindThen(ctx, p, e, names, f.carries))
        DefFlow(r.carries, f.forwards ++ r.forwards)
      case other => blockFlow2(other, ctx)

  private def matchFlow2(m: MatchExpr, ctx: DefCtx): DefFlow =
    val scrutinee = flow2(m.scrutinee, ctx)
    val caseFlows = m.cases.map(c => caseFlow2(scrutinee.carries, ctx, c))
    DefFlow(caseFlows.flatMap(_.carries).toSet, scrutinee.forwards ++ caseFlows.flatMap(_.forwards))

  private def caseFlow2(carried: Set[SymbolId], ctx: DefCtx, c: MatchCase): DefFlow =
    val names = Patterns.alternatives(c.pattern).flatMap(binderNames).distinct
    val inner = ctx.copy(env = ctx.env ++ names.map(_ -> carried), defs = ctx.defs -- names)
    val g = c.guard.map(flow2(_, inner)).getOrElse(defFlowNone)
    val b = flow2(c.body, inner)
    DefFlow(b.carries, g.forwards ++ b.forwards)

  /** A nested handler: its own effects' operations are intercepted, so their deliveries reach the
    * clause parameters instead of leaving; the clauses' own forwards propagate. An ambient effect
    * the inner handler does not name passes through unchanged.
    */
  private def handleFlow2(h: HandleExpr, ctx: DefCtx): DefFlow =
    val own = effectsOf(h).toSet
    val subject = flow2(h.subject, ctx)
    def delivered(effect: String): Set[SymbolId] =
      subject.forwards.collect { case (e, f) if symbols(f).name == effect => e }
    val ret = h.returnClause.map { rc =>
      val names = binderNames(rc.param)
      flow2(rc.body, ctx.copy(env = ctx.env ++ names.map(_ -> subject.carries), defs = ctx.defs -- names))
    }.getOrElse(defFlowNone)
    val clauses = h.operationClauses.map { c =>
      val names = c.params.flatMap(binderNames)
      flow2(c.body, ctx.copy(env = ctx.env ++ names.map(_ -> delivered(c.effect)), defs = ctx.defs -- names))
    }
    DefFlow(
      (subject.carries ++ ret.carries ++ clauses.flatMap(_.carries)) -- own,
      subject.forwards.filterNot((e, f) => own.contains(e) || own.contains(f)) ++
        (ret.forwards ++ clauses.flatMap(_.forwards)).filterNot((e, _) => own.contains(e))
    )

  private def applyFlow2(call: Tree, callee: Tree, args: List[Tree], ctx: DefCtx): DefFlow =
    val f = flow2(callee, ctx)
    val argFlows = args.map(flow2(_, ctx))
    val carries = f.carries ++ argFlows.flatMap(_.carries)
    val forwards = f.forwards ++ argFlows.flatMap(_.forwards)
    val holds = unit.typeOf(call).exists(holdsFunction)
    val row = calleeRow(call)
    val own = definitionOf(callee, ctx.defs).filter(hasBody) match
      case Some(d) =>
        val s = summaryOf(d)
        (if holds then s.result else Set.empty[SymbolId], s.forwards)
      case None =>
        val effects = row.map(_.sym)
        (if holds then effects.toSet else Set.empty[SymbolId], rowForwards(row))
    withSignature(own, carries, row, holds, forwards)

  private def memberFlow2(call: Tree, receiver: Option[Tree], args: List[Tree], ctx: DefCtx): DefFlow =
    val recv = receiver.map(flow2(_, ctx))
    val argFlows = args.map(flow2(_, ctx))
    val carries = recv.map(_.carries).getOrElse(Set.empty[SymbolId]) ++ argFlows.flatMap(_.carries)
    val forwards = recv.map(_.forwards).getOrElse(Set.empty[(SymbolId, SymbolId)]) ++ argFlows.flatMap(_.forwards)
    operationOf(call) match
      case Some(o) =>
        val holds = unit.typeOf(call).exists(holdsFunction)
        DefFlow(if holds then carries else Set.empty, forwards ++ carries.map(e => (e, o.effect)))
      case None =>
        val (row, holds, effects) = rowOf(call)
        val own = if holds then effects.toSet else Set.empty[SymbolId]
        withSignature((own, rowForwards(row)), carries, row, holds, forwards)

  private def withSignature(
      own: (Set[SymbolId], Set[(SymbolId, SymbolId)]),
      carries: Set[SymbolId],
      row: List[CoreEffectBound],
      holds: Boolean,
      forwards: Set[(SymbolId, SymbolId)]
  ): DefFlow =
    val (ownCarries, ownForwards) = own
    val sigCarries = if holds then carries else Set.empty[SymbolId]
    val sigForwards = carriedForwards(carries, row)
    DefFlow(ownCarries ++ sigCarries, ownForwards ++ sigForwards ++ forwards)

  private def rowOf(call: Tree): (List[CoreEffectBound], Boolean, List[SymbolId]) =
    val row = calleeRow(call)
    (row, unit.typeOf(call).exists(holdsFunction), row.map(_.sym))

  private def rowForwards(row: List[CoreEffectBound]): Set[(SymbolId, SymbolId)] =
    val effects = row.map(_.sym)
    (for e <- effects; b <- row if effectTakesFunction(b) yield (e, b.sym)).toSet

  private def carriedForwards(
      carries: Set[SymbolId],
      row: List[CoreEffectBound]
  ): Set[(SymbolId, SymbolId)] =
    (for e <- carries; b <- row if effectTakesFunction(b) yield (e, b.sym)).toSet

  private def usedEffects(t: Tree, env: Map[String, Set[SymbolId]]): Set[SymbolId] =
    t match
      case Ident(n, _) => env.getOrElse(n, Set.empty)
      case _           => Trees.children(t).flatMap(usedEffects(_, env)).toSet

  private def definitionOf(t: Tree, defs: Map[String, Tree]): Option[Tree] =
    Trees.bare(t) match
      case Ident(n, _)   => defs.get(n).filter(hasBody)
      case l: LambdaExpr => Some(l)
      case _             => None

  /** A declaration without a body is a signature: its row and result type are all the caller has. */
  private def hasBody(d: Tree): Boolean =
    d match
      case f: FnDecl     => f.body.isDefined
      case _: LambdaExpr => true
      case _             => false

  private def ambientOf(t: Tree): Set[SymbolId] = Option(ambientAt.get(t)).getOrElse(Set.empty)

  /** Walk the unit's top-level items. A function or lambda body is its own lexical definition, so
    * the walk enters it with the enclosing bindings but no enclosing handler.
    */
  private def boundaryAll(): Unit =
    unit.items.foreach(walkBoundary(_, WalkCtx(topDefs, Nil)))

  private def walkBoundary(t: Tree, ctx: WalkCtx): Unit =
    t match
      case l: LambdaExpr =>
        walkDefaults(l.params.map(_.default), ctx)
        walkBoundary(l.body, ctx.copy(active = Nil, defs = ctx.defs -- l.params.map(_.name)))
      case f: FnDecl =>
        walkDefaults(f.params.map(_.default), ctx)
        f.body.foreach { b =>
          walkBoundary(b, ctx.copy(active = Nil, defs = (ctx.defs + (f.name -> f)) -- f.params.map(_.name)))
        }
      case Block(stmts, _)  => walkBlock(stmts, ctx)
      case DoExpr(stmts, _) =>
        walkBlock(
          stmts.map {
            case DoBind(p, e, s) => LetExpr(p, e, s)
            case other           => other
          },
          ctx
        )
      case h: HandleExpr =>
        walkBoundary(h.subject, ctx.copy(active = h :: ctx.active))
        h.returnClause.foreach(rc => walkBoundary(rc.body, ctx.copy(defs = ctx.defs -- binderNames(rc.param))))
        h.operationClauses.foreach(c =>
          walkBoundary(c.body, ctx.copy(defs = ctx.defs -- c.params.flatMap(binderNames)))
        )
      case m: MatchExpr =>
        walkBoundary(m.scrutinee, ctx)
        m.cases.foreach { c =>
          val inner = ctx.copy(defs = ctx.defs -- Patterns.alternatives(c.pattern).flatMap(binderNames))
          c.guard.foreach(walkBoundary(_, inner))
          walkBoundary(c.body, inner)
        }
      case IfExpr(c, a, b, _) =>
        walkBoundary(c, ctx)
        walkBoundary(a, ctx)
        walkBoundary(b, ctx)
      case Apply(f, args, _) =>
        checkCall(t, Some(f), ctx)
        walkBoundary(f, ctx)
        args.foreach(walkBoundary(_, ctx))
      case Pipe(l, Apply(f, as, _), _) => walkPipe(t, l, f, as, ctx)
      case Pipe(l, f, _)               => walkPipe(t, l, f, Nil, ctx)
      case m: MethodCall               =>
        if operationOf(m).isEmpty then checkCall(t, None, ctx)
        walkBoundary(m.receiver, ctx)
        m.args.getOrElse(Nil).foreach(walkBoundary(_, ctx))
      case s: StaticCall =>
        if operationOf(s).isEmpty then checkCall(t, None, ctx)
        s.args.getOrElse(Nil).foreach(walkBoundary(_, ctx))
      case other => Trees.children(other).foreach(walkBoundary(_, ctx))

  private def walkDefaults(defaults: List[Option[Tree]], ctx: WalkCtx): Unit =
    defaults.foreach(_.foreach(d => walkBoundary(d, ctx.copy(active = Nil))))

  private def walkPipe(call: Tree, l: Tree, f: Tree, as: List[Tree], ctx: WalkCtx): Unit =
    checkCall(call, Some(f), ctx)
    walkBoundary(l, ctx)
    walkBoundary(f, ctx)
    as.foreach(walkBoundary(_, ctx))

  private def walkBlock(stmts: List[Tree], ctx: WalkCtx): Unit =
    stmts match
      case Nil                  => ()
      case (l: LetExpr) :: rest =>
        walkBoundary(l.init, ctx)
        walkBlock(rest, ctx.copy(defs = bindDef(ctx.defs, l.pattern, l.init, binderNames(l.pattern))))
      case (f: FnDecl) :: rest =>
        walkBoundary(f, ctx)
        walkBlock(rest, ctx.copy(defs = ctx.defs + (f.name -> f)))
      case e :: rest =>
        walkBoundary(e, ctx)
        walkBlock(rest, ctx)

  private def checkCall(call: Tree, callee: Option[Tree], ctx: WalkCtx): Unit =
    val summary = callee.flatMap(c => definitionOf(c, ctx.defs).filter(hasBody)) match
      case Some(d) => summaryOf(d)
      case None    => signatureSummary(call)
    if unit.typeOf(call).exists(holdsFunction) then
      summary.result.foreach { e =>
        ctx.active.find(h => effectsOf(h).contains(e)).foreach { h =>
          if escapes(h, call) then report(call, e, h)
        }
      }
    summary.forwards.foreach { (e, f) =>
      ctx.active.find(h => effectsOf(h).contains(e)).foreach { hE =>
        val hF = ctx.active.find(h => effectsOf(h).contains(f))
        if hF.exists(h => indexOf(h, ctx.active) <= indexOf(hE, ctx.active)) then
          if escapes(hE, call, Boundary(List(call -> Set(f)), carryTaint = false)) then report(call, e, hE)
        else report(call, e, hE)
      }
    }

  private def signatureSummary(call: Tree): Summary =
    val (row, holds, effects) = rowOf(call)
    Summary(if holds then effects.toSet else Set.empty, rowForwards(row))

  private def indexOf(h: HandleExpr, active: List[HandleExpr]): Int = active.indexWhere(_ eq h)

  private def report(call: Tree, effect: SymbolId, h: HandleExpr): Unit =
    val key = (System.identityHashCode(call), effect.toInt, System.identityHashCode(h))
    if seen.add(key) then
      val bound = calleeRow(call).find(_.sym == effect).getOrElse(CoreEffectBound(effect, Nil))
      diags += diagnostic(call.span, bound, unit.typeOf(call))
