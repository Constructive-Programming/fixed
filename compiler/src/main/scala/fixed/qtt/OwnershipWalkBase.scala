package fixed.qtt

import java.util.concurrent.atomic.AtomicReference

import scala.collection.mutable
import scala.util.DynamicVariable

import fixed.ast.{Tree, Trees}
import fixed.core.{EffectBound, SymbolId, Type, TypeF, render}
import fixed.diagnostics.*
import fixed.source.Span
import fixed.typer.{Members, Program, Resolution}

/** One enclosing `handle` as seen from its subject. */
final private[qtt] case class HandleFrame(
    /** The effects it handles. */
    effects: Set[SymbolId],
    /** Owners live where it was entered; an abort of a handled effect stops there, so they outlive it. */
    entered: Set[Tree],
    /** Whether its resuming clauses may let a continuation-capturing closure escape. */
    escaping: Boolean,
    /** Entered binders live across a multi-shot operation of a handled effect, with the first such site. */
    across: mutable.LinkedHashMap[Tree, Span] = mutable.LinkedHashMap.empty
)

/** The dynamically scoped part of a walk, restored where the construct that set it ends: the effects handled around
  * here, the enclosing `handle` subjects (innermost first) and their frames, the effects the enclosing lambdas' types
  * declare, the collectors and raised instances of the handle subjects being walked (innermost first, the function's
  * own last), the lambda depth of the body of the innermost abortive clause, the lambda depth, the depth of the
  * innermost function or lambda invocation, and whether an enclosing handler may capture an escaping continuation.
  * Clauses borrow like nested closures but execute inside the enclosing invocation: only a new function or lambda
  * separates its aborts from that invocation's owners.
  */
final private[qtt] case class WalkScope(
    handled: Set[SymbolId],
    /** Enclosing `handle` frames, innermost first. */
    frames: List[HandleFrame],
    lambdaRow: Set[SymbolId],
    collectors: List[mutable.LinkedHashMap[EffectBound, Type]],
    raising: List[mutable.LinkedHashSet[EffectBound]],
    receiving: Option[Int],
    depth: Int,
    /** The depth of the innermost function or lambda invocation. */
    invocation: Int,
    /** Whether an enclosing handler may let a continuation-capturing closure escape. */
    escapingContinuation: Boolean = false
)

/** The state of one function body's walk and its cleanup bookkeeping: what is live, what an abort may clean, which
  * effects cleanups perform, and which suppressed payloads they may meet. `owner` is the function's symbol (or the
  * data type for `release`); the walk of a local function starts at lambda depth `startDepth`.
  */
abstract private[qtt] class WalkBase(
    round: Round,
    decl: Trees.FnLike,
    owner: SymbolId,
    inPrelude: Boolean,
    startDepth: Int
):
  import fixed.core.SymKind

  protected type Env = Map[String, Bound]

  protected val analysis: Analysis = round.analysis
  protected val unit: Program = analysis.unit
  protected val symbols: fixed.core.SymbolTable = analysis.symbols
  protected val types: Types = analysis.types
  protected val scope: Map[String, SymbolId] = symbols.scopeFor(inPrelude)

  /** The type parameters that a caller gives, with their `Cleanup`: those of the function, or of the member's own. */
  protected val tparams: List[SymbolId] = symbols.typeParamsOf(analysis.memberOf.getOrElse(owner, owner))

  protected def bodySummary(body: SymbolId): Option[FnSummary] = round.ofBody(body)

  /** Whether this is a member's body: its row is the member's, and `self` is a parameter of it. */
  protected val isMember: Boolean = symbols(owner).kind == SymKind.Method

  protected val (declared, writtenCleanup) =
    if isMember then (symbols(owner).info.row.map(_.sym).toSet, Set.empty[SymbolId])
    else analysis.written(decl, scope, tparams)

  /** Whether `t` introduces a parameter of this function: a `FnParam`, or the body itself for a member's `self`. */
  protected def parameter(t: Tree): Boolean = t match
    case _: Trees.FnParam => true
    case _                => isMember && (t eq decl)

  /** A `release` declares its effects in the row of its `Resource` satisfaction: the cleanups in its body may
    * perform them.
    */
  private val releaseDeclared: Set[SymbolId] = decl match
    case m: Trees.InstanceMethod if m.name == "release" && symbols(owner).kind == SymKind.Data =>
      types.releaseRow(owner, tparams.map(Type.TypeRef(_, Nil))).toList.flatten.map(_.sym).toSet
    case _ => Set.empty

  /** Live state: binder tree -> live. A binder absent from the map is out of scope. */
  private val liveCell = AtomicReference(Map.empty[Tree, Boolean])

  protected def live: Map[Tree, Boolean] = liveCell.get

  protected def live_=(state: Map[Tree, Boolean]): Unit = liveCell.set(state)

  /** Whether owner `b` belongs to the innermost function or lambda invocation. */
  private def mine(b: Binder): Boolean = b.depth >= current.invocation

  /** The owners live here. The body of a closure can name one from outside it, but meets no value that waits there. */
  private def owners: Iterable[Binder] =
    live.collect { case (b, true) => b }.flatMap(binders.get).filter(b => b.name.nonEmpty || mine(b))

  /** The parameters of a member's body that its caller cleans, whatever the body does with them, and the names it
    * gives to parts of them.
    */
  protected val lent = mutable.Set.empty[Tree]

  protected val partial = mutable.Set.empty[Tree]
  protected val dup = mutable.Set.empty[Tree]

  /** Field paths moved out of a still-live owner (`pair.first`): binder -> paths. Once every field that needs
    * cleanup is moved the owner counts as moved; an owner left with parts to clean is rejected where it ends.
    */
  private val fieldsCell = AtomicReference(Map.empty[Tree, Set[List[String]]])

  protected def fields: Map[Tree, Set[List[String]]] = fieldsCell.get

  protected def fields_=(state: Map[Tree, Set[List[String]]]): Unit = fieldsCell.set(state)

  /** The binders whose obligations flowed into a `let` or pattern binder: duplicating the binder duplicates them. */
  protected val origins = mutable.HashMap.empty[Tree, Set[Tree]]
  protected val moveLog = mutable.ArrayBuffer.empty[Tree]
  protected val movedSpan = mutable.HashMap.empty[Tree, Span]
  protected val cleanupParams = mutable.LinkedHashSet.empty[SymbolId]
  protected val cleanupFx = mutable.LinkedHashSet.empty[EffectBound]
  protected val binders = mutable.HashMap.empty[Tree, Binder]

  /** Owners live where something may abort ([[abortPoint]]), with the first such place: each needs its cleanup
    * (settled in [[exposures]] once the parameter modes are known), unless it is cleaned there anyway.
    */
  private val exposed = mutable.LinkedHashMap.empty[Tree, Span]
  protected val cleaned = mutable.Set.empty[Tree]

  /** Owners live where a multi-shot effect operation or call is performed, with the first such site. */
  protected val multishotLive = mutable.LinkedHashMap.empty[Tree, Span]

  /** Borrowed binders live across a multi-shot operation inside an escaping handler that does not handle it. */
  protected val multishotEscapes = mutable.LinkedHashMap.empty[Tree, Span]

  /** Outer binders borrowed across a multi-shot operation in an escaping handler that handles it. */
  protected val multishotContinuationEscapes = mutable.LinkedHashMap.empty[Tree, Span]

  /** Effects with at least one operation declared `multishot`. */
  protected val multishotEffects: Set[SymbolId] = analysis.multishotOpEffects

  /** Rigid row variables of this function across which an owned resource is live. */
  protected val nonMultishotRowVars = mutable.LinkedHashSet.empty[(SymbolId, Option[SymbolId])]

  /** Live binders seen across a call whose row contains each row variable, checked once parameter modes are known. */
  protected val rowVarLive = mutable.LinkedHashMap.empty[SymbolId, mutable.LinkedHashSet[Tree]]

  /** The handle subjects being walked: each collects the failure instances with a mandatory payload its subject can
    * raise ([[noteRow]]), which its abortive clauses may find suppressed on the failure they catch.
    */
  protected val hidden = mutable.LinkedHashMap.empty[EffectBound, Type]

  private val scoped = DynamicVariable(
    WalkScope(
      Set.empty,
      Nil,
      Set.empty,
      List(hidden),
      List(mutable.LinkedHashSet.empty[EffectBound]),
      None,
      startDepth,
      startDepth,
      false
    )
  )

  protected def current: WalkScope = scoped.value

  /** Run `body` with the scoped state changed by `change`, restored after it. */
  protected def within(change: WalkScope => WalkScope)(body: => Unit): Unit =
    scoped.withValue(change(current))(body)

  protected def depth: Int = current.depth

  protected def nested(body: => Unit): Unit = within(s => s.copy(depth = s.depth + 1))(body)

  protected def report(code: DiagCode, span: Span, msg: String): Unit =
    if !inPrelude then round.diags += Diagnostic(Severity.Error, code, span, msg)

  protected def arrow: Option[Type.ArrowType] = symbols(owner).info match
    case a: Type.ArrowType => Some(a)
    case _                 => None

  protected def paramTypes(arity: Int, info: Option[Type]): List[Option[Type]] =
    info.map(_.function) match
      case Some(Type.ArrowType(Type.TupleType(ts), _, _)) => ts.map(Some(_)).padTo(arity, None)
      case Some(Type.ArrowType(t, _, _)) if arity == 1    => List(Some(t))
      case _                                              => List.fill(arity)(None)

  protected def bind(b: Binder, env: Env): Env =
    live = live.updated(b.tree, true)
    binders(b.tree) = b
    env + (b.name -> Bound.Var(b))

  protected def concrete(b: Binder): Boolean = types.concrete(b.tpe)

  def needParam(p: SymbolId): Unit = cleanupParams += p

  /** Whether the function's written row has an abortive operation (Rule E3.3). */
  protected lazy val aborts: Boolean =
    declared.exists(e => symbols.membersOf(e).exists(m => Members.abortive(symbols, e, m.name)))

  /** The instantiated effect row of a callable type `t`. */
  protected def rowEffects(t: Option[Type]): List[EffectBound] =
    t.map(_.function) match
      case Some(Type.ArrowType(_, _, fx)) => fx.effects
      case _                              => Nil

  private def combineParts(parts: Iterable[(Set[SymbolId], Set[SymbolId])]): (Set[SymbolId], Set[SymbolId]) =
    parts.foldLeft((Set.empty[SymbolId], Set.empty[SymbolId])) { case ((es, vs), (moreE, moreV)) =>
      (es ++ moreE, vs ++ moreV)
    }

  private def effectPartsOfType(t: Type, seen: Set[SymbolId]): (Set[SymbolId], Set[SymbolId]) =
    t match
      case Type.TypeRef(sym, _) if symbols(sym).kind == SymKind.Effect                     => (Set(sym), Set.empty)
      case Type.TypeRef(sym, Nil) if symbols(sym).kind == SymKind.TypeParam                => (Set.empty, Set(sym))
      case Type.TypeRef(sym, args) if symbols(sym).kind == SymKind.TypeAlias && !seen(sym) =>
        val by = symbols.argumentsOf(sym, args)
        effectPartsOfType(symbols(sym).info.substituted(by), seen + sym)
      case Type.TupleType(items) => combineParts(items.map(effectPartsOfType(_, seen)))
      case Type.IsBound(bs)      => combineParts(bs.map(effectPartsOfType(_, seen)))
      case other                 => combineParts(other.children.map(effectPartsOfType(_, seen)))

  /** The concrete effect symbols and row variables denoted by effect bound `e`. */
  protected def effectParts(e: EffectBound): (Set[SymbolId], Set[SymbolId]) =
    symbols(e.sym).kind match
      case SymKind.Effect    => (Set(e.sym), Set.empty)
      case SymKind.TypeParam => combineParts(e.args.map(effectPartsOfType(_, Set.empty)))
      case SymKind.TypeAlias => effectPartsOfType(Type.TypeRef(e.sym, e.args), Set.empty)
      case _                 => (Set.empty, Set.empty)

  protected def rowEffectParts(effects: List[EffectBound]): (Set[SymbolId], Set[SymbolId]) =
    combineParts(effects.map(effectParts))

  protected def rowVarsIn(effects: List[EffectBound]): Set[SymbolId] = rowEffectParts(effects)._2

  protected def multishotEffectsInRow(effects: List[EffectBound]): Set[SymbolId] =
    rowEffectParts(effects)._1.filter(multishotEffects.contains)

  /** Record live binders across a call whose row carries row variables; checked against parameter modes at function end. */
  protected def noteRowVarLive(t: Option[Type]): Unit =
    val vars = rowVarsIn(rowEffects(t))
    if vars.nonEmpty then
      vars.foreach { v =>
        val seen = rowVarLive.getOrElseUpdate(v, mutable.LinkedHashSet.empty)
        seen ++= owners.map(_.tree)
      }

  /** Record binders live at a multi-shot operation of effects `msEffects`; handled frames decide whether outer binders
    * are merely borrowed, moved, or captured by an escaping continuation.
    */
  protected def multishotPoint(msEffects: Set[SymbolId], span: Span): Unit =
    if msEffects.nonEmpty then
      current.frames.find(f => msEffects.subsetOf(f.effects)) match
        case Some(frame) =>
          owners.map(_.tree).foreach { b =>
            val _ = (if frame.entered(b) then frame.across else multishotLive).getOrElseUpdate(b, span)
          }
        case None =>
          owners.map(_.tree).foreach { b =>
            val _ = multishotLive.getOrElseUpdate(b, span)
            if current.escapingContinuation then
              val _ = multishotEscapes.getOrElseUpdate(b, span)
          }

  /** Resolve the effect symbol of an operation call, including an effect-row alias and imported effects. */
  protected def operationEffect(s: Trees.StaticCall): Option[SymbolId] =
    unit.typing
      .flatMap(_.operations.find(o => o.call eq s).map(_.effect))
      .orElse(scope.get(s.qualifier))
      .flatMap(effectAliasTarget)

  private def effectAliasTarget(id: SymbolId): Option[SymbolId] =
    symbols(id).kind match
      case SymKind.Effect    => Some(id)
      case SymKind.TypeAlias =>
        def one(t: Type): Option[SymbolId] = t match
          case Type.TypeRef(e, _) if symbols(e).kind == SymKind.Effect    => Some(e)
          case Type.TypeRef(e, _) if symbols(e).kind == SymKind.TypeAlias => effectAliasTarget(e)
          case Type.IsBound(List(b))                                      => one(b)
          case _                                                          => None
        one(symbols(id).info)
      case _ => None

  /** The resolved effect symbol of handler clause `c`. */
  protected def clauseEffect(c: Trees.OperationClause): Option[SymbolId] =
    val info = unit.typing.flatMap(_.types.clauseOf(c))
    info.map(_.effect).orElse(scope.get(c.effect))

  /** The row variables in a function/type signature, including those of its parameter function types. */
  protected def rowVarsOf(id: SymbolId): Set[SymbolId] =
    def all(t: Type): List[EffectBound] = t match
      case Type.ArrowType(l, r, fx) => fx.effects ++ all(l) ++ all(r)
      case Type.Generic(_, _, fn)   => all(fn)
      case other                    => other.children.flatMap(all)
    rowVarsIn(all(symbols(id).info))

  /** Row variables of `target` that an imported contract marks as non-multishot. */
  protected def importedRowVars(c: ImportedContract, target: SymbolId): Set[(SymbolId, Option[SymbolId])] =
    val vars = rowVarsOf(target)
    val tps = symbols.typeParamsOf(target)
    c.nonMultishotRowVars.flatMap { (row, held) =>
      vars.filter(v => if row.isEmpty then symbols.isUnnamedRow(v) else symbols(v).name == row)
        .map(_ -> held.flatMap(p => tps.find(symbols(_).name == p)))
    }.toSet

  /** What of a value of type `t` may carry an obligation: `None` for a known owner, else each type parameter in it. */
  protected def heldTypes(t: Type): List[Option[SymbolId]] =
    if types.concrete(t) then List(None)
    else
      t.folded[List[SymbolId]] {
        case TypeF.TypeRefF(p, Nil) if symbols(p).kind == SymKind.TypeParam => List(p)
      }.distinct.map(Some(_))

  /** Reject a call of `s` that instantiates a non-multishot row variable to a multishot effect and holds an owner
    * across it, at the instantiation `by`; propagate rigid row variables to this function's summary.
    */
  protected def checkCalleeRowVars(s: FnSummary, inst: Option[Type], by: Map[SymbolId, Type], at: Tree): Unit =
    if s.nonMultishotRowVars.nonEmpty then
      val row = rowEffects(inst)
      s.nonMultishotRowVars.foreach { (r, held) =>
        val (effects, vars) = rowEffectParts(row.filter(_.sym == r))
        val bad = effects.intersect(multishotEffects)
        val owners = held.fold(List(None))(p => heldTypes(by.getOrElse(p, Type.TypeRef(p, Nil))))
        if bad.isEmpty then nonMultishotRowVars ++= vars.flatMap(v => owners.map(v -> _))
        else if !owners.contains(None) then owners.flatten.foreach(p => unowed(Type.TypeRef(p, Nil)))
        else
          val rowVar =
            if symbols.isUnnamedRow(r) then "an unnamed row variable" else s"`${symbols(r).name}`"
          report(
            DiagCode.E072,
            at.span,
            s"`${s.name}` keeps an owned resource live across $rowVar, instantiated with multi-shot effect `${symbols(bad.head).name}`"
          )
      }

  protected def require(plan: TypeCleanup, span: Span, what: String): Unit =
    val (fx, ps) = types.effects(plan)
    val handled = current.handled
    val lambdaRow = current.lambdaRow
    noteRow(fx)
    cleanupParams ++= ps
    fx.foreach { e =>
      if !handled(e.sym) && !lambdaRow(e.sym) then cleanupFx += e
      if !declared(e.sym) && !releaseDeclared(e.sym) && !handled(e.sym) && !lambdaRow(e.sym) then
        report(
          DiagCode.E080,
          span,
          s"cleanup of $what performs effect ${symbols(e.sym).name}, which `${decl.name}` does not declare"
        )
    }

  /** Whether effect `e` has an abortive operation (Rule E3.3). */
  protected def abortive(e: SymbolId): Boolean =
    symbols.membersOf(e).exists(m => Members.abortive(symbols, e, m.name))

  protected def intrinsic(t: Tree): Option[String] =
    unit.resolutionOf(Trees.bare(t)).collect { case Resolution.Intrinsic(n) => n }

  protected def isBorrowed(name: String, env: Env): Boolean =
    env.get(name).exists {
      case _: Bound.Borrowed => true
      case _                 => false
    }

  /** The tracked binder that `t` names, if it is a name bound to one. */
  protected def varOf(t: Tree, env: Env): Option[Binder] = Trees.bare(t) match
    case i: Trees.Ident => env.get(i.name).collect { case Bound.Var(b) => b }
    case _              => None

  /** The depth of the clause whose snapshot `t` is or is part of: `Fail.suppressed()` in a clause, or a name bound
    * to (a part of) one.
    */
  protected def entrySource(t: Tree, env: Env): Option[Int] = Trees.bare(t) match
    case s: Trees.StaticCall if intrinsic(s).contains("suppressed") => current.receiving
    case Trees.Ident(n, _)                                          => env.get(n).collect { case Bound.Entry(d) => d }
    case _                                                          => None

  /** Whether `t` is a borrow of a suppressed payload: `e.payload()` at a type with an obligation, or a name bound to
    * (a part of) one.
    */
  protected def borrowSource(t: Tree, env: Env): Boolean = Trees.bare(t) match
    case Trees.Ident(n, _)   => isBorrowed(n, env)
    case m: Trees.MethodCall => intrinsic(m).contains("payload") && typeOf(m).exists(types.concrete)
    case _                   => false

  /** `e.payload()` at a type with an obligation borrows the payload of a clause that is still running: `e` must be a
    * name bound to an entry of the snapshot of an enclosing clause of this function, outside any lambda entered
    * since (which could run after the clause ended). An escaped snapshot, a parameter or any other value gives no such
    * proof (`E085`).
    */
  protected def projection(t: Tree, env: Env): Boolean = Trees.bare(t) match
    case m: Trees.MethodCall =>
      val running = Trees.bare(m.receiver) match
        case Trees.Ident(n, _) =>
          env.get(n).exists { case Bound.Entry(d) => d >= current.invocation; case _ => false }
        case _ => false
      if !running then
        report(
          DiagCode.E085,
          m.span,
          s"`payload()` at `${typeOf(m).fold("?")(symbols.render)}` borrows a payload its receiving clause releases: " +
            "call it on an entry of `Fail.suppressed()` of a clause that is still running, outside any closure"
        )
      running
    case _ => true

  /** The type parameters of this function that may stand for no owner ([[FnSummary.projects]]). */
  protected val projected = mutable.LinkedHashSet.empty[SymbolId]

  /** `e.payload()` at a type that mentions a type parameter of the function and no concrete owner: record those
    * parameters, for the instantiations to check (`E085` at an owner).
    */
  protected def genericProjection(m: Trees.MethodCall): Unit =
    if intrinsic(m).contains("payload") then typeOf(m).foreach(unowed)

  /** `t` may carry no obligation: record the type parameters of this function it mentions, unless it is known. */
  protected def unowed(t: Type): Unit =
    if types.tracked(t) && !types.concrete(t) then
      projected ++= t.folded[List[SymbolId]] {
        case TypeF.TypeRefF(p, Nil) if tparams.contains(p) => List(p)
        case TypeF.CapRefF(c, _, _) if selfCap.contains(c) => List(c)
      }

  /** A value of type `t`: an array copies what it reads and releases no element, so its elements own nothing. The backend
    * refuses a known owner (`B005`).
    */
  protected def elements(t: Type): Unit =
    t match
      case Type.TypeRef(a, List(e)) if symbols.prelude.get("Array").contains(a) => unowed(e)
      case _                                                                    => ()

  /** A call of a function that takes no owner at some of its type parameters ([[FnSummary.projects]]): `E085` where one
    * is instantiated at a type with an obligation. At a type parameter of this function, the same holds of that.
    */
  protected def projectingCall(s: FnSummary, by: Map[SymbolId, Type], at: Tree): Unit =
    projected ++= s.projects.filter(selfCap.contains)
    s.projects.flatMap(by.get).foreach { t =>
      unowed(t)
      if types.concrete(t) then
        report(
          DiagCode.E085,
          at.span,
          s"`${s.name}` takes no `${symbols.render(t)}`, which carries an obligation: it keeps one in an array, which releases no element, holds one across a multi-shot effect operation, lets a closure that reads one leave its scope, calls a member that hands on a part of one it only borrows, or projects a suppressed payload, which borrows from a receiving clause it cannot prove live"
        )
    }

  /** Bind the binders of `p`, matched against `t`, as snapshot entries or as borrows when `t` is one. */
  protected def provenance(p: Tree, t: Tree, env: Env): Option[Env] =
    entrySource(t, env) match
      case Some(d) =>
        Some(patternBinders(p, typeOf(t)).foldLeft(env)((e, b) => e + (nameOf(b._1) -> Bound.Entry(d))))
      case None if borrowSource(t, env) =>
        projection(t, env)
        Some(patternBinders(p, typeOf(t)).foldLeft(env) { (e, b) =>
          val n = nameOf(b._1)
          e + (n -> (if types.tracked(b._2) then Bound.Borrowed(n) else Bound.Plain))
        })
      case None => None

  protected def borrowedUse(name: String, at: Tree): Unit =
    report(
      DiagCode.E072,
      at.span,
      s"`$name` borrows a suppressed payload, which its receiving clause releases: it can be read, not moved, released or kept"
    )

  /** The payload type of an abortive operation of instance `e` (`Fail of H`: `H`), when it is concrete and carries a
    * mandatory obligation (Rule Q7.6.b); an affine-only or plain payload needs no release.
    */
  private def resourcePayload(e: EffectBound): Option[Type] =
    val by = symbols.argumentsOf(e.sym, e.args.map(zonk))
    fixed.typer.Resources.abortivePayload(symbols, e.sym).map(_.substituted(by)).filter(owes)

  /** Whether a payload of type `t` needs a release: a concrete owner, or a type over the function's own type
    * parameters that some instantiation makes one (kept symbolic, substituted at each call, [[noteCallee]]).
    */
  private def owes(t: Type): Boolean =
    if mentionsParam(t) then types.needs(t) && t.depth <= maxNesting else types.mandatory(t)

  /** The deepest payload type a summary keeps: a polymorphic recursion that grows it (`f(Box.Box(x))`) stops here.
    * A payload beyond it is not released by its clause; it is marked owned when raised (`fx_abort_owned`), so the
    * program ends (status 105) rather than free it.
    */
  private val maxNesting = 6

  protected def mentionsParam(t: Type): Boolean =
    t.any { case TypeF.TypeRefF(p, Nil) if symbols(p).kind == SymKind.TypeParam => true }

  /** Record the instances of `fx` whose failures carry a mandatory payload: in the program's set, and in each handle
    * subject being walked.
    */
  protected def noteRow(fx: List[EffectBound]): Unit =
    fx.foreach { e =>
      val inst = EffectBound(e.sym, e.args.map(zonk))
      if abortive(e.sym) then
        val _ = current.raising.head.add(inst)
      resourcePayload(e).foreach(t => note(inst, t))
    }

  /** A failure instance whose payload must be released, which may ride on a failure leaving the current scope. */
  protected def note(inst: EffectBound, t: Type): Unit =
    round.failing += inst
    if !mentionsParam(t) then round.suppressible(inst) = t
    current.collectors.head(inst) = t

  /** A call of a function value the analysis cannot follow: any failure it lets out may carry any concrete owned
    * payload of the program suppressed (conservative; a payload over a type parameter is not covered, and is caught
    * at run time, `fx_abort_owned`).
    */
  protected def noteUnknown(): Unit =
    round.known.foreach((e, t) => note(e, t))

  /** A call of `s`: the payloads that may leave it suppressed ([[FnSummary.suppresses]]), its type parameters replaced
    * by the types `by` of this use.
    */
  protected def noteCallee(s: FnSummary, by: Map[SymbolId, Type]): Unit =
    s.suppresses.foreach { (e, t) =>
      val at = zonk(t.substituted(by))
      if owes(at) then note(EffectBound(e.sym, e.args.map(a => zonk(a.substituted(by)))), at)
    }

  /** What may abort when a cleanup of plan `plan` runs: `Some(e)` an abortive effect of a `release`, `None` the
    * cleanup of a type parameter, which some instantiation may make abortive.
    */
  protected def planAborts(plan: TypeCleanup): List[Option[SymbolId]] =
    val (fx, ps) = types.effects(plan)
    noteRow(fx)
    fx.map(_.sym).filter(abortive).distinct.map(Some(_)) ++ (if ps.nonEmpty then List(None) else Nil)

  /** What may abort in an (instantiated) effect row: its abortive effects, the cleanups its `Cleanup of X` entries
    * stand for, and `None` for a row variable of this function's own signature, which a caller may instantiate to
    * an abortive effect. An unsolved variable stands for no effect.
    */
  private def rowAborts(fx: List[EffectBound]): List[Option[SymbolId]] =
    def arg(t: Type): List[Option[SymbolId]] = zonk(t) match
      case Type.TupleType(items)                                        => items.flatMap(arg)
      case Type.TypeRef(e, as) if symbols(e).kind == SymKind.Effect     => rowAborts(List(EffectBound(e, as)))
      case Type.TypeRef(p, Nil) if symbols(p).kind == SymKind.TypeParam => List(None)
      case _                                                            => Nil
    fx.flatMap { e =>
      if symbols.prelude.get("Cleanup").contains(e.sym) then e.args.flatMap(a => planAborts(types.cleanup(zonk(a))))
      else if symbols(e.sym).kind == SymKind.TypeParam then e.args.flatMap(arg)
      else if symbols(e.sym).kind == SymKind.Effect && abortive(e.sym) then List(Some(e.sym))
      else Nil
    }.distinct

  protected def arrowAborts(t: Option[Type]): List[Option[SymbolId]] =
    val fx = rowEffects(t)
    noteRow(fx)
    rowAborts(fx)

  /** Something here may abort for `sources` ([[planAborts]]): every owner of this body live now is cleaned by the
    * abort (the backend's `untilMoved` and `scoped`), so it needs its cleanup, except where a `handle` that
    * catches every source was entered after it.
    */
  protected def abortPoint(sources: List[Option[SymbolId]], span: Span): Unit =
    if sources.nonEmpty then
      val survivors = sources.map {
        case Some(e) => current.frames.find(_.effects(e)).fold(Set.empty[Tree])(_.entered)
        case None    => Set.empty[Tree]
      }
      owners.filter(b => mine(b) && survivors.exists(!_(b.tree))).foreach { b =>
        val _ = exposed.getOrElseUpdate(b.tree, span)
      }

  /** Require the cleanup of each owner an abort may clean ([[abortPoint]]) that no scope end, arm or earlier rule
    * already cleans, except `skip` (borrowed and duplicating parameters).
    */
  protected def exposures(skip: Set[Tree]): Unit =
    exposed.foreach { (b, span) =>
      binders.get(b).filter(_.name.isEmpty).foreach { x =>
        val _ = round.waits.put(x.tree, x.tree)
      }
      if !cleaned(b) && !skip(b) then
        binders.get(b).foreach { x =>
          val it = item(x)
          if it.plan != TypeCleanup.NoCleanup then require(it.plan, span, s"${shown(x)} on an abort before it moves")
        }
    }

  /** `b` in a message: its name, or its type for a value that waits for the operands after it. */
  protected def shown(b: Binder): String =
    if b.name.isEmpty then s"a value of type `${symbols.render(b.tpe)}`" else s"`${b.name}`"

  protected def item(b: Binder): CleanupItem = CleanupItem(b.tree, b.name, b.tpe, types.cleanup(b.tpe))

  protected def exitItem(scope: Tree, b: Binder, span: Span): Unit =
    cleanupAt(round.exits, scope, b, span, valueOf(scope))

  /** Table the cleanup of `b` under `key`, where its scope or arm ends at `span` yielding a value of type `value`. */
  protected def cleanupAt(
      table: java.util.IdentityHashMap[Tree, List[CleanupItem]],
      key: Tree,
      b: Binder,
      span: Span,
      value: => Option[Type]
  ): Unit =
    val it = item(b)
    if !lent(b.tree) then unreleased(b.tpe, b.tree)
    if it.plan != TypeCleanup.NoCleanup && !lent(b.tree) then
      round.add(table, key, it)
      cleaned += b.tree
      require(it.plan, span, s"`${b.name}`")
      val fails = planAborts(it.plan)
      abortPoint(fails, span)
      delivered(value, span, fails.nonEmpty)

  /** The type of the value a scope yields. */
  private def valueOf(scope: Tree): Option[Type] = scope match
    case c: Trees.MatchCase       => typeOf(c.body)
    case l: Trees.LambdaExpr      => typeOf(l.body)
    case c: Trees.OperationClause => typeOf(c.body)
    case r: Trees.ReturnClause    => typeOf(r.body)
    case _ if scope eq decl       => arrow.map(_.rhs)
    case _                        => typeOf(scope)

  /** A scope whose cleanup aborts after it produced its owned value of type `value` cleans that value too, since its
    * receiver never gets it (the backend's `Cleanups.delivering`): so the scope needs that cleanup as well when the
    * row can abort.
    */
  protected def delivered(value: Option[Type], span: Span, fails: Boolean): Unit =
    if aborts || fails then
      value.filter(types.tracked).map(types.cleanup).filter(_ != TypeCleanup.NoCleanup).foreach(plan =>
        require(plan, span, "the result on an abort before its delivery")
      )

  protected def discard(at: Tree, binder: Tree, name: String, t: Type): Unit =
    val plan = types.cleanup(t)
    unreleased(t, binder)
    if plan != TypeCleanup.NoCleanup then
      round.add(round.discards, at, CleanupItem(binder, name, t, plan))
      require(plan, at.span, if name.isEmpty then "a dropped value" else s"`$name`")
      abortPoint(planAborts(plan), at.span)

  /** A value of type `t`, which `binder` has, is dropped. One of type `Self` in a default body has no `Cleanup` there, so
    * it is no resource: the parameter that it came from takes none, and without one the member has no resource for `Self`.
    */
  private def unreleased(t: Type, binder: Tree): Unit =
    val self = selfCap.exists(c => t.any { case TypeF.CapRefF(`c`, _, _) => true })
    if types.anyRelease && self && !markDup(binder) then unowed(t)

  protected def markDup(t: Tree): Boolean

  protected def typeOf(t: Tree): Option[Type] = unit.typeOf(t).map(zonk)

  /** The capability whose default body this is, or is in: a value of it is of type `Self`. */
  def selfCap: Option[SymbolId] = analysis.defaultOf.get(owner)

  /** `t` with its variables solved, and with the type that stands for each bound, but for `Self` in a default body, also
    * inside another bound (`is Optional of Self`).
    */
  protected def zonk(t: Type): Type =
    def selves(t: Type): List[Type] = t match
      case Type.IsBound(List(Type.CapRef(c, _, _))) if selfCap.contains(c) => List(t)
      case _                                                               => t.children.flatMap(selves)
    def known(t: Type): Type = t match
      case _: (Type.IsBound | Type.CapRef) => analysis.represent(t)
      case other                           => other.mapChildren(known)
    unit.typing.fold(t) { s =>
      val solved = s.unifier.zonk(t)
      val hidden: Map[Type, Type] =
        if selfCap.isEmpty then Map.empty
        else selves(solved).distinct.zipWithIndex.map((self, i) => self -> Type.TypeVar(Int.MinValue + i)).toMap
      Members.replaced(known(Members.replaced(solved, hidden)), hidden.map(_.swap))
    }

  /** The type parameters of function `sym`, if the callee is known, at the types that its use `ref` gives them. */
  protected def instantiationAt(sym: Option[SymbolId], ref: Tree): Map[SymbolId, Type] =
    sym.zip(unit.typing).fold(Map.empty)((f, s) => s.solvedAt(f, ref))

  /** The instantiation of member `s`'s type parameters, from its declared and its recorded (instantiated) types. */
  protected def instantiation(s: SymbolId, inst: Option[Type]): Map[SymbolId, Type] =
    val tps = symbols.typeParamsOf(s).toSet
    val acc = mutable.HashMap.empty[SymbolId, Type]
    def go(p: Type, a: Type): Unit = (p.function, a.function) match
      case (Type.TypeRef(x, Nil), _) if tps(x)                    => if !acc.contains(x) then acc(x) = a
      case (Type.ArrowType(pl, pr, _), Type.ArrowType(al, ar, _)) => pairwise(List(pl, pr), List(al, ar))
      case (Type.TupleType(ps), Type.TupleType(as))               => pairwise(ps, as)
      case (Type.TypeRef(x, ps), Type.TypeRef(y, as)) if y == x   => pairwise(ps, as)
      case _                                                      => ()
    def pairwise(ps: List[Type], as: List[Type]): Unit = if ps.size == as.size then ps.zip(as).foreach(go)
    inst.foreach(go(symbols(s).info, _))
    acc.toMap

  protected def nameOf(b: Tree): String = b match
    case Trees.BinderPat(n, _) => n
    case _                     => ""

  /** The binder and wildcard leaves of pattern `p` matched against a value of type `t`, each with its type where
    * known; through ascriptions only where `ascribed`.
    */
  private def leaves(p: Tree, t: Option[Type], ascribed: Boolean): List[(Tree, Option[Type])] =
    def go(p: Tree, t: Option[Type]): List[(Tree, Option[Type])] = p match
      case _: Trees.BinderPat | _: Trees.WildcardPat => List(p -> t)
      case Trees.TuplePat(es, _)                     => es.zip(tupleParts(t, es.size)).flatMap((e, et) => go(e, et))
      case Trees.DataVariantPat(_, v, fs, _)         =>
        val fts = fieldTypes(t, v)
        fs.toList.flatten.zipWithIndex.flatMap((f, i) => go(f, fts.lift(i)))
      case Trees.StructDestructurePat(_, fs, _, _) => fs.flatMap((n, f) => go(f, fieldTypeByName(t, n)))
      case Trees.OrPat(l, _, _)                    => go(l, t)
      case Trees.Ascribed(e, _, _) if ascribed     => go(e, t)
      case _                                       => Nil
    go(p, t)

  /** The binders of pattern `p` matched against a value of type `t`, each with its type where known. */
  protected def patternBinders(p: Tree, t: Option[Type]): List[(Trees.BinderPat, Type)] =
    leaves(p, t, ascribed = true).collect { case (b: Trees.BinderPat, bt) =>
      b -> bt.orElse(typeOf(b)).getOrElse(Type.UnitType)
    }

  private def tupleParts(t: Option[Type], n: Int): List[Option[Type]] = t match
    case Some(Type.TypeRef(_, List(a, b))) if n == 2 => List(Some(a), Some(b))
    case Some(Type.TypeRef(_, List(a, b))) if n > 2  => Some(a) :: tupleParts(Some(b), n - 1)
    case Some(Type.TupleType(ts)) if ts.size == n    => ts.map(Some(_))
    case _                                           => List.fill(n)(None)

  /** The data type and arguments of `t`, when it is a data type. */
  private def dataOf(t: Option[Type]): Option[(SymbolId, List[Type])] = t.collect {
    case Type.TypeRef(d, args) if symbols(d).kind == SymKind.Data => (d, args)
  }

  private def fieldTypes(t: Option[Type], variant: String): List[Type] =
    dataOf(t).fold(Nil)((d, args) => types.variants(d, args).find((v, _) => symbols(v).name == variant).fold(Nil)(_._2))

  private def fieldTypeByName(t: Option[Type], name: String): Option[Type] =
    dataOf(t).flatMap { (d, args) =>
      val by = symbols.argumentsOf(d, args)
      symbols.variantsOf(d).flatMap(v => symbols.fieldsOf(v.id)).find(_.name == name).map(_.info.substituted(by))
    }

  /** Wildcards in a destructuring pattern drop the owned parts they match. */
  protected def wildcards(p: Tree, t: Option[Type], at: Tree): Unit =
    p match
      case _: Trees.WildcardPat | _: Trees.BinderPat => ()
      case _                                         =>
        leaves(p, t, ascribed = false).foreach {
          case (w: Trees.WildcardPat, wt) if w ne Trees.bare(at) =>
            wt.filter(types.tracked).foreach(discard(w, w, "", _))
          case _ => ()
        }
