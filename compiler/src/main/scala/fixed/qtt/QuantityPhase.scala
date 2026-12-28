package fixed.qtt

import scala.collection.mutable

import fixed.CompilationUnit
import fixed.ast.{ResumptionKind, Tree, Trees}
import fixed.core.{MessageValue, Phase, SymKind, SymbolId}
import fixed.typer.{Members, Patterns, Resolution, Stdlib, Unfolding}
import fixed.util.{DiagCode, Diagnostic, Severity}

/** The kind of each `handle`, keyed by tree identity (`docs/plans/phase-3.4-qtt.md` 3.4.M1), for the
  * backend (`MemoryReport`). Binder and parameter quantities stay inside the walk.
  */
final class QuantityTable(
    handlers: java.util.IdentityHashMap[Tree, HandlerKind],
    val declaredLinear: Set[SymbolId] = Set.empty,
    val inferredOps: Set[LinearEffects.OpKey] = Set.empty,
    verified: java.util.IdentityHashMap[Tree, java.lang.Boolean] = java.util.IdentityHashMap[Tree, java.lang.Boolean](),
    /** Resource ownership: contracts, cleanup plans and checks (`docs/plans/resource-ownership.md`). */
    val ownership: OwnershipTable = OwnershipTable.empty,
    val declaredMultishot: Set[SymbolId] = Set.empty,
    val declaredContracts: Map[(SymbolId, String), ResumptionKind] = Map.empty
):
  /** The kind of a `handle` install site (`spec/memory_management.md` Rule MM14.1). */
  def handler(h: Trees.HandleExpr): Option[HandlerKind] = Option(handlers.get(h))

  /** Whether effect `effect` is declared `multishot` (`spec/quantities.md` Rule Q5.11). */
  def isMultishot(effect: SymbolId): Boolean = declaredMultishot.contains(effect)

  /** The effective declared resumption contract of `effect.op`; an unknown operation defaults to affine. */
  def operationContract(effect: SymbolId, op: String): ResumptionKind =
    declaredContracts.getOrElse((effect, op), ResumptionKind.Affine)

  def isOperationDeclaredLinear(effect: SymbolId, op: String): Boolean =
    operationContract(effect, op) == ResumptionKind.Linear

  def isOperationMultishot(effect: SymbolId, op: String): Boolean =
    operationContract(effect, op) == ResumptionKind.Multishot

  private lazy val multishotOpEffects: Set[SymbolId] = LinearEffects.multishotEffectsOf(declaredContracts)

  def effectHasMultishotOp(effect: SymbolId): Boolean = multishotOpEffects.contains(effect)

  /** Whether a handler clause was verified linear (`spec/effects.md` Rule E3.5). */
  def clauseVerified(c: Trees.OperationClause): Boolean = Option(verified.get(c)).exists(_.booleanValue)

  /** Whether operation `op` of this effect instance has a verified linear contract. */
  def operationLinear(effect: SymbolId, argsKey: String, op: String): Boolean =
    declaredLinear.contains(effect) ||
      isOperationDeclaredLinear(effect, op) ||
      inferredOps.contains((effect, argsKey, op))

/** What a clause body does to its continuation (Rule Q5.11): how often it may use it on one path,
  * whether a capture of it can escape the clause, and whether it creates or uses a capturing
  * closure at all. An escape is `E072` (Rule Q5.11.a).
  */
final private[qtt] case class ContinuationFlow(uses: Quantity, escapes: Boolean, captures: Boolean):
  def +(that: ContinuationFlow): ContinuationFlow =
    ContinuationFlow(uses + that.uses, escapes || that.escapes, captures || that.captures)

  infix def join(that: ContinuationFlow): ContinuationFlow =
    ContinuationFlow(uses join that.uses, escapes || that.escapes, captures || that.captures)

  /** The same flow where it may run any number of times, so a use is unbounded. */
  def many: ContinuationFlow =
    ContinuationFlow(if uses == Quantity.Zero then Quantity.Zero else Quantity.Many, escapes, captures)

private[qtt] object ContinuationFlow:
  val none: ContinuationFlow = ContinuationFlow(Quantity.Zero, false, false)

  val one: ContinuationFlow = ContinuationFlow(Quantity.One, false, false)

  /** A continuation-capturing closure used as a value, so its invocation count is not bounded. */
  val escape: ContinuationFlow = ContinuationFlow(Quantity.Zero, true, true)

  def joinAll(fs: Iterable[ContinuationFlow]): ContinuationFlow = fs.reduceOption(_ join _).getOrElse(none)

/** How a `handle` install treats its continuation (`spec/memory_management.md` Rule MM14.1). */
enum HandlerKind:
  case TailResumptive, Abortive, CapturingLocal, CapturingEscaping

object HandlerKind:
  private enum Shape:
    case NoResume, Tail, Other

  /** The kind of a handler whose resuming clauses have `bodies` and continuation flows `flows`;
    * abortive clauses never resume. `count` counts the direct `resume`s on one path, not those
    * inside lambdas or nested handlers, which decides tail position.
    */
  def of(bodies: List[Tree], flows: List[ContinuationFlow], count: Tree => Quantity): HandlerKind =
    def shape(t: Tree): Shape =
      t match
        case Trees.Resume(v, _)    => if v.exists(count(_) != Quantity.Zero) then Shape.Other else Shape.Tail
        case Trees.Block(stmts, _) =>
          if stmts.dropRight(1).exists(count(_) != Quantity.Zero) then Shape.Other
          else stmts.lastOption.fold(Shape.NoResume)(shape)
        case Trees.IfExpr(c, a, b, _)  => if count(c) != Quantity.Zero then Shape.Other else combine(shape(a), shape(b))
        case Trees.MatchExpr(s, cs, _) =>
          if count(s) != Quantity.Zero || cs.exists(_.guard.exists(count(_) != Quantity.Zero)) then Shape.Other
          else cs.map(c => shape(c.body)).foldLeft(Shape.NoResume)(combine)
        case other => if count(other) == Quantity.Zero then Shape.NoResume else Shape.Other
    def combine(a: Shape, b: Shape): Shape =
      if a == Shape.Other || b == Shape.Other then Shape.Other
      else if a == Shape.Tail || b == Shape.Tail then Shape.Tail
      else Shape.NoResume
    val shapes = bodies.map(shape)
    if flows.exists(_.escapes) then CapturingEscaping
    else if flows.exists(_.captures) then CapturingLocal
    else if shapes.contains(Shape.Other) then CapturingLocal
    else if shapes.contains(Shape.Tail) then TailResumptive
    else Abortive

/** Runs after the typer, on the trees the backend lowers: the unit's functions and the prelude's,
  * each in its own scope.
  */
object QuantityPhase extends Phase:
  def run(unit: CompilationUnit): CompilationUnit =
    if unit.typing.isEmpty then unit
    else
      val declaredMultishot = LinearEffects.declaredMultishot(unit, unit.symbols)
      val contracts = LinearEffects.declaredContracts(unit, unit.symbols)
      val walk = Quantities(unit, contracts)
      val diags = walk.run()
      val linear = LinearCheck.run(unit, unit.symbols, unit.typing.get)
      val (ownership, owned) = Ownership.run(unit, Some(walk.handlersTable))
      val table = QuantityTable(
        walk.handlersTable,
        linear.declaredLinear,
        linear.inferredOps,
        linear.verifiedClauses,
        ownership,
        declaredMultishot,
        contracts
      )
      unit.copy(quantities = Some(table)).report(diags ++ linear.diags ++ owned)

/** One walk per round; rounds repeat until no parameter quantity changes (recursion, Rule Q5.2).
  * Every quantity only grows, and the lattice has height 3, so this terminates.
  */
final private class Quantities(unit: CompilationUnit, contracts: Map[(SymbolId, String), ResumptionKind]):
  import Quantity.*

  private enum Bound:
    case Local(binder: Tree)
    case LocalFn(decl: Trees.FnDecl)

  private type Env = Map[String, Bound]

  private val symbols = unit.symbols
  private val ids = java.util.IdentityHashMap[Tree, Integer]()
  private val signatures = java.util.IdentityHashMap[Trees.FnDecl, List[Quantity]]()
  private val diags = mutable.ArrayBuffer.empty[Diagnostic]

  /** Whether a prelude function is being walked: it reports nothing, and resolves names in the prelude's scope. */
  private val inPrelude = scala.util.DynamicVariable(false)

  /** Walk state per function this round: absent, in progress (`false`) or done (`true`). */
  private val walked = java.util.IdentityHashMap[Trees.FnDecl, java.lang.Boolean]()

  /** Signatures read while their function was still being walked (recursion), as read. */
  private val early = mutable.ArrayBuffer.empty[(Trees.FnDecl, List[Quantity])]

  private val tops: Map[SymbolId, Trees.FnDecl] = Stdlib.functions(unit.tree, symbols)

  /** The top-level scope of the function being walked: the prelude's for a prelude function. */
  private def scope: Map[String, SymbolId] = symbols.scopeFor(inPrelude.value)

  def handlersTable: java.util.IdentityHashMap[Tree, HandlerKind] = handlers

  private val handlers = java.util.IdentityHashMap[Tree, HandlerKind]()

  /** Walk every function, callees first. A recursive call reads the signature as it stands; if
    * that read turns out wrong, walk again (the reads then see the previous round's result).
    */
  def run(): List[Diagnostic] =
    diags.clear()
    early.clear()
    walked.clear()
    tops.values.foreach(top)
    if early.exists((d, read) => signatures.get(d) != read) then run() else diags.toList

  private def top(d: Trees.FnDecl): Unit =
    if !walked.containsKey(d) then inPrelude.withValue(Stdlib.prelude.exists(_ eq d))(fn(d, Map.empty)): Unit

  /** The parameter quantities of `d`, walking it first if no one has yet. */
  private def signature(d: Trees.FnDecl, isTop: Boolean): List[Quantity] =
    if isTop then top(d)
    val now = Option(signatures.get(d)).getOrElse(d.params.map(_ => Zero))
    if !walked.get(d) then early += d -> now
    now

  /** Record `fn`'s parameter quantities; return what its body uses of enclosing binders. A
    * self-recursive function that read its own signature wrongly is walked again on the spot.
    */
  private def fn(decl: Trees.FnDecl, env: Env): Usage =
    val _ = walked.put(decl, false)
    val (reads, reported) = (early.size, diags.size)
    val body = decl.body.fold(Usage.none)(expr(_, env ++ locals(decl.params)))
    val qs = decl.params.map(p => body(id(p)))
    val _ = signatures.put(decl, qs)
    val own = early.drop(reads).filter(_._1 eq decl)
    early --= own
    if own.exists(_._2 != qs) then
      diags.dropRightInPlace(diags.size - reported)
      fn(decl, env)
    else
      val _ = walked.put(decl, true)
      record(decl.params, body)

  private def id(b: Tree): Int =
    Option(ids.get(b)).fold {
      val n = ids.size
      val _ = ids.put(b, n)
      n
    }(_.intValue)

  private def locals(bs: List[Tree]): Env = bs.flatMap(b => name(b).map(_ -> Bound.Local(b))).toMap

  private def name(b: Tree): Option[String] = b match
    case p: Trees.FnParam     => Some(p.name)
    case p: Trees.LambdaParam => Some(p.name)
    case p: Trees.BinderPat   => Some(p.name)
    case _                    => None

  /** Warn of each binder in `bs` that `u` never uses, and remove them from `u`. */
  private def record(bs: List[Tree], u: Usage): Usage =
    bs.filter(b => u(id(b)) == Zero).foreach(unused)
    u.without(bs.map(id))

  /** `W021` for a binder used nowhere, unless its name starts with `_` or it is a `consume` parameter, whose
    * disposal is the point (Rule Q5.1).
    */
  private def unused(b: Tree): Unit =
    val consumed = b match
      case p: Trees.FnParam => p.binding.isConsume
      case _                => false
    name(b).filterNot(n => n.startsWith("_") || consumed || inPrelude.value).foreach(n =>
      diags += Diagnostic(Severity.Warning, DiagCode.W021, b.span, s"`$n` is never used; name it `_$n` if intended")
    )

  /** What `t` uses of the binders in `env`. Prop bodies use nothing at runtime (Rule Q5.5). */
  private def expr(t: Tree, env: Env): Usage =
    t match
      case Trees.Ident(n, _)       => localUse(n, env)
      case Trees.BinOp(_, l, r, _) => expr(l, env) + expr(r, env)
      case Trees.UnaryOp(_, a, _)  => expr(a, env)
      case _: (Trees.IntLit | Trees.FloatLit | Trees.StringLit | Trees.CharLit | Trees.BoolLit | Trees.UnitLit) =>
        Usage.none
      case Trees.Block(stmts, _)         => block(stmts, env)
      case Trees.IfExpr(c, a, b, _)      => expr(c, env) + (expr(a, env) join expr(b, env))
      case m: Trees.MatchExpr            => expr(m.scrutinee, env) + cases(m.cases, env)
      case h: Trees.HandleExpr           => handle(h, env)
      case l: Trees.LambdaExpr           => lambda(l, env).scale(Many)
      case Trees.Unreachable(message, _) =>
        messageUsage(message.flatMap(lit => unit.typing.flatMap(_.types.messageOf(lit))), env)
      case Trees.Apply(f, args, _)                 => application(f, args, env)
      case Trees.Pipe(l, Trees.Apply(f, as, _), _) => application(f, l :: as, env)
      case Trees.Pipe(l, f, _)                     => application(f, List(l), env)
      case m: Trees.MethodCall                     => methodCall(m, env)
      case s: Trees.StaticCall                     => staticCall(s, env)
      case Trees.DoExpr(stmts, _)                  => doBlock(stmts, env)
      case _: Trees.ForallExpr | _: Trees.Implies  => Usage.none
      case other                                   => Usage.sum(Trees.children(other).map(expr(_, env)))

  /** A block, from its end: a `let` binder's quantity is its usage in the rest (Rule Q5.1). A
    * `let`-bound lambda's captures scale by the binder's quantity (Rule Q5.7).
    */
  private def block(stmts: List[Tree], env: Env): Usage =
    stmts match
      case Nil                        => Usage.none
      case (l: Trees.LetExpr) :: rest =>
        val bs = binderPats(l.pattern)
        val after = block(rest, env ++ locals(bs))
        val init = (Trees.bare(l.init), bs) match
          case (lam: Trees.LambdaExpr, List(b)) => lambda(lam, env).scale(after(id(b)))
          case (e, _)                           => expr(e, env)
        init + record(bs, after)
      case (f: Trees.FnDecl) :: rest =>
        val inner = env + (f.name -> Bound.LocalFn(f))
        fn(f, inner).scale(Many) + block(rest, inner)
      case e :: rest => expr(e, env) + block(rest, env)

  /** `do` binds run the rest once per value the monad yields, so the rest scales by ω. */
  private def doBlock(stmts: List[Tree], env: Env): Usage =
    stmts match
      case Trees.DoBind(p, e, _) :: rest =>
        val bs = binderPats(p)
        expr(e, env) + record(bs, doBlock(rest, env ++ locals(bs))).scale(Many)
      case other => block(other, env)

  /** A lambda's use of enclosing binders, once per call. */
  private def lambda(l: Trees.LambdaExpr, env: Env): Usage =
    record(l.params, expr(l.body, env ++ locals(l.params)))

  /** What the cases `cs` use of `env`, from the first on. A pattern miss runs the suffix; a hit
    * evaluates the guard and then joins the body with the suffix, because a false guard falls
    * through to it (Rule M5.6.c, Rule Q5.9.a); an unguarded hit runs only the body. The scrutinee
    * is counted once, by the caller.
    */
  private def cases(cs: List[Trees.MatchCase], env: Env): Usage =
    val first = diags.size
    val used = cs.foldRight(Usage.none)((c, suffix) => matchCase(c, env, suffix) join suffix)
    val added = diags.drop(first).sortBy(_.span.start)
    diags.dropRightInPlace(diags.size - first)
    diags ++= added
    used

  /** A case runs its guard and body under the binders of the one alternative of its pattern that matched, so what it
    * uses of enclosing binders is the join over its alternatives (Rule M5.5.b, as for branches, Q5.9): a name an
    * alternative does not bind is the enclosing one there. Where every alternative binds the same names (Rule M5.5.a)
    * they all count alike, and the first stands for them; else each is walked, and what the walks report is reported
    * once. A guarded alternative also uses the suffix `after`, which its false guard falls through to (Rule Q5.9.a).
    */
  private def matchCase(c: Trees.MatchCase, env: Env, after: Usage): Usage =
    val alts = Patterns.alternatives(c.pattern)
    val names = alts.map(a => binderPats(a).flatMap(name).toSet)
    val reported = diags.size
    val used = joined(if names.distinct.size == 1 then alts.take(1) else alts, c, env, after)
    val added = diags.drop(reported).distinct
    diags.dropRightInPlace(diags.size - reported)
    diags ++= added
    used

  /** The join over alternatives `alts` of case `c` of what each uses on a hit, its binders
    * recorded, a name unused in several reported once. The suffix `after` rides along on a guarded
    * hit, where a false guard runs it.
    */
  private def joined(alts: List[Tree], c: Trees.MatchCase, env: Env, after: Usage): Usage =
    val (uses, _) = alts.foldLeft((List.empty[Usage], Set.empty[String])) {
      case ((done, reported), alt) =>
        val bs = binderPats(alt)
        val inner = env ++ locals(bs)
        val u = c.guard match
          case Some(g) => expr(g, inner) + (expr(c.body, inner) join after)
          case None    => expr(c.body, inner)
        val fresh = bs.filterNot(b => name(b).exists(reported))
        (record(fresh, u).without(bs.map(id)) :: done, reported ++ fresh.filter(b => u(id(b)) == Zero).flatMap(name))
    }
    Usage.joinAll(uses)

  /** Clauses that resume may run once per operation performed, so they scale by ω (Rules Q5.7,
    * Q7.4). Abortive clauses and the return clause are exclusive: at most one of them runs.
    */
  private def handle(h: Trees.HandleExpr, env: Env): Usage =
    val (abortive, resuming) = h.operationClauses.partition(abortiveOp)
    val resumingFlows = resuming.map(c => c -> continuation(c.body))
    val abortiveFlows = abortive.map(c => c -> continuation(c.body))
    val retFlows = h.returnClause.toList.map(r => r -> continuation(r.body))
    val _ = handlers.put(h, HandlerKind.of(resuming.map(_.body), resumingFlows.map(_._2), directResumes))
    expr(h.subject, env) +
      Usage.joinAll(resumingFlows.map((c, f) => clause(c.params, c.body, env, f, multishotClause(c)))).scale(Many) +
      Usage.joinAll(
        abortiveFlows.map((c, f) => clause(c.params, c.body, env, f)) ++
          retFlows.map((r, f) => clause(List(r.param), r.body, env, f))
      )

  private def clause(
      params: List[Tree],
      body: Tree,
      env: Env,
      flow: ContinuationFlow,
      multishot: Boolean = false
  ): Usage =
    val bs = params.flatMap(binderPats)
    if !inPrelude.value && !multishot && (flow.uses == Many || flow.escapes) then
      val why =
        if flow.escapes then
          "a continuation capture escapes, so its single use cannot be established (Rule Q5.11.a)"
        else "`resume` may run twice on one path (Rule Q5.11)"
      diags += Diagnostic(Severity.Error, DiagCode.E072, body.span, why)
    record(bs, expr(body, env ++ locals(bs)))

  /** Whether clause `c` resumes a non-abortive operation whose declared contract is `multishot`, so `resume` may run at ω. */
  private def multishotClause(c: Trees.OperationClause): Boolean =
    !abortiveOp(c) && resolvedEffect(c).exists { effect =>
      contracts.get((effect, resolvedOp(c))).contains(ResumptionKind.Multishot)
    }

  private def resolvedEffect(c: Trees.OperationClause): Option[SymbolId] =
    unit.typing.flatMap(_.types.clauseOf(c)).map(_.effect).orElse(scope.get(c.effect))

  private def resolvedOp(c: Trees.OperationClause): String =
    unit.typing.flatMap(_.types.clauseOf(c)).map(_.op).getOrElse(c.op)

  private def abortiveOp(c: Trees.OperationClause): Boolean =
    resolvedEffect(c).exists(Members.abortive(symbols, _, resolvedOp(c)))

  /** What `body` does to the clause's continuation (Rules Q5.11, Q5.11.a). */
  private def continuation(body: Tree): ContinuationFlow = flow(body, Map.empty, direct = true)

  private type CapEnv = Map[String, Cap]

  /** A continuation-capturing closure: what one invocation does, and whether it lets the capture
    * escape. A local function is the same, with one call of its body as the invocation.
    */
  final private case class Cap(uses: Quantity, escapes: Boolean):
    def capturing: Boolean = uses != Zero || escapes

  /** What `t` does to the continuation when it is the clause's own (`direct`); inside a nested
    * handler's clauses a `resume` belongs to that handler. Binding a capturing closure to a local
    * name is free, calling it uses the continuation once per call, and any other use lets the
    * capture escape, so its invocation count cannot be bounded (Rule Q5.11.a).
    */
  private def flow(t: Tree, env: CapEnv, direct: Boolean): ContinuationFlow =
    t match
      case Trees.Resume(v, _) =>
        (if direct then ContinuationFlow.one else ContinuationFlow.none) +
          v.fold(ContinuationFlow.none)(flow(_, env, direct))
      case Trees.Ident(n, _) =>
        if env.get(n).exists(_.capturing) then ContinuationFlow.escape else ContinuationFlow.none
      case l: Trees.LambdaExpr =>
        if capOf(l, env, direct).capturing then ContinuationFlow.escape else ContinuationFlow.none
      case Trees.Apply(f, args, _)                 => invocation(f, args, env, direct)
      case Trees.Pipe(l, Trees.Apply(f, as, _), _) => invocation(f, l :: as, env, direct)
      case Trees.Pipe(l, f, _)                     => invocation(f, List(l), env, direct)
      case Trees.Block(stmts, _)                   => blockFlow(stmts, env, direct)
      case Trees.IfExpr(c, a, b, _) => flow(c, env, direct) + (flow(a, env, direct) join flow(b, env, direct))
      case m: Trees.MatchExpr       => flow(m.scrutinee, env, direct) + casesFlow(m.cases, env, direct)
      case h: Trees.HandleExpr      => flow(h.subject, env, direct) + nestedFlow(h, env)
      case Trees.DoExpr(stmts, _)   => doFlow(stmts, env, direct)
      case m: Trees.MethodCall      => flow(m.receiver, env, direct) + sumFlow(m.args.getOrElse(Nil), env, direct)
      case s: Trees.StaticCall      => sumFlow(s.args.getOrElse(Nil), env, direct)
      case Trees.Ascribed(e, _, _)  => flow(e, env, direct)
      case other                    => sumFlow(Trees.children(other), env, direct)

  private def sumFlow(ts: List[Tree], env: CapEnv, direct: Boolean): ContinuationFlow =
    ts.foldLeft(ContinuationFlow.none)((f, t) => f + flow(t, env, direct))

  /** A call: calling a capture uses the continuation once per call; anything else is a use of the
    * callee and its arguments as values, where a capture escapes.
    */
  private def invocation(f: Tree, args: List[Tree], env: CapEnv, direct: Boolean): ContinuationFlow =
    val once = capOfValue(f, env, direct).map(c => ContinuationFlow(c.uses, c.escapes, captures = true))
    once.fold(flow(f, env, direct))(identity) + sumFlow(args, env, direct)

  /** What one call of `l` does to the continuation; its parameters shadow outer names. */
  private def capOf(l: Trees.LambdaExpr, env: CapEnv, direct: Boolean): Cap =
    val f = flow(l.body, env -- l.params.map(_.name), direct)
    Cap(f.uses, f.escapes)

  /** The capture a value denotes: a capturing closure, or a name that already denotes one. */
  private def capOfValue(t: Tree, env: CapEnv, direct: Boolean): Option[Cap] =
    Trees.bare(t) match
      case Trees.Ident(n, _)   => env.get(n).filter(_.capturing)
      case l: Trees.LambdaExpr =>
        val c = capOf(l, env, direct)
        if c.capturing then Some(c) else None
      case _ => None

  /** A block, from its end: a `let` of a capture aliases it, a local function is a capture when
    * its body uses the continuation, and every other statement runs before the rest.
    */
  private def blockFlow(stmts: List[Tree], env: CapEnv, direct: Boolean): ContinuationFlow =
    stmts match
      case Nil                        => ContinuationFlow.none
      case (l: Trees.LetExpr) :: rest =>
        val bs = binderPats(l.pattern)
        (capOfValue(Trees.bare(l.init), env, direct), bs) match
          case (Some(_), Nil) =>
            ContinuationFlow(Zero, escapes = false, captures = true) + blockFlow(rest, env, direct)
          case (Some(cap), List(b)) if name(b).isDefined =>
            ContinuationFlow(Zero, escapes = false, captures = true) +
              blockFlow(rest, env + (name(b).get -> cap), direct)
          case _ =>
            flow(Trees.bare(l.init), env, direct) + blockFlow(rest, env -- bs.flatMap(name), direct)
      case (f: Trees.FnDecl) :: rest =>
        val cap = localFnCap(f, env, direct)
        if cap.capturing then
          ContinuationFlow(Zero, escapes = false, captures = true) +
            blockFlow(rest, env + (f.name -> cap), direct)
        else blockFlow(rest, env - f.name, direct)
      case e :: rest => flow(e, env, direct) + blockFlow(rest, env, direct)

  /** What one call of local `f` does to the continuation, to a fixpoint because `f` may call
    * itself: a use after a recursive call sums, one in a branch joins (Rule Q5.9).
    */
  private def localFnCap(f: Trees.FnDecl, env: CapEnv, direct: Boolean): Cap =
    def step(cap: Cap, left: Int): Cap =
      val inner = (env + (f.name -> cap)) -- f.params.flatMap(name)
      val body = f.body.fold(ContinuationFlow.none)(flow(_, inner, direct))
      val next = Cap(body.uses, body.escapes)
      if next == cap || left <= 0 then next else step(next, left - 1)
    step(Cap(Zero, false), 8)

  private def doFlow(stmts: List[Tree], env: CapEnv, direct: Boolean): ContinuationFlow =
    stmts match
      case Trees.DoBind(p, e, _) :: rest =>
        flow(e, env, direct) + blockFlow(rest, env -- binderPats(p).flatMap(name), direct).many
      case other => blockFlow(other, env, direct)

  /** What the cases `cs` do, from the first on: a miss runs the suffix; a hit runs the guard and
    * then the body or, when the guard is false, the suffix (Rule Q5.9.a); an unguarded hit runs
    * only the body.
    */
  private def casesFlow(cs: List[Trees.MatchCase], env: CapEnv, direct: Boolean): ContinuationFlow =
    cs.foldRight(ContinuationFlow.none)((c, suffix) => caseFlow(c, env, direct, suffix) join suffix)

  private def caseFlow(c: Trees.MatchCase, env: CapEnv, direct: Boolean, after: ContinuationFlow): ContinuationFlow =
    ContinuationFlow.joinAll(Patterns.alternatives(c.pattern).map { alt =>
      val inner = env -- binderPats(alt).flatMap(name)
      val body = flow(c.body, inner, direct)
      c.guard match
        case Some(g) => flow(g, inner, direct) + (body join after)
        case None    => body
    })

  /** A nested handler's clauses belong to its own continuation, but an outer capture they use may
    * run once per operation the nested handler intercepts, so its use is unbounded (Rule Q5.11.a).
    */
  private def nestedFlow(h: Trees.HandleExpr, env: CapEnv): ContinuationFlow =
    val clauses =
      h.operationClauses.map(c => flow(c.body, env -- c.params.flatMap(binderPats).flatMap(name), direct = false))
    val ret = h.returnClause.toList.map(r => flow(r.body, env -- binderPats(r.param).flatMap(name), direct = false))
    ContinuationFlow.joinAll(clauses ++ ret).many

  /** How often a direct `resume` runs on one path through `t`, ignoring captures and nested
    * handler clauses: `HandlerKind.of` reads it for tail position (Rule MM14.1).
    */
  private def directResumes(t: Tree): Quantity =
    t match
      case Trees.Resume(v, _)        => One + v.fold(Zero)(directResumes)
      case _: Trees.LambdaExpr       => Zero
      case h: Trees.HandleExpr       => directResumes(h.subject)
      case Trees.IfExpr(c, a, b, _)  => directResumes(c) + (directResumes(a) join directResumes(b))
      case Trees.MatchExpr(s, cs, _) => directResumes(s) + caseDirectResumes(cs)
      case other                     => Trees.children(other).map(directResumes).foldLeft(Zero)(_ + _)

  /** How often a direct `resume` runs on one path through the cases `cs` (Rule Q5.9.a). */
  private def caseDirectResumes(cs: List[Trees.MatchCase]): Quantity =
    cs.foldRight(Zero) { (c, suffix) =>
      val hit = c.guard match
        case Some(g) => directResumes(g) + (directResumes(c.body) join suffix)
        case None    => directResumes(c.body)
      hit join suffix
    }

  /** A call: a known function scales each argument by its parameter's quantity (§9); anything
    * else (a closure, a function without a body) may use its arguments any number of times.
    */
  private def application(f: Tree, args: List[Tree], env: Env): Usage =
    val preludeSink = Trees.bare(f) match
      case Trees.Ident(n, _) if !env.contains(n) =>
        scope.get(n).filter(id =>
          symbols.prelude.get(n).contains(id) && symbols(id).owner == SymbolId.Prelude &&
            symbols(id).kind == SymKind.Fn
        ).map(_ => n)
      case _ => None
    preludeSink match
      case Some("inspect") => Usage.sum(args.map(arg(_, Quantity.One, env)))
      case Some("trace")   =>
        args match
          case List(lit: Trees.StringLit) =>
            messageUsage(unit.typing.flatMap(_.types.messageOf(lit)), env)
          case other => Usage.sum(other.map(arg(_, Quantity.One, env)))
      case _ =>
        val callee = Trees.bare(f) match
          case Trees.Ident(n, _) =>
            env.get(n) match
              case Some(Bound.LocalFn(d)) => Some(signature(d, isTop = false))
              case None                   => scope.get(n).flatMap(tops.get).map(signature(_, isTop = true))
              case _                      => None
          case _ => None
        callee match
          case Some(qs) =>
            Usage.sum(args.zipAll(qs, Trees.UnitLit(f.span), Many).map((a, q) => arg(a, q, env)))
          case None => expr(f, env) + Usage.sum(args.map(arg(_, Many, env)))

  private def localUse(n: String, env: Env): Usage =
    env.get(n) match
      case Some(Bound.Local(b)) => Usage.one(id(b))
      case _                    => Usage.none

  /** A use of a value in a diagnostic message, once per interpolated path. */
  private def messageUsage(parts: Option[List[fixed.core.MessagePart]], env: Env): Usage =
    parts.fold(Usage.none) { ps =>
      Usage.sum(ps.collect { case MessageValue(name, _, _, _, _) => localUse(name, env) })
    }

  /** An argument passed at quantity `q` (§9). Evaluation is strict: a composite argument is
    * computed once, so only a binder passed as itself, or captured by a lambda argument, is
    * scaled. Quantity 0 erases the argument whatever its form.
    */
  private def arg(a: Tree, q: Quantity, env: Env): Usage =
    Trees.bare(a) match
      case _ if q == Zero        => Usage.none
      case _: Trees.Ident        => expr(a, env).scale(q)
      case lam: Trees.LambdaExpr => lambda(lam, env).scale(q)
      case _                     => expr(a, env)

  /** A field read and a derived `fold` use their receiver once; other members are abstract here
    * and count as ω (Rule Q5.12). Arguments of any member count as ω.
    */
  private def methodCall(m: Trees.MethodCall, env: Env): Usage =
    val once = unit.resolutionOf(m).exists {
      case _: Resolution.Field | _: Resolution.DerivedFold => true
      case _                                               => false
    }
    arg(m.receiver, if once then One else Many, env) + Usage.sum(m.args.toList.flatten.map(arg(_, Many, env)))

  /** A constructor stores each argument once; a derived `unfold` takes its seed once. Effect
    * operations and other statics are abstract: ω.
    */
  private def staticCall(s: Trees.StaticCall, env: Env): Usage =
    val raw = s.args.getOrElse(Nil)
    val owner = scope.get(s.qualifier)
    val construct =
      owner.exists(o => symbols.membersOf(o).exists(v => v.kind == SymKind.Variant && v.name == s.method)) ||
        unit.typing.exists(_.constructors.exists(_._1 eq s))
    val once =
      if construct || s.method == Unfolding.skip || s.method == Unfolding.done then raw.size
      else Unfolding.layered(s.method).fold(0)(_.step)
    Usage.sum(raw.zipWithIndex.map { (a, i) =>
      arg(a, if i < once then One else Many, env)
    })

  /** The binders a pattern introduces; an or-pattern's are its left side's, where one is not split
    * ([[matchCase]] splits it; Rule M5.5.c allows one only at the top of a case).
    */
  private def binderPats(p: Tree): List[Tree] =
    p match
      case b: Trees.BinderPat                      => List(b)
      case Trees.TuplePat(es, _)                   => es.flatMap(binderPats)
      case Trees.DataVariantPat(_, _, fs, _)       => fs.toList.flatten.flatMap(binderPats)
      case Trees.StructDestructurePat(_, fs, _, _) => fs.flatMap(f => binderPats(f._2))
      case Trees.OrPat(l, _, _)                    => binderPats(l)
      case _                                       => Nil
