package fixed.qtt

import fixed.CompilationUnit
import fixed.ast.*
import fixed.core.{SymKind, SymbolId, SymbolTable, Type, TypeF, render}
import fixed.typer.{Members, Stdlib, TyperState}
import fixed.util.{Diagnostic, Span}

import LinearEffects.OpKey

/** Shared identity and naming of linear operations (`spec/effects.md` Rule E3.5). */
object LinearEffects:
  type OpKey = (SymbolId, String, String)

  def key(effect: SymbolId, argsKey: String, op: String): OpKey = (effect, argsKey, op)

  /** `args` as a text, equal for equal types: with the identity of each type parameter, since two may print the same
    * (`is Show` of two parameters).
    */
  def argsKey(symbols: SymbolTable, args: List[Type]): String =
    args.map { t =>
      val params = t.folded[List[SymbolId]] {
        case TypeF.TypeRefF(p, rest) if symbols(p).kind == SymKind.TypeParam => p :: rest.flatten
      }
      (symbols.render(t) :: params.map(_.toInt.toString)).mkString("#")
    }.mkString("|")

  /** Effect arguments of `effect` in an arrow signature. */
  def effectArgsOf(sig: Type, effect: SymbolId): List[Type] = sig match
    case Type.ArrowType(_, _, fx) => fx.effects.find(_.sym == effect).map(_.args).getOrElse(Nil)
    case _                        => Nil

  /** The declared effects in `items` at `scope`, paired with their symbols. */
  def effectsIn(
      items: List[Tree],
      scope: Map[String, SymbolId],
      symbols: SymbolTable
  ): List[(Trees.EffectDecl, SymbolId)] =
    items.collect {
      case d: Trees.EffectDecl =>
        scope.get(d.name).filter(symbols(_).kind == SymKind.Effect).map(d -> _)
    }.flatten

  /** The declared effects of the unit, its imported interfaces, the prelude, and stdlib modules. */
  def declaredEffects(unit: CompilationUnit, symbols: SymbolTable): List[(Trees.EffectDecl, SymbolId)] =
    val own = effectsIn(unit.items, symbols.scope, symbols)
    val imported = unit.externalModules.toList.sortBy(_._1).flatMap { (pkg, items) =>
      val scope = symbols.modules.getOrElse(pkg, symbols.scope)
      effectsIn(items, scope, symbols)
    }
    val stdlib = Stdlib.modules.toList.sortBy(_._1).flatMap { (module, items) =>
      val scope = symbols.modules.getOrElse(module, Map.empty)
      effectsIn(items, scope, symbols)
    }
    (own ++ imported ++ effectsIn(Stdlib.prelude, symbols.prelude, symbols) ++ stdlib).distinctBy(_._2)

  private def effectSymbols(
      unit: CompilationUnit,
      symbols: SymbolTable,
      matches: Trees.EffectDecl => Boolean
  ): Set[SymbolId] =
    declaredEffects(unit, symbols).collect { case (d, sym) if matches(d) => sym }.toSet

  /** The declared linear effects of the unit, its imported interfaces, stdlib modules, and the prelude. */
  def declaredLinear(unit: CompilationUnit, symbols: SymbolTable): Set[SymbolId] =
    effectSymbols(unit, symbols, _.isLinear)

  /** The declared multi-shot effects of the unit, its imported interfaces, stdlib modules, and the prelude. */
  def declaredMultishot(unit: CompilationUnit, symbols: SymbolTable): Set[SymbolId] =
    effectSymbols(unit, symbols, _.isMultishot)

  /** The effects with at least one operation whose declared contract is `multishot`. */
  def multishotEffectsOf(contracts: Map[(SymbolId, String), ResumptionKind]): Set[SymbolId] =
    contracts.collect { case ((effect, _), ResumptionKind.Multishot) => effect }.toSet

  /** The effective declared resumption contract of operation `m` in effect `e`. */
  def effectiveContract(
      e: Trees.EffectDecl,
      m: Trees.FnLike,
      effect: SymbolId,
      symbols: SymbolTable
  ): Option[ResumptionKind] =
    ResumptionKind.effective(e.modifier, Trees.resumptionOf(m), Members.abortive(symbols, effect, m.name))

  /** The effective declared resumption contracts of every resumable operation, by `(effect, operation)`. */
  def declaredContracts(unit: CompilationUnit, symbols: SymbolTable): Map[(SymbolId, String), ResumptionKind] =
    declaredEffects(unit, symbols).flatMap { (e, sym) =>
      e.members.collect { case m: Trees.FnLike =>
        effectiveContract(e, m, sym, symbols).map((sym, m.name) -> _)
      }.flatten
    }.toMap

  /** Declaration-level rule E3.5 problems for the unit's own effects: abortive operations with a linear contract,
    * explicit modifiers on abortive operations, and conflicting per-operation modifiers under a uniform effect.
    */
  def declarationProblems(unit: CompilationUnit, symbols: SymbolTable): List[(Span, String)] =
    effectsIn(unit.items, symbols.scope, symbols).flatMap { (e, sym) =>
      e.members.toList.collect { case m: Trees.FnLike => m }.flatMap { m =>
        val abortive = Members.abortive(symbols, sym, m.name)
        val opMod = Trees.resumptionOf(m)
        if abortive then
          (e.modifier, opMod) match
            case (Some(ResumptionKind.Linear), _) =>
              List(
                m.span ->
                  s"linear effect `${e.name}` operation `${m.name}` returns `!`; a linear operation must return a value"
              )
            case (_, Some(ResumptionKind.Linear)) =>
              List(
                m.span ->
                  s"`linear fn` operation `${e.name}.${m.name}` returns `!`; a linear operation must return a value"
              )
            case (_, Some(other)) =>
              List(
                m.span ->
                  s"`${other.word} fn` operation `${e.name}.${m.name}` returns `!`; an abortive operation cannot resume"
              )
            case _ => Nil
        else
          (e.modifier, opMod) match
            case (Some(uniform), Some(written)) if uniform != written =>
              List(
                m.span ->
                  s"effect `${e.name}` declares a uniform `${uniform.word}` contract, but operation `${m.name}` is declared `${written.word}`"
              )
            case _ => Nil
      }
    }

  /** The `impossible as ctor` mappings of a unit's satisfactions, by data type, capability and constructor. */
  def impossibleConstructors(unit: CompilationUnit, symbols: SymbolTable): Map[(SymbolId, SymbolId, String), String] =
    unit.items.collect { case d: Trees.SatisfiesDecl => d }.flatMap { d =>
      val data = symbols.scope.get(d.typeName).filter(symbols(_).kind == SymKind.Data)
      val cap = d.capRef match
        case r: Trees.NamedRef => symbols.scope.get(r.name).flatMap(symbols.capability)
        case _                 => None
      data.toList.flatMap { dId =>
        cap.toList.flatMap { cId =>
          d.mappings.collect { case m: Trees.ImpossibleMapping =>
            (dId, cId, m.capCtor) -> d.typeName
          }
        }
      }
    }.toMap

final case class LinearResult(
    diags: List[Diagnostic],
    declaredLinear: Set[SymbolId],
    inferredOps: Set[LinearEffects.OpKey],
    verifiedClauses: java.util.IdentityHashMap[Tree, java.lang.Boolean]
)

/** Rules E3.5.a–c and Q7.4: the path-sensitive resumption contract, local inference for ordinary
  * clauses where the evidence checked permits it, and the verified-clause table the direct-style
  * backend reads. Evidence is lexical: a handler installation's verified clause is evidence for
  * its subject, never a global fact about an operation.
  */
object LinearCheck:
  def run(unit: CompilationUnit, symbols: SymbolTable, typing: TyperState): LinearResult =
    LinearChecker(unit, symbols, typing).run()

final private[qtt] case class Issue(
    span: Span,
    cause: String,
    contexts: List[(Issue.HandlerToken, String)]
):
  def what: String =
    if contexts.isEmpty then cause
    else contexts.map(_._2).mkString + cause

  /** Identity of the failure for deduplication: the failing site and message, not the locally handled clauses that wrap
    * it. Functions that handle each other's failures in a cycle reach one site through every order of their clauses, more
    * of them than any summary can hold; the wrappers of the first are reported.
    */
  def stableKey: Issue.Key =
    (span.start, span.end, cause)

  /** Add a locally handled clause wrapper; a recursive revisit of the same clause adds no depth. */
  def inLocalHandler(token: Issue.HandlerToken, prefix: String): Issue =
    if contexts.exists(_._1 == token) then this
    else copy(contexts = (token, prefix) :: contexts)

private[qtt] object Issue:
  final case class HandlerToken(effect: SymbolId, op: String, start: Int, end: Int)
  type Key = (Int, Int, String)

  def apply(span: Span, what: String): Issue = new Issue(span, what, Nil)

  def dedup(issues: List[Issue]): List[Issue] =
    if issues.sizeIs <= 1 then issues
    else
      val seen = scala.collection.mutable.HashSet.empty[Key]
      val out = scala.collection.mutable.ListBuffer.empty[Issue]
      issues.foreach { issue =>
        if seen.add(issue.stableKey) then out += issue
      }
      out.toList

/** A callable head held by an abstract value. Values are finite sets of these; closure
  * captures are merged per callable tree in the session, so no recursive value structure or
  * structural tree hashing is built.
  */
sealed private[qtt] trait Target
final private[qtt] case class FnTarget(id: SymbolId, prelude: Boolean) extends Target
final private[qtt] case class ClosureTarget(tree: Int) extends Target
private[qtt] case object UnknownTarget extends Target

final private[qtt] case class StateKey(
    tree: Int,
    evidence: Set[OpKey],
    abortive: Set[SymbolId],
    prelude: Boolean
)

/** Merged inputs and last summary of one callable tree under one lexical effect context. */
final private[qtt] class CallState(val key: StateKey):
  val bindings: scala.collection.mutable.HashMap[String, scala.collection.mutable.HashSet[Target]] =
    scala.collection.mutable.HashMap.empty
  private val versionCell = new java.util.concurrent.atomic.AtomicLong(0L)
  private val summaryCell = new java.util.concurrent.atomic.AtomicReference[List[Issue]](Nil)

  def version: Long = versionCell.get
  def bumpVersion(): Long = versionCell.incrementAndGet()
  def summary: List[Issue] = summaryCell.get
  def setSummary(issues: List[Issue]): Unit = summaryCell.set(Issue.dedup(issues))

/** Per-clause analysis state: abstract captures per closure tree, merged call bindings and the
  * recursive summary fixpoint. Inputs only grow, so the monotone iteration terminates.
  */
final private[qtt] class SummarySession:
  val captures: scala.collection.mutable.HashMap[
    Int,
    scala.collection.mutable.HashMap[String, scala.collection.mutable.HashSet[Target]]
  ] = scala.collection.mutable.HashMap.empty
  val captureVersions: scala.collection.mutable.HashMap[Int, Long] = scala.collection.mutable.HashMap.empty
  val states: scala.collection.mutable.LinkedHashMap[StateKey, CallState] =
    scala.collection.mutable.LinkedHashMap.empty
  val active: scala.collection.mutable.HashSet[StateKey] = scala.collection.mutable.HashSet.empty
  val pass: scala.collection.mutable.HashMap[StateKey, (Long, Long, List[Issue])] =
    scala.collection.mutable.HashMap.empty
  private val changedCell = new java.util.concurrent.atomic.AtomicBoolean(false)
  private val fixpointCell = new java.util.concurrent.atomic.AtomicBoolean(false)

  def changed: Boolean = changedCell.get
  def markChanged(): Unit = { val _ = changedCell.set(true); () }
  def clearChanged(): Unit = { val _ = changedCell.set(false); () }
  def inFixpoint: Boolean = fixpointCell.get
  def enterFixpoint(): Unit = { val _ = fixpointCell.set(true); () }
  def leaveFixpoint(): Unit = { val _ = fixpointCell.set(false); () }

  def beginPass(): Unit =
    clearChanged()
    active.clear()
    pass.clear()

final private[qtt] case class Ctx(
    env: Map[String, Set[Target]],
    prelude: Boolean,
    evidence: Set[OpKey] = Set.empty,
    abortive: Set[SymbolId] = Set.empty,
    session: SummarySession = new SummarySession
)

final private[qtt] case class MethodBody(fn: Trees.FnLike, prelude: Boolean, default: Boolean)

private[qtt] object LinearSupport:
  def isInt(t: Type, zonk: Type => Type): Boolean = zonk(t) match
    case Type.PrimType(n) => Set("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64")(n)
    case _                => false

  def patternNames(p: Tree): List[String] =
    Trees.subtrees(p).flatMap {
      case Trees.BinderPat(name, _) => List(name)
      case _                        => Nil
    }

  def shadowNames(ctx: Ctx, names: List[String]): Ctx =
    ctx.copy(env = ctx.env ++ names.map(_ -> Set(UnknownTarget)))
