package fixed.qtt

import java.util.concurrent.atomic.AtomicReference

import scala.collection.mutable
import scala.jdk.CollectionConverters.*

import fixed.ast.{ResumptionKind, Tree, Trees}
import fixed.core.{EffectBound, SymKind, SymbolId, SymbolTable, Type}
import fixed.diagnostics.Diagnostic
import fixed.prover.PropVerdict
import fixed.source.Span
import fixed.typer.{MemberTables, Members, Program, Resolution, Satisfaction, Stdlib, TyperPhase}

/** The analysis results, keyed by tree identity. */
final class OwnershipTable private[qtt] (
    val summaries: Map[SymbolId, FnSummary],
    bySymbol: Map[SymbolId, FnSummary],
    byTree: java.util.IdentityHashMap[Tree, FnSummary],
    exits: java.util.IdentityHashMap[Tree, List[CleanupItem]],
    discards: java.util.IdentityHashMap[Tree, List[CleanupItem]],
    branches: java.util.IdentityHashMap[Tree, List[CleanupItem]],
    calls: java.util.IdentityHashMap[Tree, List[(SymbolId, Type, TypeCleanup)]],
    moves: java.util.IdentityHashMap[Tree, Tree],
    transfers: java.util.IdentityHashMap[Tree, Tree],
    waits: java.util.IdentityHashMap[Tree, Tree],
    plans: Type => TypeCleanup,
    suppressedAt: java.util.IdentityHashMap[Tree, List[(EffectBound, Type)]] = java.util.IdentityHashMap(),
    val suppressible: List[(EffectBound, Type)] = Nil,
    /** Whether some failure may carry a payload that needs a release ([[suppressible]] holds the concrete ones). */
    val resourceFailures: Boolean = false,
    /** Functions whose clauses own suppressed payloads at their type parameters: built per instance in every mode. */
    val genericReceivers: Set[SymbolId] = Set.empty
):
  def summaryOf(fn: SymbolId): Option[FnSummary] = bySymbol.get(fn)

  def summaryOfTree(t: Tree): Option[FnSummary] = Option(byTree.get(t))

  /** Owned binders introduced by `scope` that are still live at its normal end, in acquisition order (clean them in
    * reverse): a function's (or `release`'s) parameters, a block's `let`s, a case's pattern binders, a lambda's
    * parameters.
    */
  def exitCleanups(scope: Tree): List[CleanupItem] = Option(exits.get(scope)).getOrElse(Nil)

  /** Owned values dropped at `t`: a non-final block statement, a `let _ = e`, a wildcard in a pattern that destructures
    * an owner, or an owned temporary in a borrowing position (clean it once the enclosing call or operator is done).
    */
  def discardCleanups(t: Tree): List[CleanupItem] = Option(discards.get(t)).getOrElse(Nil)

  /** Outer owners that a sibling arm moves and arm `branch` (an `if` branch or a case body) does not: clean at its end.
    */
  def branchCleanups(branch: Tree): List[CleanupItem] = Option(branches.get(branch)).getOrElse(Nil)

  /** The `Cleanup of T` evidence a call passes: callee type parameter, its instantiation, and how to clean it. */
  def callCleanup(call: Tree): List[(SymbolId, Type, TypeCleanup)] = Option(calls.get(call)).getOrElse(Nil)

  /** The binder whose obligation moves, whole or in part, where `use` is evaluated: an identifier moves the whole
    * owner, a field selection (`p.h`) only that part of it.
    */
  def movedAt(use: Tree): Option[Tree] = Option(moves.get(use))

  /** Whether `t` yields a value whose obligation passes to its receiver (a callee's owning parameter, a built value,
    * a binder): a fresh owner, a moved binder or field, or a block, `if` or `match` yielding one. A borrowed selection
    * or alias, and a temporary only borrowed ([[discardCleanups]]), do not.
    */
  def transfers(t: Tree): Boolean = transfers.containsKey(t)

  /** Whether an operand after `t`, in the same call or built value, may abort while the owned value of `t` waits. */
  def waits(t: Tree): Boolean = waits.containsKey(t)

  def typeCleanup(t: Type): TypeCleanup = plans(t)

  /** The failure instances with a mandatory payload that an abortive clause `clause` may find suppressed on the
    * failure it catches (those its handle's subject can raise), with their payload types: the clause owns them and
    * releases them where it ends (Rule Q7.6.b). [[suppressible]] holds every such instance of the program.
    */
  def suppressedCleanups(clause: Tree): List[(EffectBound, Type)] = Option(suppressedAt.get(clause)).getOrElse(Nil)

object OwnershipTable:
  val empty: OwnershipTable =
    OwnershipTable(Map.empty, Map.empty, none, none, none, none, none, none, none, none, _ => TypeCleanup.NoCleanup)

  /** A fresh, empty identity table. */
  private def none[A]: java.util.IdentityHashMap[Tree, A] = java.util.IdentityHashMap()

  def of(unit: Quantified): OwnershipTable = unit.quantities.fold(empty)(_.ownership)

/** Resource ownership on typed trees (`docs/plans/resource-ownership.md`): infers each function's contract, checks
  * moves, duplication and cleanup effects, and tables the cleanup the backend must run.
  */
object Ownership:
  private val imported = scala.util.DynamicVariable(Map.empty[(String, String), ImportedContract])

  /** Run `body` with dependency contracts visible to the analysis, keyed by (package, function name). */
  def withImported[A](contracts: Map[(String, String), ImportedContract])(body: => A): A =
    imported.withValue(contracts)(body)

  /** Share finite declaration summaries across all cleanup queries in a lowering run. */
  private[fixed] def cleanupRequired(symbols: SymbolTable, represent: Type => Type): Type => Boolean =
    represent.andThen(Types(symbols, represent).needs)

  /** Whether a value of a concrete type carries an ownership obligation (affine or mandatory release). */
  private[fixed] def ownershipTracked(symbols: SymbolTable, represent: Type => Type = identity): Type => Boolean =
    represent.andThen(Types(symbols, represent).concrete)

  def typeCleanup(t: Type, symbols: SymbolTable): TypeCleanup = Types(symbols).cleanup(t)

  /** The last round of an empty program: what the walks of the prelude's functions find in a program without a release. */
  private[qtt] lazy val prelude: Round = Analysis(TyperPhase.preludeAlone, Map.empty, None, Nil, alone = true).last

  /** For each of the prelude's functions, the bounds that the types in it name, or those in a function that it calls: a
    * program may choose another type for one ([[Representation]]), and so change what the walk finds.
    */
  private[qtt] lazy val preludeBounds: Map[SymbolId, Set[Type]] =
    val analysis = prelude.analysis
    import analysis.{symbols, tops}
    val fields = mutable.HashMap.empty[SymbolId, Set[Type]]

    /** The bounds in `t`, and in the fields of the data types in it. */
    def in(t: Type): Set[Type] =
      val here = t match
        case _: (Type.IsBound | Type.CapRef | Type.TypeVar | Type.AppliedVar) => Set(t)
        case Type.TypeRef(p, _) if symbols(p).kind == SymKind.TypeParam       => Set(t)
        case Type.TypeRef(d, _) if symbols(d).kind == SymKind.Data            =>
          fields.getOrElse(
            d, {
              fields(d) = Set.empty
              val found =
                symbols.variantsOf(d).toList.flatMap(v => symbols.fieldsOf(v.id)).flatMap(f => in(f.info)).toSet
              fields(d) = found
              found
            }
          )
        case _ => Set.empty
      here ++ t.children.flatMap(in)
    val own = tops.map((s, d) =>
      s ->
        (Trees.subtrees(d).flatMap(analysis.unit.typeOf).distinct
          .map(t => analysis.unit.typing.fold(t)(_.unifier.zonk(t))).toSet + symbols(s).info).flatMap(in)
    )
    val calls = tops.transform((_, d) =>
      Trees.subtrees(d).collect { case Trees.Ident(n, _) => symbols.prelude.get(n) }.flatten.filter(tops.contains).toSet
    )
    @scala.annotation.tailrec
    def reached(from: Set[SymbolId]): Set[SymbolId] =
      val all = from ++ from.flatMap(calls)
      if all == from then all else reached(all)
    tops.transform((s, _) => reached(Set(s)).flatMap(own))

  /** What each of [[preludeBounds]] means in an empty program, found once: the tables of [[prelude]]'s analysis are not for
    * compiles that run at once to write.
    */
  private[qtt] lazy val preludeMeant: Map[Type, (Type, List[Type])] =
    preludeBounds.values.flatten.toSet.map(t => t -> prelude.analysis.meant(t)).toMap

  /** What `Cleanup of t` stands for: the concrete effects of the releases it runs, and the type parameters whose own
    * `Cleanup of T` it still needs.
    */
  def cleanupRow(t: Type, symbols: SymbolTable): (List[EffectBound], List[SymbolId]) =
    val types = Types(symbols)
    types.effects(types.cleanup(t))

  /** The effects that the releases of each function of `unit` perform, by the function's span. */
  def cleanups(unit: Program): Map[Span, List[EffectBound]] =
    run(unit)._1.summaries.map((id, summary) => unit.symbols(id).span -> summary.cleanupEffects)

  def run(
      unit: Program,
      handlers: Option[java.util.IdentityHashMap[Tree, HandlerKind]] = None,
      props: List[PropVerdict] = Nil
  ): (OwnershipTable, List[Diagnostic]) =
    if unit.typing.isEmpty then (OwnershipTable.empty, Nil)
    else Analysis(unit, imported.value, handlers, props).run()

/** One analysis of a unit: rounds over every function until the summaries stop changing (recursion), then the
  * diagnostics and tables of the last round. With `alone`, the prelude's functions are walked too, and not taken from
  * [[Ownership.prelude]].
  */
final private[qtt] class Analysis(
    val unit: Program,
    val imports: Map[(String, String), ImportedContract],
    val handlerKinds: Option[java.util.IdentityHashMap[Tree, HandlerKind]],
    props: List[PropVerdict],
    alone: Boolean = false
):
  val symbols = unit.symbols

  /** Whether `h`'s resuming clauses let a continuation-capturing closure escape (`spec/memory_management.md` Rule MM14.1). */
  def escapingHandler(h: Trees.HandleExpr): Boolean =
    handlerKinds.exists(m => Option(m.get(h)).contains(HandlerKind.CapturingEscaping))

  /** A value that only a bound names is of the one data type that the compiler takes for it. */
  val represent = Representation(unit, props)
  val types = Types(symbols, represent(_))
  val declaredContracts: Map[(SymbolId, String), ResumptionKind] =
    LinearEffects.declaredContracts(unit, symbols)
  val multishotOpEffects: Set[SymbolId] = LinearEffects.multishotEffectsOf(declaredContracts)
  val tops: Map[SymbolId, Trees.FnDecl] = Stdlib.functions(unit.tree, symbols)

  /** Whether `effect.op` is a declared `multishot` operation. */
  def isMultishotOp(effect: SymbolId, op: String): Boolean =
    declaredContracts.get((effect, op)).contains(ResumptionKind.Multishot)
  val preludeTrees = java.util.IdentityHashMap[Tree, Unit]()
  Stdlib.prelude.foreach(t => preludeTrees.put(t, ()))

  /** The `consume` flags of every effect's operation and capability's member, by the names of the two. */
  val consumeFlags: Map[(String, String), List[Boolean]] =
    (Stdlib.prelude ++ Stdlib.modules.values.flatten ++ unit.externalModules.values.flatten ++ unit.items).collect {
      case e: Trees.EffectDecl => e.name -> e.members
      case c: Trees.CapDecl    => c.name -> c.body
    }.flatMap((of, ms) =>
      ms.collect { case m: Trees.FnLike => (of, m.name) -> m.params.map(_.binding.isConsume) }
    ).toMap

  /** Which arguments a call of `member` through a value hands over: those its capability declares `consume`. */
  def consumes(member: SymbolId): List[Boolean] =
    consumeFlags.getOrElse(symbols(symbols(member).owner).name -> symbols(member).name, Nil)

  /** The `release` implementations of the unit: method, satisfying data type. */
  val releases: List[(Trees.InstanceMethod, SymbolId)] =
    unit.items.collect {
      case s: Trees.SatisfiesDecl if releasing(s) =>
        symbols.scope.get(s.typeName).toList.flatMap(d =>
          s.mappings.collect { case m: Trees.InstanceMethod if m.name == "release" && m.body.isDefined => m -> d }
        )
    }.flatten

  /** The other bodies of the unit's members, a capability's default ones included: each with its symbol
    * ([[fixed.typer.MemberBodies]]) and the member it is of.
    */
  val members: List[(Trees.FnLike, SymbolId, SymbolId)] =
    for
      typing <- unit.typing.toList
      (cap, body) <- unit.items.collect {
        case s: Trees.SatisfiesDecl => capName(s.capRef) -> s.mappings
        case c: Trees.CapDecl       => Some(c.name) -> c.body
      }
      case m: Trees.FnLike <- body
      if m.body.isDefined && !releases.exists(_._1 eq m)
      id <- typing.bodies.symbolOf(m).toList
      of <- cap.flatMap(symbols.scope.get).flatMap(symbols.capability).toList
      entry <- typing.members.definedBy(of, MemberTables.kindOf(m), m.name).take(1)
    yield (m, id, entry.member.id)

  /** The member that each body of [[members]] is of. */
  val memberOf: Map[SymbolId, SymbolId] = members.map((_, body, member) => body -> member).toMap

  /** The capability that each default body is of. */
  val defaultOf: Map[SymbolId, SymbolId] =
    val caps = unit.items.collect { case c: Trees.CapDecl => c.body }.flatten
    members.collect { case (fn, body, member) if caps.exists(_ eq fn) => body -> symbols(member).owner }.toMap

  val holding = Holding(symbols)

  private val standings = mutable.HashMap.empty[Type, List[Type]]

  /** The types that a value of type `t` may have: `t` itself, or for a result `is C` the data types that satisfy `C`. */
  def standing(t: Type): List[Type] = standings.getOrElseUpdate(
    t,
    t match
      case _: (Type.IsBound | Type.CapRef) =>
        val caps = Members.expandAliases(symbols, List(t)).collect { case Type.CapRef(c, _, _) => c }
        symbols.denotations.filter(_.kind == SymKind.Data).map(d => Type.TypeRef(d.id, Nil))
          .filter(d =>
            caps.forall(c => unit.typing.exists(s => Satisfaction.boundsReach(s, symbols.satisfactionsOf(d), c)))
          )
          .toList
      case _ => List(t)
  )

  /** The type that stands for `t`, and those that a value of it may have. */
  def meant(t: Type): (Type, List[Type]) =
    val one = represent(t)
    one -> standing(one)

  /** Whether satisfaction `s` is of `Resource` or of a capability extending it (`cap Closeable extends Resource of E`). */
  private def releasing(s: Trees.SatisfiesDecl): Boolean =
    (capName(s.capRef).flatMap(symbols.scope.get) zip fixed.typer.Resources.resourceCap(symbols)).exists(
      fixed.typer.Resources.reaches(symbols, _, _)
    )

  private def capName(t: Tree): Option[String] = t match
    case r: Trees.NamedRef         => Some(r.name)
    case Trees.AdaptedCap(c, _, _) => capName(c)
    case _                         => None

  /** The walks of the prelude's functions, done once. A program changes what they find by a release, since a function
    * value may then leave a payload that needs one ([[WalkBase.noteUnknown]]), and by what a bound stands for
    * ([[again]]).
    *
    * ponytail: a program with a release walks the whole prelude in each round; keep a second result if that costs.
    */
  val walked: Option[Round] = Option.when(!alone && !types.anyRelease)(Ownership.prelude)

  /** The prelude's functions in which a bound is of another type than in an empty program: they are walked again. */
  val again: Set[SymbolId] = walked.fold(Set.empty) { _ =>
    val changed = Ownership.preludeMeant.collect { case (t, alone) if meant(t) != alone => t }.toSet
    if changed.isEmpty then Set.empty
    else Ownership.preludeBounds.collect { case (s, bounds) if bounds.exists(changed) => s }.toSet
  }

  private val againTrees: List[Tree] = again.toList.flatMap(tops.get).flatMap(Trees.subtrees)

  /** What the walks of the prelude's functions put in the table `of`, if they are done, but for those of [[again]]. */
  def started[A](of: Round => java.util.IdentityHashMap[Tree, A]): java.util.IdentityHashMap[Tree, A] =
    val table = java.util.IdentityHashMap[Tree, A]()
    walked.foreach(p => table.putAll(of(p)))
    againTrees.foreach(table.remove)
    table

  /** The summaries of local functions, by declaration, kept across rounds. */
  val localSummaries: java.util.IdentityHashMap[Tree, FnSummary] = started(_.analysis.localSummaries)

  /** At most 12 rounds; each sees the previous round's summaries and the concrete failure instances with an owned
    * payload it found: what a call of an unknown function value may leave suppressed ([[WalkBase.noteUnknown]]).
    */
  def last: Round =
    @scala.annotation.tailrec
    def rounds(previous: Map[SymbolId, FnSummary], known: List[(EffectBound, Type)], left: Int): Round =
      val round = Round(this, previous, known)
      round.all()
      val found = round.suppressibleNow
      val changed = round.summaries != previous || round.localChanged || found != known
      if changed && left > 1 then rounds(round.summaries, found, left - 1) else round
    rounds(Map.empty, Nil, 12)

  def run(): (OwnershipTable, List[Diagnostic]) =
    val round = last
    (round.table, round.diags.toList.distinct)

  /** The written `with` row of a function: effect symbols, and the type parameters of `Cleanup of T` entries. */
  def written(
      d: Trees.FnLike,
      scope: Map[String, SymbolId],
      tparams: List[SymbolId]
  ): (Set[SymbolId], Set[SymbolId]) =
    def bounds(t: Tree): List[Trees.EffectBound] = t match
      case Trees.WithClause(r, _) => bounds(r)
      case Trees.EffectRow(es, _) => es.flatMap(bounds)
      case b: Trees.EffectBound   => List(b)
      case _                      => Nil
    val bs = d.withClause.toList.flatMap(bounds)
    val cleanup = bs.filter(_.name == "Cleanup").flatMap(_.ofArg).collect {
      case Trees.TypeRef(n, None, _) => tparams.find(symbols(_).name == n)
    }.flatten
    (bs.flatMap(b => scope.get(b.name)).toSet, cleanup.toSet)

/** A tracked binder: the tree that introduced it, its name, type, and the lambda depth it lives at. */
final private[qtt] case class Binder(tree: Tree, name: String, tpe: Type, depth: Int)

/** How a use treats the value it reads. */
private[qtt] enum Pos:
  case Borrow, Move, Escape, Dup

/** What a name in scope denotes to the walk. */
private[qtt] enum Bound:
  case Var(b: Binder)
  case Plain

  case LocalFn(d: Trees.FnDecl, sym: Option[SymbolId])

  /** A value of the snapshot `Fail.suppressed()` of a clause entered at lambda depth `depth` (the list, an entry). */
  case Entry(depth: Int)

  /** A borrow of a suppressed payload (`e.payload()` at a type with an obligation, Rule Q7.6.b): readable, never
    * moved, released or kept past its clause.
    */
  case Borrowed(name: String)

/** One round's walk of every function. `previous` holds the last round's summaries (for recursion), `known` the
  * suppressible failure instances it found.
  */
final private[qtt] class Round(
    val analysis: Analysis,
    previous: Map[SymbolId, FnSummary],
    val known: List[(EffectBound, Type)]
):
  import analysis.{preludeTrees, started, tops, types}

  val diags = mutable.ArrayBuffer.empty[Diagnostic]
  private val current =
    AtomicReference(analysis.walked.fold(Map.empty[SymbolId, FnSummary])(_.summaries -- analysis.again))

  /** The summaries of the top-level functions walked this round. */
  def summaries: Map[SymbolId, FnSummary] = current.get

  /** The local functions whose summary changed this round. */
  val changedLocals = mutable.Set.empty[Tree]

  def localChanged: Boolean = changedLocals.nonEmpty

  val byTree: java.util.IdentityHashMap[Tree, FnSummary] = started(_.byTree)
  val exits: java.util.IdentityHashMap[Tree, List[CleanupItem]] = started(_.exits)
  val discards: java.util.IdentityHashMap[Tree, List[CleanupItem]] = started(_.discards)
  val branches: java.util.IdentityHashMap[Tree, List[CleanupItem]] = started(_.branches)
  val calls: java.util.IdentityHashMap[Tree, List[(SymbolId, Type, TypeCleanup)]] = started(_.calls)
  val moves: java.util.IdentityHashMap[Tree, Tree] = started(_.moves)
  val transfers: java.util.IdentityHashMap[Tree, Tree] = started(_.transfers)
  val waits: java.util.IdentityHashMap[Tree, Tree] = started(_.waits)
  val suppressedAt: java.util.IdentityHashMap[Tree, List[(EffectBound, Type)]] = started(_.suppressedAt)

  /** Every failure instance with a mandatory payload this round met in a row or a cleanup ([[WalkBase.noteRow]]). */
  val suppressible = mutable.LinkedHashMap.empty[EffectBound, Type]

  def suppressibleNow: List[(EffectBound, Type)] = suppressible.toList

  /** The failure instances whose payload needs a release, concrete or not: some failure of the program may carry
    * such a payload when there is one.
    */
  val failing = mutable.Set.empty[EffectBound]

  /** The functions with a clause that owns suppressed payloads of a type over their type parameters. */
  val genericReceivers = mutable.LinkedHashSet.empty[SymbolId]

  def table: OwnershipTable =
    val own = summaries.filter((s, _) => tops.get(s).exists(d => !preludeTrees.containsKey(d)))
    val nested = analysis.localSummaries.asScala.flatMap((f, summary) =>
      analysis.unit.resolutionOf(f).collect { case Resolution.NestedFn(id) => id -> summary }
    )
    OwnershipTable(
      own,
      summaries ++ nested,
      byTree,
      exits,
      discards,
      branches,
      calls,
      moves,
      transfers,
      waits,
      types.cleanup,
      suppressedAt,
      suppressible.toList,
      failing.nonEmpty,
      genericReceivers.toSet
    )

  def all(): Unit =
    tops.foreach((s, d) => if !summaries.contains(s) then fnTop(s, d))
    analysis.releases.foreach((m, d) => release(m, d))
    analysis.members.foreach((m, id, of) =>
      keep(m, id, Walk(this, m, id, inPrelude = false, Map.empty, None, 0).member(of))
    )

  def add[A](m: java.util.IdentityHashMap[Tree, List[A]], k: Tree, a: A): Unit =
    val _ = m.put(k, Option(m.get(k)).getOrElse(Nil) :+ a)

  /** The current summary of a top-level function: this round's if walked, else the previous round's (recursion). */
  def summaryOf(s: SymbolId): Option[FnSummary] =
    summaries.get(s).orElse {
      tops.get(s) match
        case Some(d) if !progress(s) => fnTop(s, d); summaries.get(s)
        case Some(_)                 => previous.get(s)
        case None                    => None
    }

  private val progress = mutable.Set.empty[SymbolId]

  private def fnTop(s: SymbolId, d: Trees.FnDecl): Unit =
    progress += s
    val summary = Walk(this, d, s, preludeTrees.containsKey(d), Map.empty, None, 0).fn()
    keep(d, s, summary)
    progress -= s

  private def keep(d: Tree, s: SymbolId, summary: FnSummary): Unit =
    current.set(summaries.updated(s, summary))
    val _ = byTree.put(d, summary)

  /** The summary of the member's body `s`, this round's if walked. */
  def ofBody(s: SymbolId): Option[FnSummary] = summaries.get(s).orElse(previous.get(s))

  private def release(m: Trees.InstanceMethod, data: SymbolId): Unit =
    val summary = Walk(this, m, data, inPrelude = false, Map.empty, None, 0).release(data)
    val _ = byTree.put(m, summary)
