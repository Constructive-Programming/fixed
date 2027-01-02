package fixed.typer

import scala.collection.immutable.IntMap

import cats.Traverse
import dev.constructive.eo.generics.lens
import fixed.ast.{Tree, Trees}
import fixed.core.*
import fixed.diagnostics.*
import fixed.prover.Obligation
import fixed.source.Span

/** An effect operation call the typer resolved, with the operation's type at the call. */
final case class OperationCall(call: Trees.StaticCall, effect: SymbolId, signature: Type)

/** `picked` restricts a clause to its exact effect instance. `receives` requests a snapshot for Fail.suppressed(). */
final case class ClauseInfo(
    effect: SymbolId,
    args: List[Type],
    op: String,
    paramTypes: List[Type],
    result: Type,
    picked: Boolean = false,
    receives: Boolean = false
)

/** Threaded typer state (`docs/plans/phase-3-typer.md` §3.4): the type side table, the symbol table (local bindings
  * join it), the unifier and the diagnostics so far (newest first). `rigidBounds` are the bounds of a capability
  * member's own type parameters while one of its bodies is typed (`Declarations.memberBody`); the unifier reads them
  * too ([[unifying]]). `inPrelude` holds while the prelude's own code is typed (`TyperPhase.inPrelude`). `constants`:
  * the values of constant `let` bindings by symbol; `lets`: the initialiser of each `let` binding by symbol, with its
  * scope; `folded`: each constant operation with its value. `unused`: each effect a `fn` at a span declares and its
  * body cannot perform; `removed`: those the compiler removed from the rows of the `fn`s at those spans
  * (`spec/effects.md` Rule E3.6.e.3, [[TyperPhase.typeBodies]]). `goals`: the unit's range goals, decided once across
  * rounds; `known`: what the previous round learnt about builders, and the summaries of builders this round typed
  * before a call needed them; `calls`: each call of a `fn` by name this round, caller first; `consulted`: each call
  * that may take a premise, with the summary and the effect summary table it took ([[TyperPhase.typeBodies]]);
  * `entries`: the entries of the sites of this round that perform an arithmetic effect, by site and effect; `tables`:
  * the effect summary table of each `fn` this round typed ([[EffectTables]]). `solved`: the type that the round
  * before found for what stood at a place with a type not known yet; `open`: each such type of this round
  * ([[OpenTypes]]). `laws`: the props at the top level that a range goal may rest on. `unproved`: how many of the
  * errors are `E107` ([[typeErrors]]). `steady`: each `fold` of this round whose steps keep a size ([[Folds]]).
  * `ownSizes`: the size or the sides each data type gives itself; `ownAt`: the data types that write an `at`;
  * `shown`: the laws of a size that a satisfaction's bodies show ([[OwnSizes]]). `bodies`: the program's member
  * bodies, which a call may know as it knows a `fn`. `choices`: what the typing before showed of each
  * `unfold` ([[Unfolding.Choices]]). `invariants`: the props of each data type; `predicates`: what a condition may call;
  * `generators`: the props of each function that makes a capability ([[Invariants]]). `effectful`: the constants whose value performs an effect (`spec/type_system.md` Rule 5.13, item
  * 2). `released`: the arithmetic effects that a `release` may perform, which no table removes. `written`: the result as written of each `fn` whose body settled it ([[Results]]).
  * `knots`: the fields and operations whose use performs `Diverge` ([[Positivity]]). `locals`: the calls of each
  * local function, by its span; none where a use is no call ([[LocalCalls]]).
  */
final case class TyperState(
    types: TypeTable,
    symbols: SymbolTable,
    unifier: Unifier,
    diags: List[Diagnostic],
    errors: Int,
    members: MemberTables,
    obligations: List[(Type, Type, Span)],
    constructors: List[(Trees.StaticCall, SymbolId, String)],
    row: List[(EffectBound, Span)],
    rowChecks: List[RowCheck],
    boundChecks: List[BoundCheck],
    lanes: List[List[(EffectBound, Span)]] = Nil,
    rigidBounds: IntMap[List[Type]] = IntMap.empty,
    inPrelude: Boolean = false,
    constants: IntMap[BigInt] = IntMap.empty,
    lets: Map[SymbolId, (Tree, Map[String, SymbolId])] = Map.empty,
    folded: List[(Tree, Either[String, BigInt])] = Nil,
    unused: List[(Span, EffectBound)] = Nil,
    removed: Map[Span, List[EffectBound]] = Map.empty,
    goals: RangeGoals = RangeGoals(),
    known: BuilderFacts = BuilderFacts.empty,
    calls: Set[(SymbolId, SymbolId)] = Set.empty,
    consulted: Set[Took] = Set.empty,
    entries: Map[(Span, SymbolId), List[Obligation]] = Map.empty,
    tables: Map[SymbolId, EffectTable] = Map.empty,
    solved: Map[Span, Type] = Map.empty,
    open: List[(Span, Type)] = Nil,
    unproved: Int = 0,
    needs: List[Merges.Need] = Nil,
    equivalences: List[Merges.Equivalence] = Nil,
    mergesUsed: Set[Span] = Set.empty,
    declaredEq: Set[Type] = Set.empty,
    invariants: Map[SymbolId, List[Trees.PropDecl]] = Map.empty,
    predicates: Map[SymbolId, Invariants.Predicate] = Map.empty,
    generators: Map[SymbolId, List[Trees.PropDecl]] = Map.empty,
    operations: List[OperationCall] = Nil,
    widened: List[Widened] = Nil,
    propSelf: Option[Type] = None,
    laws: List[fixed.prover.Law] = Nil,
    steady: Map[Span, List[Tree]] = Map.empty,
    ownAt: Set[SymbolId] = Set.empty,
    ownSizes: OwnSizes.Table = Map.empty,
    shown: Set[(Span, String)] = Set.empty,
    bodies: MemberBodies = MemberBodies.empty,
    choices: Unfolding.Choices = Unfolding.Choices(),
    effectful: Set[String] = Set.empty,
    released: Set[SymbolId] = Set.empty,
    written: Map[SymbolId, Type] = Map.empty,
    imported: List[Imports.Laws] = Nil,
    ownLaws: List[(SymbolId, Trees.CapDecl)] = Nil,
    knots: Set[SymbolId] = Set.empty,
    locals: Map[Span, Option[List[LocalCall]]] = Map.empty
):
  /** This state with the table `next`, which extends its own, and a type table of its own. */
  def on(next: SymbolTable): TyperState = copy(types = types.copied, symbols = next, members = MemberTables(next))

  def record(tree: Tree, t: Type): TyperState = copy(types = types.updated(tree, t))

  /** The table of the function or member body `id`: the one this round found, else the one of the round before
    * (`spec/effects.md` Rule E3.6.e), so that what a round learns reaches every caller after it in the same round.
    */
  def tableOf(id: SymbolId): Option[EffectTable] = tables.get(id).orElse(known.tables.get(id))

  /** The errors but the `unproved` refinements (`E107`): a refinement a member's arguments do not prove does not
    * make that member the wrong candidate.
    */
  def typeErrors: Int = errors - unproved

  /** A fresh unconstrained unification variable. */
  def fresh: (TyperState, Type) =
    val (u, v) = unifier.fresh(numeric = false, default = None)
    (copy(unifier = u), v)

  /** `n` fresh unconstrained variables. */
  def freshVars(n: Int): (TyperState, List[Type]) =
    Traverse[List].mapAccumulate(this, List.fill(n)(()))((si, _) => si.fresh)

  /** The unifier, reading bounds in the current table (it grows while bodies are typed), rigid bounds first. */
  def unifying: Unifier =
    unifier.copy(
      paramBounds = p => rigidBounds.getOrElse(p.toInt, Members.boundsOf(symbols, p)),
      ancestors = Members.ancestors(symbols, _),
      reshape = Members.reshaped(symbols, _, _, _),
      rowVars = symbols(_).kind == SymKind.TypeParam,
      literals = Members.takesLiterals(this, _),
      inferredEffects = Resources.cleanupEffect(symbols).contains,
      rowParam = Rows.parameter(symbols, _, _),
      generic = OwnerReads.generic(this, _)
    )

  /** Unify `expected` with `actual` without reporting: the extended state, if they unify and every
    * type the unification gave a bounded variable satisfies its bound. A bound with a merge item stays an obligation,
    * so that the type's equivalence is required (`spec/type_system.md` Rule 6.2.g).
    */
  def tryUnify(expected: Type, actual: Type): Option[TyperState] =
    unifying.unify(expected, actual, Members.isNumeric(this, _)).toOption.flatMap { u =>
      val merging = u.obligations.filter((_, bound) => Merges.merging(this, bound)).map((v, b) => (v, b, Span.NoSpan))
      val solved = copy(unifier = u.copy(obligations = Nil), obligations = merging ++ obligations)
      Option.when(u.obligations.forall((value, bound) => Satisfaction.satisfies(solved, value, bound)))(solved)
    }

  /** The recorded type of `tree`, with every solved variable substituted. */
  def typeOf(tree: Tree): Option[Type] = types.get(tree).map(unifier.zonk)

  /** Each type parameter of function `f` at the type that its use `ref` gives it, if one does: the element type of a
    * `D is Folding` has no name.
    */
  def solvedAt(f: SymbolId, ref: Tree): Map[SymbolId, Type] =
    symbols.typeParamsOf(f).zip(types.instanceOf(Trees.bare(ref)).getOrElse(Nil).map(unifier.zonk))
      .filter { case (_, _: Type.TypeVar) => false; case _ => true }.toMap

  def contextOf(tree: Tree): Option[Context] = types.contextOf(tree)

  /** What `t`, the name of a `let` in `scope`, is bound to, and the names there. */
  def letOf(t: Tree, scope: Map[String, SymbolId]): Option[(Tree, Map[String, SymbolId])] = t match
    case Trees.Ident(n, _) => scope.get(n).flatMap(lets.get)
    case _                 => None

  /** The prelude's capability and its member that call `m` runs, by name. */
  def memberOf(m: Tree): Option[(String, String)] = types.resolution(m).collect { case Resolution.CapMember(_, id) =>
    symbols.preludeName(symbols(id).owner) -> symbols(id).name
  }

  /** Whether member call `m` is one of the prelude's `cap` by `name`: resolved to it, or, in a body not typed yet, it
    * can be no other.
    */
  def runs(m: Tree, cap: String, name: String): Boolean = memberOf(m).fold(symbols.onlyPrelude(name))(_ == cap -> name)

  /** The type whose static member the call `tree` resolved to, solved. */
  def staticSelf(tree: Tree): Option[Type] = types.staticSelf(tree).map(unifier.zonk)

  /** Enter `name` as a `Local` of type `t`, bound in `ctx`: the state and the extended context. */
  def local(ctx: Context, name: String, t: Type, span: Span): (TyperState, Context) =
    val (table, id) = symbols.enter(name, ctx.owner, SymKind.Local, t, span)
    (copy(symbols = table), ctx.bind(name, id))

  /** Enter each `(name, type)` of `entries` as a `Local` of `ctx`, in order. */
  def enterLocals(ctx: Context, entries: List[(String, Type)], span: Span): (TyperState, Context) =
    entries.foldLeft((this, ctx)) { case ((si, ci), (name, t)) => si.local(ci, name, t, span) }

  /** Report an error once: a prototype re-checked by an enclosing node repeats the same finding. */
  def error(code: DiagCode, span: Span, message: String, hint: Option[String] = None): TyperState =
    val d = Diagnostic(Severity.Error, code, span, message, hint)
    if diags.contains(d) then this else copy(diags = d :: diags, errors = errors + 1)

  /** Merge diagnostics produced outside the typer (the Namer's), in source order. */
  def report(more: List[Diagnostic]): TyperState =
    copy(diags = more.reverse ++ diags, errors = errors + more.count(_.isError))

  /** `T032` where `name`, declared at `span`, is reserved. */
  def reservedName(name: String, span: Span): TyperState =
    Namer.reserved(name).fold(this)(error(DiagCode.T032, span, _))

  def warn(code: DiagCode, span: Span, message: String): TyperState =
    copy(diags = Diagnostic(Severity.Warning, code, span, message) :: diags)

  /** A construct the typer does not handle yet (`T005`): a gap in the typer, not in the program. */
  def unsupported(span: Span, what: String): TyperState =
    warn(DiagCode.T005, span, s"$what is not supported by the typer yet")

  /** Check a body's effect row when the unit finishes. */
  def checkRow(c: RowCheck): TyperState = copy(rowChecks = c :: rowChecks)

  /** Check the arguments of every applied type the program writes against the
    * bounds of the type's parameters; check the effect rows recorded while typing (their arguments may solve literal
    * variables); let the obligations that hold solve the capability arguments they meet; default unsolved literal
    * variables; discharge the capability obligations; re-check the deferred bound checks; check integer literals against
    * the ranges of their types and constant arithmetic against its type (`T025`); report empty lists whose element type
    * nothing fixed (`T029`); and order the diagnostics. Recorded types stay as typed; `typeOf` substitutes on read.
    */
  def finish: TyperState =
    val wellFormed = symbols.written.reverse.foldLeft(this) { case (si, (t, span)) =>
      Declarations.block(Satisfaction.checkWritten(si, t, span), t)
    }
    val compared = obligations.reverse.foldLeft(wellFormed) { case (si, (value, bound, span)) =>
      val met = Satisfaction.adoptRows(si, value, bound)
      Effects.pairs(met.copy(unifier = met.unifier.copy(rowPairs = Nil)), met.unifier.rowPairs, span)
    }
    val settled = Rows.mixed(Effects.settled(compared))
    val rows = settled.rowChecks.reverse.foldLeft(Effects.lanes(settled))(Effects.discharge)
    val adopted = obligations.reverse.foldLeft(rows) { case (si, (value, bound, _)) =>
      Satisfaction.adopt(si, value, bound)
    }
    val checked = Unsolved.erase(adopted.copy(unifier = adopted.unifier.applyDefaults)) {
      obligations.reverse.foldLeft(_) { case (si, (value, bound, span)) =>
        Satisfaction.discharge(si, value, bound, span)
      }
    }
    val bounded = boundChecks.reverse.foldLeft(checked.copy(boundChecks = Nil))(Typer.requireBound(_, _, last = true))
    val ranged =
      LiteralChecks.emptyLists(
        TypeParamRefinements.checkTrusted(
          Ranges.checkFolded(LiteralChecks.pointLiterals(LiteralChecks.literalRanges(bounded)))
        )
      )
    ranged.copy(diags = ranged.diags.reverse)

object TyperState:
  /** Lenses to the unifier's fields (see [[Unifier.lenses]]). */
  object lenses:
    private val unifier = lens[TyperState](_.unifier)
    val varBounds = unifier.andThen(Unifier.lenses.varBounds)
    val diverging = unifier.andThen(Unifier.lenses.diverging)

  def apply(symbols: SymbolTable): TyperState =
    TyperState(
      TypeTable.empty,
      symbols,
      Unifier.empty.copy(tuple = symbols.prelude.get("Tuple")),
      Nil,
      0,
      MemberTables(symbols),
      Nil,
      Nil,
      Nil,
      Nil,
      Nil
    )
