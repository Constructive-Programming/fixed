package fixed.typer

import fixed.CompilationUnit
import fixed.ast.{Tree, Trees}
import fixed.core.{Context, Denotation, EffectBound, EffectRow, Phase, SymKind, SymbolId, SymbolTable, Type}
import fixed.prover.{Obligation, PropsLock, Prover, Result}
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** Namer, then Typer: types the body of every top-level `fn` against its declared return type,
  * then checks `satisfies` and capability declarations (3.1.M3).
  */
object TyperPhase extends Phase:

  private def fnBodyMap(
      s: TyperState,
      decls: List[Tree],
      lookup: String => Option[SymbolId]
  ): Map[SymbolId, Trees.FnLike] =
    decls.collect { case f: Trees.FnDecl => f }.flatMap(f =>
      lookup(f.name).filter(id => s.symbols(id).kind == SymKind.Fn).map(id => id -> (f: Trees.FnLike))
    ).toMap

  def run(unit: CompilationUnit): CompilationUnit =
    val read = unit.copy(lock = unit.lock.orElse(Some(PropsLock.read(unit.source))))
    unit.tree.fold(unit)(written =>
      val external = unit.externalModules
      val (plain, required, wrong) = Requirements.read(written)
      if wrong.nonEmpty then unit.report(wrong)
      else
        val uses = ConstantUses(plain, external, unit.computed)
        typed(read, FieldFolds(PartFolds(uses, external.values.flatten)), required)
    )

  /** `written` typed with each `unfold` in the form that `choices` leaves it ([[Unfolding]]), and again where its types
    * show that one needs another; each of `tested` calls the version of its function that tests what `required` says.
    */
  @scala.annotation.tailrec
  private def typed(
      source: CompilationUnit,
      plain: Tree,
      required: Requirements,
      choices: Unfolding.Choices = Unfolding.Choices(),
      tested: Requirements.Calls = Map.empty
  ): CompilationUnit =
    val written = required.tested(plain, tested)
    val (named, namerDiags) = Namer.index(written, source.externalModules)
    val tree = Unfolding(written, named, choices)
    val symbols = if tree eq written then named else Namer.index(tree, source.externalModules)._1
    val unit = source.copy(tree = Some(tree))
    val recorded = PropsLock.recordedGoals(unit)
    val goals = RangeGoals(unit.prover, unit.proverSteps, recorded, PropsLock.recordedBudget(unit))
    val state = rounds(tree, symbols, goals, Some(prelude), Some(unit), choices.rows)
    val needed = Unfolding.revised(choices, tree, state)
    val open = required.open(tree, state).removedAll(tested.keys)
    if needed != choices then typed(source, plain, required, needed, tested)
    else if open.nonEmpty then typed(source, plain, required, choices, tested ++ open)
    else
      val recursion = if state.errors == 0 then Totality.check(tree, state) else Nil
      val decided = goals.decided
      val known = settled(tree, symbols, state)(rounds(tree, _, goals, Some(prelude), Some(unit), choices.rows))
      val wrong = if known eq state then Nil else known.diags.filter(_.isError)
      unit.copy(
        typing = Some(known),
        goals = decided
      ).report(required.told(namerDiags ++ state.diags ++ recursion ++ wrong, tested))

  /** `state`, where it has no error, typed again until each anonymous result that a body fixes to a concrete type has it
    * ([[Results]]). An error then is one that the bounds hid: the values that a body returns have two types. Then the
    * same for the results that are of a type parameter of their `fn`, which each call says the type of: that a value has
    * a type only later in the caller can lose a proof, and then such results stay bounds.
    *
    * ponytail: one result that loses a proof keeps all of the second kind bounds, `B005` where the backend needs the
    * type; settle them one by one if a program meets it.
    */
  @scala.annotation.tailrec
  private def settled(tree: Tree, table: SymbolTable, state: TyperState)(typed: SymbolTable => TyperState): TyperState =
    def found(params: Boolean) = if state.errors == 0 then Results.settled(state, itemsOf(tree), params) else Map.empty
    val concrete = found(false)
    val results = if concrete.isEmpty then found(true) else concrete
    val next = Results.in(table, results)
    val again = if results.isEmpty then state else typed(next)
    if results.isEmpty || concrete.isEmpty && again.errors > 0 then state
    else
      val written =
        results.map((id, _) => id -> state.symbols(id).info).collect { case (id, a: Type.ArrowType) => id -> a.rhs }
      settled(tree, next, again.copy(written = written ++ state.written))(typed)

  /** Type every top-level `fn` body and check the declarations, the program's in its scope and the
    * prelude's in the prelude's; returns the finished state of the last round (`spec/effects.md`
    * Rule E3.6.e), whose diagnostics alone are reported. A round types every body with what the
    * round before learnt: the [[Summary]] of each builder a body calls ([[Ranges.facts]]), and the
    * effects removed from rows. An effect a `fn` declares and its body cannot perform is `W081` and
    * is removed from its row (Rule E3.6.e.3; there is no `pub` yet, whose exported row would keep
    * it), since a caller may then perform none either. The rounds end when one learns nothing new.
    * `main`'s row, checked against the runtime's effects (`T016`), and a unit with errors other than
    * undeclared effects, whose bodies may not have been typed whole, keep theirs; such a unit stops.
    *
    * A summary depends on the summaries of the builders it calls outside a cycle, never on a proof
    * or a row, so the summaries are stable after at most one round more than the `fn`s are; the
    * removed effects only grow, at most once per declared effect; [[Ranges.floats]] needs one round
    * more. Between two removals the effect summary tables are stable after one round more than the
    * `fn`s are ([[EffectTables]]). Hence the bound below.
    *
    * The prelude's bodies, the same in every unit, are typed once ([[prelude]]). A
    * round where every call took the summary the round found ends the rounds ([[Ranges.settled]]).
    */
  def typeBodies(tree: Tree, symbols: SymbolTable, goals: RangeGoals = RangeGoals()): TyperState =
    rounds(tree, symbols, goals, Some(prelude))

  /** The prelude's bodies, typed and checked: the last round of an empty program, less what only the checks that end a
    * unit read ([[TyperState.finish]]). No program changes them, so each round of a program starts from this state.
    * Their goals have the default budget, so that the prelude's rows do not depend on a package's (`spec/effects.md`
    * Rule E3.6.e). Their results come with the compiler ([[Stdlib.goals]]).
    */
  private[fixed] lazy val prelude: TyperState = prelude(Stdlib.goals)

  /** The typed prelude, with the goals that are not `recorded` decided by the prover. */
  private[fixed] def prelude(recorded: Map[String, fixed.prover.Result]): TyperState =
    val s = rounds(Trees.CompilationUnit(Nil, Span.NoSpan), Namer.bare, RangeGoals(recorded = recorded), None)
    s.copy(
      known = Ranges.facts(s),
      obligations = Nil,
      rowChecks = Nil,
      boundChecks = Nil,
      lanes = Nil,
      folded = Nil,
      assumed = Nil,
      propOps = Nil,
      unused = Nil,
      consulted = Set.empty,
      openOps = Nil,
      onArrays = Nil,
      openArgs = Nil,
      decoded = Nil,
      widened = Nil
    )

  /** The rounds of `tree` from the typed prelude `base`, or of the prelude itself where there is none; the last state.
    * A round whose call took a premise in a cycle, or a table the round did not find, removes no effect: a table
    * [[Ranges.settle]] made weaker could have removed it.
    */
  private def rounds(
      tree: Tree,
      named: SymbolTable,
      goals: RangeGoals,
      base: Option[TyperState],
      source: Option[CompilationUnit] = None,
      stepRows: Map[Span, EffectRow] = Map.empty
  ): TyperState =
    val start = base.fold(BuilderFacts.empty)(_.known)
    val (symbols, bodies) = MemberBodies.enter(named, itemsOf(tree))
    val fns = symbols.denotations.filter(_.kind == SymKind.Fn).toList
    val resourceUnit = source.filter(_ => Resources.resourceCap(symbols).exists(Resources.hasSatisfaction(symbols, _)))
    val released = Resources.released(symbols, EffectTables.arithmetic.flatMap(symbols.prelude.get))
    val publicFnSpans = fns.filter(d => symbols.isPublic(d.id)).map(_.span).toSet
    val effects = fns.map(_.info).collect { case Type.ArrowType(_, _, fx) => fx.effects.size }.sum
    val stated = itemsOf(tree).collect { case d: Trees.CapDecl => fixed.prover.Props.declaredIn(d.body).size }.sum
    val equalities = fixed.prover.Props.declaredIn(itemsOf(tree)).size
    val bound = (fns.size + bodies.symbols.size + 2) * (effects + 2) + 1 + 2 * (stated + equalities)
    @scala.annotation.tailrec
    def until(round: Int, removed: Map[Span, List[EffectBound]], known: BuilderFacts, floats: Set[Span]): TyperState =
      assert(round <= bound, s"typing did not settle within $bound rounds")
      goals.start()
      val table = symbols.denotations.foldLeft(symbols)(without(removed))
      val typed =
        typeOnce(
          tree,
          base.fold(TyperState(table))(_.on(table))
            .copy(
              removed = removed,
              known = known,
              goals = goals,
              lateFloats = floats,
              bodies = bodies,
              stepRows = stepRows,
              released = released
            ),
          base.isEmpty,
          resourceUnit,
          source
        )
      val found = Ranges.facts(typed)
      val ended = typed.copy(known = found)
      val unit = source.map(_.copy(prover = asked(ended)))
      val learnt = found.copy(
        laws = unit.filter(_ => stated > 0).toList.flatMap(MemberLaws.of(ended, _, itemsOf(tree))),
        equalities = unit.toList.flatMap(DataEquality.written(ended, _, itemsOf(tree)))
      )
      val clean = known.laws.forall(learnt.laws.contains) && known.equalities.forall(learnt.equalities.contains) &&
        !typed.consulted.exists(_.cyclic(learnt)) &&
        typed.consulted.forall(_.tableHeld(learnt))
      val more =
        if clean then typed.unused.reverse.filterNot((at, _) => publicFnSpans(at)).groupMap(_._1)(_._2)
        else Map.empty
      val untyped =
        typed.diags.exists(d => d.isError && !Set(DiagCode.E080, DiagCode.E103, DiagCode.E107, DiagCode.E111)(d.code))
      val solved = Ranges.floats(typed)
      val settled = typed.consulted.forall(c => start.summaries.contains(c.callee) || c.held(learnt))
      val held = typed.steady.keySet == known.steady.keySet && learnt.ownSizes == known.ownSizes &&
        learnt.laws == known.laws && learnt.equalities == known.equalities &&
        learnt.unfoldBounds == known.unfoldBounds
      if (clean && more.isEmpty && solved == floats && settled && held) || untyped
      then finished(typed, removed, goals)
      else
        until(
          round + 1,
          more.foldLeft(removed) { case (r, (at, es)) => r.updated(at, r.getOrElse(at, Nil) ++ es) },
          learnt.copy(summaries = learnt.summaries ++ start.summaries),
          solved
        )
    until(1, Map.empty, start, Set.empty)

  /** The last round's state, with a `W081` for each removed effect and the lock's note on an undeclared effect whose
    * range goal ran out of budget.
    */
  private def finished(typed: TyperState, removed: Map[Span, List[EffectBound]], goals: RangeGoals): TyperState =
    val warnings = removed.toList.sortBy(_._1.start).flatMap((at, es) => es.map(at -> _)).map { (at, e) =>
      Diagnostic(
        Severity.Warning,
        DiagCode.W081,
        at,
        s"unused declared effect ${Effects.show(typed, e)}, removed from its row"
      )
    }
    typed.copy(diags = goals.noted(typed.diags) ++ warnings)

  /** `table` where the `fn` declared as `d` loses the effects `removed` lists at its span.
    * Public functions keep their declared effect row (`spec/effects.md` Rule E3.6.e.3, Rule CM6.7).
    */
  def without(removed: Map[Span, List[EffectBound]])(table: SymbolTable, d: Denotation): SymbolTable =
    (removed.get(d.span), d.info) match
      case (Some(es), Type.ArrowType(l, r, fx)) if d.kind == SymKind.Fn && !table.isPublic(d.id) =>
        table.refine(d.id, Type.ArrowType(l, r, EffectRow(fx.effects.filterNot(es.contains))))
      case _ => table

  /** One round: every body typed from `start`, which holds what the round before learnt. */
  /** Generated releases count as performed effects before W081 can erase a private function's row.
    * Only feed matching declarations into discharge. Ownership reports a missing declaration at
    * its precise cleanup site after typing. Do not change the ordinary unused-effect rule.
    */
  private def cleanupRows(state: TyperState, source: Option[CompilationUnit]): TyperState =
    source match
      case Some(unit) if state.errors == 0 && state.rowChecks.exists(c => c.unused && c.declared.effects.nonEmpty) =>
        val (ownership, _) = fixed.qtt.Ownership.run(unit.copy(typing = Some(state)))
        val performed = ownership.summaries.map((id, summary) => state.symbols(id).span -> summary.cleanupEffects)
        state.copy(rowChecks = state.rowChecks.map { c =>
          val extra = performed.getOrElse(c.span, Nil).filter(e => c.declared.effects.exists(_.sym == e.sym))
          if !c.unused || extra.isEmpty then c else c.copy(performed = extra.map(_ -> c.span) ++ c.performed)
        })
      case _ => state

  private def itemsOf(tree: Tree): List[Tree] = tree match
    case Trees.CompilationUnit(items, _) => items
    case _                               => Nil

  private def typeOnce(
      tree: Tree,
      start: TyperState,
      ofPrelude: Boolean,
      source: Option[CompilationUnit],
      unit: Option[CompilationUnit]
  ): TyperState =
    val items = itemsOf(tree)
    val packages = unit.fold(Map.empty)(_.externalModules)
    val declared = Invariants.declared(start.symbols, packages, items)
    val eq = declaredEq(start.symbols, items, preludeSatisfactions) ++ importedEq(packages, start)
    val stated =
      PropTyper.topLevel(
        start.copy(
          declaredEq = eq,
          invariants = Invariants.of(start.symbols, declared),
          predicates = Invariants.predicates(start.symbols, declared),
          ownAt = OwnSizes.reading(start.symbols, items),
          imported = Imports.laws(start, packages, items),
          ownLaws =
            items.collect { case d: Trees.CapDecl => d }.flatMap(d => start.symbols.scope.get(d.name).map(_ -> d))
        ),
        items
      )
    val laws = unit.toList.flatMap(u => fixed.prover.Props.laws(u.copy(typing = Some(stated), prover = asked(stated))))
    val fnBodies = fnBodyMap(stated, items, stated.symbols.scope.get)
    val bodies = items.collect { case f: Trees.FnDecl => f }.foldLeft(stated.copy(laws = laws, fnBodies = fnBodies))(
      typeFnBody
    )
    val withPrelude = if !ofPrelude then bodies
    else
      inPrelude(bodies) { s =>
        val preludeBodies = fnBodyMap(s, Stdlib.prelude, s.symbols.prelude.get)
        val fns = Stdlib.prelude.collect { case f: Trees.FnDecl if f.body.isDefined => f }
          .foldLeft(s.copy(fnBodies = s.fnBodies ++ preludeBodies))(typeFnBody)
        val laws = preludeLaws.filterNot(preludeDefaults.contains)
        laws.foldLeft(Declarations.check(fns, preludeSatisfactions ++ preludeDefaults))(PropTyper.capProps)
      }
    val (s0, others) = Declarations.restated(withPrelude, items, preludeSatisfactions)
    val s1 = Imports.typed(Declarations.singular(s0, items))
    Visibility.check(
      Hiding.check(
        PropLiterals.check(
          Merges.finish(cleanupRows(
            PropTyper.misplaced(OwnSizes.found(Declarations.check(s1, others), items), items),
            source
          ).finish),
          items
        ),
        items
      ),
      items
    )

  /** The prover as `s` asks it for a range goal, so that a prop at the top level is decided once for all rounds and
    * `props.lock` keeps the result. A result that took more than `budget` is none.
    */
  private def asked(s: TyperState)(ob: Obligation, budget: Long): Result =
    val found = s.goals.decide(ob, Span.NoSpan, "prop")()
    if found.steps <= budget then found else Result.Open(Prover.exhausted, budget)

  /** The types a satisfaction gives a body of `Eq.eq`, written or a program's capability's default, among the program's
    * `items` and the prelude's: not `Substitutive` by derivation (`spec/stdlib.md` §4.7.a).
    */
  private def declaredEq(symbols: SymbolTable, items: List[Tree], prelude: List[Trees.SatisfiesDecl]): Set[Type] =
    val members = MemberTables(symbols)
    def withBody(in: SymbolTable)(d: Trees.SatisfiesDecl) = d.capRef match
      case r: Trees.CapRef =>
        in.scope.get(r.name).exists(MemberTables.orderedBodies(symbols, members, _, d).exists(_._1.name == "eq"))
      case _ => false
    val inPrelude = symbols.copy(scope = symbols.prelude)
    val own = items.collect { case d: Trees.SatisfiesDecl if withBody(symbols)(d) => Merges.named(symbols, d.typeName) }
    (own ++ prelude.filter(withBody(inPrelude)).map(d => Merges.named(inPrelude, d.typeName))).toSet

  /** The types whose package exports a body of `Eq.eq`. */
  private def importedEq(modules: Map[String, List[Tree]], s: TyperState): Set[Type] =
    val eq = s.symbols.preludeMember("Eq", "eq").map(_.id)
    Imports.satisfactions(s.symbols, modules)
      .filter(_.members(s.members).exists((m, _) => eq.contains(s.members.identity(m.id)))).map(_.self).toSet

  /** The prelude's capabilities with props: the laws of `Eq` and the order (`spec/stdlib.md` §4.7, §4.8), typed in every
    * unit, since the prover offers them as premises (`spec/properties.md` Rule P7.2).
    */
  lazy val preludeLaws: List[Trees.CapDecl] =
    Stdlib.prelude.collect { case d: Trees.CapDecl if fixed.prover.Props.declaredIn(d.body).nonEmpty => d }

  /** The prelude's props at the top level, as laws: what follows of products from the laws of `Integral`
    * (`spec/stdlib.md` Rule S4.9.k.1). They are proved in the compiler's tests, as the prelude's other laws are.
    */
  lazy val preludeLemmas: List[fixed.prover.Law] = fixed.prover.Laws.declared(integralUnit).map(_._2)

  /** The laws of `Integral` themselves (Rule S4.9.k). */
  lazy val integralLaws: List[fixed.prover.Law] = integral.flatMap(fixed.prover.Laws.ofCap(integralUnit, _))

  /** Those that speak of a member, by the name of each integer type, whose `==` is identity. */
  lazy val memberLaws: Map[String, List[fixed.prover.Law]] =
    fixed.prover.VarType.values.toList.map(_.spelling).map { name =>
      val laws = integral.flatMap(fixed.prover.Laws.ofCap(integralUnit, _, Some(Type.PrimType(name))))
      name ->
        laws.filter(l => fixed.prover.Laws.calls(l.body).nonEmpty).map(l => l.copy(name = s"Integral.${l.name}[$name]"))
    }.toMap

  private def integral: List[Trees.CapDecl] = preludeLaws.filter(_.name == "Integral")

  /** The prelude's props at the top level and those of `Integral`, typed: no goal of them asks the prover. */
  private lazy val integralUnit: CompilationUnit =
    val empty = TyperState(Namer.bare)
    val typed = inPrelude(empty)(s => PropTyper.topLevel(integral.foldLeft(s)(PropTyper.capProps), Stdlib.prelude))
    val tree = Trees.CompilationUnit(Stdlib.prelude, Span.NoSpan)
    val unit = CompilationUnit(fixed.util.SourceFile.fromString("prelude.fixed", ""))
    unit.copy(tree = Some(tree), typing = Some(typed))

  /** The prelude's capabilities with a default body, whose bodies and props are typed as a program capability's are
    * (`Numeric`'s `checked…`, `spec/stdlib.md` §4.9; `DenseIndexed`'s `at`, Rule S4.16.b).
    */
  lazy val preludeDefaults: List[Trees.CapDecl] =
    Stdlib.prelude.collect {
      case d: Trees.CapDecl if d.body.exists {
            case f: Trees.FnLike => f.body.isDefined
            case _               => false
          } => d
    }

  /** The prelude's `satisfies` declarations; the backend lowers their bodies too. */
  lazy val preludeSatisfactions: List[Trees.SatisfiesDecl] =
    Stdlib.prelude.collect { case d: Trees.SatisfiesDecl => d }

  /** `f` on the prelude's code, which resolves names in the prelude's scope, finds members only in
    * the prelude's capabilities and resolves constructors only to the prelude's data types (Rule 8.6).
    */
  private def inPrelude(s: TyperState)(f: TyperState => TyperState): TyperState =
    val done = f(s.copy(symbols = s.symbols.copy(scope = s.symbols.prelude), inPrelude = true))
    done.copy(symbols = done.symbols.copy(scope = s.symbols.scope), inPrelude = false)

  private def typeFnBody(s: TyperState, fn: Trees.FnDecl): TyperState =
    s.symbols.scope.get(fn.name).filter(s.symbols(_).kind == SymKind.Fn) match
      case Some(id) => Typer.typedFnBody(s, id, fn)(using Context(Map.empty, s.symbols.scope, id))
      case None     => s
