package fixed.typer

import fixed.ast.*
import fixed.core.*
import fixed.diagnostics.DiagCode
import fixed.source.Span

/** What some code performs, the last first, and where. */
type Performed = List[(EffectBound, Span)]

/** A body's performed effects against what it may perform, checked when the unit finishes
  * (`docs/plans/phase-3.2-effects.md` §3.1). `owner` names the declaration in messages; `unused`
  * warns about declared effects the body never performs; `runtime` restricts the declared row to
  * the effects the runtime handles (`main`); `constant`: the body is a constant's, which the compiler runs; `groups`:
  * those its clause names.
  */
final case class RowCheck(
    performed: Performed,
    declared: EffectRow,
    owner: String,
    span: Span,
    unused: Boolean,
    runtime: Boolean,
    constant: Boolean = false,
    groups: List[EffectGroup] = Nil,
    value: Boolean = false
)

/** An alias of several effects that a `with` clause names (`Arithmetic`): it admits each, and need not perform all
  * (`spec/effects.md` Rule E4.5.f).
  */
final case class EffectGroup(name: String, effects: List[SymbolId])

/** Effect rows during body typing (`spec/effects.md` §5): what a body performs accumulates in
  * [[TyperState.row]]; bodies, lambdas and `handle` subjects each start from an empty row.
  */
object Effects:

  /** Calling something of row `fx` at `span` performs it. */
  def perform(s: TyperState, fx: EffectRow, span: Span): TyperState =
    if fx.effects.isEmpty then s else s.copy(row = fx.effects.map(_ -> span) ++ s.row)

  /** The groups that the clause of `fn` names. */
  def groups(s: TyperState, fn: Trees.FnLike): List[EffectGroup] =
    for
      case Trees.EffectBound(name, None, _) <- fn.withClause.toList.flatMap(Written.effectList)
      id <- s.symbols.scope.get(name).toList if s.symbols(id).kind == SymKind.TypeAlias
      effects = Namer.aliased(s.symbols, EffectBound(id, Nil)).map(_.sym) if effects.sizeIs > 1
    yield EffectGroup(name, effects)

  /** What of a clause with these `groups` to report where the body does not perform `unused`: a group only as a whole. */
  def idle(s: TyperState, groups: List[EffectGroup], unused: List[EffectBound]): List[String] =
    val whole = groups.filter(_.effects.forall(e => unused.exists(_.sym == e))).map(_.name)
    whole ++ unused.filterNot(e => groups.exists(_.effects.contains(e.sym))).map(show(s, _))

  /** The row of what may not end. */
  def diverge(s: TyperState): EffectRow = EffectRow(s.symbols.prelude.get("Diverge").map(EffectBound(_, Nil)).toList)

  /** The row of using the fields or the operation `parts`: that of what may not end if one is a knot ([[Positivity]]). */
  def using(s: TyperState, parts: Iterable[SymbolId]): EffectRow =
    if parts.exists(s.knots) then diverge(s) else EffectRow.empty

  /** [[perform]] by a call at `span` that gives each parameter type its argument: what a row variable stands for is
    * performed at the argument, where only one speaks of it.
    */
  def performWith(s: TyperState, fx: EffectRow, passed: List[(Type, Tree)], span: Span): TyperState =
    fx.effects.reverse.foldLeft(s) { (si, e) =>
      val at = passed.filter((p, _) => isRowVar(s, e) && e.args.exists(p.contains)) match
        case List((_, argument)) => argument.span
        case _                   => span
      perform(si, EffectRow(List(e)), at)
    }

  /** Run `body` with an empty row; the result, its row, and `s`'s row restored. */
  def isolated[A](s: TyperState)(body: TyperState => (TyperState, A)): (TyperState, A, Performed) =
    val (s1, a) = body(if s.row.isEmpty then s else s.copy(row = Nil))
    (if s1.row eq s.row then s1 else s1.copy(row = s.row), a, s1.row)

  /** The effects of `performed` whose types are known, each once. */
  def known(s: TyperState, performed: Performed): Performed =
    performed.flatMap((e, at) => expand(s, List(e)).map(x => x.copy(args = x.args.map(s.unifier.zonk)) -> at))
      .filterNot(_._1.args.exists(_.any { case _: TypeF.TypeVarF => true }))
      .distinctBy(_._1)

  /** Whether `t`, a part of a clause, resumes where other handlers may be current than at the clause: in a function,
    * which may be called anywhere, or in what a nested `handle` with a clause that `counts` handles. `moved`: `t` is in
    * such a place.
    */
  def resumesElsewhere(t: Tree, moved: Boolean = false)(counts: Trees.OperationClause => Boolean): Boolean =
    t match
      case _: Trees.Resume if moved => true
      case l: Trees.LambdaExpr      => resumesElsewhere(l.body, moved = true)(counts)
      case f: Trees.FnDecl          => f.body.exists(resumesElsewhere(_, moved = true)(counts))
      case h: Trees.HandleExpr      => resumesElsewhere(h.subject, moved || h.operationClauses.exists(counts))(counts)
      case _                        => Trees.children(t).exists(resumesElsewhere(_, moved)(counts))

  /** A row as an [[EffectRow]], duplicates dropped. */
  def rowOf(performed: Performed): EffectRow =
    if performed.isEmpty then EffectRow.empty else EffectRow(performed.map(_._1).distinct)

  /** Rule E5.5.a: a function value of row `fx` meets a function type of row `bound`, which must allow its effects. */
  def meet(s: TyperState, span: Span, bound: EffectRow, fx: EffectRow): TyperState =
    if fx.effects.isEmpty then s
    else absorb(s, fx, bound).checkRow(allowed(fx, bound, span))

  private def allowed(fx: EffectRow, bound: EffectRow, span: Span): RowCheck =
    RowCheck(fx.effects.map(_ -> span), bound, "the expected function type", span, false, false, value = true)

  /** The rows that unification compared before all of their variables were known, each to allow the other's effects. */
  def pairs(s: TyperState, rows: List[(EffectRow, EffectRow)], span: Span): TyperState =
    rows.foldLeft(s) { case (si, (x, y)) => si.checkRow(allowed(x, y, span)).checkRow(allowed(y, x, span)) }

  /** The row variables that [[absorb]] extends, extended until no value has an effect that its type can still take. */
  @annotation.tailrec
  def settled(s: TyperState): TyperState =
    val next = s.rowChecks.foldLeft(s)((si, c) => absorb(si, EffectRow(c.performed.map(_._1)), c.declared))
    if next.unifier eq s.unifier then s else settled(next)

  /** A row variable (§8.1): an entry whose symbol is a type variable, its argument the variable
    * itself (rigid inside its own signature's body) or the unification variable instantiating it.
    */
  private def isRowVar(s: TyperState, e: EffectBound): Boolean = s.symbols(e.sym).kind == SymKind.TypeParam

  /** `es` with each solved row variable replaced by its solution, recursively. A solution is a
    * tuple of effect references ending in the variable for the rest of the row.
    */
  def expand(s: TyperState, es: List[EffectBound]): List[EffectBound] =
    es.flatMap { e =>
      if !isRowVar(s, e) then List(e)
      else
        s.unifier.resolve(e.args.head) match
          case Type.TupleType(items) => expand(s, items.map(entry(s, e.sym, _)))
          case Type.UnitType         => Nil

          /** A row variable a capability's `of` list or a call instantiates to one effect (`Resource of Console`). */
          case t @ Type.TypeRef(sym, _) if named(s, sym) => List(entry(s, e.sym, t))

          /** A row variable instantiated to another rigid row variable (`Resource of E` at a function's own `E`) is that variable, in the identity its declaring row gives it (`EffectBound(E, List(E))`). */
          case t @ Type.TypeRef(sym, Nil) if sym != e.sym && s.symbols(sym).kind == SymKind.TypeParam =>
            List(EffectBound(sym, List(t)))
          case other => List(EffectBound(e.sym, List(other)))
    }

  /** Whether `sym` is an entry by itself: an effect, or an owner that is read. */
  private def named(s: TyperState, sym: SymbolId): Boolean =
    s.symbols(sym).kind == SymKind.Effect || s.symbols.isRead(sym)

  private def entry(s: TyperState, rowVar: SymbolId, t: Type): EffectBound =
    t match
      case Type.TypeRef(sym, args) if named(s, sym) => EffectBound(sym, args)
      case Type.TypeRef(sym, _)                     => EffectBound(sym, List(t))
      case other                                    => EffectBound(rowVar, List(other))

  /** A lane of a `par`: `typed` as without the `par`, its row noted to be checked at the end ([[lanes]]). `folds`: it is
    * the fold of a stream, of which the backend sees whether it ends.
    */
  def lane(s: TyperState, folds: Boolean)(typed: TyperState => (TyperState, Type)): (TyperState, Type) =
    val (s1, t, row) = isolated(s)(typed)
    val judged = if folds then row.filterNot((e, _) => s.symbols.prelude.get("Diverge").contains(e.sym)) else row
    (if row.isEmpty then s1 else s1.copy(row = row ++ s1.row, lanes = judged :: s1.lanes), t)

  /** Rule Q5.13.a.1: the row of each lane of a `par` has only effects whose operations all abort (`E113`). */
  def lanes(s: TyperState): TyperState =
    /** Also of an effect that is not known, which is reported where it is named, and of a row variable: the functions
      * that reach the lane are judged where they are all known (Rule Q5.13.e.1).
      */
    def aborts(e: EffectBound) =
      val operations = s.symbols.membersOf(e.sym).filter(_.kind == SymKind.Operation).toList
      s.symbols(e.sym).kind != SymKind.Effect || s.symbols.silent(e.sym) ||
      operations.nonEmpty && operations.forall(op => Members.abortive(s.symbols, e.sym, op.name))
    s.lanes.reverse.flatten.foldLeft(s) { case (all, (e, span)) =>
      known(s, e).filterNot(aborts).foldLeft(all)((si, e1) =>
        si.error(
          DiagCode.E113,
          span,
          s"a lane of `par` performs ${show(si, e1)}, and only effects that abort may enter a lane",
          Some("compute it before the `par`, or handle the effect inside the lane")
        )
      )
    }

  /** The effects that `e` stands for, but for a variable of a row that nothing has closed. */
  private def known(s: TyperState, e: EffectBound): List[EffectBound] =
    expand(s, List(e)).flatMap(cleanup(s, _)).filter(e1 => openTail(s, List(e1)).isEmpty)

  /** What `row` is known to perform now: [[expand]]ed, without the variables that are not solved. */
  def performed(s: TyperState, row: Performed): Performed =
    row.flatMap((e, at) => expand(s, List(e)).filter(e1 => openTail(s, List(e1)).isEmpty).map(_ -> at)).distinct

  /** The unsolved unification variable ending `row`, if it is open. */
  private def openTail(s: TyperState, row: List[EffectBound]): Option[Type.TypeVar] =
    row.iterator.filter(isRowVar(s, _)).map(e => s.unifier.resolve(e.args.head)).collectFirst { case v: Type.TypeVar =>
      v
    }

  /** Rule E8.2: a callback's effects that an open expected row does not name extend its row
    * variable, so the receiving function's own `with E` performs them.
    */
  def absorb(s: TyperState, fx: EffectRow, bound: EffectRow): TyperState =
    val open = expand(s, bound.effects)
    openTail(s, open).fold(s) { tail =>
      val named = open.filter(e => openTail(s, List(e)).isEmpty)
      val extra = expand(s, fx.effects).filterNot(e => named.exists(_.sym == e.sym) || openTail(s, List(e)).isDefined)
      if extra.isEmpty then s
      else
        val (s1, rest) = s.fresh
        val items = extra.map(asType(s, _)) :+ rest
        s1.tryUnify(tail, Type.TupleType(items)).getOrElse(s1)
    }

  /** Rule E5.2: every performed effect is declared (`E080`); a declared one never performed is a
    * warning (`W081`, Rule E3.6.e.3); `main` declares only runtime effects (`T016`, Rule E5.4).
    */
  def discharge(s: TyperState, c: RowCheck): TyperState =
    val declared = expand(s, c.declared.effects)
    val allowed = (declared ++ declared.flatMap(cleanup(s, _))).distinct
    val performed =
      c.performed.flatMap((e, span) => known(s, e).map(_ -> span))
    val checked = performed.reverse.foldLeft(s) { case (si, (e, span)) =>
      ambiguous(si, declared, e, span).getOrElse {
        allowed.iterator.flatMap(d => if d.sym == e.sym then unifyArgs(si, d, e) else None).nextOption().getOrElse {

          /** A `Cleanup of T` left undeclared is inferred after typing (`fixed.qtt.Ownership`); a `Cleanup of X` of a
            * concrete `X` left unexpanded ([[Resources.cleanupRow]] gave up) is checked like any other effect.
            */
          if Resources.isCleanup(si.symbols, e) && abstractCleanup(si, e) then si
          else if si.symbols.isRead(e.sym) then
            if c.value then OwnerReads.refused(si, e.sym, span) else si
          else if c.constant && evaluated(si, e.sym) then
            if si.symbols.silent(e.sym) then si else si.copy(effectful = si.effectful + c.owner)
          else
            OwnerReads.escaped(si, Type.UnitType :: e.args, span).getOrElse(si.error(
              DiagCode.E080,
              span,
              s"effect ${show(si, e)} is not declared by ${c.owner}",
              Rows.undeclared(si, e)
            ))
        }
      }
    }

    /** A declared `Cleanup of T` is a requirement on callers, not an effect the body performs. */
    val unused =
      if c.unused then
        declared.filterNot(d =>
          Resources.isCleanup(s.symbols, d) || s.symbols.isUnnamedRow(d.sym) || performed.exists(_._1.sym == d.sym)
        )
      else Nil
    val recorded = unused.foldLeft(checked)((si, d) =>
      if isRowVar(si, d) || c.runtime then si else si.copy(unused = (c.span, d) :: si.unused)
    )
    val warned = idle(recorded, c.groups, unused)
      .foldLeft(recorded)((si, name) => si.warn(DiagCode.W081, c.span, s"unused declared effect $name"))
    val foreign = if c.runtime then declared.filterNot(d => mainMayLeave(s, d.sym)) else Nil
    foreign.foldLeft(warned) { (si, d) =>
      si.error(DiagCode.T016, c.span, s"main performs ${show(si, d)}, which the runtime does not handle")
    }

  /** Rule E6.1.b.3: a performed effect that fits several distinct instances of the declared row names none of them
    * (`E096`), as an integer literal alone between two integer instances.
    */
  private def ambiguous(s: TyperState, declared: List[EffectBound], e: EffectBound, span: Span): Option[TyperState] =
    val fits = declared.filter(d => d.sym == e.sym && unifyArgs(s, d, e).isDefined).distinct
    val distinct = fits.combinations(2).exists {
      case List(a, b) => unifyArgs(s, a, b).isEmpty
      case _          => false
    }
    Option.when(distinct) {
      val shown = fits.map(show(s, _))
      s.error(
        DiagCode.E096,
        span,
        s"${s.symbols(e.sym).name} matches ${shown.init.mkString(", ")} and ${shown.last}",
        Some("write the type of an argument (`e is T`, `spec/type_system.md` Rule 5.11)")
      )
    }

  /** A performed `Cleanup of X` as the effects cleaning up an `X` performs ([[Resources.cleanupRow]]): `Cleanup of T`
    * for a type parameter `T` stays; an `X` not known yet stays as written.
    */
  private def cleanup(s: TyperState, e: EffectBound): List[EffectBound] =
    if !Resources.isCleanup(s.symbols, e) then List(e)
    else
      e.args.map(s.unifier.resolve) match
        case List(_: Type.TypeVar) => List(e)
        case List(t)               => Resources.cleanupRow(s.symbols, t, s.unifier.resolve)
        case _                     => List(e)

  /** Whether `Cleanup of X` is about a type not known here: a type parameter or an unsolved variable. */
  private def abstractCleanup(s: TyperState, e: EffectBound): Boolean =
    e.args.map(s.unifier.resolve) match
      case List(_: Type.TypeVar)                                                => true
      case List(Type.TypeRef(p, Nil)) if s.symbols(p).kind == SymKind.TypeParam => true
      case _                                                                    => false

  private def unifyArgs(s: TyperState, d: EffectBound, e: EffectBound): Option[TyperState] =
    s.tryUnify(Type.TupleType(d.args), Type.TupleType(e.args))

  /** The effects `main` may leave unhandled: those `std.io` declares, for which the runtime installs
    * handlers (Rule E5.4), the prelude's arithmetic effects, whose handler ends the program (Rule
    * E3.6.j) and `OutOfBounds` (Rule S4.16.b), and the prelude's `Diverge`, which has no operation (Rule 7.4.h).
    */
  private def mainMayLeave(s: TyperState, effect: SymbolId): Boolean =
    s.symbols.stdIo(s.symbols(effect).name).contains(effect) ||
      evaluated(s, effect) || s.symbols.prelude.get("Decode").contains(effect)

  /** The effects a constant may perform: the compiler sees whether one happens (`spec/type_system.md` Rule 5.13). */
  private def evaluated(s: TyperState, effect: SymbolId): Boolean =
    ("Diverge" :: "OutOfBounds" :: EffectTables.arithmetic).exists(s.symbols.prelude.get(_).contains(effect))

  def show(s: TyperState, e: EffectBound): String = s.symbols.render(s.unifier.zonk(asType(s, e)))

  /** An entry as a type: an effect reference, or a row variable's own variable. */
  private def asType(s: TyperState, e: EffectBound): Type =
    if isRowVar(s, e) then e.args.head else Type.TypeRef(e.sym, e.args)

  /** What a handler clause handles: an operation of `effect`, at the instance `instance` when the clause picked one of
    * several (Rule E6.1.a), else at every instance of the effect the subject performs. `failed`: the clause fits several
    * instances or none, which is reported; it then handles every instance, and is no duplicate (`W092`).
    */
  final case class Handled(effect: SymbolId, instance: Option[List[Type]], op: String, failed: Boolean = false):
    def key: (SymbolId, Option[List[Type]]) = (effect, instance)

  /** The instances of `effect` among `performed`, solved, when two of them do not unify (Rule E4.2: the subject performs
    * distinct effects); else none, and a clause handles every instance as one.
    */
  def instances(s: TyperState, effect: SymbolId, performed: Performed): List[List[Type]] =
    val all = performed.collect { case (e, _) if e.sym == effect => e.args.map(s.unifier.zonk) }.distinct
    val distinct = all.combinations(2).exists {
      case List(a, b) => s.tryUnify(Type.TupleType(a), Type.TupleType(b)).isEmpty
      case _          => false
    }
    if distinct then all else Nil

  /** Whether a clause that handles `h` takes the performed effect `e` out of the subject's row. */
  def handles(s: TyperState, h: Handled, e: EffectBound): Boolean =
    h.effect == e.sym && h.instance.forall(_ == e.args.map(s.unifier.zonk))

  /** A second clause of one operation of one effect instance is unreachable: `warning[W092]`, the
    * first one wins (`spec/effects.md` §5.3). Clauses that pick different instances (Rule E6.1.a)
    * are not duplicates.
    */
  def unreachableClauses(
      s: TyperState,
      clauses: List[(Trees.OperationClause, Option[Handled])]
  ): TyperState =
    clauses.foldLeft((s, Set.empty[Handled])) {
      case ((si, seen), (_, Some(key))) if key.failed => (si, seen)
      case ((si, seen), (c, Some(key))) if seen(key)  =>
        val warned =
          si.warn(DiagCode.W092, c.span, s"unreachable handler clause: an earlier clause handles ${c.effect}.${c.op}")
        (warned, seen)
      case ((si, seen), (_, key)) => (si, seen ++ key)
    }._1

  /** Rule E5.3: a handler names an effect only by covering every one of its operations (`E093`), with the clause heads
    * of the missing operations, their parameters named as declared, to paste (Rule M6.4.c).
    */
  def coverage(s: TyperState, clauses: List[Handled], span: Span): TyperState =
    val missing = clauses.map(_.key).distinct.flatMap { case key @ (effect, instance) =>
      s.symbols.membersOf(effect).filter(op =>
        op.kind == SymKind.Operation && !clauses.exists(h => h.key == key && h.op == op.name)
      )
        .map { op =>
          val params = s.symbols.membersOf(op.id).filter(_.kind == SymKind.ValueParam).map(_.name).mkString(", ")
          val of = instance.fold("")(i => s" (instance ${show(s, EffectBound(effect, i))})")
          (s"${s.symbols(effect).name}.${op.name}$of", s"${s.symbols(effect).name}.${op.name}($params) => ...")
        }
    }
    if missing.isEmpty then s
    else
      val names = missing.map(_._1).mkString(", ")
      s.error(
        DiagCode.E093,
        span,
        s"handler does not cover operations $names",
        Some(missing.map(_._2).mkString("\n"))
      )
