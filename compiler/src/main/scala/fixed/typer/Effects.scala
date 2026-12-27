package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{EffectBound, EffectRow, SymKind, SymbolId, Type, render}
import fixed.util.{DiagCode, Span}

/** A body's performed effects against what it may perform, checked when the unit finishes
  * (`docs/plans/phase-3.2-effects.md` §3.1). `owner` names the declaration in messages; `unused`
  * warns about declared effects the body never performs; `runtime` restricts the declared row to
  * the effects the runtime handles (`main`).
  */
final case class RowCheck(
    performed: List[(EffectBound, Span)],
    declared: EffectRow,
    owner: String,
    span: Span,
    unused: Boolean,
    runtime: Boolean
)

/** Effect rows during body typing (`spec/effects.md` §5): what a body performs accumulates in
  * [[TyperState.row]]; bodies, lambdas and `handle` subjects each start from an empty row.
  */
object Effects:

  /** Calling something of row `fx` at `span` performs it. */
  def perform(s: TyperState, fx: EffectRow, span: Span): TyperState =
    if fx.effects.isEmpty then s else s.copy(row = fx.effects.map(_ -> span) ++ s.row)

  /** Run `body` with an empty row; the result, its row, and `s`'s row restored. */
  def isolated[A](s: TyperState)(body: TyperState => (TyperState, A)): (TyperState, A, List[(EffectBound, Span)]) =
    val (s1, a) = body(if s.row.isEmpty then s else s.copy(row = Nil))
    (if s1.row eq s.row then s1 else s1.copy(row = s.row), a, s1.row)

  /** A row as an [[EffectRow]], duplicates dropped. */
  def rowOf(performed: List[(EffectBound, Span)]): EffectRow =
    if performed.isEmpty then EffectRow.empty else EffectRow(performed.map(_._1).distinct)

  /** A value of function type `actual` meets `expected` (Rule E5.5.a, plan §3.2). An expected
    * function type with a `with` clause bounds the value's row; anything else lets the row pass
    * through to the enclosing body, which must declare or handle it. Where it passes through an
    * effect an enclosing `handle` handles, the value captures that handler's evidence (Rule E7.8).
    */
  def meet(s: TyperState, span: Span, met: Type, actual: Type, value: Tree): TyperState =
    actual.writtenFunction match
      case Type.ArrowType(_, _, fx) if fx.effects.nonEmpty =>
        s.unifier.resolve(met).writtenFunction match
          case Type.ArrowType(_, _, bound) if bound.effects.nonEmpty =>
            absorb(
              s,
              fx,
              bound
            ).checkRow(RowCheck(fx.effects.map(_ -> span), bound, "the expected function type", span, false, false))
          case _ => capture(perform(s, fx, span), fx, met, value, span)
      case _ => s

  /** Rule E7.8: each effect of `fx` whose innermost enclosing handler is in scope is evidence the
    * value captures. The type it met, `expected`, is kept for the `E085` hint.
    */
  private def capture(s: TyperState, fx: EffectRow, expected: Type, value: Tree, span: Span): TyperState =
    val effects = expand(s, fx.effects)
    val (handled, ambient) = effects.partition(e => s.handlerScopes.exists(_.effects.contains(e.sym)))
    val events = handled.flatMap { e =>
      s.handlerScopes.collectFirst {
        case HandlerScope(h, effects) if effects.contains(e.sym) => CaptureEvent(value, e, h, expected, span)
      }
    }
    val own = if s.inPrelude then Nil else ambient.map(e => AmbientCapture(value, e, expected, span))
    if events.isEmpty && own.isEmpty then s
    else s.copy(captures = events ++ s.captures, ambientCaptures = own ++ s.ambientCaptures)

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
          case t @ Type.TypeRef(sym, _) if s.symbols(sym).kind == SymKind.Effect => List(entry(s, e.sym, t))

          /** A row variable instantiated to another rigid row variable (`Resource of E` at a function's own `E`) is that variable, in the identity its declaring row gives it (`EffectBound(E, List(E))`). */
          case t @ Type.TypeRef(sym, Nil) if sym != e.sym && s.symbols(sym).kind == SymKind.TypeParam =>
            List(EffectBound(sym, List(t)))
          case other => List(EffectBound(e.sym, List(other)))
    }

  private def entry(s: TyperState, rowVar: SymbolId, t: Type): EffectBound =
    t match
      case Type.TypeRef(sym, args) if s.symbols(sym).kind == SymKind.Effect => EffectBound(sym, args)
      case Type.TypeRef(sym, _)                                             => EffectBound(sym, List(t))
      case other                                                            => EffectBound(rowVar, List(other))

  /** The variables of the row variables in `params` that a callback cannot extend (Rule E8.2 joins
    * only the row of a parameter of function type, not one inside another type): an empty row there
    * is not known to stay empty.
    */
  def unjoined(s: TyperState, params: List[Type]): Set[Int] =
    def vars(t: Type): Set[Int] = s.unifier.resolve(t).function match
      case Type.ArrowType(l, r, fx) =>
        vars(l) ++ vars(r) ++ fx.effects.filter(isRowVar(s, _)).flatMap(e => e.args.map(s.unifier.resolve)).collect {
          case Type.TypeVar(id) => id
        }
      case other => other.children.toSet.flatMap(vars)
    params.toSet.map(_.function).flatMap {
      case Type.ArrowType(l, r, _) => vars(l) ++ vars(r)
      case other                   => vars(other)
    }

  /** A lane of a `par`: `typed` as without the `par`, its row noted to be checked at the end ([[lanes]]). */
  def lane(s: TyperState)(typed: TyperState => (TyperState, Type)): (TyperState, Type) =
    val (s1, t, row) = isolated(s)(typed)
    (if row.isEmpty then s1 else s1.copy(row = row ++ s1.row, lanes = row :: s1.lanes), t)

  /** Rule Q5.13.a.1: the row of each lane of a `par` has only effects whose operations all abort (`E113`). */
  def lanes(s: TyperState): TyperState =
    /** Also of an effect that is not known, which is reported where it is named. */
    def aborts(e: EffectBound) =
      val operations = s.symbols.membersOf(e.sym).filter(_.kind == SymKind.Operation).toList
      !Set(SymKind.Effect, SymKind.TypeParam)(s.symbols(e.sym).kind) ||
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

  /** The unsolved unification variable ending `row`, if it is open. */
  private def openTail(s: TyperState, row: List[EffectBound]): Option[Type.TypeVar] =
    row.collectFirst { case e if isRowVar(s, e) => s.unifier.resolve(e.args.head) }.collect { case v: Type.TypeVar =>
      v
    }

  /** Rule E8.2: a callback's effects that an open expected row does not name extend its row
    * variable, so the receiving function's own `with E` performs them.
    */
  private def absorb(s: TyperState, fx: EffectRow, bound: EffectRow): TyperState =
    val open = expand(s, bound.effects)
    openTail(s, open).fold(s) { tail =>
      val extra = expand(s, fx.effects).filterNot(e => open.exists(_.sym == e.sym) || openTail(s, List(e)).isDefined)
      if extra.isEmpty then s.copy(metRows = s.metRows + tail.id)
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
    val performed =
      c.performed.flatMap((e, span) => known(s, e).map(_ -> span))
    val checked = performed.reverse.foldLeft(s) { case (si, (e, span)) =>
      ambiguous(si, declared, e, span).getOrElse {
        declared.iterator.flatMap(d => if d.sym == e.sym then unifyArgs(si, d, e) else None).nextOption().getOrElse {

          /** A `Cleanup of T` left undeclared is inferred after typing (`fixed.qtt.Ownership`); a `Cleanup of X` of a
            * concrete `X` left unexpanded ([[Resources.cleanupRow]] gave up) is checked like any other effect.
            */
          if Resources.isCleanup(si.symbols, e) && abstractCleanup(si, e) then si
          else si.error(DiagCode.E080, span, s"effect ${show(si, e)} is not declared by ${c.owner}")
        }
      }
    }

    /** A declared `Cleanup of T` is a requirement on callers, not an effect the body performs. */
    val unused =
      if c.unused then
        declared.filterNot(d => Resources.isCleanup(s.symbols, d) || performed.exists(_._1.sym == d.sym))
      else Nil
    val warned = unused.foldLeft(checked) { (si, d) =>
      val recorded = if isRowVar(si, d) || c.runtime then si else si.copy(unused = (c.span, d) :: si.unused)
      recorded.warn(DiagCode.W081, c.span, s"unused declared effect ${show(si, d)}")
    }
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
      List(
        "Diverge",
        "Overflow",
        "DivideByZero",
        "Decode",
        "OutOfBounds"
      ).exists(s.symbols.prelude.get(_).contains(effect))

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
  def instances(s: TyperState, effect: SymbolId, performed: List[(EffectBound, Span)]): List[List[Type]] =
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
