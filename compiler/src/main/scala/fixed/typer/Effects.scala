package fixed.typer

import fixed.ast.Trees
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
    * through to the enclosing body, which must declare or handle it.
    */
  def meet(s: TyperState, span: Span, expected: Type, actual: Type): TyperState =
    actual match
      case Type.ArrowType(_, _, fx) if fx.effects.nonEmpty =>
        s.unifier.resolve(expected) match
          case Type.ArrowType(_, _, bound) if bound.effects.nonEmpty =>
            absorb(
              s,
              fx,
              bound
            ).checkRow(RowCheck(fx.effects.map(_ -> span), bound, "the expected function type", span, false, false))
          case _ => perform(s, fx, span)
      case _ => s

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
          case other                 => List(EffectBound(e.sym, List(other)))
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
    def vars(t: Type): Set[Int] = s.unifier.resolve(t) match
      case Type.ArrowType(l, r, fx) =>
        vars(l) ++ vars(r) ++ fx.effects.filter(isRowVar(s, _)).flatMap(e => e.args.map(s.unifier.resolve)).collect {
          case Type.TypeVar(id) => id
        }
      case other => other.children.toSet.flatMap(vars)
    params.toSet.flatMap {
      case Type.ArrowType(l, r, _) => vars(l) ++ vars(r)
      case other                   => vars(other)
    }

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
      c.performed.flatMap((e, span) => expand(s, List(e)).filter(e1 => openTail(s, List(e1)).isEmpty).map(_ -> span))
    val checked = performed.reverse.foldLeft(s) { case (si, (e, span)) =>
      declared.iterator.flatMap(d => if d.sym == e.sym then unifyArgs(si, d, e) else None).nextOption().getOrElse {
        si.error(DiagCode.E080, span, s"effect ${show(si, e)} is not declared by ${c.owner}")
      }
    }
    val unused = if c.unused then declared.filterNot(d => performed.exists(_._1.sym == d.sym)) else Nil
    val warned = unused.foldLeft(checked) { (si, d) =>
      val recorded = if isRowVar(si, d) || c.runtime then si else si.copy(unused = (c.span, d) :: si.unused)
      recorded.warn(DiagCode.W081, c.span, s"unused declared effect ${show(si, d)}")
    }
    val foreign = if c.runtime then declared.filterNot(d => mainMayLeave(s, d.sym)) else Nil
    foreign.foldLeft(warned) { (si, d) =>
      si.error(DiagCode.T016, c.span, s"main performs ${show(si, d)}, which the runtime does not handle")
    }

  private def unifyArgs(s: TyperState, d: EffectBound, e: EffectBound): Option[TyperState] =
    s.tryUnify(Type.TupleType(d.args), Type.TupleType(e.args))

  /** The effects `main` may leave unhandled: those `std.io` declares, for which the runtime installs
    * handlers (Rule E5.4), the prelude's arithmetic effects, whose handler ends the program (Rule
    * E3.6.j), and the prelude's `Diverge`, which has no operation (Rule 7.4.h).
    */
  private def mainMayLeave(s: TyperState, effect: SymbolId): Boolean =
    s.symbols.stdIo(s.symbols(effect).name).contains(effect) ||
      List("Diverge", "Overflow", "DivideByZero").exists(s.symbols.prelude.get(_).contains(effect))

  def show(s: TyperState, e: EffectBound): String = s.symbols.render(s.unifier.zonk(asType(s, e)))

  /** An entry as a type: an effect reference, or a row variable's own variable. */
  private def asType(s: TyperState, e: EffectBound): Type =
    if isRowVar(s, e) then e.args.head else Type.TypeRef(e.sym, e.args)

  /** A second clause of one operation of one effect is unreachable: `warning[W092]`, the first one
    * wins (`spec/effects.md` §5.3). ponytail: the key is the effect, not its instance, since clauses
    * cannot pick an instance yet (Rule E6.1.a, not built); add the instance with that rule.
    */
  def unreachableClauses(
      s: TyperState,
      clauses: List[(Trees.OperationClause, Option[(SymbolId, String)])]
  ): TyperState =
    clauses.foldLeft((s, Set.empty[(SymbolId, String)])) {
      case ((si, seen), (c, Some(key))) if seen(key) =>
        val warned =
          si.warn(DiagCode.W092, c.span, s"unreachable handler clause: an earlier clause handles ${c.effect}.${c.op}")
        (warned, seen)
      case ((si, seen), (_, key)) => (si, seen ++ key)
    }._1

  /** Rule E5.3: a handler names an effect only by covering every one of its operations (`E093`), with the clause heads
    * of the missing operations, their parameters named as declared, to paste (Rule M6.4.c).
    */
  def coverage(s: TyperState, clauses: List[(SymbolId, String)], span: Span): TyperState =
    val missing = clauses.map(_._1).distinct.flatMap { effect =>
      s.symbols.membersOf(effect).filter(op => op.kind == SymKind.Operation && !clauses.contains(effect -> op.name))
        .map { op =>
          val params = s.symbols.membersOf(op.id).filter(_.kind == SymKind.ValueParam).map(_.name).mkString(", ")
          (s"${s.symbols(effect).name}.${op.name}", s"${s.symbols(effect).name}.${op.name}($params) => unreachable")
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
