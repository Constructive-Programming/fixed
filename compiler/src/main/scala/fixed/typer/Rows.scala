package fixed.typer

import cats.Traverse
import fixed.ast.Trees
import fixed.core.*
import fixed.diagnostics.DiagCode
import fixed.source.Span

/** The row of a function type inside another type at `at`, and what it got beside to fit a wider one. */
final case class Widened(row: EffectRow, more: EffectBound, at: Span)

/** The rows of function types (`spec/effects.md` §8): the unnamed row variable of a signature, and the fresh variables
  * by which a function with fewer effects fits where more are allowed.
  */
private[typer] object Rows:

  /** The types written on a clause's parameters (`HandlerParam`), translated in the clause's scope. */
  def written(s: TyperState, c: Trees.OperationClause)(using
      ctx: Context
  ): (TyperState, List[Option[Type]]) =
    if c.paramTypes.isEmpty then (s, c.params.map(_ => None))
    else
      Traverse[List].mapAccumulate(s, c.paramTypes) {
        case (si, None)    => (si, None)
        case (si, Some(t)) =>
          val (table, ty, diags) = Namer.translate(si.symbols, ctx.frames, ctx.owner, t)
          val (sj, rowed) = inferred(si.copy(symbols = table).report(diags), ty)
          (sj, Some(rowed))
      }

  /** The prelude's name of the row variable that stands in rows made while typing. No program can write it. */
  val key: String = "with"

  /** Parameter `i` of data type `data` where it is a row: a function in the data takes its effects from it. */
  def parameter(symbols: SymbolTable, data: SymbolId, i: Int): Option[SymbolId] =
    def row(d: SymbolId, j: Int, seen: Set[(SymbolId, Int)]): Boolean =
      symbols.parametersOf(d).lift(j).exists(p =>
        def in(t: Type): Boolean = t match
          case Type.ArrowType(l, r, fx) => fx.effects.exists(_.sym == p) || in(l) || in(r)
          case Type.TypeRef(of, as)     =>
            as.zipWithIndex.exists((a, k) =>
              if a == Type.TypeRef(p, Nil) then !seen((of, k)) && row(of, k, seen + (of -> k)) else in(a)
            )
          case other => other.children.exists(in)
        symbols.variantsOf(d).exists(v => symbols.fieldsOf(v.id).exists(f => in(f.info)))
      )
    symbols.parametersOf(data).lift(i).filter(_ => symbols(data).kind == SymKind.Data && row(data, i, Set(data -> i)))

  /** Whether `t` has a function type without a `with` clause in it. A generic one has `Cleanup` entries of its own. */
  private def plain(t: Type): Boolean =
    t.writtenFunction match
      case Type.ArrowType(l, r, fx) => fx.effects.isEmpty || plain(l) || plain(r)
      case other                    => other.children.exists(plain)

  /** `t` with `row` in each function type that has no `with` clause, and in each one that takes such a function. */
  private def including(t: Type, row: EffectBound): Type = t match
    case Type.ArrowType(l, r, fx)                       => widened(l, r, fx, fx, row)
    case Type.Generic(ps, bs, Type.ArrowType(l, r, fx)) =>
      Type.Generic(ps, bs, widened(l, r, fx, EffectRow(t.writtenFunction.row), row))
    case other => other.mapChildren(including(_, row))

  private def widened(l: Type, r: Type, fx: EffectRow, written: EffectRow, row: EffectBound): Type =
    val taken = including(l, row)
    val wide = if written.effects.isEmpty || taken != l then EffectRow(fx.effects :+ row) else fx
    Type.ArrowType(taken, including(r, row), wide)

  /** Rule E8.5: the types of the parameters `params` and the result `result` of `owner` with its unnamed row variable
    * in each function type that a parameter has without a `with` clause, or a function that is the result takes; and
    * the entry that the row of `owner` gets. `None` if there is no such type.
    */
  def unnamed(table: SymbolTable, owner: SymbolId, params: List[Type], result: Type, at: Span)
      : Option[(SymbolTable, List[Type], EffectBound)] =
    val taken = result match
      case Type.ArrowType(l, _, _) => List(l)
      case _                       => Nil
    Option.when((params ++ taken).exists(plain)) {
      val (rows, id) = table.enterRow(owner, at)
      val entry = EffectBound(id, List(Type.TypeRef(id, Nil)))
      val made = result match
        case Type.ArrowType(l, r, fx) if plain(l) =>
          Type.ArrowType(including(l, entry), r, EffectRow(fx.effects :+ entry))
        case other => other
      (rows, params.map(including(_, entry)) :+ made, entry)
    }

  /** Whether `t` has a function type in it. */
  def within(s: TyperState, t: Type): Boolean = s.unifier.any(t) { case _: TypeF.ArrowTypeF[?] => true }

  /** A row that is a fresh variable. */
  def fresh(s: TyperState): (TyperState, EffectBound) =
    val (s1, v) = s.fresh
    (s1, EffectBound(s.symbols.prelude(key), List(v)))

  /** `t`, written where no caller gives its row (a `let`, a lambda's parameter), with a fresh row in each function type
    * that has no `with` clause: the program's use decides it.
    */
  def inferred(s: TyperState, t: Type): (TyperState, Type) =
    if !plain(t) then (s, t)
    else
      val (s1, row) = fresh(s)
      (s1, including(t, row))

  /** `t`, the type of a value at `at`, as the type it has where more effects are allowed: a fresh variable is added to
    * the row of each function it gives. With `offered` false `t` is what is expected, whose functions that are taken are
    * widened: a function that takes a function with more effects takes one with fewer.
    */
  def open(s: TyperState, t: Type, offered: Boolean, at: Span): (TyperState, Type) =
    if !within(s, t) then (s, t)
    else
      s.unifier.resolve(t) match
        case Type.ArrowType(l, r, fx) =>
          val (s1, takes) = part(s, l, !offered, at)
          val (s2, gives) = part(s1, r, offered, at)
          if !offered then (s2, Type.ArrowType(takes, gives, fx))
          else
            val (s3, row) = fresh(s2)
            (s3, Type.ArrowType(takes, gives, EffectRow(fx.effects :+ row)))
        case other => part(s, other, offered, at)

  /** [[open]] of a type inside another one. What its row gets is noted, for [[mixed]]. */
  private def part(s: TyperState, t: Type, offered: Boolean, at: Span): (TyperState, Type) =
    s.unifier.resolve(t) match
      case f: Type.ArrowType =>
        open(s, f, offered, at) match
          case (s1, wide @ Type.ArrowType(_, _, fx)) if offered =>
            (s1.copy(widened = Widened(f.fx, fx.effects.last, at) :: s1.widened), wide)
          case other => other
      case Type.TupleType(items) =>
        val (s1, opened) = Traverse[List].mapAccumulate(s, items)(part(_, _, offered, at))
        (s1, Type.TupleType(opened))
      case Type.TypeRef(data, args) =>
        val (s1, opened) = Traverse[List].mapAccumulate(s, args.zip(Variance.of(s.symbols, data))) {
          case (si, (a, Variance.Out)) => part(si, a, offered, at)
          case (si, (a, Variance.In))  => part(si, a, !offered, at)
          case (si, (a, _))            => (si, a)
        }
        (s1, Type.TypeRef(data, opened ++ args.drop(opened.size)))
      case other => (s, other)

  /** Rule E8.7: a function inside another type whose row is a row variable of the enclosing function, where an effect
    * that resumes is named too (`T002`). The variable may stand for the same effect with another handler, and a function
    * that is not at hand cannot be told which one is its own.
    */
  def mixed(s: TyperState): TyperState =
    s.widened.reverse.foldLeft(s) { (si, w) =>
      def known(es: List[EffectBound]) = Effects.performed(s, es.map(_ -> w.at)).map(_._1)
      val more = known(List(w.more)).filter(e => resumes(s, e.sym))
      if more.isEmpty || !known(w.row.effects).exists(e => s.symbols(e.sym).kind == SymKind.TypeParam) then si
      else
        val shown = Typer.show(s, Type.TypeRef(more.head.sym, more.head.args))
        si.error(
          DiagCode.T002,
          w.at,
          s"a function in this type performs what a row variable stands for, which may be another `$shown` than the one expected here",
          Some(s"pass each function by itself, or name `$shown` in its row")
        )
    }

  private def resumes(s: TyperState, effect: SymbolId): Boolean =
    val operations = s.symbols.membersOf(effect).filter(_.kind == SymKind.Operation)
    s.symbols(effect).kind == SymKind.Effect && operations.exists(o => !Members.abortive(s.symbols, effect, o.name))

  /** What to say where effect `e` is not declared: of `Diverge`, which knots of the program perform it (Rule 7.4.n). */
  def undeclared(s: TyperState, e: EffectBound): Option[String] =
    if Effects.diverge(s).effects.contains(e) then
      val knots = s.knots.toList.sortBy(_.toInt).map(s.symbols(_)).map(k =>
        s"`${s.symbols(k.owner).name.stripPrefix("$")}.${k.name}`"
      )
      Option.when(knots.nonEmpty)(
        s"what uses ${knots.mkString(" or ")} performs `Diverge`: a function can be given itself there"
      )
    else hint(s, e.args)

  /** What to write where one of the types `ts` that do not agree has the unnamed row variable. */
  def hint(s: TyperState, ts: List[Type]): Option[String] =
    Option.when(ts.exists(s.unifier.zonk(_).any {
      case TypeF.TypeRefF(id, _) if s.symbols.isUnnamedRow(id) => true
    }))(
      "a function type without `with` in a parameter may perform any effect of the function it is given: write its row"
    )

  /** `t` without the row of its own, for a comparison that reads that row apart ([[Effects.meet]]). */
  def rowless(t: Type): Type = t match
    case Type.ArrowType(l, r, _)  => Type.ArrowType(l, r, EffectRow.empty)
    case Type.Generic(ps, bs, fn) => Type.Generic(ps, bs, rowless(fn))
    case other                    => other

  /** Rule E8.5: `table`, with the unnamed row variables of the enclosing functions in the row of the nested function
    * `id`, those of the values its body `names`. No program can write them there.
    */
  def enclosing(s: TyperState, table: SymbolTable, id: SymbolId, names: List[SymbolId]): SymbolTable =
    val rows: List[EffectBound] = names.distinct.flatMap(n =>
      s.unifier.zonk(table(n).info).folded[List[SymbolId]] {
        case TypeF.TypeRefF(v, Nil) if table.isUnnamedRow(v) => List(v)
      }
    ).distinct.map(v => EffectBound(v, List(Type.TypeRef(v, Nil))))
    table(id).info match
      case Type.ArrowType(l, r, fx) if rows.nonEmpty =>
        table.refine(id, Type.ArrowType(l, r, EffectRow((fx.effects ++ rows).distinct)))
      case _ => table

/** How a data type's fields use its type parameters: whether `D of A` is a `D of B` where an `A` is a `B`. */
private[typer] enum Variance:
  case Out, In, Neither

private[typer] object Variance:

  /** The variance of each type parameter of `data`. One that no field uses is `Out`. */
  def of(symbols: SymbolTable, data: SymbolId): List[Variance] = in(symbols, data, Set.empty)

  private def in(symbols: SymbolTable, data: SymbolId, open: Set[SymbolId]): List[Variance] =
    val params = symbols.parametersOf(data)
    val fields = if symbols(data).kind != SymKind.Data then Nil
    else symbols.variantsOf(data).toList.flatMap(v => symbols.fieldsOf(v.id).map(_.info))
    val within = open + data

    /** The signs with which `t`, at sign `out`, uses `p`. */
    def signs(t: Type, p: SymbolId, out: Boolean): Set[Boolean] = t match
      case Type.TypeRef(`p`, _)               => Set(out)
      case Type.ArrowType(l, r, fx)           => signs(l, p, !out) ++ signs(r, p, out) ++ fx.args.flatMap(both(_, p))
      case Type.TupleType(items)              => items.toSet.flatMap(signs(_, p, out))
      case Type.TypeRef(d, args) if d == data =>
        if args.zip(params).forall((a, q) => a == Type.TypeRef(q, Nil)) then Set.empty
        else args.flatMap(both(_, p)).toSet
      case Type.TypeRef(d, args) if within(d)               => args.flatMap(both(_, p)).toSet
      case Type.TypeRef(d, args) if args.exists(uses(_, p)) =>
        args.zipAll(in(symbols, d, within), Type.UnitType, Neither).toSet.flatMap {
          case (a, Out) => signs(a, p, out)
          case (a, In)  => signs(a, p, !out)
          case (a, _)   => both(a, p)
        }
      case other => other.children.toSet.flatMap(both(_, p))
    def uses(t: Type, p: SymbolId): Boolean = t.refersTo(p)
    def both(t: Type, p: SymbolId): Set[Boolean] = if uses(t, p) then Set(true, false) else Set.empty
    params.map { p =>
      val used = fields.toSet.flatMap(signs(_, p, true))
      if used.sizeIs > 1 then Neither else if used(false) then In else Out
    }
