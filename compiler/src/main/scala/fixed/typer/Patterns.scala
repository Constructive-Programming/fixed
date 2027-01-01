package fixed.typer

import fixed.ast.*
import fixed.core.{SymKind, SymbolId, Type, TypeF, render}
import fixed.diagnostics.*
import fixed.source.Span

/** Pattern binding and `match` typing (`spec/pattern_matching.md` §3–§6), with the exhaustiveness check of §6.1;
  * the refinement-aided check of Rule M6.2 is not built.
  */
object Patterns:

  /** Bind `pat` against the scrutinee type `t`: the state and the context extended by its binders. */
  def bind(s: TyperState, pat: Tree, t: Type)(using ctx: Context): (TyperState, Context) =
    pat match
      case Trees.WildcardPat(_)        => (s.record(pat, t), ctx)
      case Trees.BinderPat(name, span) =>
        val (table, id) = s.symbols.enter(name, ctx.owner, SymKind.Local, t, span)
        (s.reservedName(name, span).copy(symbols = table).record(pat, t), ctx.bind(name, id))
      case Trees.LiteralPat(_, span) if Members.satisfyingData(s, s.unifier.resolve(t), "FromInteger") =>
        val shown = s.symbols.render(s.unifier.zonk(t))
        (s.error(DiagCode.T002, span, s"a numeric literal pattern on $shown, a data type: match its variants"), ctx)
      case Trees.LiteralPat(value, _)  => (Typer.typedExpr(s, value, Proto.ExpectedType(t))._1.record(pat, t), ctx)
      case Trees.TuplePat(elems, span) =>
        val (s1, vars) = s.freshVars(elems.size)
        val tuple = if vars.isEmpty then Type.UnitType else Type.TupleType(vars)
        val s2 = Namer.tupleArity(elems.size) match
          case Some(m) => s1.error(DiagCode.T031, span, m)
          case None    => Typer.unify(s1, span, tuple, t).record(pat, tuple)
        bindAll(s2, elems.zip(vars))
      case p: Trees.DataVariantPat                                     => variant(s, p, t)
      case Trees.StructDestructurePat(typeName, fields, hasRest, span) =>
        ctx.lookup(typeName).filter(s.symbols(_).kind == SymKind.Data) match
          case None       => (s.error(DiagCode.T001, span, s"not found: data $typeName"), ctx)
          case Some(data) =>
            val (s1, args) = Members.freshArgs(s, data)
            val s2 = Typer.unify(s1, span, t, Type.TypeRef(data, args))
            s2.symbols.variantsOf(data).toList match
              case v :: Nil if v.name == typeName =>
                val known = s2.symbols.fieldsOf(v.id).toList
                val (s3, types) = Members.fieldTypes(s2, data, args, v.id)
                val byName = known.map(_.name).zip(types).toMap
                val missing = known.map(_.name).filterNot(n => fields.exists(_._1 == n))
                val s4 =
                  if hasRest || missing.isEmpty then s3
                  else
                    s3.error(
                      DiagCode.T006,
                      span,
                      missing.mkString("missing field(s) ", ", ", "; name them or end with `..`")
                    )

                /** Rule M3.6.c: a field named again (`One { a: x, a: _ }`) is `E099` once, at its second pattern. */
                val again = fields.zipWithIndex.collect {
                  case ((n, p), i) if byName.contains(n) && fields.take(i).count(_._1 == n) == 1 => n -> p
                }
                val s5 = again.foldLeft(s4) { case (si, (n, p)) =>
                  si.error(DiagCode.E099, p.span, s"field $n is named twice in a pattern of $typeName")
                }
                val ids = known.map(f => f.name -> f.id).toMap
                val s6 = reading(s5, fields.flatMap((n, p) => ids.get(n).map(p -> _)))
                fields.foldLeft((s6.record(pat, t), ctx)) { case ((si, ci), (name, p)) =>
                  byName.get(name) match
                    case Some(ft) => bind(si, p, ft)(using ci)
                    case None     => (si.error(DiagCode.T001, p.span, s"not found: field $name of $typeName"), ci)
                }
              case _ =>
                /** Rule M3.6.b; the fields bind to fresh types so their names resolve. */
                val msg =
                  s"not found: $typeName.$typeName as the one variant of $typeName, which a struct pattern needs"
                val (s3, vars) = s2.error(DiagCode.T001, span, msg).freshVars(fields.size)
                bindAll(s3.record(pat, t), fields.map(_._2).zip(vars))
      case or @ Trees.OrPat(left, right, _) =>
        val (s1, c1) = bind(s, left, t)
        val (s2, c2) = bind(s1, right, t)

        /** The body sees the names of the alternative that binds more, so a name E095 reports is not also T001. */
        (agree(s2, or, c1, c2).record(pat, t), if binders(right).size > binders(left).size then c2 else c1)
      case _: Trees.Error => (s, ctx)
      case other          => (s.unsupported(other.span, "this pattern"), ctx)

  /** The names pattern `p` binds. */
  private[typer] def binders(p: Tree): Set[String] = Trees.subtrees(p).collect { case Trees.BinderPat(n, _) => n }.toSet

  /** Rule M5.5.a: the alternatives of `or` bind the same names (`E095`), each at one type; `left` and `right` are the
    * contexts they bind in.
    */
  private def agree(s: TyperState, or: Trees.OrPat, left: Context, right: Context): TyperState =
    val (l, r) = (binders(or.left), binders(or.right))
    if l != r then
      val missing = (l diff r) ++ (r diff l)
      s.error(
        DiagCode.E095,
        or.span,
        s"or-pattern alternatives bind different names: ${missing.toList.sorted.mkString(", ")}"
      )
    else
      l.toList.flatMap(n => left.lookup(n).zip(right.lookup(n))).foldLeft(s) { case (si, (a, b)) =>
        Typer.unify(si, or.span, si.symbols(a).info, si.symbols(b).info)
      }

  /** The data type `t` is, if it is one. */
  private[typer] def dataOf(s: TyperState, t: Type): Option[SymbolId] = s.unifier.resolve(t) match
    case Type.TypeRef(id, _) if s.symbols(id).kind == SymKind.Data => Some(id)
    case _                                                         => None

  private def bindAll(s: TyperState, pairs: List[(Tree, Type)])(using ctx: Context): (TyperState, Context) =
    pairs.foldLeft((s, ctx)) { case ((si, ci), (p, ty)) => bind(si, p, ty)(using ci) }

  /** The data type variant pattern `p` is read as at a value of type `t`: the one it names, else `t`'s. */
  private[typer] def patternData(s: TyperState, p: Trees.DataVariantPat, t: Type)(using
      ctx: Context
  ): Option[SymbolId] =
    p.qualifier.flatMap(ctx.lookup).filter(s.symbols(_).kind == SymKind.Data).orElse(dataOf(s, t))

  /** `D.V(p1, ...)` / `V(...)` / `D.V`: the variant's fields bind against its instantiated field types. */
  private def variant(s: TyperState, p: Trees.DataVariantPat, t: Type)(using ctx: Context): (TyperState, Context) =
    val data = patternData(s, p, t)
    data.flatMap(d =>
      s.symbols.variantsOf(d).find(_.name == p.variant).map(d -> _)
    ) match
      case None =>
        (s.error(DiagCode.T001, p.span, s"not found: variant ${p.qualifier.fold("")(_ + ".")}${p.variant}"), ctx)
      case Some((d, v)) =>
        val (s1, at) = fresh(s, d)
        val typed = boundOf(s1, t).filter(decides(s1, _, at, p.span)).getOrElse(t)
        val s2 = atBounds(Typer.unify(s1, p.span, typed, at).record(p, t), typed, at, p.span)
        val (s3, fieldTypes) = Members.fieldTypes(s2, d, at.args, v.id)
        val pats = p.fields.getOrElse(Nil)

        /** On an arity mismatch, extra sub-patterns still bind (to fresh types) so their names resolve. */
        val (s4, extra) = s3.freshVars((pats.size - fieldTypes.size).max(0))
        val s5 =
          if p.fields.isDefined && pats.size != fieldTypes.size then
            s4.error(DiagCode.T006, p.span, s"${v.name} has ${fieldTypes.size} field(s), the pattern ${pats.size}")
          else s4
        val s6 = reading(s5, pats.zip(s.symbols.fieldsOf(v.id).map(_.id)))
        bindAll(s6, pats.zip(fieldTypes ++ extra))

  /** What taking the fields `read`, each with the pattern it goes to, out of a value performs; `_` takes nothing. */
  private def reading(s: TyperState, read: List[(Tree, SymbolId)]): TyperState =
    val (pats, ids) = read.filter { case (_: Trees.WildcardPat, _) => false; case _ => true }.unzip
    pats.headOption.fold(s)(p => Effects.perform(s, Effects.using(s, ids), p.span))

  /** Data type `d` at fresh arguments. */
  private def fresh(s: TyperState, d: SymbolId): (TyperState, Type.TypeRef) =
    val (s1, args) = Members.freshArgs(s, d)
    (s1, Type.TypeRef(d, args))

  /** The bounds of `t` where it is a bounded type parameter of a function (`r: is Result of (ParseError, i8)`), which a
    * variant pattern of a type that satisfies them reads as `atBounds` reads a value typed by them: each caller's
    * type is the one the backend compiles the pattern at. A capability's, a data type's or `Self` is not one.
    */
  private def boundOf(s: TyperState, t: Type): Option[Type] =
    Option(s.unifier.resolve(t)).collect { case Type.TypeRef(id, Nil) if ofFn(s, id) => id }
      .map(Members.boundsOf(s, _)).filter(_.nonEmpty).map(Type.IsBound(_))

  /** Whether `bound` fixes the arguments of `data`, a pattern's type. Where it leaves one open (`r: R is Eq` matched with
    * `Maybe.Just(x)`), or `data` does not meet it, the body could fix it to a type no caller passes: the parameter
    * takes no pattern of `data` (`T002`).
    */
  private def decides(s: TyperState, bound: Type, data: Type.TypeRef, at: Span): Boolean =
    !atBounds(s, bound, data, at).unifier.any(data) { case _: TypeF.TypeVarF => true }

  /** Whether `id` is a function's type parameter, not a capability's, a data type's or an effect's (`Self` among
    * them). A function's own are entered before it is, with no owner.
    */
  private def ofFn(s: TyperState, id: SymbolId): Boolean =
    val owner = s.symbols(id).owner
    s.symbols(id).kind == SymKind.TypeParam &&
    !(owner.toInt >= 0 && Set(SymKind.Cap, SymKind.Data, SymKind.Effect)(s.symbols(owner).kind))

  /** A variant pattern of `data` on a value typed only by capability bounds (`is Result of (String, K)`, Rule S4.9.d)
    * takes the bounds' arguments where `data`'s satisfactions give them: `Res.Good(k)` binds `k` to a `K`. Where two
    * of its satisfactions of one bound give `data` different arguments, the fields' types are not known: `T011`.
    */
  private def atBounds(s: TyperState, t: Type, data: Type.TypeRef, at: Span): TyperState =
    s.unifier.resolve(t) match
      case Type.IsBound(bs) =>
        Members.expandAliases(s.symbols, bs).foldLeft(s) {
          case (si, Type.CapRef(c, cargs, _)) =>
            val ways = Satisfaction.fits(si, data, c, cargs).map(_.unifier.zonk(data)).toList.distinct
            if ways.sizeIs < 2 then Satisfaction.holds(si, data, c, cargs).getOrElse(si)
            else
              val shown = ways.map(si.symbols.render).mkString(" or ")
              si.error(
                DiagCode.T011,
                at,
                s"ambiguous satisfaction for ${si.symbols.render(si.unifier.zonk(t))}: the pattern's type may be $shown",
                Some(s"declare `${si.symbols(data.sym).name} satisfies ${si.symbols(c).name}` once")
              )
          case (si, _) => si
        }
      case _ => s

  /** `match scrutinee: cases` — each case binds its pattern, checks its guard, and its body meets
    * the prototype (or the first body's type that is not `!`, which fits any and decides none).
    */
  def typedMatch(s: TyperState, m: Trees.MatchExpr, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val (s1, scrutinee) = Typer.typedExpr(s, m.scrutinee, Proto.Wildcard)
    val sc = Guards.Scrutinee.of(s1, m.scrutinee, scrutinee)
    val start = (s1, Option.empty[Type], false, (List.empty[Trees.BinOp], List.empty[Guards.Earlier], ctx.paths))
    val (s2, result, wrong, _) = m.cases.foldLeft(start) {
      case ((si, first, wrong, (excluded, guarded, paths)), c) =>
        val (sb, bound) = bind(si, c.pattern, scrutinee)
        val si1 = literalFields(Floats.patterns(sb, c.pattern, inSubset = false), c.pattern)
        val ci0 = Guards.paths(si1, sc, c.pattern, bound.copy(paths = paths))
        val earlier = Guards.premises(si1, guarded, c.pattern, scrutinee)
        val (ci, literal) = premises(c.pattern, m.scrutinee, excluded, ci0.copy(facts = earlier ++ ci0.facts))
        val si2 = c.guard.fold(si1)(g => Typer.typedExpr(si1, g, Proto.ExpectedType(Typer.bool))(using ci)._1)
        val expect = pt.orExpect(first)
        val (si3, bodyType) = Typer.typedExpr(si2, c.body, expect)(using c.guard.fold(ci)(ci.knowing))
        val decided = first.orElse(Some(bodyType).filter(si3.unifier.resolve(_) != Type.NeverType))
        val next = literal.toList.map(eq => c.guard.fold(eq)(Trees.BinOp(Trees.BinOperator.And, eq, _, eq.span))) ++
          excluded
        val more = c.guard.map(Guards.Earlier(c.pattern, _, ci.local)).toList
        (si3.record(c, bodyType), decided, wrong || si1.errors > si.errors, (next, guarded ++ more, ci.paths))
    }

    /** Bodies were checked against an expected type already; report each mismatch once. A pattern in
      * error is not checked for coverage.
      */
    val typed = pt.orElse(result.getOrElse(Type.NeverType))
    val checked =
      if wrong then s2
      else
        val ex = exhaustive(mixed(s2, m), m, scrutinee)
        reachable(ex, m, scrutinee)
    (checked, typed)

  /** The premises of a case's body for its range goals (`spec/effects.md` Rule E3.6.d): the
    * scrutinee differs from the literal of every earlier case or its guard was false, equals this case's
    * literal, or equals the name this case binds; read in the scope of the `match` (`outer`). The
    * equality with this case's literal, to exclude from later cases.
    */
  private def premises(pat: Tree, scrutinee: Tree, excluded: List[Trees.BinOp], ci: Context)(
      using outer: Context
  ): (Context, Option[Trees.BinOp]) =
    val at = scrutinee.span
    val known = excluded.map(e => Trees.UnaryOp(Trees.UnaryOperator.Not, e, at) -> outer.local)
    val withKnown = ci.copy(facts = known ++ ci.facts)
    pat match
      case Trees.LiteralPat(lit, _) =>
        val eq = Trees.BinOp(Trees.BinOperator.Eq, scrutinee, lit, at)
        (withKnown.copy(facts = (eq -> outer.local) :: withKnown.facts), Some(eq))
      case Trees.BinderPat(name, _) =>
        /** `#bound`, no name a program can write, is the binder; the scrutinee's names stay `outer`'s. */
        val named = ci.lookup(name).map(id => outer.local.updated("#bound", id))
        val eq = Trees.BinOp(Trees.BinOperator.Eq, Trees.Ident("#bound", at), scrutinee, at)
        (named.fold(withKnown)(scope => withKnown.copy(facts = (eq -> scope) :: withKnown.facts)), None)
      case _ => (withKnown, None)

  /** `pat` bound at a value of type `t` where it must match every value (Rule M4.3): a `let`, and by ruling A a
    * handler's operation or `return` clause and a do-bind, `where` naming the place in the message. A pattern the
    * typer refuses is not also `E090`. No `E097` here: without an or-pattern one pattern stands at each place, a struct
    * pattern naming a field once (Rule M3.6.c, `E099`).
    */
  def bindIrrefutable(s: TyperState, pat: Tree, t: Type, where: String)(using Context): (TyperState, Context) =
    val (s1, ctx1) = bind(s, pat, t)
    (if s1.errors > s.errors then s1 else irrefutable(s1, pat, t, where), ctx1)

  /** `E090` where `pat` is refutable at a value of type `t`, a value it does not match left uncovered by the pattern
    * matrix of its one row, as for a `match` of one case. A number's other values show as `_`, so a literal is named.
    */
  private def irrefutable(s: TyperState, pat: Tree, t: Type, where: String)(using Context): TyperState =
    val literal = Trees.subtrees(pat).collectFirst { case Trees.LiteralPat(l, _) => l }
    uncovered(s, List(List(pat)), List(t), pat.span).fold(s) { w =>
      val why = literal.fold("")(l => s", as its literal ${shown(l)} matches one value only")
      s.error(DiagCode.E090, pat.span, s"refutable pattern in $where: it does not match ${w.head}$why; use `match`")
    }

  /** Literal `l` as written. */
  private def shown(l: Tree): String =
    l match
      case Trees.IntLit(v, _)                                            => v.toString
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, Trees.IntLit(v, _), _) => s"-$v"
      case Trees.FloatLit(v, _)                                          => v.toString
      case Trees.StringLit(v, _)                                         => s"\"$v\""
      case Trees.CharLit(v, _)                                           => s"'$v'"
      case Trees.BoolLit(v, _)                                           => v.toString
      case Trees.UnitLit(_)                                              => "()"
      case _                                                             => "here"

  /** Rule M6.1 by the pattern matrix (Maranget 2008) over §6.1's table (`E091`, with the cases to add): `bool`, `()`, tuples and data
    * types have finitely many constructors; any other type is covered only by `_` or a binder; a type
    * not known here (a variable, a bound no variant pattern names, `!`) counts as covered. Cases with a guard do not count.
    */
  private def exhaustive(s: TyperState, m: Trees.MatchExpr, scrutinee: Type)(using Context): TyperState =
    val rows = m.cases.filter(_.guard.isEmpty).map(c => List(c.pattern))
    uncovered(s, rows, List(scrutinee), m.span).fold(s) { w =>
      val cases = missingCtors(s, rows.map(_.head), scrutinee, m.span).filter(_.nonEmpty).getOrElse(List(w.head))
      val paste = cases.map(c => s"$c => ...").mkString("\n")
      s.error(DiagCode.E091, m.span, s"non-exhaustive match: missing case ${w.head}", Some(paste))
    }

  /** A row of the pattern matrix, with the source case it came from. */
  final private case class Row(id: Int, pats: List[Tree])

  /** Whether a value matching the query can escape the matrix; if not, the cases whose rows cover it. */
  final private case class Coverage(useful: Boolean, support: Set[Int])

  /** `W092` for unreachable `match` cases (Rule M7.1): a case is dead when its own pattern has empty intersection with
    * the space left after the earlier cases whose guard is absent or provably always true. The pattern-matrix
    * usefulness check tests that intersection and names the earlier case(s) covering it.
    */
  private def reachable(s: TyperState, m: Trees.MatchExpr, scrutinee: Type)(using Context): TyperState =
    m.cases.zipWithIndex.foldLeft((s, List.empty[(Int, Tree)])) { case ((si, earlier), (c, i)) =>
      val rows = earlier.map((id, p) => Row(id, List(p)))
      val (_, cov) = useful(s, rows, List(c.pattern), List(scrutinee), m.span)
      val warned =
        if cov.useful then si
        else
          val covers = cov.support.toList.sorted.map(id => renderPattern(s, m.cases(id).pattern))
          val names = covers match
            case one :: Nil => s"earlier case $one"
            case many       => s"earlier cases ${many.mkString(", ")}"
          si.warn(
            DiagCode.W092,
            c.pattern.span,
            s"unreachable match case ${renderPattern(s, c.pattern)}: subsumed by $names"
          )
      val effective = c.guard.isEmpty || c.guard.exists(g => guardConst(g).contains(true))
      (warned, if effective then earlier :+ (i -> c.pattern) else earlier)
    }._1

  /** Whether a pattern is a wildcard, binder or error: it matches every value of its column. */
  private def wild(p: Tree): Boolean = p match
    case _: Trees.WildcardPat | _: Trees.BinderPat | _: Trees.Error => true
    case _                                                          => false

  /** The constant truth of a guard, where it has one: a literal `true`, `false`, their boolean operations, or
    * short-circuiting on such a literal. Conservatively `None` for anything else.
    */
  private def guardConst(g: Tree): Option[Boolean] = g match
    case Trees.BoolLit(v, _)                          => Some(v)
    case Trees.UnaryOp(Trees.UnaryOperator.Not, e, _) => guardConst(e).map(!_)
    case Trees.BinOp(Trees.BinOperator.And, l, r, _)  =>
      guardConst(l) match
        case Some(false) => Some(false)
        case Some(true)  => guardConst(r)
        case None        => Option.when(guardConst(r).contains(false))(false)
    case Trees.BinOp(Trees.BinOperator.Or, l, r, _) =>
      guardConst(l) match
        case Some(true)  => Some(true)
        case Some(false) => guardConst(r)
        case None        => Option.when(guardConst(r).contains(true))(true)
    case Trees.BinOp(op @ (Trees.BinOperator.Eq | Trees.BinOperator.Neq), l, r, _) =>
      constLit(l).zip(constLit(r)).map((a, b) => if op == Trees.BinOperator.Eq then a == b else a != b)
    case _ => None

  /** A literal expression's key, for constant equality in a guard: same kind and value. */
  private def constLit(v: Tree): Option[String] = v match
    case Trees.UnaryOp(Trees.UnaryOperator.Neg, Trees.IntLit(x, _), _) => Some(s"int:${-x}")
    case _                                                             => litKey(v)

  /** Whether pattern `q` is useful against `rows` (Maranget 2008): some value it matches is matched by no row. When
    * it is not, `support` names the rows that cover it. A guarded earlier case is absent from `rows` unless its guard
    * is provably always true. Or-patterns split lazily at the column being tested, so alternatives are only expanded
    * where they occur, and the whole query is dead only when every alternative is dead.
    */
  private def useful(
      s: TyperState,
      rows: List[Row],
      q: List[Tree],
      ts: List[Type],
      at: Span
  )(using ctx: Context): (TyperState, Coverage) =
    if q.isEmpty then
      (s, if rows.isEmpty then Coverage(useful = true, Set.empty) else Coverage(useful = false, Set(rows.head.id)))
    else if ts.exists(t => definitelyEmpty(s, t)) then (s, Coverage(useful = true, Set.empty))
    else
      q.head match
        case Trees.OrPat(l, r, _) =>
          val (s1, left) = useful(s, rows, l :: q.tail, ts, at)
          if left.useful then (s1, left)
          else
            val (s2, right) = useful(s1, rows, r :: q.tail, ts, at)
            if right.useful then (s2, right)
            else (s2, Coverage(useful = false, left.support ++ right.support))
        case _ if rows.isEmpty => (s, Coverage(useful = true, Set.empty))
        case qhead             =>
          val expanded = rows.flatMap(row =>
            row.pats match
              case p :: rest => alternatives(p).map(a => Row(row.id, a :: rest))
              case Nil       => List(row)
          )
          val heads = qhead :: expanded.map(_.pats.head)
          val (s0, t0) = column(s, heads, ts.head, at)
          val rest = ts.tail
          val resolved = s0.unifier.resolve(t0)
          if finiteType(s0, resolved) then
            constructors(s0, t0) match
              case Some((s1, ctors)) =>
                if ctors.isEmpty then (s1, Coverage(useful = true, Set.empty))
                else if wild(qhead) then
                  val covering = expanded.find(r => r.pats.length == q.length && r.pats.forall(wild))
                  covering match
                    case Some(r)                                => (s1, Coverage(useful = false, Set(r.id)))
                    case None if completeHeads(ctors, expanded) =>
                      checkAll(s1, ctors, expanded, q.tail, rest, qhead.span, at)
                    case None => useful(s1, defaultRows(expanded), q.tail, rest, at)
                else
                  ctors.find(c => c.of(qhead).isDefined) match
                    case Some(c) =>
                      val fields = c.of(qhead).getOrElse(List.fill(c.fields.size)(Trees.WildcardPat(qhead.span)))
                      val spec = specialize(expanded, c)
                      useful(s1, spec, fields ++ q.tail, c.fields ++ rest, at)
                    case None => (s1, Coverage(useful = true, Set.empty))
              case None => (s0, Coverage(useful = true, Set.empty))
          else
            resolved match
              case Type.TypeVar(id) if !s0.unifier.isNumber(id)      => (s0, Coverage(useful = true, Set.empty))
              case _: Type.IsBound | _: Type.CapRef | Type.NeverType => (s0, Coverage(useful = true, Set.empty))
              case _                                                 =>
                if wild(qhead) then useful(s0, defaultRows(expanded), q.tail, rest, at)
                else
                  qhead match
                    case Trees.LiteralPat(v, _) =>
                      litKey(v) match
                        case Some(k) =>
                          val spec = expanded.flatMap { row =>
                            row.pats.head match
                              case p if wild(p)                                      => Some(Row(row.id, row.pats.tail))
                              case Trees.LiteralPat(v2, _) if litKey(v2).contains(k) =>
                                Some(Row(row.id, row.pats.tail))
                              case _ => None
                          }
                          useful(s0, spec, q.tail, rest, at)
                        case None => (s0, Coverage(useful = true, Set.empty))
                    case _ => (s0, Coverage(useful = true, Set.empty))

  /** Maranget's default matrix: the rows whose first column is a wildcard, with that column dropped, keeping the
    * remaining columns.
    */
  private def defaultRows(rows: List[Row]): List[Row] =
    rows.filter(r => wild(r.pats.head)).map(r => Row(r.id, r.pats.tail))

  /** Whether every constructor of `ctors` is named explicitly by the first column of `rows` (wildcards name none),
    * so the wildcard query must branch over `ctors` rather than use the default matrix.
    */
  private def completeHeads(ctors: List[Ctor], rows: List[Row]): Boolean =
    ctors.forall(c => rows.exists(r => r.pats.headOption.exists(p => !wild(p) && c.of(p).isDefined)))

  /** Whether the value type `t` has no values: an empty data type, a tuple with an uninhabited element, or a data type
    * whose every variant has an uninhabited field (recursion without a base counts as empty). Opaque types count as
    * inhabited.
    */
  private def definitelyEmpty(s: TyperState, t: Type, seen: Set[SymbolId] = Set.empty): Boolean =
    s.unifier.resolve(t) match
      case Type.TupleType(ts)                     => ts.exists(t => definitelyEmpty(s, t, seen))
      case Type.UnitType | Type.PrimType(_)       => false
      case Type.TypeRef(d, _) if finiteData(s, d) =>
        val variants = s.symbols.variantsOf(d).toList
        variants.isEmpty || seen(d) ||
        variants.forall(v => s.symbols.fieldsOf(v.id).exists(f => definitelyEmpty(s, f.info, seen + d)))
      case _ => false

  /** Whether a type has a complete finite constructor set: `bool`, `()`, a tuple, or a data type other than a
    * built-in one (`String`, `Array`), as [[constructors]] reads them.
    */
  private def finiteType(s: TyperState, t: Type): Boolean = t match
    case Type.PrimType("bool") | Type.UnitType | Type.TupleType(_) => true
    case Type.TypeRef(d, _)                                        => finiteData(s, d)
    case _                                                         => false

  /** Whether `d` is a data type whose constructors [[constructors]] enumerates (not a built-in one).
    */
  private def finiteData(s: TyperState, d: SymbolId): Boolean =
    s.symbols(d).kind == SymKind.Data && !s.symbols.builtinData(d)

  /** Specialize `rows` by constructor `c`: wildcard heads take its fields as wildcards, rows of `c` its field patterns,
    * and other rows drop out.
    */
  private def specialize(rows: List[Row], c: Ctor): List[Row] =
    rows.flatMap { row =>
      row.pats match
        case p :: rest if wild(p) => Some(Row(row.id, List.fill(c.fields.size)(Trees.WildcardPat(p.span)) ++ rest))
        case p :: rest            => c.of(p).map(fs => Row(row.id, fs ++ rest))
        case Nil                  => None
    }

  /** A wildcard query on a finite type: every constructor must match, or the union of the branches' covering rows
    * covers it.
    */
  private def checkAll(
      s: TyperState,
      ctors: List[Ctor],
      rows: List[Row],
      tail: List[Tree],
      rest: List[Type],
      span: Span,
      at: Span
  )(using Context): (TyperState, Coverage) =
    def branch(state: TyperState, remaining: List[Ctor], support: Set[Int]): (TyperState, Coverage) =
      remaining match
        case Nil            => (state, Coverage(useful = false, support))
        case c :: restCtors =>
          val spec = specialize(rows, c)
          val q = List.fill(c.fields.size)(Trees.WildcardPat(span)) ++ tail
          val (s1, cov) = useful(state, spec, q, c.fields ++ rest, at)
          if cov.useful then (s1, cov) else branch(s1, restCtors, support ++ cov.support)
    branch(s, ctors, Set.empty)

  /** A literal pattern's key, for equality of duplicate literals in one column. */
  private def litKey(v: Tree): Option[String] = v match
    case Trees.IntLit(x, _)   => Some(s"int:$x")
    case Trees.FloatLit(x, _) =>
      val z = x.bigDecimal.stripTrailingZeros
      Some(s"float:${if z.signum == 0 then "0" else z}")
    case Trees.StringLit(x, _) => Some(s"str:$x")
    case Trees.CharLit(x, _)   => Some(s"char:$x")
    case Trees.BoolLit(x, _)   => Some(s"bool:$x")
    case Trees.UnitLit(_)      => Some("unit")
    case _                     => None

  /** Pattern `p` as written, for `W092`. */
  private def renderPattern(s: TyperState, p: Tree): String = p match
    case Trees.WildcardPat(_)   => "_"
    case Trees.BinderPat(n, _)  => n
    case Trees.LiteralPat(l, _) => shown(l)
    case Trees.TuplePat(es, _)  => if es.isEmpty then "()" else es.map(renderPattern(s, _)).mkString("(", ", ", ")")
    case Trees.DataVariantPat(q, v, fs, _) =>
      val head = q.fold(v)(qq => s"$qq.$v")
      fs.fold(head)(ps => s"$head(${ps.map(renderPattern(s, _)).mkString(", ")})")
    case Trees.StructDestructurePat(n, fs, hasRest, _) =>
      val parts = fs.map((f, q) => s"$f: ${renderPattern(s, q)}") ++ Option.when(hasRest)("..")
      s"$n { ${parts.mkString(", ")} }"
    case Trees.OrPat(l, r, _) => s"${renderPattern(s, l)} | ${renderPattern(s, r)}"
    case Trees.Error(_, _)    => "<error>"
    case _                    => "_"

  /** The constructors of the scrutinee's type that no case's pattern names, with their fields as `_`, where no case is
    * `_` or a binder: one case each to add (Rule M6.4.c). None where the type has none the check can name.
    */
  private def missingCtors(s: TyperState, heads: List[Tree], t: Type, at: Span)(using Context): Option[List[String]] =
    val pats = heads.flatMap(alternatives)
    val (s0, ty) = column(s, pats, t, at)
    val wild = pats.exists {
      case _: Trees.WildcardPat | _: Trees.BinderPat => true
      case _                                         => false
    }
    constructors(s0, ty).filterNot(_ => wild).map((_, cs) =>
      cs.filterNot(c => pats.exists(c.of(_).isDefined)).map(c => c.show(c.fields.map(_ => "_")))
    )

  /** The type a column of patterns `heads` must cover, at a value of type `t`: where `t` is typed only by bounds, the
    * data type its variant patterns name (Rule S4.9.d), at the arguments the bounds give it (a literal field is not all
    * of an `i8`), as each value that reaches it is one; else `t`. At the top of a `match` or at any depth.
    */
  private def column(s: TyperState, heads: List[Tree], t: Type, at: Span)(using ctx: Context): (TyperState, Type) =
    named(s, heads, t).headOption.fold((s, t)) { (d, _) =>
      val (s1, data) = fresh(s, d)
      (atBounds(s1, boundOf(s1, t).getOrElse(t), data, at), data)
    }

  /** The data types the variant patterns among `pats` name, each with its first pattern, where they meet a value of
    * type `t` typed only by bounds.
    */
  private def named(s: TyperState, pats: List[Tree], t: Type)(using ctx: Context): List[(SymbolId, Tree)] =
    val bounded = s.unifier.resolve(t) match
      case _: Type.IsBound => true
      case r               => boundOf(s, r).isDefined
    val all = pats.collect { case p @ Trees.DataVariantPat(Some(q), _, _, _) => ctx.lookup(q).map(_ -> p) }.flatten
    if bounded then all.filter(d => s.symbols(d._1).kind == SymKind.Data).distinctBy(_._1) else Nil

  /** `E097` where the variant patterns at one place of a `match`'s patterns, a value typed only by bounds, name two data
    * types: one type represents the value (Rule S4.9.d), and a pattern of the other would read it as its own.
    */
  private def mixed(s: TyperState, m: Trees.MatchExpr)(using ctx: Context): TyperState =
    m.cases.flatMap(c => places(s, c.pattern, Nil)).groupMap(_._1)(_._2).values.foldLeft(s) { (si, pats) =>
      named(si, pats, pats.flatMap(si.typeOf).headOption.getOrElse(Type.NeverType)) match
        case (d, _) :: (e, p) :: _ =>
          val (a, b) = (si.symbols(d).name, si.symbols(e).name)
          si.error(
            DiagCode.E097,
            p.span,
            s"variant patterns of `$a` and `$b` on one value typed by bounds",
            Some("one data type represents such a value: name the variants of one of them here")
          )
        case _ => si
    }

  /** Each pattern within `p` with its place, the path of variant fields and tuple elements to it from `path`: a struct
    * pattern's field is at its variant's field of that name, as a variant pattern's.
    */
  private def places(s: TyperState, p: Tree, path: List[String])(using ctx: Context): List[(List[String], Tree)] =
    def inside(v: String, ps: List[Tree]) = ps.zipWithIndex.flatMap((q, i) => places(s, q, s"$v.$i" :: path))
    val here = (path -> p) :: Nil
    p match
      case Trees.OrPat(l, r, _)              => places(s, l, path) ++ places(s, r, path)
      case Trees.TuplePat(ps, _)             => here ++ ps.zipWithIndex.flatMap((q, i) => places(s, q, s"$i" :: path))
      case Trees.DataVariantPat(_, v, ps, _) => here ++ inside(v, ps.toList.flatten)
      case Trees.StructDestructurePat(n, fs, _, _) =>
        val names = ctx.lookup(n).toList.flatMap(s.symbols.variantsOf(_).take(1)).flatMap(v => s.symbols.fieldsOf(v.id))
        here ++
          inside(n, names.map(f => fs.collectFirst { case (f.name, q) => q }.getOrElse(Trees.WildcardPat(p.span))))
      case _ => here

  /** A constructor: its name as a value shows it, its field types, and a pattern's fields if the pattern is it. */
  final private case class Ctor(name: String, fields: List[Type], of: Tree => Option[List[Tree]]):
    def show(ws: List[String]): String =
      if name.isEmpty then ws.mkString("(", ", ", ")")
      else if ws.isEmpty then name else ws.mkString(s"$name(", ", ", ")")

  /** One value per column of `ts` that no row of patterns matches, as shown, if there is one. */
  private def uncovered(s: TyperState, matrix: List[List[Tree]], ts: List[Type], at: Span)(
      using Context
  ): Option[List[String]] =
    ts match
      case Nil        => Option.when(matrix.isEmpty)(Nil)
      case t0 :: rest =>
        val rows = matrix.flatMap(r => alternatives(r.head).map(_ :: r.tail))
        val (s0, t) = column(s, rows.map(_.head), t0, at)
        def default = uncovered(s0, rows.filter(r => wild(r.head)).map(_.tail), rest, at)
        constructors(s0, t) match
          case None           => uncovered(s0, rows.map(_.tail), rest, at).map("_" :: _)
          case Some((s1, cs)) =>
            cs.filterNot(c => rows.exists(r => c.of(r.head).isDefined)) match
              case missing :: _ => default.map(missing.show(missing.fields.map(_ => "_")) :: _)
              case Nil          =>
                cs.iterator.flatMap { c =>
                  val n = c.fields.size
                  val fill = List.fill(n)(Trees.WildcardPat(Span.NoSpan))
                  val special = rows.flatMap(r => (if wild(r.head) then Some(fill) else c.of(r.head)).map(_ ++ r.tail))
                  uncovered(s1, special, c.fields ++ rest, at).map(w => c.show(w.take(n)) :: w.drop(n))
                }.nextOption()

  /** The constructors of `t`; a type of too many values (a number, also a literal's, `String`) has one
    * that no pattern is, which only `_` or a binder covers; `None` for a type not known here.
    */
  private def constructors(s: TyperState, t: Type): Option[(TyperState, List[Ctor])] =
    def literal(v: Boolean)(p: Tree) = p match
      case Trees.LiteralPat(l: Trees.BoolLit, _) => Option.when(l.value == v)(Nil)
      case _                                     => None
    def tuple(n: Int)(p: Tree) = p match
      case Trees.TuplePat(ps, _)                 => Some(ps.padTo(n, Trees.WildcardPat(p.span)).take(n))
      case Trees.LiteralPat(_: Trees.UnitLit, _) => Some(Nil)
      case _                                     => None
    s.unifier.resolve(t) match
      case Type.PrimType("bool") => Some((s, List(true, false).map(b => Ctor(b.toString, Nil, literal(b)))))
      case Type.UnitType         => Some((s, List(Ctor("()", Nil, tuple(0)))))
      case Type.TupleType(ts)    => Some((s, List(Ctor("", ts, tuple(ts.size)))))
      case Type.TypeRef(d, args) if finiteData(s, d) =>
        val variants = s.symbols.variantsOf(d).toList
        Some(variants.foldLeft((s, List.empty[Ctor])) { case ((si, cs), v) =>
          val (si1, fields) = Members.fieldTypes(si, d, args, v.id)
          val names = si1.symbols.fieldsOf(v.id).map(_.name).toList
          def of(p: Tree): Option[List[Tree]] = p match
            case Trees.DataVariantPat(_, w, ps, _) if w == v.name =>
              tuple(fields.size)(Trees.TuplePat(ps.getOrElse(Nil), p.span))
            case Trees.StructDestructurePat(_, fs, _, sp) if variants.sizeIs == 1 =>
              Some(names.map(n => fs.find(_._1 == n).fold(Trees.WildcardPat(sp))(_._2)))
            case _: Trees.TuplePat if variants.sizeIs == 1 => tuple(fields.size)(p)
            case _                                         => None
          (si1, cs :+ Ctor(s"${si1.symbols(d).name}.${v.name}", fields, of))
        })
      case Type.TypeVar(id) if !s.unifier.isNumber(id)       => None
      case _: Type.IsBound | _: Type.CapRef | Type.NeverType => None
      case _                                                 => Some((s, List(Ctor("_", Nil, _ => None))))

  /** `W063` at each constructor pattern of `pat` with a field that holds a literal, at any depth or in one alternative,
    * whose data type declares its `Eq`
    * (`spec/pattern_matching.md` §3; owner's decision of 2026-11-27, "Equality", item 6): a pattern is structural and
    * never calls `eq`, so `Ratio.Ratio(1, 2)` does not match a `Ratio` that is `==` to it. `pat` is bound.
    */
  private def literalFields(s: TyperState, pat: Tree): TyperState =
    val fields = pat match
      case p: Trees.DataVariantPat                 => p.fields.getOrElse(Nil)
      case Trees.StructDestructurePat(_, fs, _, _) => fs.map(_._2)
      case _                                       => Nil

    /** The prelude's `Ordered` declares an `Eq` that is identity on its values (`spec/stdlib.md` Rule S4.9.g). */
    val identity = s.symbols.prelude.get("Ordered")
    val declared = dataOf(s, s.typeOf(pat).getOrElse(Type.NeverType))
      .filter(d => s.declaredEq(Type.TypeRef(d, Nil)) && !identity.contains(d))
    val here = declared.filter(_ => fields.flatMap(alternatives).exists(hasLiteral)).fold(s)(d =>
      val name = s.symbols(d).name
      s.warn(
        DiagCode.W063,
        pat.span,
        s"a pattern of $name with a literal field compares its structure, not its declared `==`"
      )
    )
    Trees.children(pat).foldLeft(here)(literalFields)

  /** Whether `p` holds a literal, which the backend tests before it binds `p`. */
  def hasLiteral(p: Tree): Boolean =
    p match
      case _: Trees.LiteralPat                     => true
      case Trees.TuplePat(ps, _)                   => ps.exists(hasLiteral)
      case Trees.StructDestructurePat(_, fs, _, _) => fs.exists(f => hasLiteral(f._2))
      case Trees.DataVariantPat(_, _, ps, _)       => ps.exists(_.exists(hasLiteral))
      case _                                       => false

  /** The alternatives of an or-pattern, or the pattern itself. */
  def alternatives(p: Tree): List[Tree] =
    p match
      case Trees.OrPat(l, r, _) => alternatives(l) ++ alternatives(r)
      case other                => List(other)

  /** Type a nested `fn` declaration met in a block: signature via the Namer, then its body. */
  def nestedFn(s: TyperState, fn: Trees.FnDecl)(using ctx: Context): (TyperState, Context) =
    val (named, id, diags) = Namer.nestedFn(s.symbols, ctx.frames, ctx.owner, fn)
    val names = fn.body.toList.flatMap(Trees.subtrees).collect { case Trees.Ident(n, _) => n }.flatMap(ctx.lookup)
    val rowed = OwnerReads.nested(s, Rows.enclosing(s, named, id, names), id, names)
    val table = TyperPhase.without(s.removed)(rowed, rowed(id))
    val s1 = s.copy(symbols = table, types = s.types.resolved(fn, Resolution.NestedFn(id))).report(diags)
    val inner = ctx.bind(fn.name, id)
    (Typer.typedFnBody(s1, id, fn)(using inner.copy(receiving = None, inside = fn.span :: ctx.inside)), inner)
