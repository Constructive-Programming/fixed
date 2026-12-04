package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, Proto, SymKind, SymbolId, Type, render}
import fixed.util.{DiagCode, Span}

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
                fields.foldLeft((s4.record(pat, t), ctx)) { case ((si, ci), (name, p)) =>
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
      case Trees.OrPat(left, right, _) =>
        /** ponytail: both alternatives must bind the same names (Rule M5.5.a, `E095`); not checked yet. */
        val (s1, c1) = bind(s, left, t)
        (bind(s1, right, t)._1.record(pat, t), c1)
      case _: Trees.Error => (s, ctx)
      case other          => (s.unsupported(other.span, "this pattern"), ctx)

  /** The data type `t` is, if it is one. */
  private[typer] def dataOf(s: TyperState, t: Type): Option[SymbolId] = s.unifier.resolve(t) match
    case Type.TypeRef(id, _) if s.symbols(id).kind == SymKind.Data => Some(id)
    case _                                                         => None

  private def bindAll(s: TyperState, pairs: List[(Tree, Type)])(using ctx: Context): (TyperState, Context) =
    pairs.foldLeft((s, ctx)) { case ((si, ci), (p, ty)) => bind(si, p, ty)(using ci) }

  /** `D.V(p1, ...)` / `V(...)` / `D.V`: the variant's fields bind against its instantiated field types. */
  private def variant(s: TyperState, p: Trees.DataVariantPat, t: Type)(using ctx: Context): (TyperState, Context) =
    val data = p.qualifier.flatMap(ctx.lookup).filter(s.symbols(_).kind == SymKind.Data).orElse(dataOf(s, t))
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
        bindAll(s5, pats.zip(fieldTypes ++ extra))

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
    def open(t: Type): Boolean = t match
      case _: Type.TypeVar => true
      case _               => t.children.exists(open)
    !open(atBounds(s, bound, data, at).unifier.zonk(data))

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
          case (si, Type.CapRef(c, cargs)) =>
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
        val (s3, covered) = matched(s2, m, scrutinee)
        exhaustive(s3, m, covered)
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

  /** Rule M6.1 by the pattern matrix (Maranget 2008) over §6.1's table: `bool`, `()`, tuples and data
    * types have finitely many constructors; any other type is covered only by `_` or a binder; a type
    * not known here (a variable, a bound no variant pattern names, `!`) counts as covered. Cases with a guard do not count.
    */
  private def exhaustive(s: TyperState, m: Trees.MatchExpr, scrutinee: Type): TyperState =
    val rows = m.cases.filter(_.guard.isEmpty).map(c => List(c.pattern))
    uncovered(s, rows, List(scrutinee)).fold(s)(w => s.error(DiagCode.T020, m.span, s"missing case ${w.head}"))

  /** The type whose cases a `match` on a value typed only by bounds must cover: the data type its variant patterns
    * name (Rule S4.9.d), at the arguments the bounds give it (a literal field is not all of an `i8`), as each value
    * that reaches it is one; else the scrutinee's own.
    */
  private def matched(s: TyperState, m: Trees.MatchExpr, scrutinee: Type)(using ctx: Context): (TyperState, Type) =
    val bounded = s.unifier.resolve(scrutinee) match
      case _: Type.IsBound => true
      case t               => boundOf(s, t).isDefined
    val named = m.cases.map(_.pattern).collectFirst { case Trees.DataVariantPat(Some(q), _, _, _) => ctx.lookup(q) }
    named.flatten.filter(d => bounded && s.symbols(d).kind == SymKind.Data).fold((s, scrutinee)) { d =>
      val (s1, at) = fresh(s, d)
      (atBounds(s1, boundOf(s1, scrutinee).getOrElse(scrutinee), at, m.span), at)
    }

  /** A constructor: its name as a value shows it, its field types, and a pattern's fields if the pattern is it. */
  final private case class Ctor(name: String, fields: List[Type], of: Tree => Option[List[Tree]]):
    def show(ws: List[String]): String =
      if name.isEmpty then ws.mkString("(", ", ", ")")
      else if ws.isEmpty then name else ws.mkString(s"$name(", ", ", ")")

  /** One value per column of `ts` that no row of patterns matches, as shown, if there is one. */
  private def uncovered(s: TyperState, matrix: List[List[Tree]], ts: List[Type]): Option[List[String]] =
    ts match
      case Nil       => Option.when(matrix.isEmpty)(Nil)
      case t :: rest =>
        val rows = matrix.flatMap(r => flatten(r.head).map(_ :: r.tail))
        def wild(p: Tree) = p match
          case _: Trees.WildcardPat | _: Trees.BinderPat | _: Trees.Error => true
          case _                                                          => false
        def default = uncovered(s, rows.filter(r => wild(r.head)).map(_.tail), rest)
        constructors(s, t) match
          case None           => uncovered(s, rows.map(_.tail), rest).map("_" :: _)
          case Some((s1, cs)) =>
            cs.filterNot(c => rows.exists(r => c.of(r.head).isDefined)) match
              case missing :: _ => default.map(missing.show(missing.fields.map(_ => "_")) :: _)
              case Nil          =>
                cs.iterator.flatMap { c =>
                  val n = c.fields.size
                  val fill = List.fill(n)(Trees.WildcardPat(Span.NoSpan))
                  val special = rows.flatMap(r => (if wild(r.head) then Some(fill) else c.of(r.head)).map(_ ++ r.tail))
                  uncovered(s1, special, c.fields ++ rest).map(w => c.show(w.take(n)) :: w.drop(n))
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
      case Type.TypeRef(d, args) if s.symbols(d).kind == SymKind.Data && !s.symbols.prelude.get("String").contains(d) =>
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
      case Type.TypeVar(id) if !s.unifier.numericVars(id)    => None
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
    val here = declared.filter(_ => fields.flatMap(flatten).exists(hasLiteral)).fold(s)(d =>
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

  private def flatten(p: Tree): List[Tree] =
    p match
      case Trees.OrPat(l, r, _) => flatten(l) ++ flatten(r)
      case other                => List(other)

  /** Type a nested `fn` declaration met in a block: signature via the Namer, then its body. */
  def nestedFn(s: TyperState, fn: Trees.FnDecl)(using ctx: Context): (TyperState, Context) =
    val (named, id, diags) = Namer.nestedFn(s.symbols, ctx.frames, ctx.owner, fn)
    val table = TyperPhase.without(s.removed)(named, named(id))
    val s1 = s.copy(symbols = table, types = s.types.resolved(fn, Resolution.NestedFn(id))).report(diags)
    val inner = ctx.bind(fn.name, id)
    (Typer.typedFnBody(s1, id, fn)(using inner), inner)
