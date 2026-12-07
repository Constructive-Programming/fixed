package fixed.backend

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, Type, render}
import fixed.typer.Patterns

/** `match` (`spec/pattern_matching.md` §3–§4): the cases are tried in order, and a case is taken
  * when its pattern matches. A literal matches a value equal to it by the type's equality
  * ([[equalValues]]); a variant pattern on a data value is decided by a `Switch` on the variant,
  * whose branch tries the cases that cover that variant in order.
  */
private[backend] trait Cases extends Tables:
  this: Lower =>

  /** `match` on a data value: one `Switch` branch per variant, which tries the cases covering it;
    * on any other value, the cases in order (an `If` on `true` joins their results into one value).
    */
  private[backend] def matchExpr(m: Trees.MatchExpr, sc: Scope)(k: K): Expr =
    val t = typeOf(m.scrutinee, sc)
    val rt = ctype(typeOf(m, sc), m.span)

    /** An or-pattern (only at the top of a case) is its alternatives, each a case with the same body (Rule M5.5). */
    val cases = m.cases.flatMap(c => Patterns.alternatives(c.pattern).map(p => c.copy(pattern = p)))

    /** Take the first of `cases` whose pattern matches `s`; `variant` holds the field types of the
      * variant a variant pattern meets. The `Nil` arm follows the last case, which the typer's
      * exhaustiveness check makes unreachable.
      */
    def tryCases(cases: List[Trees.MatchCase], s: Scrutinee, variant: List[Type]): Expr =
      cases match
        case Nil       => Expr.Ret(Atom.UnitC)
        case c :: rest =>
          val (test, body) = positional(c.pattern, t) match
            case Trees.DataVariantPat(_, _, pats, _) =>
              val parts = fieldPats(pats.getOrElse(Nil), variant, t, c.span)
              (
                allOf(parts.map(field(s.value, _, sc))),
                () => fields(s.value, parts.map(f => f.copy(pat = tested(f.pat))), sc, Some(rt))(tail(c.body, _))
              )
            case p => (matches(p, s, sc), () => bindPattern(tested(p), s, sc, Some(rt))(tail(c.body, _)))
          test {
            case Atom.BoolC(true) => body()
            case flag             =>
              val out = fresh("case", rt)
              Expr.Let(out, Rhs.If(flag, body(), tryCases(rest, s, variant)), Expr.Ret(out))
          }
    if cases.exists(_.guard.isDefined) then unsupported(m.span, "`match` with guards", k)
    else
      expr(m.scrutinee, sc) { a =>
        val s = Scrutinee(a, t)
        dataOf(t) match
          case Some((data, _)) if cases.exists(c => foreign(c.pattern, data)) =>
            unsupported(m.span, represented(t), k)
          case Some((data, dargs)) =>
            val branches =
              byVariant(data, dargs)((v, variant) => tryCases(cases.filter(c => covers(c.pattern, v)), s, variant))
            bind(Rhs.Switch(a, branches), m, sc)(k)
          case None if cases.exists(c => variantPattern(c.pattern)) =>
            /** A variant pattern on a type not known here (a function's bounded parameter in its baseline): only an
              * instance at a known type can tell the variants apart.
              */
            unsupported(m.span, s"a variant pattern on a value of type ${symbols.render(t)}", k)
          case None =>
            bind(Rhs.If(Atom.BoolC(true), tryCases(cases, s, Nil), Expr.Ret(Atom.UnitC)), m, sc)(k)
      }

  /** A `Switch` branch per variant of `data` at `dargs`: its tag, and `branch` of its name and field types. */
  private[backend] def byVariant(
      data: SymbolId,
      dargs: List[Type]
  )(branch: (String, List[Type]) => Expr): List[(Int, Expr)] =
    symbols.variantsOf(data).toList.zipWithIndex.map((v, tag) => tag -> branch(v.name, fieldTypes(data, dargs, v.id)))

  private def represented(t: Type): String =
    s"a variant pattern of another type on a value represented by ${symbols.render(t)}"

  private[backend] def variantPattern(p: Tree): Boolean =
    Trees.subtrees(p).exists { case _: Trees.DataVariantPat => true; case _ => false }

  /** Whether case pattern `p` (or a side of it) is a variant pattern that is not of `data`: a value
    * typed only by capabilities is represented by one type ([[Representation]]), and a pattern of
    * another type that satisfies them, `Parsed.Ok` where the program's own `Result` type is chosen,
    * would read its cell as the wrong type.
    */
  private def foreign(p: Tree, data: SymbolId): Boolean =
    p match
      case Trees.DataVariantPat(q, v, _, _) =>
        q.exists(_ != symbols(data).name) || !symbols.variantsOf(data).exists(_.name == v)
      case Trees.OrPat(l, r, _) => foreign(l, data) || foreign(r, data)
      case _                    => false

  /** Whether case pattern `p` covers variant `variant`. A tuple pattern meets only a tuple (the
    * typer reports any other scrutinee), so it covers the tuple's one variant. Like a variant
    * pattern, it may still be refutable: [[tryCases]] tests the literals inside it.
    */
  private def covers(p: Tree, variant: String): Boolean =
    p match
      case Trees.DataVariantPat(_, v, _, _)                                                              => v == variant
      case _: Trees.TuplePat | _: Trees.StructDestructurePat | _: Trees.WildcardPat | _: Trees.BinderPat => true
      case Trees.OrPat(l, r, _) => covers(l, variant) || covers(r, variant)
      case _                    => false

  /** A struct pattern as the variant pattern of the one variant of its type (Rule M3.6.b, which the typer checks),
    * its fields in declared order and `_` for those it leaves out; any other pattern as it is.
    */
  private[backend] def positional(p: Tree, t: Type): Tree =
    (p, dataOf(t)) match
      case (Trees.StructDestructurePat(_, fs, _, span), Some((data, _))) =>
        val v = symbols.variantsOf(data).next()
        val pats = symbols.fieldsOf(v.id).toList.map(f => fs.find(_._1 == f.name).fold(Trees.WildcardPat(span))(_._2))
        Trees.DataVariantPat(None, v.name, Some(pats), span)
      case _ => p

  /** `p` with its literals, which [[matches]] has tested, replaced by `_` for [[bindPattern]]. */
  private def tested(p: Tree): Tree =
    p match
      case Trees.LiteralPat(_, span)                  => Trees.WildcardPat(span)
      case Trees.TuplePat(ps, span)                   => Trees.TuplePat(ps.map(tested), span)
      case Trees.DataVariantPat(q, v, ps, span)       => Trees.DataVariantPat(q, v, ps.map(_.map(tested)), span)
      case Trees.StructDestructurePat(n, fs, r, span) =>
        Trees.StructDestructurePat(n, fs.map((f, q) => f -> tested(q)), r, span)
      case other => other

  /** `k` given whether `s` matches the refutable parts of `p`: the literals at its top, in its tuples and in its
    * nested variant and struct patterns, and the variant of each nested variant pattern; `true` without a test where
    * there are none. An or-pattern is only at the top of a case, which [[matchExpr]] splits.
    */
  private def matches(p: Tree, s: Scrutinee, sc: Scope)(k: K): Expr =
    val Scrutinee(a, t) = s
    p match
      case Trees.LiteralPat(l: Trees.FloatLit, _) => unsupported(l.span, "a float literal pattern", k)
      case Trees.LiteralPat(l, _)                 => expr(l, sc)(v => equalValues(t, a, v)(k))
      case Trees.TuplePat(ps, _)                  =>
        allOf(fieldPats(ps, dataOf(t).fold(Nil)(_._2), t, p.span).map(field(a, _, sc)))(k)
      case v: Trees.DataVariantPat       => variantOf(v, s, sc)(k)
      case v: Trees.StructDestructurePat =>
        positional(v, t) match
          case d: Trees.DataVariantPat => variantOf(d, s, sc)(k)
          case _                       => k(Atom.BoolC(true))
      case _ => k(Atom.BoolC(true))

  /** `k` given whether `s`, a field, is of the variant `p` names and its fields match `p`'s: a `Switch` on the variant. */
  private def variantOf(p: Trees.DataVariantPat, s: Scrutinee, sc: Scope)(k: K): Expr =
    dataOf(s.tpe) match
      case Some((data, _)) if foreign(p, data) =>
        unsupported(p.span, represented(s.tpe), k)
      case Some((data, dargs)) =>
        val branches = byVariant(data, dargs) { (v, types) =>
          val parts = fieldPats(p.fields.getOrElse(Nil), types, s.tpe, p.span)
          if v == p.variant then allOf(parts.map(field(s.value, _, sc)))(Expr.Ret(_)) else Expr.Ret(Atom.BoolC(false))
        }
        val r = fresh("is", CType.Bool)
        Expr.Let(r, Rhs.Switch(s.value, branches), k(r))
      case None => unsupported(p.span, s"a variant pattern on a value of type ${symbols.render(s.tpe)}", k)

  /** [[matches]] for the field of `obj` that `f` meets; loaded only if its pattern holds a literal or a variant. */
  private def field(obj: Atom, f: FieldPat, sc: Scope)(k: K): Expr =
    if !Patterns.hasLiteral(f.pat) && !variantPattern(f.pat) then k(Atom.BoolC(true))
    else loadField(obj, f)(matches(f.pat, _, sc)(k))

  /** `body` given the field of `obj` that `f` meets, loaded into a fresh variable. */
  private[backend] def loadField(obj: Atom, f: FieldPat)(body: Scrutinee => Expr): Expr =
    val x = typed(fresh("f", ctype(f.tpe, f.pat.span)), f.tpe, f.pat.span)
    Expr.Let(x, Rhs.Field(obj, f.slot), body(Scrutinee(x, f.tpe)))

  /** `k` given the conjunction of `tests`, each tried only if those before it held. */
  private def allOf(tests: List[K => Expr])(k: K): Expr =
    tests match
      case Nil          => k(Atom.BoolC(true))
      case test :: rest =>
        test {
          case Atom.BoolC(true) => allOf(rest)(k)
          case flag             =>
            val r = fresh("all", CType.Bool)
            Expr.Let(r, Rhs.If(flag, allOf(rest)(Expr.Ret(_)), Expr.Ret(Atom.BoolC(false))), k(r))
        }
