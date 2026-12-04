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
                () => fields(s.value, parts.map(f => f.copy(pat = tested(f.pat))), sc)(tail(c.body, _))
              )
            case p => (matches(p, s, sc), () => bindPattern(tested(p), s, sc)(tail(c.body, _)))
          test {
            case Atom.BoolC(true) => body()
            case flag             =>
              val out = fresh("case", rt)
              Expr.Let(out, Rhs.If(flag, body(), tryCases(rest, s, variant)), Expr.Ret(out))
          }
    if m.cases.exists(_.guard.isDefined) then unsupported(m.span, "`match` with guards", k)
    else
      expr(m.scrutinee, sc) { a =>
        val s = Scrutinee(a, t)
        dataOf(t) match
          case Some((data, _)) if m.cases.exists(c => foreign(c.pattern, data)) =>
            unsupported(m.span, s"a variant pattern of another type on a value represented by ${symbols.render(t)}", k)
          case Some((data, dargs)) =>
            val branches = symbols.variantsOf(data).toList.zipWithIndex.map { (v, tag) =>
              val variant = fieldTypes(data, dargs, v.id)
              tag -> tryCases(m.cases.filter(c => covers(c.pattern, v.name)), s, variant)
            }
            bind(Rhs.Switch(a, branches), m, sc)(k)
          case None if m.cases.exists(c => variantPattern(c.pattern)) =>
            /** A variant pattern on a type not known here (a function's bounded parameter in its baseline): only an
              * instance at a known type can tell the variants apart.
              */
            unsupported(m.span, s"a variant pattern on a value of type ${symbols.render(t)}", k)
          case None =>
            bind(Rhs.If(Atom.BoolC(true), tryCases(m.cases, s, Nil), Expr.Ret(Atom.UnitC)), m, sc)(k)
      }

  private def variantPattern(p: Tree): Boolean =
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
      case Trees.LiteralPat(_, span) => Trees.WildcardPat(span)
      case Trees.TuplePat(ps, span)  => Trees.TuplePat(ps.map(tested), span)
      case other                     => other

  /** `k` given whether `s` equals the literals of `p` at its top or in its tuples:
    * `true` without a test where there are none. A literal under an or-pattern or a nested variant
    * pattern is not tested here: [[bindPattern]] reports those patterns as `B005`.
    */
  private def matches(p: Tree, s: Scrutinee, sc: Scope)(k: K): Expr =
    val Scrutinee(a, t) = s
    p match
      case Trees.LiteralPat(l: Trees.FloatLit, _) => unsupported(l.span, "a float literal pattern", k)
      case Trees.LiteralPat(l, _)                 => expr(l, sc)(v => equalValues(t, a, v)(k))
      case Trees.TuplePat(ps, _)                  =>
        allOf(fieldPats(ps, dataOf(t).fold(Nil)(_._2), t, p.span).map(field(a, _, sc)))(k)
      case _ => k(Atom.BoolC(true))

  /** [[matches]] for the field of `obj` that `f` meets; loaded only if its pattern holds a literal. */
  private def field(obj: Atom, f: FieldPat, sc: Scope)(k: K): Expr =
    if !Patterns.hasLiteral(f.pat) then k(Atom.BoolC(true))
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
