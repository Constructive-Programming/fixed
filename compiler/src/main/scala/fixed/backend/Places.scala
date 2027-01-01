package fixed.backend

import fixed.ast.{Tree, Trees}
import fixed.core.*
import fixed.diagnostics.{DiagCode, Diagnostic}
import fixed.source.Span

/** Whether a value fits the type of the place it goes to, where a bound is that type (`spec/compilation_model.md` Rule
  * CM4.5).
  */
private[backend] trait Places:
  this: Lower =>

  /** `B005` where a value of type `value` meets a place of type `declared`, whose bound [[Representation]] gives another
    * type: the place would be read as what it does not hold. The result of a top-level `fn` has the type of its body by
    * now ([[fixed.typer.TyperPhase]]); a field, an element, a member's and a nested `fn`'s result do not.
    */
  private[backend] def fits(value: Type, declared: Type, sc: Scope, span: Span): Unit =
    def unlike(v: Type, p: Type): Boolean = (v, p) match
      case (_: (Type.IsBound | Type.CapRef | Type.TypeVar) | Type.NeverType, _) | (_, _: Type.TypeVar) => false
      case (Type.TypeRef(a, xs), Type.TypeRef(b, ys)) => a != b || xs.lazyZip(ys).exists(unlike)
      case (Type.TupleType(xs), Type.TupleType(ys))   => xs.lazyZip(ys).exists(unlike)
      case (_: Type.ArrowType, _: Type.ArrowType)     => false
      case _                                          => v != p
    if declared.unresolved && unlike(value, typeAt(declared, sc)) then
      val (v, d) = (symbols.render(value), symbols.render(declared))
      problems += problem(
        DiagCode.B005,
        span,
        s"a value of type $v where the type is `$d` is not supported by the backend slice yet: write `$v` as the type"
      )

  /** `E064` for each choice point the program meets whose candidates give different results, when nothing chooses one
    * (`spec/type_system.md` Rule 6.5.5.a): a variant built or matched with a field of its bound, or a top-level `fn`
    * whose body leaves its anonymous result to selection. Reported before lowering, so no `B005` repeats it.
    */
  private[backend] lazy val unchosen: List[Diagnostic] =
    def fields(data: SymbolId, name: String) =
      symbols.variantsOf(data).find(_.name == name).toList.flatMap(v => symbols.fieldsOf(v.id).map(_.info))
    def variant(t: Tree, name: String) = unit.typeOf(t).toList.flatMap {
      case Type.TypeRef(data, _) => fields(data, name)
      case _                     => Nil
    }
    val met = unit.items.flatMap(Trees.subtrees).flatMap {
      case s: Trees.StaticCall     => variant(s, s.method).map(_ -> s.span)
      case p: Trees.DataVariantPat => variant(p, p.variant).map(_ -> p.span)
      case f: Trees.FnDecl         => f.body.flatMap(unit.typeOf).map(_ -> f.span).toList
      case _                       => Nil
    }
    met.map((t, span) => (t, span, represent.undecided(t))).filter(_._3.nonEmpty).distinctBy(_._1).map {
      (t, span, cs) =>
        problem(
          DiagCode.E064,
          span,
          s"the candidates of `${symbols.render(t)}` give different results (${cs.map(_.name).mkString(", ")}), and the " +
            "program does not choose one: build its values from one type, pin one in the lock file, or require a " +
            "capability that only one of them has"
        )
    }

  /** [[fits]] for each value that `body` returns at the result type `declared`. */
  private[backend] def returned(body: Option[Tree], declared: Type, sc: Scope): Unit =
    body.toList.flatMap(fixed.typer.Ranges.tails).foreach(t => fits(typeOf(t, sc), declared, sc, t.span))
