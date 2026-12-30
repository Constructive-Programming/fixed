package fixed.backend

import fixed.ast.Tree
import fixed.core.*
import fixed.diagnostics.DiagCode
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

  /** [[fits]] for each value that `body` returns at the result type `declared`. */
  private[backend] def returned(body: Option[Tree], declared: Type, sc: Scope): Unit =
    body.toList.flatMap(fixed.typer.Ranges.tails).foreach(t => fits(typeOf(t, sc), declared, sc, t.span))
