package fixed.typer

import fixed.core.{SymKind, SymbolId, Type, render}
import fixed.typer.Typer.show
import fixed.util.{DiagCode, Span}

/** The errors of [[Typer.requireBound]] that name the bound or the declaration to write. */
private[typer] object MissingBounds:

  /** `T010`: `clone` on a concrete type that is not `Clone`; a data type has it only on request, and
    * with it only where its arguments have it. The hint names the type to declare it for: the type
    * itself, or the first argument, going inward through types that declare it, that lacks it.
    */
  def notCloned(s: TyperState, t: Type, cap: SymbolId, span: Span): TyperState =
    def declares(u: Type) = u match
      case Type.TypeRef(id, _) => Satisfaction.declared(s, Type.TypeRef(id, Nil), cap)
      case _: Type.TupleType   => true
      case _                   => false
    def solved(u: Type) = s.unifier.resolve(u) match
      case Type.TypeVar(_) | Type.AppliedVar(_, _) => false
      case _                                       => true
    def lacking(u: Type): Type =
      if !declares(u) then u
      else u.children.filter(solved).find(Satisfaction.holds(s, _, cap, Nil).isEmpty).fold(u)(lacking)
    val zonked = s.unifier.zonk(t)
    val culprit = lacking(zonked)
    val hint = culprit match
      case Type.TypeRef(id, _) if !declares(culprit) && s.symbols.dataNamed(s.symbols(id).name).contains(id) =>
        val where = if culprit == zonked then "declare it: " else s"${show(s, culprit)} inside it does not; declare "
        Some(s"$where`${s.symbols(id).name} satisfies Clone`")
      case _ => None
    s.error(DiagCode.T010, span, s"${show(s, t)} does not satisfy Clone", hint)

  /** `T022`, with the bound written out as the hint: on `param` (the type parameter or anonymous
    * bound that lacks it, `c.value` itself or a type inside it), or, for `self` in a capability's
    * own default body, on the capability's `extends` clause.
    */
  def missingBound(s: TyperState, c: BoundCheck, param: Type): TyperState =
    val r = s.symbols.render
    def written(bounds: List[Type]) = (bounds :+ Type.CapRef(c.cap, Nil)).map(r).mkString(" + ")
    def declared(id: SymbolId) = s.symbols(id).info match
      case Type.IsBound(bs) => bs
      case _                => Nil
    val hint = param match
      case Type.TypeRef(id, _) if Members.anonymousParam(s, id) => s"`is ${written(declared(id))}`"
      case Type.TypeRef(id, _)                                  =>
        val (param, owner) = (s"${s.symbols(id).name} is ${written(declared(id))}", s.symbols(s.symbols(id).owner))
        owner.kind match
          case SymKind.Data                          => s"`data ${owner.name} of ($param)`"
          case SymKind.Method | SymKind.StaticMethod =>
            s"`$param` in the signature of `${s.symbols(owner.owner).name}.${owner.name}`"
          case _ => s"`$param`"
      case Type.IsBound(List(Type.CapRef(cap, _, _))) if cap == c.owner =>
        s"`cap ${s.symbols(cap).name} extends ${written(declared(cap))}`"
      case Type.IsBound(bs) => s"`is ${written(bs)}`"
      case other            => s"`is ${written(List(other))}`"
    s.error(
      DiagCode.T022,
      c.span,
      s"`${c.op}` on a value of type ${show(s, c.value)} needs the bound `${s.symbols(c.cap).name}`" +
        (if param == c.value then "" else s" on ${show(s, param)}"),
      Some(s"write the bound: $hint")
    )
