package fixed.backend

import fixed.core.{SymbolId, Type}
import fixed.typer.Members

/** Operations on typer types that lowering and the generated members share. */
object TypeOps:

  /** The parameter types and the result type of a declared function type. */
  def signature(info: Type): (List[Type], Type) =
    info match
      case Type.ArrowType(lhs, r, _) => (Members.params(lhs), r)
      case other                     => (Nil, other)

  /** Whether declared parameter type `t` is an anonymous bound (`is Folding of String`). */
  def anonymous(t: Type): Boolean =
    t match
      case _: Type.IsBound | _: Type.CapRef => true
      case _                                => false

  /** Replace type parameters by their concrete types. */
  def subst(t: Type, sigma: Map[SymbolId, Type]): Type = t.substituted(sigma)

  /** Match a declared signature against a concrete type, solving the declared type parameters. */
  def solve(
      params: Set[SymbolId],
      declared: Type,
      concrete: Type,
      acc: Map[SymbolId, Type],
      boundsOf: SymbolId => List[Type] = _ => Nil,
      argsOf: (Type, SymbolId) => List[List[Type]] = (_, _) => Nil
  ): Map[SymbolId, Type] =
    def step(a: Map[SymbolId, Type], dc: (Type, Type)) = solve(params, dc._1, dc._2, a, boundsOf, argsOf)
    declared match
      case Type.TypeRef(p, Nil) if params(p) =>
        /** A parameter's bound arguments (`C is Folding of A`) are those the first of the type's
          * satisfactions that writes them all gives the capability (`argsOf`), else its element arguments.
          */
        val elements = (boundsOf(p), concrete) match
          case (List(Type.CapRef(cap, as)), Type.TypeRef(_, cs)) if as.nonEmpty =>
            argsOf(concrete, cap).find(_.sizeIs == as.size)
              .orElse(Option.when(cs.sizeIs >= as.size)(cs.takeRight(as.size)))
              .fold(Nil)(as.zip)
          case _ => Nil
        val withP = if acc.contains(p) then acc else acc.updated(p, concrete)
        elements.foldLeft(withP)(step)
      case _ if declared.ordinal == concrete.ordinal =>
        declared.children.zip(concrete.children).foldLeft(acc)(step)
      case _ => acc

  /** `t` with each type that is a key of `by` replaced by its value. */
  def replaceAll(t: Type, by: Map[Type, Type]): Type = fixed.typer.Members.replaced(t, by)

  /** Whether `t` mentions type `self` anywhere. */
  def mentions(t: Type, self: Type): Boolean = t == self || t.children.exists(mentions(_, self))
