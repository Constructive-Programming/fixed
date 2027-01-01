package fixed.backend

import fixed.core.{SymbolId, SymbolTable, Type}
import fixed.typer.Members

/** Operations on typer types that lowering and the generated members share. */
object TypeOps:

  /** Whether function `id` has a type parameter, declared or implicit ([[Callees.baselineOf]]). */
  def polymorphic(symbols: SymbolTable, id: SymbolId): Boolean =
    symbols.typeParamsOf(id).nonEmpty || signature(symbols(id).info)._1.exists(anonymous)

  /** Whether type parameter `p` of a function or a member is a variable of its effect row: it stands for no type. */
  def rowVariable(symbols: SymbolTable, p: SymbolId): Boolean =
    def named(t: Type): Boolean =
      (t match
        case Type.ArrowType(_, _, fx) => fx.effects.exists(_.sym == p)
        case _                        => false
      ) || t.children.exists(named)
    named(symbols(symbols(p).owner).info)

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
        val elements = concrete match
          case Type.TypeRef(_, cs) =>
            boundsOf(p).collect {
              case Type.CapRef(cap, as, _) if as.nonEmpty =>
                argsOf(concrete, cap).find(_.sizeIs == as.size)
                  .orElse(Option.when(cs.sizeIs >= as.size)(cs.takeRight(as.size)))
                  .fold(Nil)(as.zip)
            }.flatten
          case _ => Nil
        val withP = if acc.contains(p) then acc else acc.updated(p, concrete)
        elements.foldLeft(withP)(step)
      case _ if declared.ordinal == concrete.ordinal =>
        declared.children.zip(concrete.children).foldLeft(acc)(step)
      case _ => acc
