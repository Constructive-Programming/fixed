package fixed.qtt

import fixed.core.{SymbolId, SymbolTable, Type}
import fixed.typer.Members

/** Which members that the compiler makes hold a result of the function they call while they call it again, so that an
  * abort has to clean it (Rule Q7.6.c.1). A `map` on `Maybe` holds none, nor does a `fold` of a list.
  */
final private[qtt] class Holding(symbols: SymbolTable):

  /** `map` over the last type parameter of `data`. */
  def map(data: SymbolId): Boolean = mapped(data, Set.empty)

  /** `fold` with a function for each variant of `data`, whose recursive fields are folded first. */
  def fold(data: SymbolId): Boolean = holds(data, _ == Members.declaredSelf(symbols, data), Set(data))

  /** Whether a recursive field of `data` is inside another type (`List of Self`). */
  def nested(data: SymbolId): Boolean =
    val self = Members.declaredSelf(symbols, data)
    symbols.declaredFields(data).flatten.exists(f => f != self && reaches(f, _ == self))

  private def mapped(data: SymbolId, seen: Set[SymbolId]): Boolean =
    val own = Members.declaredSelf(symbols, data) ::
      symbols.typeParamsOf(data).lastOption.map(Type.TypeRef(_, Nil)).toList
    holds(data, own.contains, seen + data)

  /** Whether a variant of `data` has several fields with a part that `made` names, or one inside a type whose `map` holds. */
  private def holds(data: SymbolId, made: Type => Boolean, seen: Set[SymbolId]): Boolean =
    symbols.declaredFields(data).map(_.filter(reaches(_, made))).exists {
      case List(f) => !made(f) && inner(f).exists((g, _) => !seen(g) && mapped(g, seen))
      case fs      => fs.nonEmpty
    }

  private def reaches(t: Type, made: Type => Boolean): Boolean = made(t) || inner(t).exists((_, a) => reaches(a, made))

  /** The type that a derived member maps through to reach the last argument of `t`, and that argument. */
  private def inner(t: Type): Option[(SymbolId, Type)] =
    Members.through(symbols, t).map((f, args) => f -> args.last)
