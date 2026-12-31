package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.*

/** The guard of an earlier `match` case as a premise of a later case's range goals (owner's decision of 2026-11-30,
  * item 8; `spec/effects.md` Rule E3.6.d, item 2): a later case holds that the earlier pattern did not match or its
  * guard was false. Built where the premise can be written soundly: the earlier pattern is a wildcard or a binder, or a
  * variant whose fields are binders or wildcards and which the later case's pattern is (or which is its type's only
  * variant); a literal's is [[Patterns]]' `scrutinee != lit` with the guard. Binders are read as paths of the
  * scrutinee, where it is a binding: a binder as the scrutinee, a variant's field binder as that variant's field of it,
  * one variable for every case that binds it and, for a type of one variant, for a field read (`d.k`,
  * [[Context.paths]]). Any other earlier guarded case gives no premise.
  */
object Guards:

  /** An earlier guarded case: its pattern, its guard, and the scope the guard was typed in. */
  final case class Earlier(pattern: Tree, guard: Tree, scope: Map[String, SymbolId])

  /** A `match`'s scrutinee of type `t`, and the binding that it is or is a field of, if it is one. */
  final case class Scrutinee(t: Type, root: Option[(SymbolId, Path)])

  object Scrutinee:
    /** `scrutinee` of type `t`, read in `outer`. */
    def of(s: TyperState, scrutinee: Tree, t: Type)(using outer: Context): Scrutinee =
      def part(e: Tree): Option[(SymbolId, Path)] = Trees.bare(e) match
        case Trees.Ident(n, _) =>
          outer.lookup(n).filter(id => Set(SymKind.Local, SymKind.ValueParam)(s.symbols(id).kind)).map(_ -> Nil)
        case m: Trees.MethodCall =>
          for
            step <- Origins.field(s, m)
            (root, path) <- part(m.receiver)
            of <- s.typeOf(m.receiver)
          yield (root, path :+ (step -> of))
        case _ => None
      Scrutinee(t, part(scrutinee))

  /** `ci`, the context of code after pattern `pat` took `sc` apart, with its binders as paths of the scrutinee binding. */
  def paths(s: TyperState, sc: Scrutinee, pat: Tree, ci: Context): Context =
    val named = sc.root.toList.flatMap((root, path) =>
      parts(s, pat, sc.t)(using ci).map((id, more) => id -> (root -> (path ++ more)))
    )
    ci.copy(paths = ci.paths ++ named)

  /** The names that pattern `p` of a value of type `t` binds, each with where the part it names stands in the value. */
  def parts(s: TyperState, p: Tree, t: Type)(using ctx: Context): List[(SymbolId, Path)] =
    def within(variant: Option[SymbolId], size: Int, ps: List[(Tree, Int)]) = ps.flatMap((q, i) =>
      parts(s, q, s.typeOf(q).getOrElse(Type.NeverType)).map((id, path) =>
        id -> ((Origins.Step(variant, i, size) -> t) :: path)
      )
    )
    p match
      case Trees.BinderPat(n, _)   => ctx.lookup(n).map(_ -> Nil).toList
      case Trees.TuplePat(ps, _)   => within(None, ps.size, ps.zipWithIndex)
      case v: Trees.DataVariantPat =>
        val ps = v.fields.getOrElse(Nil)
        variant(s, v, t).toList.flatMap(found => within(Some(found.id), ps.size, ps.zipWithIndex))
      case Trees.StructDestructurePat(_, ps, _, _) =>
        Ranges.dataType(s, t).flatMap(s.symbols.variantsOf(_).nextOption()).toList.flatMap { v =>
          val names = s.symbols.fieldsOf(v.id).map(_.name).toList
          within(Some(v.id), names.size, ps.map((n, q) => q -> names.indexOf(n)))
        }
      case _ => Nil

  /** The premises `earlier` gives a case with pattern `pat` on a scrutinee of type `t`, each with its scope. */
  def premises(s: TyperState, earlier: List[Earlier], pat: Tree, t: Type)(using
      Context
  ): List[(Tree, Map[String, SymbolId])] =
    earlier.filter(e => covers(s, e.pattern, pat, t)).map(e =>
      Trees.UnaryOp(Trees.UnaryOperator.Not, e.guard, e.guard.span) -> e.scope
    )

  /** Whether earlier pattern `p` matches every value that later pattern `q` matches, binding only names. */
  private def covers(s: TyperState, p: Tree, q: Tree, t: Type)(using Context): Boolean = p match
    case _: Trees.WildcardPat | _: Trees.BinderPat => true
    case vp: Trees.DataVariantPat if flat(vp)      =>
      variant(s, vp, t).isDefined &&
      (only(s, t) ||
        (q match
          case vq: Trees.DataVariantPat => variant(s, vq, t).map(_.id) == variant(s, vp, t).map(_.id)
          case _                        => false))
    case _ => false

  /** A variant pattern whose fields are binders or wildcards. */
  private def flat(p: Trees.DataVariantPat): Boolean = p.fields.getOrElse(Nil).forall {
    case _: Trees.BinderPat | _: Trees.WildcardPat => true
    case _                                         => false
  }

  /** The variant `p` names, of the data type it is read as: on a value typed by bounds (`u8.parse(s)`), the one its
    * qualifier names.
    */
  private def variant(s: TyperState, p: Trees.DataVariantPat, t: Type)(using Context): Option[fixed.core.Denotation] =
    Patterns.patternData(s, p, t).flatMap(s.symbols.variantsOf(_).find(_.name == p.variant))

  /** Whether `t` is a data type of one variant, whose field a field read names (`d.k`). */
  private def only(s: TyperState, t: Type): Boolean = Patterns.dataOf(s, t).exists(s.symbols.variantsOf(_).size == 1)
