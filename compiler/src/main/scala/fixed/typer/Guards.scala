package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, SymKind, SymbolId, Type}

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

  /** A `match`'s scrutinee of type `t`, and the binding it is, if it is one. */
  final case class Scrutinee(t: Type, root: Option[SymbolId])

  object Scrutinee:
    /** `scrutinee` of type `t`, read in `outer`. */
    def of(s: TyperState, scrutinee: Tree, t: Type)(using outer: Context): Scrutinee =
      val root = Trees.bare(scrutinee) match
        case Trees.Ident(n, _) =>
          outer.lookup(n).filter(id => Set(SymKind.Local, SymKind.ValueParam)(s.symbols(id).kind))
        case _ => None
      Scrutinee(t, root)

  /** `ci`, the context of a case with pattern `pat` on `sc`, with its binders as paths of the scrutinee binding. */
  def paths(s: TyperState, sc: Scrutinee, pat: Tree, ci: Context): Context =
    val named = sc.root.toList.flatMap { d =>
      pat match
        case Trees.BinderPat(n, _)   => ci.lookup(n).map(_ -> (d, "")).toList
        case p: Trees.DataVariantPat =>
          variant(s, p, sc.t)(using ci).toList.flatMap { v =>
            val within = if only(s, sc.t) then "" else s"/${v.name}"
            p.fields.getOrElse(Nil).zip(s.symbols.fieldsOf(v.id).toList).collect {
              case (Trees.BinderPat(n, _), f) => ci.lookup(n).map(_ -> (d, s"$within.${f.name}"))
            }.flatten
          }
        case _ => Nil
    }
    ci.copy(paths = ci.paths ++ named)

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
