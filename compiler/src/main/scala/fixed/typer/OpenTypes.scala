package fixed.typer

import fixed.ast.Tree
import fixed.core.{Type, TypeF}
import fixed.source.Span

/** Types not known yet where the typer needs them: that of `0` in `xs.fold(0, (acc, x) -> acc + x)`. What rests on one
  * waits for the next round, which starts from what this one solved (`spec/effects.md` Rule E3.6.e). What no round
  * solves is decided as if nothing were known of it.
  */
private[typer] object OpenTypes:

  /** `s` where `ty`, the type of what stands at `at`, is the one the round before solved, if not known here. One of a
    * function is not taken: the effects of its row may be fewer in this round.
    */
  def known(s: TyperState, at: Span, ty: Type): TyperState = s.unifier.resolve(ty) match
    case v: Type.TypeVar =>
      val noted = s.copy(open = (at, v) :: s.open)
      s.solved.get(at).filter(t => Typer.concrete(t) && !Rows.within(s, t))
        .flatMap(noted.tryUnify(v, _)).getOrElse(noted)
    case _ => s

  def of(s: TyperState, t: Tree): Option[Type] = s.typeOf(t).map(of(s, t.span, _)).orElse(s.solved.get(t.span))

  def of(s: TyperState, at: Span, ty: Type): Type = s.unifier.resolve(ty) match
    case v: Type.TypeVar => s.solved.getOrElse(at, v)
    case known           => known

  /** Whether `ty`, the type of what stands at `at`, is not known here and may be in the next round. */
  def waits(s: TyperState, at: Span, ty: Type): Boolean = s.unifier.resolve(ty) match
    case _: Type.TypeVar => !s.solved.contains(at)
    case _               => false

  /** The type that this round solved for each place, or a variable. The code of a generic lambda is typed at several
    * types: where one of those has members of its own, a bound stands for them.
    */
  def solved(s: TyperState): Map[Span, Type] =
    s.open.groupMap(_._1)((_, v) => s.unifier.zonk(v)).map { (at, tys) =>
      at ->
        (tys.distinct match
          case List(ty) if !ty.any { case _: TypeF.TypeVarF => true } => ty
          case more if more.exists(Ranges.requirement(s, _))          => Type.IsBound(Nil)
          case _                                                      => Type.TypeVar(-1))
    }
