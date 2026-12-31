package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.Type
import fixed.diagnostics.DiagCode
import fixed.source.Span

/** Which of several members of one name a use takes (`spec/type_system.md` Rule 6.2.b). */
private[typer] object Choice:

  /** The candidate that a use with `args` takes, and its typing by `attempt` (from the state `s` the candidates were
    * found in): in the first tier that has one, the one candidate whose parameter types accept the arguments, typed
    * without the expected result. Several there that the receiver's bound merges (`merges`, step 2) are one member, and
    * the first declared is taken, whatever the order of the sum; several else are `E067`, of type `!` so that no
    * member's result is taken; none in any tier, the first candidate's errors.
    *
    * The winner is typed last, so that the type table holds its typing of the arguments. An argument is typed once
    * where it can be, since a lambda in a lambda is typed again with each typing of the outer one: a candidate that no
    * typing can make [[fits]] is not tried, and the last one tried is not typed again.
    */
  def choose(
      s: TyperState,
      candidates: List[Members.Candidate],
      args: Option[List[Tree]],
      span: Span,
      merges: Merges.Items = Nil
  )(attempt: Members.Candidate => (TyperState, Type)): (Members.Candidate, (TyperState, Type)) =
    val first = candidates.head
    if candidates.sizeIs == 1 then (first, attempt(first))
    else
      val possible = Some(candidates.filter(fits(_, args.toList.flatten))).filter(_.nonEmpty).getOrElse(candidates)
      val tried = LazyList.from(possible.groupBy(_.tier).toList.sortBy(_._1)).map(_._2.map(c => c -> attempt(c)))
      def again(c: Members.Candidate, last: (Members.Candidate, (TyperState, Type))) =
        c -> (if c eq last._1 then last._2 else attempt(c))
      tried.map(all => all.filter(_._2._1.typeErrors == s.typeErrors) -> all.last).find(_._1.nonEmpty) match
        case Some((List((c, _)), last)) => again(c, last)
        case Some((accepted, _))        =>
          val cs = accepted.map(_._1)
          val (s1, t) = attempt(cs.head)
          (cs.head, merged(s1, cs, merges).fold((ambiguous(s1, cs, span), Type.NeverType))(_ -> t))
        case None => again(first, tried.last.last)

  /** Whether each lambda of `args` has as many parameters as the function type that `c` has in its place; the types of
    * two functions of different numbers of parameters are never one.
    */
  private def fits(c: Members.Candidate, args: List[Tree]): Boolean =
    val (s, member) = c()
    s.unifier.resolve(member) match
      case Type.ArrowType(lhs, _, _) =>
        Members.params(lhs).zip(args).forall {
          case (p, l: Trees.LambdaExpr) =>
            s.unifier.resolve(p) match
              case Type.ArrowType(Type.TupleType(ps), _, _) => ps.sizeIs == l.params.size
              case _                                        => true
          case _ => true
        }
      case _ => true

  /** Several candidates `cs` accept the arguments: the state with the merge items used where `merges` join them into
    * one member (step 2 of Rule 6.2.b); none where they do not (`E067`).
    */
  private def merged(s: TyperState, cs: List[Members.Candidate], merges: Merges.Items): Option[TyperState] =
    val ids = cs.map(_.origin).collect { case Resolution.CapMember(_, m) => s.members.identity(m) }
    Option.when(ids.size == cs.size)(ids).flatMap(Merges.joined(_, merges)).map(used =>
      s.copy(mergesUsed = s.mergesUsed ++ used)
    )

  /** `E067`: the members `cs` all answer to one name at this use, and the arguments do not choose
    * one. The hint names the ways out: a qualified call where the members' capabilities differ, a
    * block that renames one in the bound, and a merge item in the bound (Rule 6.2.g).
    */
  private def ambiguous(s: TyperState, cs: List[Members.Candidate], span: Span): TyperState =
    val (name, first) = (cs.head.called, cs.head.cap)
    val caps = cs.map(_.cap.takeWhile(_ != ' '))
    val block = s"rename one in a block of the bound (`{$first ${cs.head.member} -> other}`)"
    val hint =
      if caps.distinct.sizeIs == cs.size then
        val qualified = caps.map(c => s"`$c.$name(x, …)`").mkString(" or ")
        s"qualify the call ($qualified), or $block, or merge them in a block of the bound " +
          s"(`{${caps.last} $name == ${caps.head}.$name}`) where they are equivalent"
      else block
    s.error(
      DiagCode.E067,
      span,
      s"`$name` names ${cs.size} members here, and the arguments do not choose between them: " +
        cs.map(_.shown).mkString(", "),
      Some(hint)
    )
