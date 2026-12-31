package fixed.typer

import fixed.ast.Tree
import fixed.ast.Trees.Ident
import fixed.core.{SymbolId, Type}
import fixed.prover.{Formula, Prover, VarType}
import fixed.source.Span
import fixed.typer.Ranges.{sizeOf, sizeType}

/** The refinements read by one range goal, in the scope of each argument. */
final private[typer] class GoalClaims(s: TyperState, goal: RangeGoal, accepted: Span => Boolean):
  import goal.{bound, fresh, intType, operand, size}

  /** What `m` claims of the value `self`: its refinements, their arguments those of the call, or the parameters. A name
    * with no type is a parameter of the body that satisfies a member ([[MemberFacts.implementing]]). `at`: the code of
    * the value and its scope, for a refinement of a value known by a bound ([[Refinements.sized]]).
    */
  def claim(
      m: Met,
      self: Invariants.Value,
      at: Option[(Tree, Map[String, SymbolId])] = None
  ): Either[String, List[Formula]] =
    def argument(p: SymbolId) =
      val (a, scope) = m.args.find(_._1 == p).fold(named(p))((_, a, scope) => (a, scope))
      (Refinements.measuredAs(s, m, p), a) match
        case (ms @ _ :: _, _)                        => measuring(a, scope, ms, s.symbols(p).info, indexType(m))
        case (_, Ident(n, _)) if s.typeOf(a).isEmpty => scope.get(n).fold(Invariants.Value.Unknown)(bound)
        case _                                       => operand(a, scope)
    Prover.all(m.refinements.map { r =>
      val measured = Refinements.sized(s, r).zip(at).map { case (t, (a, scope)) =>
        measuring(a, scope, Ranges.measuresOf(s, t), t, indexType(m))
      }
      Refinements.claim(s, r, measured.getOrElse(self), argument, accepted)
    })

  /** `a` by its size or its sides, `measures`: a size is of the type that `t` says, or of `index`. */
  def measuring(
      a: Tree,
      scope: Map[String, SymbolId],
      measures: List[String],
      t: Type,
      index: VarType
  ): Invariants.Value =
    def part(m: String, vt: VarType) = size(a, m, scope, vt).getOrElse(fresh(vt))
    measures match
      case List(`sizeOf`) => Invariants.Value.Sized(part(sizeOf, sizeType(s, t).getOrElse(index)))
      case both           => Invariants.Value.Data("", both.map(m => m -> Invariants.Value.Num(part(m, VarType.U64))))

  def named(id: SymbolId): (Tree, Map[String, SymbolId]) =
    val n = s.symbols(id).name
    Ident(n, Span.NoSpan) -> Map(n -> id)

  /** The type of the size of the receiver of the member call that met `m`: that of the refined index. */
  private def indexType(m: Met): VarType =
    m.args.find((p, _, _) => s.symbols.refinementsOf(p).nonEmpty).flatMap((_, i, _) => intType(i)).getOrElse(
      VarType.U64
    )
