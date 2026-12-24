package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, Steady, SymbolId}

/** The size of what a `fold` passes from step to step (`spec/effects.md` Rule E3.6.e.9): where each step returns a value
  * of the size of the one it got, every one, and the result, has the size of the value the `fold` starts from. This holds of
  * the `fold` of every type, whose result type is a variable: it has no other value to return. A round finds it of a step
  * once its body is typed, and the next round's goals in the body take it ([[BuilderFacts]]).
  */
object Folds:
  /** What `fold` `t` starts from, and its step with the name of the parameter for what it passes on. */
  def start(s: TyperState, t: Trees.MethodCall): Option[(Tree, (Trees.LambdaExpr, String))] =
    s.memberOf(t).flatMap((cap, member) => step(cap, member, t))

  private def step(cap: String, member: String, t: Trees.MethodCall) = (cap, member, t.args) match
    case ("Folding", "fold", Some(List(init, l @ Trees.LambdaExpr(List(x, _), _, _))))      => Some(init -> (l, x.name))
    case ("Folding", "foldRight", Some(List(init, l @ Trees.LambdaExpr(List(_, x), _, _)))) => Some(init -> (l, x.name))
    case _                                                                                  => None

  /** The context of the arguments of call `t`, a `fold` whose steps the round before found to keep the size. */
  def passing(s: TyperState, origin: Resolution, t: Trees.MethodCall)(using ctx: Context): Context =
    val found =
      for
        relied <- s.known.steady.get(t.span)
        case Resolution.CapMember(c, m) <- Some(origin)
        (init, (l, x)) <- step(s.symbols.preludeName(c), s.symbols(m).name, t)
      yield (l, x, Steady(init, ctx.local, relied))
    ctx.copy(folding = found)

  /** What lambda `t` passes on, if it is the step of such a `fold`, with its value of `inner`'s scope. */
  def accumulator(t: Trees.LambdaExpr, inner: Context)(using ctx: Context): Option[(SymbolId, Steady)] =
    ctx.folding.filter(_._1 eq t).flatMap((_, x, st) => inner.local.get(x).map(_ -> st))

  /** `s` with `fold` `t` where its steps keep the size, or both sides, of what they get. The proof takes nothing the round
    * before found of this `fold`, so that a round's find does not depend on it.
    */
  def folded(s: TyperState, t: Trees.MethodCall): TyperState =
    val kept =
      for
        (_, (l, x)) <- start(s, t)
        at <- s.contextOf(l.body)
        acc <- at.local.get(x)
        passed = s.unifier.resolve(s.symbols(acc).info)
        found = Ranges.measuresOf(s, passed).map(m =>
          RangeGoal(s, at.copy(steady = at.steady - acc), None, l.body.span, arrays = true, branches = true)
            .keeps(l.body, x, m)
        )
        if found.nonEmpty && found.forall(_.isDefined)
      yield found.flatten.flatten.distinct
    kept.fold(s)(calls => s.copy(steady = s.steady.updated(t.span, calls)))
