package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, Steady, SymKind, SymbolId, Type}

/** The size of what a `fold` passes from step to step (`spec/effects.md` Rule E3.6.e.9): where each step returns a value
  * of the size of the one the `fold` starts from if it got one, every one, and the result, has that size. This holds of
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

  /** The context of the arguments of call `t` of a derived `fold` or `para` on a value of type `of`: each lambda for a
    * variant takes the fields of a value of that variant, whose invariants its body knows as a case of a `match` does
    * (`spec/effects.md` Rule E3.6.d, item 2). A parameter for what a recursive field was folded to is no field.
    */
  def taking(s: TyperState, origin: Resolution, of: Type, t: Trees.MethodCall)(using
      ctx: Context
  ): (TyperState, Context) = origin match
    case Resolution.DerivedFold(data, form) =>
      val (table, value) = s.symbols.enter("self", ctx.owner, SymKind.Local, of, t.span)
      val variants = s.symbols.variantsOf(data).toList
      val cases = variants.zip(t.args.toList.flatten).map { (v, step) =>
        val within = if variants.sizeIs == 1 then "" else s"/${v.name}"
        val paths = s.symbols.fieldsOf(v.id).toList.flatMap { f =>
          val path = Some(s"$within.${f.name}")
          if Members.foldedSelf(s.symbols, data, f.info, Type.UnitType) == f.info then List(path)
          else if form == Paras.Form.Fold then List(None)
          else List(path, None)
        }
        (step, value, paths)
      }
      (s.copy(symbols = table), ctx.copy(cases = cases))
    case _ => (s, ctx)

  /** The parameters of lambda `t` that are fields of the value a derived `fold` takes apart, each as its path. */
  def fields(t: Trees.LambdaExpr, inner: Context)(using ctx: Context): Map[SymbolId, (SymbolId, String)] =
    ctx.cases.filter(_._1 eq t).flatMap((_, value, paths) =>
      t.params.zip(paths).flatMap((p, path) => inner.local.get(p.name).zip(path.map(value -> _)))
    ).toMap

  /** What lambda `t` passes on, if it is the step of such a `fold`, with its value of `inner`'s scope. */
  def accumulator(t: Trees.LambdaExpr, inner: Context)(using ctx: Context): Option[(SymbolId, Steady)] =
    ctx.folding.filter(_._1 eq t).flatMap((_, x, st) => inner.local.get(x).map(_ -> st))

  /** `s` with `fold` `t` where its steps keep the size, or both sides, of what it starts from: an induction, whose step
    * may take what it gets to have them. The proof takes nothing the round before found of this `fold`, so that a round's
    * find does not depend on it.
    */
  def folded(s: TyperState, t: Trees.MethodCall)(using ctx: Context): TyperState =
    val kept =
      for
        (init, (l, x)) <- start(s, t)
        at <- s.contextOf(l.body)
        acc <- at.local.get(x)
        passed = s.unifier.resolve(s.symbols(acc).info)
        found = Ranges.measuresOf(s, passed).map(m =>
          val from = at.copy(steady = at.steady.updated(acc, Steady(init, ctx.local, Nil)))
          RangeGoal(s, from, None, l.body.span, arrays = true, branches = true).keeps(l.body, x, m)
        )
        if found.nonEmpty && found.forall(_.isDefined)
      yield found.flatten.flatten.distinct
    kept.fold(s)(calls => s.copy(steady = s.steady.updated(t.span, calls)))
