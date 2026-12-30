package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, Steady, SymKind, SymbolId, Type}
import fixed.prover.VarType
import fixed.util.Span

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

  /** The sizes and sides that a `fold` may keep of a value of type `t`, each with its type: its own, or those of the
    * fields of a data type of one variant, `re.width`, and of the data in them. The sides that a program's grid type
    * gives itself are none of a field.
    */
  def parts(s: TyperState, t: Type, within: Set[SymbolId] = Set.empty): List[(String, VarType)] =
    val vt = Ranges.sizeType(s, t).getOrElse(VarType.U64)
    (Ranges.measuresOf(s, t), Ranges.dataType(s, t).filterNot(within)) match
      case (Nil, Some(d)) if s.symbols.variantsOf(d).size == 1 =>
        val sigma = s.unifier.resolve(t) match
          case Type.TypeRef(_, args) => s.symbols.typeParamsOf(d).zip(args).toMap
          case _                     => Map.empty
        for
          v <- s.symbols.variantsOf(d).toList
          f <- s.symbols.fieldsOf(v.id)
          of = f.info.substituted(sigma) if !Ranges.ofGrid(s, Ranges.dataType(s, of), "width")
          (m, vt) <- parts(s, of, within + d)
        yield s"${f.name}.$m" -> vt
      case (ms, _) => ms.map(_ -> vt)

  /** [[parts]] of the fields alone. */
  def fieldParts(s: TyperState, t: Type): List[(String, VarType)] = parts(s, t).filter(_._1.contains('.'))

  /** What one induction found of the folds in its step, by their spans. */
  type Shown = scala.collection.mutable.Map[Span, Option[List[Tree]]]

  /** `s` with `fold` `t` where its steps keep the sizes it starts from. */
  def folded(s: TyperState, t: Trees.MethodCall)(using ctx: Context): TyperState =
    kept(s, t, ctx.local, Map.empty, scala.collection.mutable.Map.empty).fold(s)(calls =>
      s.copy(steady = s.steady.updated(t.span, calls))
    )

  /** The calls relied on to show that the steps of `fold` `t`, in `scope`, keep the size, or both sides, of what it
    * starts from, or those of its fields ([[parts]]): an induction, whose step may take what it gets to have them. The
    * proof takes nothing the round before found of this `fold`, so that a round's find does not depend on it. `outer`:
    * what the folds around `t` pass on, where this is part of their induction, which finds what it does of each `fold`
    * in it once, `shown`.
    */
  def kept(
      s: TyperState,
      t: Trees.MethodCall,
      scope: Map[String, SymbolId],
      outer: Map[SymbolId, Steady],
      shown: Shown
  ): Option[List[Tree]] = shown.getOrElseUpdate(
    t.span,
    for
      (init, (l, x)) <- start(s, t)
      at <- s.contextOf(l.body)
      acc <- at.local.get(x)
      from = at.copy(steady = at.steady ++ outer + (acc -> Steady(init, scope, Nil)))
      found = parts(s, s.symbols(acc).info).map((m, vt) =>
        RangeGoal(s, from, None, l.body.span, arrays = true, branches = true, inducing = Some(shown))
          .keeps(l.body, x, m, Some(vt))
      )
      if found.nonEmpty && found.forall(_.isDefined)
    yield found.flatten.flatten.distinct
  )
