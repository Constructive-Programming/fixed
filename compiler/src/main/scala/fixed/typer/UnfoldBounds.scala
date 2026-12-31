package fixed.typer

import fixed.ast.*
import fixed.core.*
import fixed.prover.*
import fixed.source.Span

import Lists.traverse
import Origins.{Found, Place, Scope, Step}
import UnfoldBounds.{Move, SeedBound}

/** Seed invariants of a layered `unfold` (`spec/effects.md` Rule E3.6.d, item 5): what its step keeps of each integer
  * in its seed, so that the range goals in the step prove the arithmetic on them.
  *
  * Each next seed is read as a [[Move]] of the integer. By induction on the depth, the integer stays on one side of
  * where it starts, or of the numbers that a next seed sets it to, plus the most that a move adds for each step before,
  * of which there are fewer than the limit. A next seed that is no move keeps that side where the prover shows that it
  * does not pass the integer it comes from ([[UnfoldTermination.keeps]]).
  *
  * `tree`: the code whose steps are read, `typed`. No bound rests on another: one that the round before found because of
  * a second one could take the place of that, and the rounds would not end.
  */
final private[typer] class UnfoldBounds(typed: TyperState, tree: Tree):
  private val s = typed.copy(known = typed.known.copy(unfoldBounds = Map.empty))
  private lazy val termination = UnfoldTermination(s, tree)
  private lazy val functions = Weights.Functions(s, tree)

  /** The bounds that hold in each step, a lambda, by its place. */
  def found: Map[Span, List[SeedBound]] =
    val bounds =
      for
        case t @ Trees.StaticCall(_, m, Some(args), _) <- Trees.subtrees(tree)
        how <- Unfolding.layered(m).toList
        case Type.TypeRef(data, _) <- s.typeOf(t).toList
        caller <- s.contextOf(t).toList
        case step: Trees.LambdaExpr <- Ranges.tails(args(how.step))
        seeds <- termination.layers(data, step.body).toList
        limit = Option.when(how.bounded)(args.head -> caller.local)
      yield step.span -> of(step, seeds, args(how.step - 1) -> caller.local, limit)
    bounds.filter(_._2.nonEmpty).toMap

  /** The bounds that `step` keeps, whose next seeds are `seeds`, from `start` on. */
  private def of(
      step: Trees.LambdaExpr,
      seeds: List[Tree],
      start: (Tree, Scope),
      limit: Option[(Tree, Scope)]
  ): List[SeedBound] =
    for
      seed <- s.contextOf(step.body).flatMap(at => step.params.headOption.flatMap(p => at.local.get(p.name))).toList
      (steps, t) <- termination.places.components(s.symbols(seed).info)
      vt <- Ranges.primitive(s, t, Map.empty).filter(_ != VarType.Bool).toList
      case Found.Code(init, scope) <- termination.places.at(start._1, start._2, steps).toList
      read = Reader(s, List(step), Place(Left(seed), steps), vt)
      first = read(init, scope).flatMap(_.number).toLeft(init -> scope)
      moves = seeds.traverse(e => s.contextOf(e).flatMap(at => read(e, at.local, steps)))
      op <- List(CmpOp.Le, CmpOp.Ge)
      (base, rise) <- moves.flatMap(UnfoldBounds.kept(op, first, _, vt)).filter(_._2 == 0 || limit.isDefined)
        .orElse(Option.when(termination.keeps(step, seeds, steps, op))(first -> BigInt(0)))
    yield SeedBound(steps.map(Origins.spelled(s, _)).mkString, vt, op, base, rise, limit.filter(_ => rise != 0))

  /** Reads values as moves of `own`, an integer of type `vt` in the seed; `within`: the code that the names are from. */
  final private class Reader(s: TyperState, within: List[Tree], own: Place, vt: VarType):
    private val places = Origins(s, within)

    /** What `t` in `scope` has at `steps`. */
    def apply(t: Tree, scope: Scope, steps: List[Step] = Nil): Option[Move] =
      t match
        case _ if places.of(t, scope).exists(p => p.copy(steps = p.steps ++ steps) == own) => Some(Move(1, 0, 0))
        case Trees.Ascribed(a, _, _)                                                       => apply(a, scope, steps)
        case _: Trees.Ident                               => s.letOf(t, scope).flatMap(apply(_, _, steps))
        case Trees.IntLit(v, _)                           => Some(Move(0, v, v))
        case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, _) => apply(a, scope).map(_ * -1)
        case Trees.BinOp(op, a, b, _)                     => (op, apply(a, scope), apply(b, scope)) match
            case (Trees.BinOperator.Add, Some(x), Some(y)) => Some(x + y)
            case (Trees.BinOperator.Sub, Some(x), Some(y)) => Some(x + y * -1)
            case (Trees.BinOperator.Mul, Some(x), Some(y)) => y.number.map(x * _).orElse(x.number.map(y * _))
            case (Trees.BinOperator.Mod, _, Some(y))       => y.number.filter(_ > 0).flatMap(remainder(t, _))
            case _                                         => None
        case _ =>
          entered(t).flatMap((in, value, at) => in(value, at, steps)).orElse(
            Option.when(steps.nonEmpty)(places.at(t, scope, steps)).flatten.flatMap {
              case Found.Code(x, at) => apply(x, at)
              case _                 => None
            }
          )

    /** What remains of the division `t` by `k`, where the laws of `Integral` show it. */
    private def remainder(t: Tree, k: BigInt): Option[Move] =
      val low = if vt.lo >= 0 then BigInt(0) else 1 - k
      for
        at <- s.contextOf(t)
        goal = RangeGoal(s, at, t.span)
        r <- goal.term(t, at.local)
        shown = Formula.And(Formula.Cmp(CmpOp.Ge, r, Term.Const(low)), Formula.Cmp(CmpOp.Le, r, Term.Const(k - 1)))
        if goal.proves(shown, "Overflow")
      yield Move(0, low, k - 1)

    /** The value that the function called by `t` returns, in its scope, its parameters bound to what `t` passes; none
      * in a call within itself.
      */
    private def entered(t: Tree): Option[(Reader, Tree, Scope)] =
      for
        (fn, args) <- functions.of(t)
        from <- s.contextOf(t)
        body <- fn.body
        inside <- s.contextOf(body)
        case List(value) <- Some(Ranges.returns(s, body))
        at <- s.contextOf(value)
        params <- fn.params.traverse(p => inside.local.get(p.name))
        if params.sizeIs == args.size && !params.exists(s.lets.contains)
      yield (
        Reader(s.copy(lets = s.lets ++ params.zip(args.map(_ -> from.local))), body :: within, own, vt),
        value,
        at.local
      )

private[typer] object UnfoldBounds:
  /** The integer at `path` of a seed, of type `vt`, is `op` `base` with `rise` more for each step that the `limit`
    * allows before this one. A base that is no number and the limit are code of the caller, each with its scope.
    */
  final case class SeedBound(
      path: String,
      vt: VarType,
      op: CmpOp,
      base: Either[BigInt, (Tree, Scope)],
      rise: BigInt,
      limit: Option[(Tree, Scope)]
  )

  /** A next value of an integer: `times` what it was, and from `low` to `high` more. An operation that does not fit the
    * type aborts, so the value is exact.
    */
  final private case class Move(times: BigInt, low: BigInt, high: BigInt):
    def +(that: Move): Move = Move(times + that.times, low + that.low, high + that.high)
    def *(k: BigInt): Move = Move(times * k, (low * k).min(high * k), (low * k).max(high * k))
    def number: Option[BigInt] = Option.when(times == 0 && low == high)(low)

  /** What an integer of type `vt` that starts at `start` and moves by `moves` is `op`, and how much that rises at most
    * with each step. A multiple is no less than a value from 0 on, and may be any amount more.
    */
  private def kept[A](
      op: CmpOp,
      start: Either[BigInt, A],
      moves: List[Move],
      vt: VarType
  ): Option[(Either[BigInt, A], BigInt)] =
    val upper = op == CmpOp.Le
    val further: (BigInt, BigInt) => BigInt = if upper then _ max _ else _ min _
    def ends(ms: List[Move]) = ms.map(m => if upper then m.high else m.low)
    val (set, others) = moves.partition(_.times == 0)
    val (moved, multiplied) = others.partition(_.times == 1)
    val rise = ends(moved).foldLeft(BigInt(0))(further)
    val base = if set.isEmpty then Some(start) else start.left.toOption.map(n => Left(ends(set).foldLeft(n)(further)))
    base.map(_ -> rise).filter((b, _) =>
      multiplied.isEmpty ||
        !upper && rise == 0 && multiplied.forall(m => m.times > 0 && m.low >= 0) &&
        (vt.lo >= 0 || b.left.exists(_ >= 0))
    )

  /** The bounds of the seed `id`, as `known`, as premises of `goal`. */
  def assumeSeed(goal: RangeGoal, id: SymbolId, known: BuilderFacts): Unit =
    for
      b <- goal.ctx.seeds.get(id).toList.flatMap(known.unfoldBounds.getOrElse(_, Nil))
      base <- b.base.fold(n => Some(Term.Const(n)), goal.term(_, _))
      limit <- b.limit.fold(Some(Term.Const(1)))(goal.term(_, _))
    do
      val name = goal.name(id) + b.path
      goal.vars(name) = b.vt
      val steps = Term.Sub(limit, Term.Const(1))
      val end = if b.rise == 0 then base else Term.Add(base, Term.Mul(Term.Const(b.rise), steps))
      goal.hyps ++= List(Formula.Cmp(b.op, Term.Var(name), end)) ++
        b.limit.map(_ => Formula.Cmp(CmpOp.Ge, limit, Term.Const(1)))
