package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, SymKind, SymbolId}
import fixed.prover.{CmpOp, Formula, IntSort, Obligation, Sort, Term}
import fixed.util.Span

/** What holds at a call of a nested `fn` or of a lambda that a `let` binds, the one at `at`: the premises `hyps` over
  * `vars`, among them that each integer parameter equals its argument; those of positions, for reads, and the calls
  * these are `relied` on ([[RangeGoal.positions]]); the code before the call that a premise comes from ([[Reliance]]);
  * `same`: each other parameter with the value passed, by name; and the local functions `inside` which the call is.
  */
final case class LocalCall(
    at: Span,
    vars: List[(String, IntSort)],
    hyps: List[Formula],
    positions: List[Formula],
    relied: List[Tree],
    after: List[(Formula, List[Span])],
    same: List[(String, String)],
    inside: List[Span]
):
  /** `vs` with the variables of this call, and what makes the parts of a parameter those of the value passed. */
  def joined(vs: List[(String, IntSort)]): (List[(String, IntSort)], List[Formula]) =
    val parts =
      for
        (p, a) <- same
        (v, vt) <- vs if v.startsWith(s"$p.")
      yield (a + v.stripPrefix(p), vt, v)
    val known = vs.map(_._1).toSet
    (
      vs ++ (vars ++ parts.map((a, vt, _) => a -> vt)).filterNot((n, _) => known(n)).distinctBy(_._1),
      parts.map((a, _, v) => Formula.Cmp(CmpOp.Eq, Term.Var(v), Term.Var(a)))
    )

/** A nested `fn` and a lambda bound by `let` whose every use is a call by its name run only from these calls, so what
  * holds at each of them holds in their code (`spec/effects.md` Rule E3.6.e.14). A goal that the code's own premises do
  * not prove is asked again with those of each call, as the round before found them ([[BuilderFacts.locals]]).
  */
object LocalCalls:

  /** ponytail: a function with more calls learns nothing from them, since each unproved goal is asked at each call. */
  private val limit = 16

  /** The most calls that one goal is asked at: those of the functions around a call multiply. */
  private val most = 64

  /** The context of the initialiser of `let`, inside a function where it is a lambda with a name. */
  def initialiser(let: Trees.LetExpr)(using ctx: Context): Context = (let.pattern, let.init) match
    case (_: Trees.BinderPat, l: Trees.LambdaExpr) => ctx.copy(inside = l.span :: ctx.inside)
    case _                                         => ctx

  /** `s` where `id` is named at `span`: a use that is no call may run the function anywhere. */
  def named(s: TyperState, id: SymbolId, span: Span)(using ctx: Context): TyperState =
    if ctx.callee.contains(span) then s
    else code(s, id).fold(s)((at, _) => s.copy(locals = s.locals.updated(at, None)))

  /** `s` with what holds at call `t`, if it names a local function. */
  def called(s: TyperState, t: Trees.Apply)(using ctx: Context): TyperState =
    val found = t.fn match
      case Trees.Ident(n, _) => ctx.local.get(n).flatMap(id => code(s, id).map((at, ps) => (id, at, ps)))
      case _                 => None
    found.fold(s) { (id, span, params) =>
      val had = s.locals.getOrElse(span, Some(Nil))
      val now = had.filter(_.sizeIs < limit).map { calls =>
        val own = Option.when(ctx.inside.contains(span))(id)
        at(s, t.span, params.zip(t.args).collect { case (Some(p), a) => p -> a }, own) :: calls
      }
      s.copy(locals = s.locals.updated(span, now))
    }

  /** What holds at the call at `site` of a local function whose parameters have the arguments `args`. The names of what
    * is not one value in the call and in the function are this call's own: those new to a goal and, where the function
    * `self` calls itself, those of the bindings and the type parameters in it. What is known around such a call is of
    * another run of `self`.
    */
  private def at(s: TyperState, site: Span, args: List[(SymbolId, Tree)], self: Option[SymbolId])(using
      ctx: Context
  ): LocalCall =
    val g = RangeGoal(s, ctx, None, site)
    g.assumeFacts()
    val passed = args.map((p, a) => (p, g.here(a), g.path(a, ctx.local)))
    val had = g.hyps.size
    g.positions()
    def own(n: String) = n.startsWith("#") || n.contains('~') || self.exists(f =>
      n.dropWhile(_ != '#').drop(1).takeWhile(_.isDigit).toIntOption.exists(_ > f.toInt)
    )
    val r = (n: String) =>
      val (root, part) = n.span(_ != '.')
      if own(n) then s"$root~${site.start}$part" else n
    def ranged(vt: IntSort) = vt match
      case Sort.Unbounded(t) => Sort.Unbounded(r(t))
      case _                 => vt
    val equal =
      passed.flatMap((p, v, _) => g.typed(s.symbols(p).info).zip(v).map((vt, x) => (Ranges.spelled(s, p), vt, x)))
    val (known, positions) = g.hyps.toList.map(Obligation.renamed(_, r)).splitAt(had)

    /** Whether a side of `p` and one of `a` have one name: a program's grid may have a field of that name. */
    def alike(p: SymbolId, a: Tree) =
      val types = List(Some(s.symbols(p).info), s.typeOf(a)).map(_.flatMap(Ranges.dataType(s, _)))
      types.map(d => Ranges.sides.map(Ranges.ofGrid(s, d, _))).distinct.sizeIs == 1
    LocalCall(
      site,
      equal.map((n, vt, _) => n -> vt) ++ g.vars.toList.map((n, vt) => r(n) -> ranged(vt)),
      equal.map((n, _, x) => Formula.Cmp(CmpOp.Eq, Term.Var(n), Obligation.renamed(x, r))) ++ known,
      positions,
      g.reliedOn,
      g.reliance.renamed(r),
      args.zip(passed).collect { case ((_, t), (p, None, Some(a))) if alike(p, t) => Ranges.spelled(s, p) -> r(a) },
      if self.isEmpty then ctx.inside else Nil
    )

  /** The span and the parameters of the local function that `id` is, none for a `_`. */
  private def code(s: TyperState, id: SymbolId): Option[(Span, List[Option[SymbolId]])] =
    s.lets.get(id) match
      case Some((l: Trees.LambdaExpr, _)) =>
        s.contextOf(l.body).map(at => l.span -> l.params.map(p => at.local.get(p.name)))
      case None if s.symbols(id).kind == SymKind.Fn =>
        Some(s.symbols(id).span -> Ranges.valueParams(s, id).map(Some(_)))
      case _ => None

  /** Whether `proves` holds with the variables `vs` and the premises `hyps` and those of each call of the innermost
    * function of `inside` whose calls are known; where it does not at a call, with those of each call of the function
    * around that, too. The functions asked for are [[RangeGoals.inside]].
    */
  def prove(s: TyperState, inside: List[Span], vs: List[(String, IntSort)], hyps: Vector[Formula], reading: Boolean)(
      proves: (List[(String, IntSort)], Vector[Formula], List[LocalCall]) => Boolean
  ): Option[List[Tree]] =
    val asked = Iterator.from(1)
    def at(inside: List[Span], vs: List[(String, IntSort)], hyps: Vector[Formula], from: List[LocalCall])
        : Option[List[Tree]] =
      s.goals.inside ++= inside
      inside.iterator.flatMap(s.known.locals.get).nextOption().flatMap { calls =>
        calls.foldLeft(Option(List.empty[Tree])) { (done, c) =>
          done.filter(_ => asked.next() <= most).flatMap { relied =>
            val (all, parts) = c.joined(vs)
            val known = hyps ++ parts ++ c.hyps ++ (if reading then c.positions else Nil)
            val here = relied ++ (if reading then c.relied else Nil)
            if proves(all, known, c :: from) then Some(here)
            else at(c.inside, all, known, c :: from).map(here ++ _)
          }
        }
      }
    at(inside, vs, hyps, Nil)

  /** What this round found of the functions that a goal asked for ([[BuilderFacts.locals]]). */
  def found(s: TyperState): Map[Span, List[LocalCall]] =
    s.locals.collect { case (at, Some(calls)) if s.goals.inside(at) => at -> calls }
