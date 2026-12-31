package fixed.typer

import fixed.ast.*
import fixed.core.*
import fixed.prover.*
import fixed.source.Span

/** Seed invariants of a bounded `unfold` (`spec/effects.md` Rule E3.6.d): what a step keeps of the integer
  * components of its seed, so that its range goals prove the arithmetic it does on them.
  *
  * The seed is a bounded integer, a tuple of them, or a data type of one variant whose fields hold them. Every
  * recursive seed expression of the step is a constructor of the unfolded layer whose recursive fields are seeds, or a
  * call of `skip`; a branch that finishes without recursing contributes no transition. Each component `c` starts at
  * its value in the initial seed and moves at every recursive call by `c + k` (with an exact, checked `+` or `-`), by
  * a constant reset, by `c * k`, or to a remainder `e % k` of any `e`; any other expression gives no bound for that
  * component. What a remainder is within is proved from the props of the prelude's `Integral`, `remainsBelow` and
  * `remainsPositive` ([[remains]]). The bounds hold by
  * induction on the depth: with a constant limit `L >= 1` the step runs at most `L - 1` times, and with a symbolic
  * limit `L` a non-increasing component stays below its initial value. Positive multiplication or addition from a
  * positive constant keeps a component at least 1, which proves a divisor nonzero without proving any real overflow
  * impossible. The facts for a call are computed from its own syntax, never from the facts of the round before, so
  * the rounds settle monotonically.
  */
object UnfoldBounds:

  /** What the step of a bounded `unfold` keeps of its seed's components. */
  final case class SeedFacts(bounds: List[SeedBound])

  sealed private trait Shape:
    def components: List[Component]
  final private case class PrimShape(components: List[Component]) extends Shape
  final private case class TupleShape(size: Int, components: List[Component]) extends Shape
  final private case class DataShape(
      data: SymbolId,
      variant: SymbolId,
      variantName: String,
      fieldCount: Int,
      fields: List[String],
      components: List[Component]
  ) extends Shape

  final private case class Component(path: String, vt: VarType, init: Tree, index: Int)

  private type Seed = (Tree, Map[String, Value])

  private enum Trans:
    case Add(delta: BigInt)
    case Reset(low: BigInt, high: BigInt)
    case Mul(factor: BigInt)
    case Other

  sealed private trait Value
  private object Value:
    final case class Component(path: String) extends Value
    final case class Root(shape: Shape) extends Value
    final case class Alias(tree: Tree, env: Map[String, Value]) extends Value
    case object Other extends Value

  private enum Lim:
    case Unbounded
    case Const(value: BigInt)
    case Symbolic(tree: Tree)

  /** Add the seed bounds of `id` as premises to `goal`, under the names its components have there. */
  private[typer] def assumeSeed(goal: RangeGoal, id: SymbolId): Unit =
    goal.ctx.seedBounds.get(id).foreach { bounds =>
      val root = goal.name(id)
      bounds.foreach { b =>
        VarType.named(b.vt).filter(_ != VarType.Bool).foreach { vt =>
          val comp = Term.Var(root + b.path)
          goal.vars(root + b.path) = vt
          b.lower.foreach(l => goal.hyps += Formula.Cmp(CmpOp.Ge, comp, Term.Const(l)))
          b.upper.foreach(u => goal.hyps += Formula.Cmp(CmpOp.Le, comp, Term.Const(u)))
          def assumed(op: CmpOp, st: SeedTerm): Unit =
            goal.term(st.tree, st.scope).foreach { t =>
              goal.hyps += Formula.Cmp(op, comp, Term.Add(t, Term.Const(st.offset)))
            }
          b.lowerFrom.foreach(assumed(CmpOp.Ge, _))
          b.upperFrom.foreach(assumed(CmpOp.Le, _))
          b.step.foreach { st =>
            val baseTerm = st.base match
              case Left(c)     => Some(Term.Const(c))
              case Right(term) =>
                goal.term(term.tree, term.scope).map(t =>
                  if term.offset == 0 then t else Term.Add(t, Term.Const(term.offset))
                )
            val limTerm = goal.term(st.limit.tree, st.limit.scope).map(t =>
              if st.limit.offset == 0 then t else Term.Add(t, Term.Const(st.limit.offset))
            )
            (baseTerm, limTerm) match
              case (Some(base), Some(lim)) =>
                goal.hyps += Formula.Cmp(CmpOp.Ge, lim, Term.Const(1))
                goal.hyps += Formula.Cmp(
                  CmpOp.Le,
                  comp,
                  Term.Add(base, Term.Mul(Term.Const(st.delta), Term.Sub(lim, Term.Const(1))))
                )
              case _ => ()
          }
        }
      }
    }

  private def stepInfo(t: Trees.StaticCall): Option[(Unfolding.Layered, List[Tree], Trees.LambdaExpr)] =
    for
      how <- Unfolding.layered(t.method)
      args <- t.args
      step <- args.lift(how.step).collect { case l: Trees.LambdaExpr if l.params.sizeIs == 1 => l }
    yield (how, args, step)

  private def stepLambda(t: Trees.StaticCall): Option[Trees.LambdaExpr] = stepInfo(t).map(_._3)

  /** The context of the arguments of layered call `t`, with the seed bounds the round before found for its step. */
  def passing(s: TyperState, t: Trees.StaticCall)(using ctx: Context): Context =
    (for
      step <- stepLambda(t)
      facts <- s.known.unfoldBounds.get(t.span)
    yield step -> facts.bounds).fold(ctx)((step, bounds) => ctx.copy(unfolding = Some((step, bounds))))

  /** `s` with the seed bounds the step of layered call `t` keeps, computed from its syntax alone. */
  def found(s: TyperState, owner: SymbolId, t: Trees.StaticCall)(using ctx: Context): TyperState =
    facts(s, owner, t, ctx.local) match
      case Some(f) if f.bounds.nonEmpty => s.copy(unfoldBounds = s.unfoldBounds.updated(t.span, f))
      case _                            => s

  private def facts(s: TyperState, owner: SymbolId, t: Trees.StaticCall, caller: Map[String, SymbolId])(using
      Context
  ): Option[SeedFacts] =
    if s.symbols(owner).kind != SymKind.Data then None
    else
      for
        (how, args, step) <- stepInfo(t)
        seedArg <- args.lift(how.step - 1)
        seedType <- s.typeOf(seedArg)
        shape <- shapeOf(s, seedType, seedArg)
        env = initialEnv(shape, step.params.head.name)
        tails <- collectTails(step.body, env)
        seeds <- collectAll(tails, { case (tail, at) => seedsOf(s, owner, tail, at) }).map(_.flatten)
        bounds <- if shape.components.isEmpty then Some(Nil) else boundsFor(s, shape, seeds, how, args, caller)
        termination = UnfoldTermination(s, step)
      yield SeedFacts(shape.components.flatMap { c =>
        val at = shape match
          case _: PrimShape  => Nil
          case t: TupleShape => List(Origins.Step(None, c.index, t.size))
          case d: DataShape  => List(Origins.Step(Some(d.variant), c.index, d.fieldCount))
        startOf(s, c, caller)(bounds.find(_.path == c.path))(termination.keeps(owner, step, at, _))
      })

  /** `known` of component `c`, with its start as a bound on each side where no recursive seed passes it, as `keeps` says,
    * and nothing better is known.
    */
  private def startOf(s: TyperState, c: Component, caller: Map[String, SymbolId])(known: Option[SeedBound])(
      keeps: CmpOp => Boolean
  ): Option[SeedBound] =
    val b = known.getOrElse(SeedBound(c.path, c.vt.spelling))
    val start = constInCaller(s, c.init, caller).toLeft(SeedTerm(c.init, caller))
    val above =
      if b.upper.isEmpty && b.upperFrom.isEmpty && keeps(CmpOp.Le) then
        Some(b.copy(upper = start.left.toOption, upperFrom = start.toOption))
      else known
    if b.lower.isEmpty && b.lowerFrom.isEmpty && keeps(CmpOp.Ge) then
      Some(above.getOrElse(b).copy(lower = start.left.toOption, lowerFrom = start.toOption))
    else above

  private def shapeOf(s: TyperState, seedType: Type, seedArg: Tree): Option[Shape] =
    s.unifier.resolve(seedType) match
      case Type.PrimType(_) =>
        integerType(s, seedType).map(vt => PrimShape(List(Component("", vt, seedArg, 0))))
      case Type.TupleType(ts) =>
        Trees.bare(seedArg) match
          case Trees.TupleExpr(es, _) if es.size == ts.size =>
            val components = ts.zip(es).zipWithIndex.flatMap { case ((t, e), i) =>
              integerType(s, t).map(vt => Component(s".$i", vt, e, i))
            }
            Some(TupleShape(ts.size, components))
          case _ => None
      case Type.TypeRef(d, dargs) if s.symbols(d).kind == SymKind.Data && s.symbols.variantsOf(d).toList.sizeIs == 1 =>
        val v = s.symbols.variantsOf(d).next()
        val fields = s.symbols.fieldsOf(v.id).toList
        val sigma = s.symbols.argumentsOf(d, dargs)
        val ctorArgs = Trees.bare(seedArg) match
          case Trees.StaticCall(_, m, Some(as), _) if m == v.name && as.size == fields.size => Some(as)
          case _                                                                            => None
        ctorArgs.map { as =>
          val components = fields.zip(as).zipWithIndex.flatMap { case ((f, a), i) =>
            integerType(s, f.info.substituted(sigma)).map(vt => Component(s".${f.name}", vt, a, i))
          }
          DataShape(d, v.id, v.name, fields.size, fields.map(_.name), components)
        }
      case _ => None

  private def initialEnv(shape: Shape, seedName: String): Map[String, Value] =
    shape match
      case _: PrimShape => Map(seedName -> Value.Component(""))
      case other        => Map(seedName -> Value.Root(other))

  private def alias(env: Map[String, Value], n: String): Option[Seed] =
    env.get(n) match
      case Some(Value.Alias(inner, e2)) => Some(inner -> e2)
      case _                            => None

  private def integerType(s: TyperState, t: Type): Option[VarType] =
    val resolved = s.unifier.resolve(t)
    resolved match
      case Type.PrimType(name) => VarType.named(name).filterNot(_ == VarType.Bool)
      case _                   => None

  /** The value of `t` at each tail of `e`, with the bindings in scope there through `let`s. */
  private def collectTails(e: Tree, env: Map[String, Value]): Option[List[Seed]] =
    Trees.bare(e) match
      case Trees.IfExpr(_, a, b, _) =>
        for
          ta <- collectTails(a, env)
          tb <- collectTails(b, env)
        yield ta ++ tb
      case Trees.Block(stmts, _) if stmts.nonEmpty =>
        collectTails(stmts.last, stmts.init.foldLeft(env)(after))
      case _: Trees.MatchExpr | _: Trees.DoExpr => None
      case other                                => Some(List(other -> env))

  private def after(env: Map[String, Value], stmt: Tree): Map[String, Value] =
    stmt match
      case l: Trees.LetExpr => bindPattern(l.pattern, l.init, env)
      case f: Trees.FnDecl  => env.updated(f.name, Value.Other)
      case _                => env

  private def fieldPaths(d: DataShape): Int => Option[String] =
    i => d.fields.lift(i).map(f => s".$f")

  private def bindIndexed(ps: List[Tree], env: Map[String, Value], path: Int => Option[String]): Map[String, Value] =
    ps.zipWithIndex.foldLeft(env) { case (ev, (p, i)) =>
      (p, path(i)) match
        case (Trees.BinderPat(n, _), Some(suffix)) => ev.updated(n, Value.Component(suffix))
        case _                                     => addBindersOther(p, ev)
    }

  private def bindPattern(pat: Tree, init: Tree, env: Map[String, Value]): Map[String, Value] =
    pat match
      case Trees.BinderPat(n, _) => env.updated(n, Value.Alias(init, env))
      case Trees.TuplePat(ps, _) =>
        rootOf(init, env) match
          case Some(shape: TupleShape) =>
            bindIndexed(ps, env, i => Option.when(i < shape.size)(s".$i"))
          case Some(d: DataShape) =>
            bindIndexed(ps, env, fieldPaths(d))
          case _ =>
            Trees.bare(init) match
              case Trees.TupleExpr(es, _) if es.size == ps.size =>
                ps.zip(es).foldLeft(env) { case (ev, (p, e)) =>
                  p match
                    case Trees.BinderPat(n, _) => ev.updated(n, Value.Alias(e, env))
                    case _                     => addBindersOther(p, ev)
                }
              case _ => addBindersOther(pat, env)
      case p: Trees.DataVariantPat =>
        (p.variant, rootOf(init, env)) match
          case (variant, Some(d: DataShape)) if variant == d.variantName =>
            bindIndexed(p.fields.getOrElse(Nil), env, fieldPaths(d))
          case _ => addBindersOther(p, env)
      case p: Trees.StructDestructurePat =>
        rootOf(init, env) match
          case Some(d: DataShape) =>
            p.fields.foldLeft(env) { case (ev, (field, q)) =>
              q match
                case Trees.BinderPat(n, _) if d.fields.contains(field) =>
                  ev.updated(n, Value.Component(s".$field"))
                case _ => addBindersOther(q, ev)
            }
          case _ => addBindersOther(p, env)
      case other => addBindersOther(other, env)

  private def rootOf(init: Tree, env: Map[String, Value]): Option[Shape] =
    Trees.bare(init) match
      case id @ Trees.Ident(_, _) => resolveRoot(id, env)
      case _                      => None

  private def addBindersOther(pat: Tree, env: Map[String, Value]): Map[String, Value] =
    Trees.subtrees(pat).collect { case Trees.BinderPat(n, _) => n }.foldLeft(env)((ev, n) => ev.updated(n, Value.Other))

  /** The recursive seed expressions of a tail of the step, each with the scope it was written in. */
  private def seedsOf(
      s: TyperState,
      owner: SymbolId,
      tail: Tree,
      env: Map[String, Value]
  ): Option[List[Seed]] =
    s.typeOf(tail) match
      case Some(t) if t == Type.NeverType          => Some(Nil)
      case Some(Type.Layer(d, _, _)) if d == owner =>
        Trees.bare(tail) match
          case Trees.Unreachable(_, _)            => Some(Nil)
          case Trees.StaticCall(_, m, argsOpt, _) =>
            if m == Unfolding.done then Some(Nil)
            else if m == Unfolding.skip then
              argsOpt match
                case Some(List(seed)) => Some(List(seed -> env))
                case _                => None
            else
              s.symbols.variantsOf(owner).find(_.name == m) match
                case None    => None
                case Some(v) =>
                  val declared = s.symbols.fieldsOf(v.id).map(_.info).toList
                  val args = argsOpt.getOrElse(Nil)
                  if args.size != declared.size then None
                  else
                    val selfType = Members.declaredSelf(s.symbols, owner)
                    val found = declared.zip(args).collect {
                      case (`selfType`, a) => a -> env
                    }
                    val nested = declared.exists(t => t != selfType && t.refersTo(owner))
                    Option.when(!nested)(found)
          case _ => None
      case _ => None

  private def boundsFor(
      s: TyperState,
      shape: Shape,
      seeds: List[(Tree, Map[String, Value])],
      how: Unfolding.Layered,
      args: List[Tree],
      caller: Map[String, SymbolId]
  )(using Context): Option[List[SeedBound]] =
    val lim =
      if !how.bounded then Lim.Unbounded
      else
        args.headOption match
          case Some(tree) =>
            constInCaller(s, tree, caller).map(Lim.Const(_)).getOrElse {
              if readableLim(tree, caller) then Lim.Symbolic(tree) else Lim.Unbounded
            }
          case None => Lim.Unbounded
    collectAll(
      shape.components,
      comp => {
        val projections =
          collectAll(seeds, { case (seedExpr, env) => project(s, shape, comp, seedExpr, env).map(expr => (expr, env)) })
        projections.map { sites =>
          val transitions = sites.map { (expr, env) =>
            transOf(expr, comp.path, env)(remains(s, comp.vt, expr.span, _))
          }
          boundOfComp(s, comp, transitions, lim, caller)
        }
      }
    ).map(_.flatten)

  private def boundOfComp(
      s: TyperState,
      comp: Component,
      transitions: List[Trans],
      lim: Lim,
      caller: Map[String, SymbolId]
  ): Option[SeedBound] =
    type Up = (Option[BigInt], Option[SeedTerm], Option[SeedStep])
    type Lo = (Option[BigInt], Option[SeedTerm])
    def upperAt(base: Either[BigInt, Tree], offset: BigInt): Up =
      base match
        case Left(c)  => (Some(c + offset), None, None)
        case Right(b) => (None, Some(SeedTerm(b, caller, offset)), None)
    def lowerAt(base: Either[BigInt, Tree], offset: BigInt): Lo =
      base match
        case Left(c)  => (Some(c + offset), None)
        case Right(b) => (None, Some(SeedTerm(b, caller, offset)))
    val addOrReset = transitions.nonEmpty && transitions.forall {
      case Trans.Add(_) | Trans.Reset(_, _) => true
      case _                                => false
    }
    val initConst = constInCaller(s, comp.init, caller)
    val rules: (Option[BigInt], Option[BigInt], Option[SeedTerm], Option[SeedTerm], Option[SeedStep]) =
      if !addOrReset then (None, None, None, None, None)
      else
        val deltas = transitions.collect { case Trans.Add(k) => k }
        val resets = transitions.collect { case r: Trans.Reset => r }
        val (deltaMax, gammaMax) = ((BigInt(0) +: deltas).max, (BigInt(0) +: deltas.map(-_)).max)
        def origin(pick: (BigInt, BigInt) => BigInt, end: Trans.Reset => BigInt): Option[Either[BigInt, Tree]] =
          if resets.isEmpty then initConst.map(Left(_)).orElse(Some(Right(comp.init)))
          else initConst.map(c => Left(resets.map(end).foldLeft(c)(pick)))
        val (u0, l0) = (origin(_.max(_), _.high), origin(_.min(_), _.low))
        val up = u0.map { base =>
          lim match
            case Lim.Unbounded =>
              if deltaMax == 0 then upperAt(base, BigInt(0)) else (None, None, None)
            case Lim.Const(l) =>
              if l >= 1 then upperAt(base, deltaMax * (l - 1)) else (None, None, None)
            case Lim.Symbolic(tree) =>
              if deltaMax == 0 then upperAt(base, BigInt(0))
              else
                val baseStep =
                  base.fold[Either[BigInt, SeedTerm]](c => Left(c), b => Right(SeedTerm(b, caller, BigInt(0))))
                val limStep = SeedTerm(tree, caller, BigInt(0))
                (None, None, Some(SeedStep(deltaMax, baseStep, limStep)))
        }.getOrElse((None, None, None))
        val lo = l0.map { base =>
          lim match
            case Lim.Unbounded =>
              if gammaMax == 0 then lowerAt(base, BigInt(0)) else (None, None)
            case Lim.Const(l) =>
              if l < 1 then (None, None)
              else if gammaMax == 0 then lowerAt(base, BigInt(0))
              else lowerAt(base, -gammaMax * (l - 1))
            case Lim.Symbolic(_) =>
              if gammaMax == 0 then lowerAt(base, BigInt(0)) else (None, None)
        }.getOrElse((None, None))
        (lo._1, up._1, lo._2, up._2, up._3)
    val (rulesLower, rulesUpper, rulesLowerFrom, rulesUpperFrom, rulesStep) = rules
    val positive =
      constInCaller(s, comp.init, caller).exists(_ >= 1) && transitions.nonEmpty && transitions.forall {
        case Trans.Reset(low, _) => low >= 1
        case Trans.Add(k)        => k >= 0
        case Trans.Mul(k)        => k >= 1
        case Trans.Other         => false
      }
    val lower = if positive then Some(rulesLower.fold(BigInt(1))(_.max(BigInt(1)))) else rulesLower
    val bound =
      SeedBound(comp.path, comp.vt.spelling, lower, rulesUpper, rulesLowerFrom, rulesUpperFrom, rulesStep)
    Option.when(
      bound.lower.isDefined || bound.upper.isDefined || bound.lowerFrom.isDefined || bound.upperFrom.isDefined ||
        bound.step.isDefined
    )(bound)

  /** The least and the greatest `x % k`, for `x` of type `vt` and a constant `k`, where the prover shows them from what
    * the props of `Integral` say of a remainder ([[fixed.prover.Products.division]]).
    */
  private def remains(s: TyperState, vt: VarType, site: Span, k: BigInt)(using ctx: Context): Option[Trans] =
    val goal = RangeGoal(s, ctx, site)
    val List(x, q, r) = List("x", "q", "r").map { n =>
      goal.vars(n) = vt
      Term.Var(n)
    }: @unchecked
    goal.hyps ++=
      IntegralLaws.products.division(x, Term.Const(k), if vt.lo >= 0 then goal.vars.keySet.toSet else Set.empty)(q, r)
    val (low, high) = (if vt.lo >= 0 then BigInt(0) else 1 - k, k - 1)
    val within = Formula.And(Formula.Cmp(CmpOp.Ge, r, Term.Const(low)), Formula.Cmp(CmpOp.Le, r, Term.Const(high)))
    Option.when(k > 0 && goal.proves(within, "Overflow"))(Trans.Reset(low, high))

  private def transOf(expr: Tree, path: String, env: Map[String, Value])(remains: BigInt => Option[Trans]): Trans =
    val (u, ev) = deref(expr, env)
    constOf(u, ev) match
      case Some(v)                     => Trans.Reset(v, v)
      case None if isComp(u, path, ev) => Trans.Add(0)
      case None                        =>
        def bySide(l: Tree, r: Tree, make: BigInt => Trans): Trans =
          val (holds, other) =
            if isComp(l, path, ev) then (true, r)
            else if isComp(r, path, ev) then (true, l)
            else (false, l)
          if holds then constOf(other, ev).fold[Trans](Trans.Other)(make) else Trans.Other
        Trees.bare(u) match
          case Trees.BinOp(op, l, r, _) =>
            op match
              case Trees.BinOperator.Add => bySide(l, r, Trans.Add(_))
              case Trees.BinOperator.Mul => bySide(l, r, Trans.Mul(_))
              case Trees.BinOperator.Mod => constOf(r, ev).flatMap(remains).getOrElse(Trans.Other)
              case Trees.BinOperator.Sub =>
                if isComp(l, path, ev) then constOf(r, ev).fold[Trans](Trans.Other)(k => Trans.Add(-k))
                else Trans.Other
              case _ => Trans.Other
          case _ => Trans.Other

  private def deref(t: Tree, env: Map[String, Value]): (Tree, Map[String, Value]) =
    val bare = Trees.bare(t)
    bare match
      case Trees.Ident(n, _) => alias(env, n).map { case (inner, e2) => deref(inner, e2) }.getOrElse(bare -> env)
      case _                 => bare -> env

  private def isComp(t: Tree, path: String, env: Map[String, Value]): Boolean =
    val (u, ev) = deref(t, env)
    Trees.bare(u) match
      case Trees.Ident(n, _)                                      => ev.get(n).contains(Value.Component(path))
      case Trees.MethodCall(Trees.Ident(root, _), field, None, _) =>
        path == "." + field && resolveRoot(Trees.Ident(root, Span.NoSpan), ev).isDefined
      case _ => false

  private def resolveRoot(t: Tree, env: Map[String, Value]): Option[Shape] =
    val resolved = deref(t, env)
    resolved._1 match
      case Trees.Ident(n, _) => resolved._2.get(n).collect { case Value.Root(shape) => shape }
      case _                 => None

  private def foldConst(op: Trees.BinOperator, x: BigInt, y: BigInt): Option[BigInt] =
    op match
      case Trees.BinOperator.Add           => Some(x + y)
      case Trees.BinOperator.Sub           => Some(x - y)
      case Trees.BinOperator.Mul           => Some(x * y)
      case Trees.BinOperator.Div if y != 0 => Some(x / y)
      case _                               => None

  private def negation(t: Tree): Option[Tree] =
    t match
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, _) => Some(a)
      case _                                            => None

  private def literal(t: Tree): Option[BigInt] =
    t match
      case Trees.IntLit(v, _) => Some(v)
      case _                  => None

  private def constWith(t: Tree, pick: String => Option[BigInt], env: Map[String, Value]): Option[BigInt] =
    val (u, ev) = deref(t, env)
    literal(Trees.bare(u)) match
      case Some(v) => Some(v)
      case None    =>
        negation(u) match
          case Some(a) => constWith(a, pick, ev).map(-_)
          case None    =>
            Trees.bare(u) match
              case Trees.Ident(n, _)        => pick(n)
              case Trees.BinOp(op, a, b, _) =>
                constWith(a, pick, ev).zip(constWith(b, pick, ev)).flatMap { case (x, y) => foldConst(op, x, y) }
              case _ => None

  private def constOf(t: Tree, env: Map[String, Value]): Option[BigInt] =
    constWith(t, _ => None, env)

  private def constInCaller(s: TyperState, t: Tree, scope: Map[String, SymbolId]): Option[BigInt] =
    constWith(t, n => scope.get(n).flatMap(id => s.constants.get(id.toInt)), Map.empty)

  private def readableLim(tree: Tree, scope: Map[String, SymbolId]): Boolean =
    val names = Trees.subtrees(tree).collect { case Trees.Ident(n, _) => n }.toSet
    names.subsetOf(scope.keySet)

  private def project(
      s: TyperState,
      shape: Shape,
      comp: Component,
      seedExpr: Tree,
      env: Map[String, Value]
  ): Option[Tree] =
    shape match
      case _: PrimShape  => Some(seedExpr)
      case t: TupleShape =>
        seedValue(s, seedExpr, env).flatMap {
          case Trees.TupleExpr(es, _) if es.size == t.size => es.lift(comp.index)
          case _                                           => None
        }
      case d: DataShape =>
        seedValue(s, seedExpr, env).flatMap {
          case Trees.StaticCall(q, m, Some(as), _)
              if m == d.variantName && as.size == d.fieldCount && ctorMatches(s, q, d.data) =>
            as.lift(comp.index)
          case _ => None
        }

  private def seedValue(s: TyperState, expr: Tree, env: Map[String, Value]): Option[Tree] =
    expandSeed(s, expr, env, Set.empty).map(Trees.bare)

  private def ctorMatches(s: TyperState, qualifier: String, data: SymbolId): Boolean =
    qualifier == "Self" || s.symbols.scope.get(qualifier).contains(data) ||
      s.symbols.prelude.get(qualifier).contains(data)

  private def expandSeed(
      s: TyperState,
      expr: Tree,
      env: Map[String, Value],
      seen: Set[SymbolId]
  ): Option[Tree] =
    val (u, ev) = deref(expr, env)
    Trees.bare(u) match
      case Trees.Ident(_, _)                                            => None
      case Trees.Apply(Trees.Ident(fn, _), args, _) if !ev.contains(fn) =>
        val id = s.symbols.scope.get(fn).orElse(s.symbols.prelude.get(fn)).filter(s.symbols(_).kind == SymKind.Fn)
        id.filterNot(seen).flatMap { fnId =>
          s.fnBodies.get(fnId).flatMap(seedBody(s, fnId, _, args)).flatMap { body =>
            expandSeed(s, body, ev, seen + fnId)
          }
        }
      case other => Some(other)

  private def seedBody(s: TyperState, id: SymbolId, f: Trees.FnLike, args: List[Tree]): Option[Tree] =
    if s.symbols.typeParamsOf(id).nonEmpty || f.params.size != args.size then None
    else
      f.body.flatMap(singleBlock).filter(simple).flatMap { body =>
        val sub = f.params.map(_.name).zip(args).toMap
        def onlyParams(t: Tree): Boolean = t match
          case Trees.Ident(n, _) => sub.contains(n)
          case _                 => Trees.children(t).forall(onlyParams)
        Option.when(onlyParams(body))(subst(body, sub))
      }

  private def singleBlock(t: Tree): Option[Tree] =
    t match
      case Trees.Block(List(only), _) => Some(only)
      case other                      => Some(other)

  private def simple(t: Tree): Boolean =
    Trees.subtrees(t).forall {
      case _: Trees.LetExpr | _: Trees.Block | _: Trees.LambdaExpr | _: Trees.MatchExpr | _: Trees.FnDecl |
          _: Trees.IfExpr | _: Trees.DoExpr | _: Trees.DoBind | _: Trees.HandleExpr | _: Trees.Pipe |
          _: Trees.StructLit | _: Trees.ListExpr =>
        false
      case _ => true
    }

  private def subst(t: Tree, sub: Map[String, Tree]): Tree =
    t match
      case Trees.Ident(n, _) if sub.contains(n) => sub(n)
      case _                                    => Trees.mapChildren(t)(subst(_, sub))

  private def collectAll[A, B](items: List[A], f: A => Option[B]): Option[List[B]] =
    items match
      case Nil       => Some(Nil)
      case x :: rest =>
        f(x).flatMap(a => collectAll(rest, f).map(a :: _))
