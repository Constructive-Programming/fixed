package fixed.backend

import scala.collection.mutable

import fixed.backend.Atom.Var
import fixed.core.Type
import fixed.typer.Unfolding

/** Fusion of codata (`spec/type_system.md` Rule 7.7.d). A codata value whose `unfold` is known where it is observed is
  * never built: the code that observes it runs its step in place, and the parts of the seeds of every stage become
  * variables. So `total(mapped(filtered(range(n), p), f))` is one loop over a number.
  *
  * The pass evaluates each function that has codata in it as far as is known. A value made by a `Con` or a `Closure` stays
  * [[Known]] until code needs it as a value; reading, matching or calling a known one leaves no code. A call is evaluated
  * in place where it takes or returns known codata, unless it can reach itself: that function gets a copy for the
  * ''shape'' of the known values it is given, whose parameters are what the shape leaves open, and a call inside the copy
  * with values of the same shape is a call of the copy. A match on what a branch gives is evaluated in the branch.
  *
  * Known codata that is needed as a value is one closure of the open parts of the stages it is made of, not one for each
  * stage. Every bound met (`budget`, `most`) only ends the evaluation, and what is left is ordinary code.
  */
object CodataFusion:

  /** The most `let`s that one function may get. */
  private val budget = 4000

  /** The most copies of the program, and the most of one function that each lead to the next. */
  private val most = 2000
  private val chain = 32

  /** The most parts of a known value that has a copy, and the most of them that stay open. */
  private val size = 200
  private val open = 24

  /** Whether function `name` is one that the pass made, or a version of one. */
  def copied(name: String): Boolean = name.contains(mark)
  private val mark = ".co"

  def apply(fns: List[Fn], lower: Lower): List[Fn] =
    val mentions = mutable.HashMap.empty[Type, Boolean]
    val codata = (x: Var) =>
      lower.types.get(x.name).exists(mentions.getOrElseUpdate(_, lower.types.get(x.name).exists(lower.codata)))
    if !fns.exists(touches(_, codata)) then fns
    else
      lower.markRowVariableClosures()
      Fuser(fns, lower, codata).run()

  private def touches(f: Fn, codata: Var => Boolean): Boolean =
    f.params.exists(codata) || Core.lets(f.body).exists((x, _) => codata(x))

  /** What an atom stands for: itself, or a value that is not built yet. */
  private enum Val:
    case At(a: Atom)
    case Known(made: Made, parts: List[Val], from: Var)

    def tpe: CType = this match
      case At(a)             => a.tpe
      case Known(_, _, from) => from.ctype

    def name: String = this match
      case Known(Made.Code(code), _, _) => code
      case _                            => ""

    /** The variable of the first codata value here, for messages. */
    def source: String = this match
      case Known(_, _, from) => from.name
      case At(_)             => ""

    def weight: Int = this match
      case At(_)              => 1
      case Known(_, parts, _) => 1 + parts.map(_.weight).sum

  /** A cell of variant `tag`, or a closure of `code`. */
  private enum Made:
    case Cell(tag: Int)
    case Code(name: String)

  import Val.*

  /** The values built so far, by identity. */
  private type Built = List[(Known, Atom)]

  /** The code left of an evaluation, with the value it gives at each end. */
  private enum Out:
    case Done(v: Val, built: Built)
    case Bind(x: Var, rhs: Rhs, next: Out)

    /** `built`: what is built before the branches, and so after them. */
    case Fork(rhs: Rhs, branches: List[Out], built: Built)

    /** A call that ends the function being made: what follows is in the code called. */
    case Jump(x: Var, rhs: Rhs)

    def jumps: Boolean = this match
      case Done(_, _)           => false
      case Bind(_, _, next)     => next.jumps
      case Fork(_, branches, _) => branches.exists(_.jumps)
      case Jump(_, _)           => true

    def ends: List[Val] = this match
      case Done(v, _)           => List(v)
      case Bind(_, _, next)     => next.ends
      case Fork(_, branches, _) => branches.flatMap(_.ends)
      case Jump(_, _)           => Nil

  import Out.*

  final private class Fuser(fns: List[Fn], lower: Lower, codata: Var => Boolean):
    private val base = fns.map(f => f.name -> f).toMap
    private val made = mutable.LinkedHashMap.empty[String, Fn]
    private val copies = mutable.HashMap.empty[String, Int].withDefaultValue(0)
    private val named = mutable.HashMap.empty[String, String]
    private val ids = Iterator.from(1)

    /** A function being made of `of`, a copy for a shape of `weight` parts unless it is `of` itself: whose code it is in
      * messages, none for a step, what it returns, and the names it binds.
      */
    final private case class Making(
        of: String,
        weight: Option[Int],
        owner: Option[String],
        ret: CType,
        used: mutable.HashSet[String]
    )

    /** The functions being made, each asked for by the next. */
    private val stack = mutable.Stack.empty[Making]
    private def room: Boolean = stack.head.used.sizeIs < budget

    def run(): List[Fn] =
      val all = fns.map { f =>
        if closed(f) || !touches(f, codata) then f
        else
          making(f.copy(body = residual(called(f, f.params.map(At(_)), Nil, Nil), f.ret)), f, f.name)
      }
      val named = mutable.LinkedHashMap.from((all ++ made.values).map(f => f.name -> f))
      DirectEvidence.promote(named, lower.yieldClosures)
      val fused = CodataLoops(shortened(named.values.toList), CodataFusion.copied, alike, typed)
      val runs = Core.running(fused)
      kept.groupBy(_._1).filter((f, _) => runs(f)).foreach((f, ks) =>
        lower.unfused(f) = lower.unfused.getOrElse(f, Nil) ++ ks.map((_, x, why) => x -> why).distinct
      )
      fused

    /** `fs` with each call of a copy that does nothing but call another going to that one: the consumer of a stage that
      * looks for its element, whose loop then goes back by jumps of its own alone ([[LoopHints]]). Such a one may lead to
      * the next, where a stream is in a stream in a stream: `left` times at most, since they may go round.
      */
    @annotation.tailrec
    private def shortened(fs: List[Fn], left: Int = chain): List[Fn] =
      val through = fs.collect {
        case Fn(f, ps, _, Expr.Let(x, Rhs.Call(g, as, false), Expr.Ret(y)), _)
            if CodataFusion.copied(f) && x == y && g != f =>
          f -> (ps, g, as)
      }.toMap
      val now = fs.map(f =>
        f.copy(body = Core.mapLets(f.body) {
          case (_, Rhs.Call(through(ps, g, as), passed, false)) =>
            val sub = ps.zip(passed).toMap[Atom, Atom]
            Rhs.Call(g, as.map(a => sub.getOrElse(a, a)), false)
          case (_, rhs) => rhs
        })
      )
      if left == 0 || now == fs then now else shortened(now, left - 1)

    /** Each codata value that a function of the program builds: the function, the value, and why it is needed. */
    private val kept = mutable.ListBuffer.empty[(String, String, String)]
    private val steps = fns.flatMap(Core.closures).toSet
    private def needed(vs: List[Val], why: => String): Unit =
      stack.head.owner.foreach(f =>
        vs.collectFirst { case k: Known if holds(k) => k }.foreach(k => kept += ((f, k.source, why)))
      )

    /** `f`, whose body is evaluated with names of its own, without what it no longer uses. It goes on with what `ends`
      * does, if any: that is whose code it is, and it returns what that does.
      */
    private def making(f: => Fn, of: Fn, name: String, weight: Option[Int] = None, ends: Option[Making] = None): Fn =
      val own = ends.fold(Option.when(!steps(of.name))(name))(_.owner)
      stack.push(Making(of.name, weight, own, ends.fold(of.ret)(_.ret), mutable.HashSet.from(of.params.map(_.name))))
      try
        val g = f
        g.copy(body = cleaned(g.body, g.params.headOption))
      finally
        val _ = stack.pop()

    /** Code that stays as it is: with a contract, or for values of types it does not know. */
    private def closed(f: Fn): Boolean =
      def unknown(x: Var) = x.ctype.slot || x.ctype == CType.Witness
      lower.fips.contains(f.name) || f.params.exists(unknown) || f.ret.slot ||
      Core.lets(f.body).exists((x, _) => unknown(x))

    /** Whether the code of `g` may take the place of a call: a handler's prompt belongs to one place, and a
      * lane is a call.
       */
    private val inline = mutable.HashMap.empty[String, Boolean]
    private def inlines(g: String): Boolean =
      inline.getOrElseUpdate(
        g,
        base.get(g).exists(f =>
          !closed(f) && !Forks.lane(g) && !Core.lets(f.body).exists { case (_, _: Rhs.Catch) => true; case _ => false }
        )
      ) && room

    /** The code of `$unfoldedCodata` and of the `build` it makes, in whichever version: they pass seeds on, so they need not
      * know their type.
      */
    private val unfolds: Set[String] =
      val own = base.keySet.filter(Unfolding.codataCall)
      own ++ own.flatMap(g => Core.closures(base(g)))

    /** Whether a call of `g` with `args` is evaluated: of an `unfold`, where its step is known. */
    private def inlines(g: String, args: => List[Val]): Boolean =
      if unfolds(g) then
        room && args.exists {
          case k: Known => !unfolds(k.name) || k.parts.exists(known)
          case _        => false
        }
      else inlines(g)

    /** Whether `g` is a `fold` in lanes, or a function that asks for one: each keeps its own copy, by
      * which an error finds the call in the program ([[Forks.refusals]]).
      */
    private def promises(g: String): Boolean =
      base.get(g).exists(f => (g :: Regions.direct(f.body)).exists(Forks.folds))

    private def direct(e: Expr): Set[String] =
      Core.lets(e).collect { case (_, Rhs.Call(g, _, false)) if base.contains(g) => g }.toSet

    /** The functions that calls lead to from `g`. */
    private val reach = mutable.HashMap.empty[String, Set[String]]
    private def reached(g: String): Set[String] =
      reach.getOrElseUpdate(g, Core.fix(direct(base(g).body))(s => s ++ s.flatMap(f => direct(base(f).body))))
    private def reachesItself(g: String): Boolean = reached(g)(g)

    /** Whether each call by which `g` reaches itself is the last thing its function does. */
    private val last = mutable.HashMap.empty[String, Boolean]
    private def ends(g: String): Boolean =
      def inside(e: Expr): Set[String] = e match
        case Expr.Let(x, Rhs.Call(_, _, false), Expr.Ret(y)) if y == x => Set.empty
        case Expr.Let(x, rhs, Expr.Ret(y)) if y == x                   => Core.branches(rhs).flatMap(inside).toSet
        case Expr.Let(x, rhs, b) => direct(Expr.Let(x, rhs, Expr.Ret(x))) ++ inside(b)
        case Expr.Dup(_, b)      => inside(b)
        case Expr.Drop(_, b)     => inside(b)
        case Expr.Ret(_)         => Set.empty
      last.getOrElseUpdate(
        g, {
          val cycle = reached(g).filter(reached(_)(g))
          cycle.forall(f => !inside(base(f).body).exists(cycle))
        }
      )

    /** The parameters whose parts a function reads, itself or through one it hands them to. */
    private lazy val reads: Set[(String, Int)] =
      val uses = fns.flatMap { f =>
        val at = f.params.zipWithIndex.map((p, i) => (p: Atom) -> (f.name, i)).toMap
        Core.lets(f.body).flatMap {
          case (_, Rhs.Field(o, _, _))        => at.get(o).map(_ -> None).toList
          case (x, Rhs.Move(o)) if !itself(x) => at.get(o).map(_ -> None).toList
          case (_, Rhs.Switch(o, _))          => at.get(o).map(_ -> None).toList
          case (_, Rhs.Call(g, as, false))    => as.zipWithIndex.flatMap((a, i) => at.get(a).map(_ -> Some((g, i))))
          case _                              => Nil
        }
      }
      Core.fix(uses.collect { case (p, None) => p }.toSet)(s => s ++ uses.collect { case (p, Some(q)) if s(q) => p })

    private def fresh(x: Var): Var =
      val used = stack.head.used
      val name = if used(x.name) then s"${x.name}$$${ids.next()}" else x.name
      used += name
      val y: Var = Atom.Var(name, x.ctype)
      if name != x.name then
        lower.types.get(x.name).foreach(lower.types(name) = _)
        lower.spans.get(x.name).foreach(lower.spans(name) = _)
        lower.bound.get(x.name).foreach(lower.bound(name) = _)
        List(lower.yieldClosures, lower.yieldTables, lower.evidenceVars, lower.cleanupEvidenceVars)
          .foreach(s => if s(x.name) then s += name)
      y

    /** What stands for `x` may start a yield where `x` may: no other name for it is left. */
    private def yields(x: Var, v: Val): Unit =
      val now = v match
        case At(a)             => a
        case Known(_, _, from) => from
      now match
        case y: Var => List(lower.yieldClosures, lower.yieldTables).foreach(s => if s(x.name) then s += y.name)
        case _      => ()

    private def itself(x: Var): Boolean = lower.types.get(x.name).exists(lower.isCodata)

    private val carrying = mutable.HashMap.empty[Type, Boolean]
    private def carries(x: Var): Boolean =
      lower.types.get(x.name).exists(t => carrying.getOrElseUpdate(t, lower.carries(t)))

    private def known(v: Val): Boolean = v match
      case _: Known => true
      case _: At    => false

    /** Whether `v` is known codata, or has some in it. */
    private def holds(v: Val): Boolean = v match
      case At(_)                 => false
      case Known(_, parts, from) => (itself(from) && parts.nonEmpty) || parts.exists(holds)

    private type Env = Map[String, Val]

    private def value(a: Atom, env: Env): Val = a match
      case v: Var => env.getOrElse(v.name, At(v))
      case _      => At(a)

    /** What follows a value `x`: `body`, in `env`. */
    final private case class Frame(x: Var, body: Expr, env: Env)

    /** `after`: what follows `e` in the function being made, innermost first. The caller adds it to what `e` gives; `e`
      * itself needs it only for a call that takes it along ([[copied]]).
      */
    private def eval(e: Expr, env: Env, built: Built, after: List[Frame]): Out = e match
      case Expr.Ret(a)                             => Done(value(a, env), built)
      case Expr.Let(x, rhs, Expr.Ret(y)) if y == x => step(x, rhs, env, built, after)
      case Expr.Let(x, rhs, body)                  =>
        val next = Frame(x, body, env)
        resumed(step(x, rhs, env, built, next :: after), next, after)
      case Expr.Dup(_, b)  => eval(b, env, built, after)
      case Expr.Drop(_, b) => eval(b, env, built, after)

    private def resumed(out: Out, next: Frame, after: List[Frame]): Out = andThen(out, next.x) { (v, b) =>
      yields(next.x, v)
      eval(next.body, next.env.updated(next.x.name, v), b, after)
    }

    @annotation.tailrec
    private def followed(out: Out, by: List[Frame]): Out = by match
      case Nil           => out
      case next :: after => followed(resumed(out, next, after), after)

    /** `out` with what follows it: in each branch where one gives known codata, else once, after the branches. A branch
      * that ends the function has it already.
      */
    private def andThen(out: Out, x: Var)(k: (Val, Built) => Out): Out = out match
      case Done(v, built)              => k(v, built)
      case Bind(y, rhs, next)          => Bind(y, rhs, andThen(next, x)(k))
      case Jump(_, _)                  => out
      case Fork(rhs, branches, before) =>
        val ends = out.ends
        if out.jumps || ends.exists(holds) && ends.sizeIs <= open && room then
          Fork(rhs, branches.map(andThen(_, x)(k)), before)
        else
          val y = fresh(x)
          Bind(y, joined(rhs, branches.map(residual(_, y.ctype))), k(At(y), before))

    private def joined(rhs: Rhs, branches: List[Expr]): Rhs =
      val each = branches.iterator
      rhs.mapBranches(_ => each.next())

    private def residual(out: Out, t: CType): Expr = out match
      case Done(v, built) =>
        needed(List(v), "it is a result of this function")
        val (steps, a, _) = build(v, built)
        steps.foldRight(Expr.Ret(a): Expr) { case ((x, r), e) => Expr.Let(x, r, e) }
      case Bind(x, rhs, next)     => Expr.Let(x, rhs, residual(next, t))
      case Jump(x, rhs)           => Expr.Let(x, rhs, Expr.Ret(x))
      case Fork(rhs, branches, _) =>
        val y: Var = fresh(Atom.Var("fork", t))
        Expr.Let(y, joined(rhs, branches.map(residual(_, t))), Expr.Ret(y))

    /** The value of `x = rhs`. */
    private def step(x: Var, rhs: Rhs, env: Env, built: Built, after: List[Frame]): Out = rhs match
      case Rhs.Move(a) if a.tpe == x.ctype =>
        value(a, env) match
          case k: Known if itself(x) => Done(k.copy(from = x), built)
          case v                     => Done(v, built)
      case Rhs.Con(tag, as)          => Done(Known(Made.Cell(tag), as.map(value(_, env)), x), built)
      case Rhs.Closure(code, as, "") => Done(Known(Made.Code(code), as.map(value(_, env)), x), built)
      case Rhs.Field(o, slot, _)     =>
        value(o, env) match
          case k: Known => part(k, slot).fold(left(x, rhs, env, built))(Done(_, built))
          case _        => left(x, rhs, env, built)
      case Rhs.Switch(s, cases) =>
        value(s, env) match
          case Known(Made.Cell(tag), _, _) =>
            eval(cases.find(_._1 == tag).getOrElse(cases.last)._2, env, built, after)
          case _ => fork(rhs, env, built, after)
      case Rhs.If(c, t, f) =>
        value(c, env) match
          case At(Atom.BoolC(b)) => eval(if b then t else f, env, built, after)
          case _                 => fork(rhs, env, built, after)
      case Rhs.CallClosure(c, as, _) =>
        value(c, env) match
          case k @ Known(Made.Code(code), _, _) if inlines(code, List(k)) =>
            called(base(code), k :: as.map(value(_, env)), built, after)
          case _ => left(x, rhs, env, built)
      case Rhs.Call(g, as, false) if promises(g) && as.exists(a => holds(value(a, env))) =>
        copied(x, g, as.map(value(_, env)), built, Nil).getOrElse(left(x, rhs, env, built))
      case Rhs.Call(g, as, false) if inlines(g, as.map(value(_, env))) =>
        val vs = as.map(value(_, env))
        if !reachesItself(g) then
          if vs.exists(holds) || codata(x) || unfolds(g) then called(base(g), vs, built, after)
          else left(x, rhs, env, built)
        else
          val along = if after.nonEmpty && carries(x) && ends(g) then after else Nil
          if along.nonEmpty || vs.zipWithIndex.exists((v, i) => holds(v) && reads((g, i))) then
            copied(x, g, vs, built, along).getOrElse(left(x, rhs, env, built))
          else left(x, rhs, env, built)
      case _ => left(x, rhs, env, built)

    private def called(f: Fn, args: List[Val], built: Built, after: List[Frame]): Out =
      eval(f.body, f.params.map(_.name).zip(args).toMap, built, after)

    /** The part of `k` that slot `slot` names. */
    private def part(k: Known, slot: Int): Option[Val] =
      val at = k.from.ctype match
        case t if t.flat          => Layout.inVariant(slot)._2
        case CType.Imm(_, tagged) => Layout.offsets(k.parts.map(_.tpe), tagged).indexOf(slot)
        case _                    => Layout.slots(k.parts.map(_.tpe)).indexOf(slot)
      k.parts.lift(at)

    private def fork(rhs: Rhs, env: Env, built: Built, after: List[Frame]): Out =
      operands(rhs, env, built)((on, now) => Fork(on, Core.branches(rhs).map(eval(_, env, now, after)), now))

    /** `x = rhs` as it is, its operands built. */
    private def left(x: Var, rhs: Rhs, env: Env, built: Built): Out =
      operands(rhs, env, built) { (on, now) =>
        val y = fresh(x)
        Bind(y, on, Done(At(y), now))
      }

    private type Steps = List[(Var, Rhs)]

    private def binds(steps: Steps, out: Out): Out = steps.foldRight(out) { case ((x, r), o) => Bind(x, r, o) }

    /** `k` of `rhs` on built operands, after the code that builds them. */
    private def operands(rhs: Rhs, env: Env, built: Built)(k: (Rhs, Built) => Out): Out =
      val vs = Core.atoms(rhs).map(value(_, env))
      needed(
        vs,
        rhs match
          case Rhs.Call(g, _, false) if g.startsWith("fused.") => "a `fold` takes it"
          case Rhs.Call(g, as, false)                          =>
            val why =
              if as.indices.exists(i => reads((g, i))) then "has it in too many forms" else "does not read it itself"
            s"`${g.takeWhile(_ != '[')}` takes it, and $why"
          case _: Rhs.CallClosure => "a function that is not known here takes it"
          case _                  => "it is part of a value that is kept"
      )
      val (steps, atoms, now) = buildAll(vs, built)
      val each = atoms.iterator
      binds(steps, k(rhs.mapAtoms(_ => each.next()), now))

    private def buildAll(vs: List[Val], built: Built, stages: Boolean = false): (Steps, List[Atom], Built) =
      vs.foldLeft((List.empty[(Var, Rhs)], List.empty[Atom], built)) { case ((steps, atoms, b), v) =>
        val (more, a, now) = build(v, b, stages)
        (steps ++ more, atoms :+ a, now)
      }

    /** The code that builds `v`, unless it is built already. */
    private def build(v: Val, built: Built, stages: Boolean = false): (Steps, Atom, Built) = v match
      case At(a)                        => (Nil, a, built)
      case k @ Known(what, parts, from) =>
        built.collectFirst { case (`k`, a) if a.tpe == from.ctype => a }.fold {
          val own = itself(from)
          val code = what match
            case Made.Code(c) if (stages || own || holds(k)) && parts.exists(known) => flattened(k, c)
            case _                                                                  => None
          val (steps, rhs, now) = code match
            case Some((name, atoms)) => (Nil, Rhs.Closure(name, atoms), built)
            case None                =>
              val (s, atoms, b) = buildAll(parts, built, own)
              val r = what match
                case Made.Cell(tag)  => Rhs.Con(tag, atoms)
                case Made.Code(name) => Rhs.Closure(name, atoms)
              (s, r, b)
          val x = fresh(from)
          (steps :+ (x, rhs), x: Atom, (k, x) :: now)
        }(a => (Nil, a, built))

    /** What is known of `v`, as text; `leaves` gets what is not. No two leaves are one: that they are equal now does not
      * say that they are in the next step.
      */
    private def shape(v: Val, leaves: mutable.ListBuffer[Atom]): String = v match
      case At(a @ (Atom.UnitC | _: Atom.StaticTable | _: Atom.StaticWitness)) => a.toString
      case At(a)                                                              =>
        leaves += a
        s"_${a.tpe}"
      case Known(what, parts, from) => parts.map(shape(_, leaves)).mkString(s"$what:${from.ctype}(", ",", ")")

    /** `v` with the leaves of its [[shape]] taken from `next`. */
    private def opened(v: Val, next: Iterator[Var]): Val = v match
      case At(Atom.UnitC | _: Atom.StaticTable | _: Atom.StaticWitness) => v
      case At(_)                                                        => At(next.next())
      case Known(what, parts, from)                                     => Known(what, parts.map(opened(_, next)), from)

    /** What is known of function `f` holds of `g`, made of it. */
    private def alike(f: String, g: String): Unit =
      List(lower.spans, lower.nestedNames, lower.diagNames).foreach(known(_, f, g))
      List(lower.pureCode, lower.diverging).foreach(s => if s(f) then s += g)

    private def typed(x: Var, y: Var): Unit =
      List(lower.types, lower.spans, lower.bound).foreach(known(_, x.name, y.name))

    private def known[A](facts: mutable.Map[String, A], of: String, to: String): Unit =
      facts.get(of).foreach(facts(to) = _)

    /** The name of the copy of `f` for `key`, a shape of `weight` parts, made by `body` where it is new; none past the
      * bounds. `ends` is the function it ends as, where it goes on with that ([[making]]).
      */
    private def copy(f: Fn, key: String, weight: Int, name: => String, ends: Option[Making] = None)(
        body: String => Fn
    ): Option[String] =
      val before = stack.toList.collect { case Making(f.name, Some(w), _, _, _) => w }

      /** A shape that grows with each copy, as of a function that adds a stage at each call, has no end. The first copies
        * may: a stream in a stream has its stages known one after the other.
        */
      val grows = before.sizeIs > 2 && weight > 2 * before.min + 8
      named.get(s"${f.name} $key").orElse(Option.when(!grows && before.sizeIs < chain && named.sizeIs < most) {
        copies(f.name) += 1
        val g = name
        named(s"${f.name} $key") = g
        alike(f.name, g)
        made(g) = making(body(g), f, g, Some(weight), ends)
        g
      })

    private def leafVars(leaves: List[Atom]): List[Var] = leaves.map {
      case v: Var => fresh(v)
      case a      => fresh(Atom.Var("part", a.tpe))
    }

    /** The code of each [[Frame]] that a copy took along, by identity. */
    private val rests = java.util.IdentityHashMap[Expr, Int]()

    /** The call `x` of `g`, which can reach itself, as a call of its copy for the known ones among `vs`. With `along`, what
      * follows the call, the copy does that too at each of its ends, where the result is known: a loop that looks for the
      * next element goes on with it, and builds nothing to return.
      */
    private def copied(x: Var, g: String, vs: List[Val], built: Built, along: List[Frame]): Option[Out] =
      val f = base(g)
      val split = vs.zipWithIndex.map {
        case (k @ Known(_: Made.Code, _, _), _)         => Left(k)
        case (k: Known, i) if holds(k) && reads((g, i)) => Left(k)
        case (v, _)                                     => Right(v)
      }
      val leaves = mutable.ListBuffer.empty[Atom]
      val taken = along.map(f => (f.body.freeVars - f.x).toList.sortBy(_.name).map(v => v.name -> value(v, f.env)))
      val key = split.map(_.fold(shape(_, leaves), _ => "*")).mkString(" ") +
        along.zip(taken).map((f, vs) =>
          vs.map((_, v) => shape(v, leaves)).mkString(
            s" then ${rests.computeIfAbsent(f.body, _ => rests.size)} ",
            " ",
            ""
          )
        ).mkString
      val (steps, others, now) = buildAll(split.collect { case Right(v) => v }, built)
      val weight = (split.flatMap(_.left.toOption) ++ taken.flatten.map(_._2)).map(_.weight).sum
      val ends = Option.when(along.nonEmpty)(stack.head)
      val ret = ends.fold(f.ret)(_.ret)
      if weight > size || leaves.sizeIs > 2 * open then None
      else
        copy(f, key, weight, s"$g$mark${copies(g) + 1}", ends) { name =>
          val open = leafVars(leaves.toList)
          val next = open.iterator
          val args = split.zip(f.params).map {
            case (Left(k), _)  => opened(k, next)
            case (Right(_), p) => At(p)
          }
          val rest = split.zip(f.params).collect { case (Right(_), p) => p }
          val after = along.zip(taken).map((f, vs) => f.copy(env = vs.map((n, v) => n -> opened(v, next)).toMap))
          ends.foreach { m =>
            lower.pureCode -= name
            if lower.diverging(m.of) then lower.diverging += name
          }
          Fn(name, open ++ rest, ret, residual(followed(called(f, args, Nil, after), after), ret))
        }.map { name =>
          val call = Rhs.Call(name, leaves.toList ++ others, false)
          if along.isEmpty then
            val y = fresh(x)
            binds(steps, Bind(y, call, Done(At(y), now)))
          else binds(steps, Jump(fresh(Atom.Var("rest", ret)), call))
        }

    /** The code of closure `k` of `code` as one that captures the leaves of its shape, and the leaves. */
    private def flattened(k: Known, code: String): Option[(String, List[Atom])] =
      val leaves = mutable.ListBuffer.empty[Atom]
      val key = shape(k, leaves)
      val types = leaves.toList.map(_.tpe)
      base.get(code).filter(f =>
        inlines(code) && k.weight <= size && types.map(_.words.size).sum <= open && f.params.nonEmpty
      ).flatMap(f =>
        copy(f, key, k.weight, s"$code$mark${copies(code) + 1}") { name =>
          val open = leafVars(leaves.toList)
          val body = residual(called(f, opened(k, open.iterator) :: f.params.tail.map(At(_)), Nil, Nil), f.ret)
          val loaded = open.zip(Layout.placed(types, lower.flat)).foldRight(body) { case ((x, at), e) =>
            Expr.Let(x, Layout.read(f.params.head, at), e)
          }
          Fn(name, f.params, f.ret, loaded)
        }
      ).map(_ -> leaves.toList)

    /** `e` without the `let`s that nothing uses and that do nothing, but for what a closure's code loads from it. */
    private def cleaned(e: Expr, env: Option[Var]): Expr = e match
      case Expr.Let(x, rhs, body) =>
        val rest = cleaned(body, env)
        val loads = rhs match
          case Rhs.Field(o, _, _) => env.contains(o)
          case _                  => false
        val checks = rhs match
          case _: Rhs.Needs => true
          case _            => false
        if !loads && !checks && PlainLets.plain(rhs, closures = true) && !rest.freeVars(x) then rest
        else Expr.Let(x, rhs.mapBranches(cleaned(_, env)), rest)
      case other => other
