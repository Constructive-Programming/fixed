package fixed.backend

import scala.collection.mutable

import fixed.backend.Atom.Var

/** Post-fusion promotion of handler evidence from `fx_ev_put` / `fx_ev_get` to direct parameters
  * (`spec/compilation_model.md` Rule CM5.5, `spec/effects.md` Rule E7.8). Lowering brackets an effect-polymorphic call
  * with `fx_ev_enter` .. `fx_ev_leave` and pushes the handler clauses onto the current handlers; a lambda inlined by
  * [[Fusion]] or [[CodataFusion]] then looks each clause up with `fx_ev_get` on every step. When the fused loop has
  * only one call site and neither it nor anything it reaches reads any other handler or calls an unknown closure or
  * table, the loop takes the clauses as parameters instead: the bracket disappears, and the caller passes the clauses
  * directly. The rewrite matches runtime calls by name and keeps each clause variable's Core type, so it is
  * independent of the representation of evidence handles.
  */
private[backend] object DirectEvidence:

  final private case class Push(effect: BigInt, op: BigInt, ev: Atom)

  final private case class Plan(
      caller: String,
      target: String,
      targetVar: Var,
      targetArgs: List[Atom],
      targetRuntime: Boolean,
      pushes: List[Push],
      kept: List[(Var, Rhs)],
      end: Expr,
      dropped: List[(String, Int)]
  )

  private def isEvNow(rhs: Rhs): Boolean = rhs match
    case Rhs.Call("fx_ev_now", Nil, _) => true
    case _                             => false

  private def isEvEnter(rhs: Rhs): Option[String] = rhs match
    case Rhs.Call("fx_ev_enter", List(Atom.Var(n, _)), _) => Some(n)
    case _                                                => None

  /** Whether `f` is a loop that fusion made, of a list ([[Fusion]]) or of codata ([[CodataFusion]]). */
  private def loop(f: String): Boolean = f.startsWith("fused.") || CodataFusion.copied(f)

  private object GetPair:
    def unapply(rhs: Rhs): Option[(BigInt, BigInt)] = rhs match
      case Rhs.Call("fx_ev_get", Atom.IntC(effect, _) :: Atom.IntC(op, _) :: _, _) => Some(effect -> op)
      case _                                                                       => None

  /** Promote every bracket that satisfies the soundness conditions, one at a time until none is left. */
  def promote(fns: mutable.Map[String, Fn], yieldClosures: mutable.Set[String] = mutable.HashSet.empty): Unit =
    @scala.annotation.tailrec
    def go(): Unit =
      fns.toList.iterator
        .flatMap((name, fn) => tryRewrite(name, fn, fns, yieldClosures).map(name -> _))
        .nextOption() match
        case Some((name, updated)) =>
          fns(name) = updated
          go()
        case None => ()
    go()

  private def tryRewrite(
      name: String,
      fn: Fn,
      fns: mutable.Map[String, Fn],
      yieldClosures: mutable.Set[String]
  ): Option[Fn] =
    def directRewrite(e: Expr, activeNow: Set[String], allowSaved: Boolean): Option[Expr] =
      direct(e, name, activeNow, allowSaved).flatMap(p => applyPlan(p, fns, yieldClosures))
    def descend(activeNow: Set[String])(e: Expr): Option[Expr] =
      e match
        case Expr.Let(x, rhs, b) =>
          val changedRhs = mapBranches(rhs)(go(_, activeNow))
          val changedBody = go(b, activeNow)
          Option.when(changedRhs.isDefined || changedBody.isDefined)(
            Expr.Let(x, changedRhs.getOrElse(rhs), changedBody.getOrElse(b))
          )
        case Expr.Dup(x, b)  => go(b, activeNow).map(Expr.Dup(x, _))
        case Expr.Drop(x, b) => go(b, activeNow).map(Expr.Drop(x, _))
        case Expr.Ret(_)     => None
    def go(e: Expr, activeNow: Set[String]): Option[Expr] =
      e match
        case Expr.Let(now, rhsNow, inner) if isEvNow(rhsNow) =>
          directRewrite(e, activeNow, allowSaved = false).orElse {
            inner match
              case Expr.Let(saved, rhsEnter @ Rhs.Call("fx_ev_enter", _, _), after)
                  if isEvEnter(rhsEnter).contains(now.name) =>
                go(after, activeNow + now.name).map(a => Expr.Let(now, rhsNow, Expr.Let(saved, rhsEnter, a)))
              case _ =>
                go(inner, activeNow + now.name).map(i => Expr.Let(now, rhsNow, i))
          }
        case _ =>
          directRewrite(e, activeNow, allowSaved = true).orElse(descend(activeNow)(e))
    go(fn.body, Set.empty).map(body => fn.copy(body = body))

  private def mapBranches(rhs: Rhs)(f: Expr => Option[Expr]): Option[Rhs] = rhs match
    case Rhs.If(c, t, e) =>
      val left = f(t)
      val right = f(e)
      Option.when(left.isDefined || right.isDefined)(Rhs.If(c, left.getOrElse(t), right.getOrElse(e)))
    case Rhs.Switch(s, cases) =>
      val mapped = cases.map((tag, c) => tag -> f(c))
      Option.when(mapped.exists(_._2.isDefined))(
        Rhs.Switch(
          s,
          mapped.zip(cases).map { case ((tag, changed), (_, original)) => tag -> changed.getOrElse(original) }
        )
      )
    case _ => None

  private def variableUses(e: Expr): Map[String, Int] =
    val atoms = Core.operands(e).flatMap(Core.vars)
    atoms.foldLeft(Map.empty[String, Int]) { (acc, v) =>
      acc.updated(v.name, acc.getOrElse(v.name, 0) + 1)
    }

  private def direct(
      e: Expr,
      caller: String,
      activeNow: Set[String],
      allowSaved: Boolean
  ): Option[Plan] =
    e match
      case Expr.Let(now, rhsNow, inner) if isEvNow(rhsNow) =>
        inner match
          case Expr.Let(saved, rhsEnter, after) if isEvEnter(rhsEnter).contains(now.name) =>
            bracket(caller, saved, after, List(now.name))
          case _ => None
      case Expr.Let(saved, rhsEnter, after)
          if allowSaved && isEvEnter(rhsEnter).exists(n => !activeNow.contains(n)) =>
        bracket(caller, saved, after, Nil)
      case _ => None

  private def bracket(
      caller: String,
      saved: Var,
      after: Expr,
      leading: List[String]
  ): Option[Plan] =
    after match
      case Expr.Let(rest, rhsRest, afterRest) if isEvNow(rhsRest) =>
        readPuts(afterRest, rest.name).flatMap { (pushes, afterPuts, putVars) =>
          if pushes.isEmpty then None
          else
            val dropped =
              leading.map(_ -> 1) ++
                List(saved.name -> 1, rest.name -> pushes.size) ++
                putVars.map(_ -> 0)
            scan(afterPuts, caller, saved, pushes, dropped)
        }
      case _ => None

  private def readPuts(e: Expr, restName: String): Option[(List[Push], Expr, List[String])] =
    e match
      case Expr.Let(x, Rhs.Call("fx_ev_put", List(Atom.IntC(eff, _), Atom.IntC(op, _), ev, Atom.Var(r, _)), _), b)
          if r == restName =>
        readPuts(b, restName).map((ps, tail, vs) => (Push(eff, op, ev) :: ps, tail, x.name :: vs))
      case Expr.Let(_, Rhs.Call("fx_ev_put", _, _), _) => None
      case other                                       => Some((Nil, other, Nil))

  private def scan(
      e: Expr,
      caller: String,
      saved: Var,
      pushes: List[Push],
      dropped: List[(String, Int)]
  ): Option[Plan] =
    def plain(rhs: Rhs): Boolean = rhs match
      case Rhs.Move(_) | _: Rhs.Prim | _: Rhs.Con | _: Rhs.Field | _: Rhs.Closure | _: Rhs.Static | _: Rhs.Needs => true
      case _ => false
    def go(
        cur: Expr,
        kept: List[(Var, Rhs)],
        target: Option[(Var, String, List[Atom], Boolean)],
        dropped: List[(String, Int)]
    ): Option[Plan] =
      cur match
        case Expr.Let(x, Rhs.Call("fx_ev_leave", List(Atom.Var(n, _)), _), b) if n == saved.name =>
          target.map { case (tv, tn, ta, trt) =>
            Plan(caller, tn, tv, ta, trt, pushes, kept.reverse, b, dropped :+ (x.name -> 0))
          }
        case Expr.Let(x, Rhs.Call(f, args, rt), b) if loop(f) =>
          if target.isDefined then None
          else go(b, (x, Rhs.Call(f, args, rt)) :: kept, Some((x, f, args, rt)), dropped)
        case Expr.Let(x, rhs, b) if plain(rhs) =>
          go(b, (x, rhs) :: kept, target, dropped)
        case _ => None
    go(e, Nil, None, dropped)

  private def applyPlan(
      plan: Plan,
      fns: mutable.Map[String, Fn],
      yieldClosures: mutable.Set[String]
  ): Option[Expr] =
    val group =
      if CodataFusion.copied(plan.target) then Core.reach(Set(plan.target), fns).filter(CodataFusion.copied)
      else Set(plan.target, s"${plan.target}.up", s"${plan.target}.end").filter(fns.contains)
    if !loop(plan.target) || !fns.contains(plan.target) then None
    else if plan.pushes.map(p => (p.effect, p.op)).distinct.size != plan.pushes.size then None
    else if plan.targetRuntime then None
    else
      fns.get(plan.caller).flatMap { caller =>
        val uses = variableUses(caller.body)
        val expectedUses = plan.dropped.toMap
        val droppedOk = expectedUses.forall((name, n) => uses.getOrElse(name, 0) == n)
        val argsOk = !plan.targetArgs.flatMap(Core.vars).exists(v => expectedUses.contains(v.name))
        val endOk = !Core.operands(plan.end).flatMap(Core.vars).exists(v => expectedUses.contains(v.name))
        val evOk = !plan.pushes.flatMap(p => Core.vars(p.ev)).exists(v => expectedUses.contains(v.name))
        val externalCalls =
          for
            (n, fn) <- fns.toList if !group(n)
            (_, rhs) <- Core.lets(fn.body)
            g <- rhs match
              case Rhs.Call(f, _, _) if group(f) => List(f)
              case Rhs.Catch(f, _) if group(f)   => List(f)
              case _                             => Nil
          yield n -> g
        val callOk = externalCalls == List(plan.caller -> plan.target) &&
          !fns.values.exists(Core.closures(_).exists(group))
        val externalOk =
          val reachable = Core.reach(group, fns) -- group
          reachable.forall(f => fns.get(f).forall(fn => cleanExternal(fn.body)))
        val indexByPair = plan.pushes.zipWithIndex.map((p, i) => (p.effect, p.op) -> i).toMap
        val groupOk = group.forall(g => fns.get(g).exists(fn => groupGetsOk(fn.body, indexByPair)))
        if droppedOk && argsOk && endOk && evOk && callOk && externalOk && groupOk then
          val used = fns.values.flatMap(f => f.params.map(_.name) ++ Core.lets(f.body).map(_._1.name)).toSet
          val evParams: List[Atom.Var] = plan.pushes.zipWithIndex.map { (push, i) =>
            val base = s"ev.direct$i"
            val chosen =
              if !used.contains(base) then base
              else Iterator.from(1).map(k => s"$base.$k").find(n => !used.contains(n)).getOrElse(base)
            Atom.Var(chosen, push.ev.tpe)
          }
          val marked = plan.pushes.zipWithIndex.collect {
            case (p, i) if Core.vars(p.ev).exists(v => yieldClosures.contains(v.name)) => i
          }.toSet ++ group.flatMap { g =>
            fns.get(g).toList.flatMap(fn =>
              Core.lets(fn.body).collect {
                case (v, GetPair(effect, op)) if yieldClosures.contains(v.name) =>
                  indexByPair.get((effect, op))
              }.flatten
            )
          }
          evParams.zipWithIndex.foreach((v, i) => if marked(i) then yieldClosures += v.name)
          val pairParam = plan.pushes.zip(evParams).map((p, v) => (p.effect, p.op) -> v).toMap
          group.foreach { g =>
            fns.get(g).foreach { fn =>
              fns(g) = fn.copy(params = fn.params ++ evParams, body = rewriteGroup(fn.body, group, evParams, pairParam))
            }
          }
          val evArgs = plan.pushes.map(_.ev)
          val kept = plan.kept.map { (x, rhs) =>
            if x.name == plan.targetVar.name then
              (x, Rhs.Call(plan.target, plan.targetArgs ++ evArgs, plan.targetRuntime))
            else (x, rhs)
          }
          Some(kept.foldRight(plan.end)((let, acc) => Expr.Let(let._1, let._2, acc)))
        else None
      }

  private def cleanExternal(e: Expr): Boolean =
    Core.lets(e).forall { case (_, rhs) =>
      rhs match
        case Rhs.Call(f, _, _) if f.startsWith("fx_ev_") => false
        case _: Rhs.CallClosure | _: Rhs.CallTable       => false
        case _                                           => true
    }

  private def groupGetsOk(body: Expr, pairs: Map[(BigInt, BigInt), Int]): Boolean =
    val lets = Core.lets(body)
    val gets = lets.collect { case (x, GetPair(effect, op)) => x -> (effect, op) }
    val badGet = lets.exists {
      case (_, GetPair(effect, op))                         => !pairs.contains((effect, op))
      case (_, Rhs.Call(f, _, _)) if f.startsWith("fx_ev_") => true
      case (_, _: Rhs.CallTable)                            => true
      case _                                                => false
    }
    val getVars = gets.collect { case (x, pair) if pairs.contains(pair) => x.name }.toSet
    val badClosure = lets.exists {
      case (_, Rhs.CallClosure(Atom.Var(n, _), _, _)) if getVars.contains(n) => false
      case (_, _: Rhs.CallClosure)                                           => true
      case _                                                                 => false
    }
    !badGet && !badClosure

  private def rewriteGroup(
      e: Expr,
      group: Set[String],
      evParams: List[Var],
      pairParam: Map[(BigInt, BigInt), Var]
  ): Expr =
    def rhs(r: Rhs): Rhs = r match
      case GetPair(effect, op)               => pairParam.get((effect, op)).fold[Rhs](r)(v => Rhs.Move(v))
      case Rhs.Call(f, args, rt) if group(f) => Rhs.Call(f, args ++ evParams, rt)
      case Rhs.Catch(f, args) if group(f)    => Rhs.Catch(f, args ++ evParams)
      case other                             => other.mapBranches(rewriteGroup(_, group, evParams, pairParam))
    e match
      case Expr.Let(x, r, b) => Expr.Let(x, rhs(r), rewriteGroup(b, group, evParams, pairParam))
      case Expr.Ret(a)       => Expr.Ret(a)
      case Expr.Dup(x, b)    => Expr.Dup(x, rewriteGroup(b, group, evParams, pairParam))
      case Expr.Drop(x, b)   => Expr.Drop(x, rewriteGroup(b, group, evParams, pairParam))
