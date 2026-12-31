package fixed.backend

import fixed.ast.Trees
import fixed.backend.Atom.Var
import fixed.backend.CurrentHandlers.runtime
import fixed.core.SymKind
import fixed.source.Span
import fixed.typer.{Effects, Members}

/** Handlers whose clause may resume under other handlers than those they were installed under (`spec/effects.md` Rule
  * E7.8, `formal/Fixed/Handlers.lean`). Such a handler is a border. The code it handles never holds a clause from outside:
  * it gets one that looks the handler up when it is called, in the level that each entry of the border sets, and runs its
  * clause there.
  */
private[backend] trait HandlerBorders:
  this: Lower =>

  /** How a capturing handler clause reaches its continuation while its body is lowered. */
  private[backend] enum CapturingResume:
    /** Through a continuation closure variable (the escaping or captured case). */
    case Closure(kFn: Var)

    /** Through a direct call of a generated resume function, with the fixed chain and snapshot arguments. At a border,
      * installed in the scope `border`, the handlers among them are those where `resume` is.
      */
    case Direct(code: String, fixed: List[Var], border: Option[Scope])

  /** The continuation target of the capturing handler clause whose body is being lowered, if any. */
  private val inCapturingClause = scala.util.DynamicVariable(Option.empty[CapturingResume])

  /** Lower a clause body with `resume` targeting `resume` (none in a linear, abortive or return clause). */
  private[backend] def inClause[A](resume: Option[CapturingResume])(body: => A): A =
    inCapturingClause.withValue(resume)(body)

  /** `resume(argument)`, the tree `t`, in the clause of a capturing handler, if `t` is in one. */
  private[backend] def resumed(argument: fixed.ast.Tree, t: fixed.ast.Tree, sc: Scope)(k: K): Option[Expr] =
    inCapturingClause.value.map(target =>
      expr(argument, sc)(arg =>
        target match
          case CapturingResume.Closure(kFn)                     => bind(Rhs.CallClosure(kFn, List(arg)), t, sc)(k)
          case CapturingResume.Direct(code, fixed, None)        => bind(Rhs.Call(code, fixed :+ arg, false), t, sc)(k)
          case CapturingResume.Direct(code, fixed, Some(there)) =>
            withRest(sc) { here =>
              val now = there.evidence.toList.map((key, v) => v -> here.evidence.getOrElse(key, v)).toMap ++
                there.rest.zip(here.rest)
              bind(Rhs.Call(code, fixed.map(v => now.getOrElse(v, v)) :+ arg, false), t, sc)(k)
            }
      )
    )

  /** `use` of `sc` with the handlers of its row variable in a variable. */
  private[backend] def withRest(sc: Scope)(use: Scope => Expr): Expr =
    if sc.rest.isDefined then use(sc)
    else
      val now = fresh("now", CType.Boxed)
      Expr.Let(now, runtime("fx_ev_now", Nil), use(sc.copy(rest = Some(now))))

  private def resumesElsewhere(c: Trees.OperationClause): Boolean =
    Effects.resumesElsewhere(c.body)(n => !Members.abortive(symbols, clauseEffect(n)._2, n.op))

  /** Whether the `handle` of `clauses`, in `sc`, is a border: only where its code may look a handler up outside.
    *
    * ponytail: where some function value of the program needs handlers, any code is taken to look for one outside; ask
    * whether a row variable of the enclosing function is open if a multi-shot handler shows the cost.
    */
  private[backend] def isBorder(clauses: List[Trees.OperationClause], sc: Scope): Boolean =
    clauses.exists(resumesElsewhere) &&
      (outsideKeys(sc).nonEmpty || sc.rest.isDefined || evidenceNeeded)

  /** The operations whose clauses `sc` has by name, less the cleanups, in one order. */
  private[backend] def outsideKeys(sc: Scope): List[String] =
    sc.evidence.keys.filterNot(_.endsWith("|cleanup")).toList.sorted

  /** Whether code of this unit may run in a border: one of its own, or, in a package, one of a package that calls it. */
  private[backend] lazy val bordersMayExist: Boolean =
    unit.packageName.nonEmpty || unit.tree.exists(t =>
      Trees.subtrees(t).exists {
        case h: Trees.HandleExpr => h.operationClauses.exists(resumesElsewhere)
        case _                   => false
      }
    )

  /** The slot of each evidence key met. */
  private val slotOf = scala.collection.mutable.HashMap.empty[String, EvidenceSlot]

  private[backend] def met(slot: EvidenceSlot): EvidenceSlot = slotOf.getOrElseUpdate(slot.key, slot)

  /** Per operation of known types, the code of [[late]], which takes only the register. */
  private val lateCode = scala.collection.mutable.HashMap.empty[String, String]

  /** A clause for operation `key` that runs the one which the register `from` finds when it is called. */
  private def late(key: String, from: Var, sc: Scope, at: Span): Rhs.Closure =
    lateCode.get(key).fold(
      lateClause(slotOf(key), from, sc, at)(Expr.Ret(_)) match
        case Expr.Let(_, made: Rhs.Closure, _) =>
          if made.captures == List(from) then lateCode(key) = made.code
          made
        case other => sys.error(s"internal: a clause is no closure: $other")
    )(Rhs.Closure(_, List(from)))

  /** What [[HandlerBorders.looked]] needs of [[late]] for a function value's lookup of `key`. */
  private[backend] def lateArgs(key: String, sc: Scope): List[Atom] =
    if !bordersMayExist then Nil
    else
      val from = fresh("from", CType.Boxed)
      val made = late(key, from, sc, Span.NoSpan)
      Atom.StrC(made.code) :: made.captures.map(a => if a == from then Atom.UnitC else a)

  private def lateClause(slot: EvidenceSlot, from: Var, sc: Scope, at: Span)(k: Var => Expr): Expr =
    val op = symbols.membersOf(slot.effect).find(d => d.kind == SymKind.Operation && d.name == slot.op).get
    val sigma = symbols.typeParamsOf(slot.effect).zip(slot.args).toMap
    val (takes, gives) = TypeOps.signature(op.info)
    def there(t: fixed.core.Type) = concrete(TypeOps.subst(t, sigma), sc.sigma, sc.bounds)
    val ret = ctype(there(gives), at)
    val params = takes.map(there).map(t => typed(fresh("arg", ctype(t, at)), t, at))
    val (clause, left) = (fresh("clause", CType.Boxed), fresh("left", CType.Boxed))
    val (result, out) = (fresh("result", ret), fresh("out", ret))
    if opMayCapture(slot.effect, fixed.qtt.LinearEffects.argsKey(symbols, slot.args), slot.op) then
      markYieldClosure(clause)
    val run = s"handle.late.${ids.next()}"
    val body = Expr.Let(result, Rhs.CallClosure(clause, params), Expr.Ret(result))
    val taken = captures(body, Nil)
    fns(run) = Fn(run, taken, ret, body)
    val looked = from :: slotId(slot)
    val steps = Expr.Let(
      clause,
      runtime("fx_ev_find", looked),
      Expr.Let(
        left,
        runtime("fx_ev_go", looked),
        Expr.Let(
          out,
          Rhs.Catch(run, taken),
          Expr.Let(fresh("inner", CType.Boxed), runtime("fx_ev_back", List(left)), Expr.Ret(out))
        )
      )
    )
    closure(params, steps, ret, handler = true)(k)

  /** The scope of what border `prompt` handles, given the clauses `own` of its that capture: each operation of `outside`
    * is looked up, by its place among the clauses of the level. `use` also gets the register to start with.
    */
  private[backend] def insideBorder(
      prompt: Var,
      outside: Map[String, Int],
      own: Map[String, Var],
      sc: Scope,
      at: Span
  )(use: (Scope, Var) => Expr): Expr =
    def view(index: Int)(rest: Var => Expr): Expr =
      val v = fresh("view", CType.Boxed)
      Expr.Let(v, runtime("fx_ev_view", List(prompt, Atom.IntC(index, CType.Int(64, signed = true)))), rest(v))
    def go(left: List[(String, Int)], found: Map[String, Var]): Expr =
      left match
        case (key, i) :: more =>
          val v = fresh("late", CType.Boxed)
          view(i)(from => Expr.Let(v, late(key, from, sc, at), go(more, found.updated(key, v))))
        case Nil =>
          view(-1) { base =>
            val cleanups = sc.evidence.filter((key, _) => key.endsWith("|cleanup"))
            use(sc.copy(evidence = cleanups ++ found, rest = Some(base)), base)
          }
    go(outside.toList.sortBy(_._2), own)

private[backend] object HandlerBorders:

  /** The lookups of function values, `fx_ev_get(effect, operation, code, captures)`, as the runtime's: where the handler
    * is outside of a border, closure `code` looks it up at each call, from the register now, which takes the place of the
    * unit among its captures. [[DirectEvidence]], which comes before, sees one call.
    */
  def looked(fns: List[Fn]): List[Fn] =
    fns.map(f =>
      f.copy(body = Core.rebuilt(f.body) {
        case (x, Rhs.Call("fx_ev_get", effect :: op :: Atom.StrC(code) :: captures, true), b) =>
          def v(base: String, t: CType): Var = Var(s"${x.name}.$base", t)
          val (crosses, now) = (v("crosses", CType.Bool), v("now", CType.Boxed))
          val id = List(effect, op)
          def got(name: String, rhs: Rhs): Expr =
            val r = v(name, CType.Boxed)
            Expr.Let(r, rhs, Expr.Ret(r))
          val late = got("late", Rhs.Closure(code, captures.map(a => if a == Atom.UnitC then now else a)))
          val found = got("found", runtime("fx_ev_get", id))
          val chosen = Rhs.If(crosses, Expr.Let(now, runtime("fx_ev_now", Nil), late), found)
          Expr.Let(crosses, runtime("fx_ev_crosses", id), Expr.Let(x, chosen, b))
        case (x, rhs, b) => Expr.Let(x, rhs, b)
      })
    )
