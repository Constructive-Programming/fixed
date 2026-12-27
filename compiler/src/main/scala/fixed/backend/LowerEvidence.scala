package fixed.backend

import fixed.ast.{Tree, Trees}
import fixed.core.{EffectRow, SymKind, SymbolId, Type}
import fixed.qtt.LinearEffects
import fixed.typer.Members
import fixed.util.{DiagCode, Span}

/** Evidence parameters and captured-row wrappers for linear and ordinary effects (`spec/effects.md`
  * §3.5, `spec/compilation_model.md` Rule CM5.5). */
private[backend] trait LowerEvidence:
  this: Lower =>

  /** One evidence slot: an operation of a non-abortive effect instance in a row. */
  final private[backend] case class EvidenceSlot(key: String, effect: SymbolId, args: List[Type], op: String)

  /** Runtime and prelude effects whose operations are special-lowered rather than dispatched. */
  private def runtimeEffect(effect: SymbolId): Boolean =
    symbols.modules.getOrElse("std.io", Map.empty).values.exists(_ == effect)

  private def ruleEffect(effect: SymbolId): Boolean =
    symbols(effect).kind != SymKind.Effect || runtimeEffect(effect)

  /** The non-abortive operations of `effect` that take evidence parameters. */
  private[backend] def evidenceOperations(effect: SymbolId): List[String] =
    if isCleanupEffect(effect) then List("cleanup")
    else if ruleEffect(effect) then Nil
    else
      symbols.membersOf(effect).filter(_.kind == SymKind.Operation)
        .filterNot(d => Members.abortive(symbols, effect, d.name)).map(_.name).toList

  /** The evidence slots of a row at `sc`'s type substitution, in canonical row and operation order. */
  private[backend] def evidenceSlots(fx: fixed.core.EffectRow, sc: Scope): List[EvidenceSlot] =
    val row = fx.map(t => concrete(t, sc.sigma, sc.bounds))
    row.effects.flatMap { e =>
      val ak = LinearEffects.argsKey(symbols, e.args)
      evidenceOperations(e.sym).map(op => EvidenceSlot(evidenceKey(e.sym, ak, op), e.sym, e.args, op))
    }.distinctBy(_.key)

  private[backend] def evidenceKey(effect: SymbolId, argsKey: String, op: String): String =
    s"${effect.toInt}|$argsKey|$op"

  private[backend] def evidenceArgs(fx: fixed.core.EffectRow, sc: Scope, at: Span): List[Atom] =
    evidenceSlots(fx, sc).map(slot => evidenceAt(slot, slot.key, sc, at))

  /** The evidence `sc` holds under `key` for `slot`, or `B002`. */
  private def evidenceAt(slot: EvidenceSlot, key: String, sc: Scope, at: Span): Atom =
    sc.evidence.get(key) match
      case Some(v) => v
      case None    =>
        problems += problem(
          DiagCode.B002,
          at,
          s"`${symbols(slot.effect).name}.${slot.op}`: no handler evidence is available for a verified linear operation"
        )
        Atom.UnitC

  private[backend] def evidenceVar(slot: EvidenceSlot): fixed.backend.Atom.Var =
    val v = fresh("ev", CType.Boxed)
    evidenceVars += v.name
    if isCleanupEffect(slot.effect) then cleanupEvidenceVars += v.name
    v

  private[backend] lazy val capturedFor: java.util.IdentityHashMap[Tree, Set[SymbolId]] =
    val m = java.util.IdentityHashMap[Tree, Set[SymbolId]]()
    def add(t: Tree, sym: SymbolId): Unit =
      m.put(t, Option(m.get(t)).getOrElse(Set.empty) + sym): Unit
    unit.typing.foreach { s =>
      s.captures.foreach(e => add(e.value, e.effect.sym))
      s.ambientCaptures.foreach(e => add(e.value, e.effect.sym))
    }
    m

  private[backend] def capturedEffects(t: Tree): Set[SymbolId] =
    Option(capturedFor.get(t)).getOrElse(Set.empty)

  private[backend] def capturedExpected(t: Tree): Option[Type] =
    unit.typing.flatMap { s =>
      s.captures.find(_.value eq t).map(_.expected).orElse(s.ambientCaptures.find(_.value eq t).map(_.expected))
    }.map(s => unit.typing.fold(s)(_.unifier.zonk(s)))

  /** Wrap a non-lambda value whose row got captured at this occurrence (Rule E7.8) in a closure
    * that passes the current evidence when it calls the value.
    */
  private[backend] def wrapCapture(t: Tree, a: Atom, sc: Scope, k: K): Expr =
    val captured = capturedEffects(t)
    t match
      /** Wrapped where its value was made, which met the same type. */
      case _: (Trees.Block | Trees.IfExpr | Trees.MatchExpr) => k(a)
      case _: Trees.LambdaExpr                               => adapted(t, a, captured, sc, k)
      case _ if captured.isEmpty                             => adapted(t, a, captured, sc, k)
      case _                                                 =>
        val fx = effectRow(typeOf(t, sc).writtenFunction)

        /** A captured `Cleanup of X` of a concrete X has no handler: synthesize its closure here. */
        if evidenceSlots(fx, sc).isEmpty then k(a)
        else withCleanupEvidence(fx, sc, t.span)(scc => wrapWith(t, a, fx, scc, k))

  /** Closure `a` of function `t` for a caller that passes the evidence of the row `t` was expected with. `t` may take
    * less (it performs fewer effects, or `captured` ones by the handler around it), or the `Cleanup of T` of a `T`
    * whose release performs the effects the expected row names: its cleanup closure is then built under those
    * handlers at the call.
    */
  private def adapted(t: Tree, a: Atom, captured: Set[SymbolId], sc: Scope, k: K): Expr =
    val of = typeOf(t, sc)
    val wanted = unit.typing.flatMap(s => s.types.callbackType(t).map(s.unifier.zonk)).map { e =>
      (e, of) match
        case (g: Type.Generic, h: Type.Generic) if g.params.sizeIs == h.params.size =>
          g.fn.renamed(g.params.zip(h.params).toMap)
        case _ => e.function
    }
    wanted match
      case Some(Type.ArrowType(_, _, expected)) if expected.effects.nonEmpty =>
        val own = ownHidden(of)
        val actual = arrowOfType(of)
        val slots = evidenceSlots(cleanupRow(expected), sc)
        val taken = evidenceSlots(cleanupRow(actual.fx), sc).filterNot(slot => captured.contains(slot.effect))
        if slots.map(_.key) == taken.map(_.key) then k(a)
        else
          val hidden = slots.map(slot => slot.key -> evidenceVar(slot))
          val inner = sc.copy(evidence = sc.evidence ++ hidden)
          val params = Members.params(actual.lhs).map(p => typed(fresh("arg", ctype(p, t.span)), p, t.span))
          val rt = ctype(actual.rhs, t.span)
          val r = typed(fresh("result", rt), actual.rhs, t.span)
          val body =
            withCleanupEvidence(EffectRow(actual.fx.effects.filterNot(e => captured(e.sym))), inner, t.span) { bound =>
              val args = own ++ taken.map(slot => evidenceAt(slot, slot.key, bound, t.span)) ++ params
              Expr.Let(r, Rhs.CallClosure(a, args), Expr.Ret(r))
            }
          closure(own ++ hidden.map(_._2) ++ params, body, rt, pure = false)(k)
      case _ => k(a)

  private def wrapWith(t: Tree, a: Atom, fx: EffectRow, sc: Scope, k: K): Expr =
    val evs = evidenceArgs(cleanupRow(fx), sc, t.span)
    val expected = capturedExpected(t).orElse(unit.typeOf(t)).map(typeAt(_, sc))
    val own = expected.toList.flatMap(ownHidden)
    val cleaned =
      expected.toList.flatMap(e => evidenceSlots(effectRow(e), sc).filter(_ => own.nonEmpty)).map(evidenceVar)
    expected.map(_.function) match
      case Some(Type.ArrowType(lhs, ret, _)) =>
        val argTypes = Members.params(lhs)
        val params = argTypes.zipWithIndex.map { (ty, i) =>
          typed(fresh(s"arg$i", ctype(ty, t.span)), ty, t.span)
        }
        val r = typed(fresh("r", ctype(ret, t.span)), ret, t.span)
        val body = underHandlers(fx, sc, t.span, value = true)(k1 =>
          Expr.Let(r, Rhs.CallClosure(a, own ++ evs ++ cleaned ++ params), k1(r))
        )(Expr.Ret(_))
        closure(
          own ++ cleaned ++ params,
          body,
          ctype(ret, t.span),
          pure = false,
          diag = Some(s"wrapper @ ${diagLocation(t.span)}")
        )(k)
      case _ => k(a)

  /** Effect row of a function type, empty when it is not an arrow. */
  private[backend] def effectRow(t: Type): EffectRow = t.function match
    case Type.ArrowType(_, _, row) => row
    case _                         => EffectRow.empty

  /** Types concretized in `sc` after zonking their solved variables. */
  private[backend] def concreteTypes(ts: List[Type], sc: Scope): List[Type] =
    ts.map(t => typeAt(unit.typing.fold(t)(_.unifier.zonk(t)), sc))

  /** The `Cleanup` entries of `row`: the evidence a function value takes as hidden arguments. */
  private[backend] def cleanupRow(row: EffectRow): EffectRow =
    EffectRow(row.effects.filter(e => isCleanupEffect(e.sym)))

  private def isRowVariable(e: fixed.core.EffectBound): Boolean = symbols(e.sym).kind == SymKind.TypeParam

  /** The effects the row variables of `row` stand for here, and whether a variable of the enclosing function is left. */
  private def solution(row: EffectRow, sc: Scope): (EffectRow, Boolean) =
    def parts(t: Type): (List[fixed.core.EffectBound], Boolean) =
      concrete(unit.typing.fold(t)(_.unifier.zonk(t)), sc.sigma, sc.bounds) match
        case Type.TupleType(items) =>
          val each = items.map(parts)
          (each.flatMap(_._1), each.exists(_._2))
        case Type.TypeRef(sym, args) if symbols(sym).kind == SymKind.Effect =>
          (List(fixed.core.EffectBound(sym, args)), false)
        case Type.TypeRef(sym, _) if symbols(sym).kind == SymKind.TypeParam => (Nil, true)
        case _                                                              => (Nil, false)
    val all = row.effects.filter(isRowVariable).flatMap(_.args.headOption).map(parts)
    (EffectRow(all.flatMap(_._1)), all.exists(_._2))

  /** The operations of `row` that a function value looks up in the current handlers (`fx_ev_get`). */
  private def handlerSlots(row: EffectRow, sc: Scope): List[EvidenceSlot] =
    evidenceSlots(row, sc).filterNot(slot => isCleanupEffect(slot.effect))

  private def slotId(slot: EvidenceSlot): List[Atom] =
    val op = evidenceOperations(slot.effect).indexOf(slot.op)
    List(instanceId(slot.effect, slot.args), Atom.IntC(BigInt(op), CType.Int(64, signed = true)))

  private val handlers = CType.Int(64, signed = true)

  private def runtime(f: String, args: List[Atom]): Rhs = Rhs.Call(f, args, runtime = true)

  /** `call`, of a callee of row `row` at the call's types, with the current handlers set to those the callee looks
    * up: those of the effects its row variables stand for, which the function values it calls perform, and, for a
    * function `value`, those its row names. They are left as they are where that changes nothing.
    */
  private[backend] def underHandlers(row: EffectRow, sc: Scope, at: Span, value: Boolean)(call: K => Expr)(k: K): Expr =
    val (solved, open) = solution(row, sc)
    val groups = List(handlerSlots(solved, sc), if value then handlerSlots(row, sc) else Nil).filter(_.nonEmpty)
    if groups.isEmpty && (!open || sc.rest.isEmpty) then call(k)
    else
      val saved = fresh("handlers", handlers)
      def put(slots: List[EvidenceSlot], rest: Atom.Var, body: Expr): Expr =
        slots.foldRight(body) { (slot, next) =>
          val clause = evidenceAt(slot, slot.key, sc, at)
          Expr.Let(fresh("put", CType.Unit), runtime("fx_ev_put", slotId(slot) ++ List(clause, rest)), next)
        }
      val bracketed = groups.foldRight(
        call(r => Expr.Let(fresh("left", CType.Unit), runtime("fx_ev_leave", List(saved)), k(r)))
      ) { (slots, body) =>
        val rest = fresh("rest", handlers)
        Expr.Let(rest, runtime("fx_ev_now", Nil), put(slots, rest, body))
      }
      def enter(from: Atom) = Expr.Let(saved, runtime("fx_ev_enter", List(from)), bracketed)
      sc.rest match
        case Some(v) => enter(v)
        case None    =>
          val now = fresh("now", handlers)
          Expr.Let(now, runtime("fx_ev_now", Nil), enter(now))

  /** What a function value of row `fx` reads on entry: its `Cleanup` evidence comes as hidden parameters, and the
    * clause of each other operation, but of the `captured` effects, from the current handlers.
    */
  final private[backend] class Entry(fx: EffectRow, sc: Scope, captured: Set[SymbolId] = Set.empty):
    private val slots =
      evidenceSlots(fx, sc).filterNot(slot => captured.contains(slot.effect)).map(slot => slot -> evidenceVar(slot))
    private val (cleanups, looked) = slots.partition((slot, _) => isCleanupEffect(slot.effect))
    private val rest = Option.when(looked.nonEmpty && fx.effects.exists(isRowVariable))(fresh("rest", handlers))
    val hidden: List[Atom.Var] = cleanups.map(_._2)
    def isEmpty: Boolean = slots.isEmpty

    def scope(in: Scope): Scope =
      val held = slots.map((slot, v) => slot.key -> v)
      in.copy(evidence = (in.evidence -- held.map(_._1)) ++ held, rest = rest)

    def read(body: Expr): Expr =
      val after = rest.fold(body) { v =>
        val now = fresh("now", handlers)
        val steps = looked.map(_._1).zip(List.fill(looked.size - 1)(fresh("rest", handlers)) :+ v)
        val (chain, _) = steps.foldLeft(((e: Expr) => e, now)) { case ((build, known), (slot, next)) =>
          ((e: Expr) => build(Expr.Let(next, runtime("fx_ev_rest", known :: slotId(slot)), e)), next)
        }
        Expr.Let(now, runtime("fx_ev_now", Nil), chain(body))
      }
      looked.foldRight(after) { case ((slot, v), next) => Expr.Let(v, runtime("fx_ev_get", slotId(slot)), next) }

  /** Lower a call whose evidence comes from `ref`, prepending it to the call arguments. A call of a generic version
    * (`generic`, [[GenericCallee]]) passes the evidence of that version's own slots ([[genericEvidenceArgs]]).
    */
  private[backend] def callEvidenceWith(
      ref: Tree,
      args: List[Tree],
      at: Tree,
      sc: Scope,
      generic: Option[GenericCallee] = None,
      value: Boolean = false
  )(k: K)(make: List[Atom] => Rhs): Expr =
    val row = generic.fold(callRow(arrowOfType(typeOf(ref, sc)).fx, at, sc))(_.instantiated)
    withCleanupEvidence(row, sc, at.span) { scc =>
      val taken = if value then cleanupRow else identity[EffectRow]
      val evs = generic.fold(evidenceArgs(taken(row), scc, at.span))(g =>
        genericEvidenceArgs(g.copy(row = taken(g.row)), scc, at.span)
      )
      all(args, sc)(as => callThenClean(make(evs ++ as), at, args, as, sc, row)(k))
    }

  /** A callee lowered once for all its instantiations (a baseline version, a generic nested fn): its own `row`,
    * whose slots `own` (the scope its definition reads the row in) gives, and the call's type arguments `sigma`.
    */
  final private[backend] case class GenericCallee(row: EffectRow, own: Scope, sigma: Map[SymbolId, Type]):
    def instantiated: EffectRow = row.map(TypeOps.subst(_, sigma))

  /** The evidence a call passes to generic callee `g`: one argument per slot of `g`'s own row, each the evidence for
    * that slot at the call's types. Read from the instantiated row instead, `Cleanup of A` and `Cleanup of B` would be
    * one slot at `A = B` while the callee takes two.
    */
  private[backend] def genericEvidenceArgs(g: GenericCallee, sc: Scope, at: Span): List[Atom] =
    evidenceSlots(g.row, g.own).map { slot =>
      val args = slot.args.map(a => concrete(TypeOps.subst(a, g.sigma), sc.sigma, sc.bounds))
      evidenceAt(slot, evidenceKey(slot.effect, LinearEffects.argsKey(symbols, args), slot.op), sc, at)
    }
