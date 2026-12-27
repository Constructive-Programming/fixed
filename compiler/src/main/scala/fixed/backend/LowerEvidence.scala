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
        withCleanupEvidence(fx, sc, t.span)(scc => wrapWith(t, a, evidenceArgs(fx, scc, t.span), sc, k))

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
        val slots = evidenceSlots(expected, sc)
        val taken = evidenceSlots(actual.fx, sc).filterNot(slot => captured.contains(slot.effect))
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

  private def wrapWith(t: Tree, a: Atom, evs: List[Atom], sc: Scope, k: K): Expr =
    if evs.isEmpty then k(a)
    else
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
          val body = Expr.Let(r, Rhs.CallClosure(a, own ++ evs ++ cleaned ++ params), Expr.Ret(r))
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

  /** The evidence arguments for a call through `ref` at `sc`. */
  private[backend] def callEvidence(ref: Tree, sc: Scope, at: Tree): List[Atom] =
    evidenceArgs(callRow(arrowOfType(typeOf(ref, sc)).fx, at, sc), sc, at.span)

  /** Lower a call whose evidence comes from `ref`, prepending it to the call arguments. A call of a generic version
    * (`generic`, [[GenericCallee]]) passes the evidence of that version's own slots ([[genericEvidenceArgs]]).
    */
  private[backend] def callEvidenceWith(
      ref: Tree,
      args: List[Tree],
      at: Tree,
      sc: Scope,
      generic: Option[GenericCallee] = None
  )(k: K)(make: List[Atom] => Rhs): Expr =
    val row = generic.fold(callRow(arrowOfType(typeOf(ref, sc)).fx, at, sc))(_.instantiated)
    withCleanupEvidence(row, sc, at.span) { scc =>
      val evs = generic.fold(callEvidence(ref, scc, at))(genericEvidenceArgs(_, scc, at.span))
      all(args, sc)(as => callThenClean(make(evs ++ as), at, args, as, sc)(k))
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
