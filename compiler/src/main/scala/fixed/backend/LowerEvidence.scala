package fixed.backend

import fixed.ast.{Tree, Trees}
import fixed.backend.CurrentHandlers.runtime
import fixed.core.{EffectRow, SymKind, SymbolId, Type}
import fixed.diagnostics.DiagCode
import fixed.qtt.LinearEffects
import fixed.source.Span
import fixed.typer.{ClauseInfo, Members, Resources}

/** Evidence parameters and the current handlers, for linear and ordinary effects (`spec/effects.md`
  * Rule E7.8, `spec/compilation_model.md` Rule CM5.5). */
private[backend] trait LowerEvidence:
  this: Lower =>

  /** One evidence slot: an operation of a non-abortive effect instance in a row. */
  final private[backend] case class EvidenceSlot(key: String, effect: SymbolId, args: List[Type], op: String)

  /** Runtime and prelude effects whose operations are special-lowered rather than dispatched. */
  private def runtimeEffect(effect: SymbolId): Boolean =
    symbols.modules.getOrElse("std.io", Map.empty).values.exists(_ == effect)

  private def ruleEffect(effect: SymbolId): Boolean =
    symbols(effect).kind != SymKind.Effect || runtimeEffect(effect)

  private def nonAbortiveOps(effect: SymbolId) =
    symbols.membersOf(effect).filter(d => d.kind == SymKind.Operation && !Members.abortive(symbols, effect, d.name))

  /** The non-abortive operations of `effect` that take evidence parameters. */
  private[backend] def evidenceOperations(effect: SymbolId): List[String] =
    if isCleanupEffect(effect) then List("cleanup")
    else if ruleEffect(effect) then Nil
    else nonAbortiveOps(effect).map(_.name).toList

  /** The evidence slots of a row at `sc`'s type substitution, in canonical row and operation order. */
  private[backend] def evidenceSlots(fx: fixed.core.EffectRow, sc: Scope): List[EvidenceSlot] =
    val row = fx.map(t => concrete(t, sc.sigma, sc.bounds))
    row.effects.flatMap { e =>
      val ak = LinearEffects.argsKey(symbols, e.args)
      evidenceOperations(e.sym).map(op => met(EvidenceSlot(evidenceKey(e.sym, ak, op), e.sym, e.args, op)))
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
          s"`${symbols(slot.effect).name}.${slot.op}`: no handler evidence is available for an operation that needs it"
        )
        Atom.UnitC

  private[backend] def evidenceVar(slot: EvidenceSlot): fixed.backend.Atom.Var =
    val v = fresh("ev", CType.Boxed)
    evidenceVars += v.name
    if isCleanupEffect(slot.effect) then cleanupEvidenceVars += v.name
    v

  /** Function `a`, the value of `t`, for a caller that calls it with the row `t` was expected with. As it is, but for
    * two cases. The caller passes the `Cleanup` evidence of that row, and `t` may take less, or the `Cleanup of T` of a
    * `T` whose release performs the effects the row names: its cleanup closure is then built under those handlers at the
    * call. And the row may name an effect that `t` has only as a part of a row variable: the handler of the named one is
    * not for `t`, which is called with what the variable stands for (Rule E8.7).
    */
  private[backend] def adapted(t: Tree, a: Atom, sc: Scope)(k: K): Expr =
    val of = typeOf(t, sc)
    val wanted = unit.typing.flatMap(s => s.types.callbackType(t).map(s.unifier.zonk)).map { e =>
      (e, of) match
        case (g: Type.Generic, h: Type.Generic) if g.params.sizeIs == h.params.size =>
          g.fn.renamed(g.params.zip(h.params).toMap)
        case _ => e.function
    }
    wanted match
      case Some(Type.ArrowType(_, _, expected)) =>
        val own = ownHidden(of)
        val actual = arrowOfType(of)
        val taken = evidenceSlots(cleanupRow(actual.fx), sc)
        val (wide, narrow) = (expanded(expected, sc), expanded(rowOf(t), sc))
        val named = handlerSlots(narrow, sc).map(_.key)
        val others = narrow.effects.exists(isRowVariable) && handlerSlots(wide, sc).exists(s => !named.contains(s.key))
        if !others && evidenceSlots(cleanupRow(expected), sc).map(_.key) == taken.map(_.key) then k(a)
        else
          val entry = Entry(wide, sc)
          val params = Members.params(actual.lhs).map(p => typed(fresh("arg", ctype(p, t.span)), p, t.span))
          val rt = ctype(actual.rhs, t.span)
          val r = typed(fresh("result", rt), actual.rhs, t.span)
          if rowMayCaptureNamed(actual.fx, sc) || rowMayCaptureNamed(expected, sc) then markYieldClosure(a)
          val body = withCleanupEvidence(actual.fx, entry.scope(sc), t.span) { bound =>
            val args = own ++ taken.map(slot => evidenceAt(slot, slot.key, bound, t.span)) ++ params
            def call(k1: K) = Expr.Let(r, Rhs.CallClosure(a, args), k1(r))
            if others then underHandlers(narrow, bound, t.span, value = true)(call)(Expr.Ret(_)) else call(Expr.Ret(_))
          }
          closure(own ++ entry.hidden ++ params, entry.read(body), rt, pure = false)(k)
      case _ => k(a)

  /** Effect row of a function type, empty when it is not an arrow. */
  private[backend] def effectRow(t: Type): EffectRow = t.function match
    case Type.ArrowType(_, _, row) => row
    case _                         => EffectRow.empty

  /** The row of the function that `t` is, before it is read at a scope's types. */
  private[backend] def rowOf(t: Tree): EffectRow = unit.typeOf(t).fold(EffectRow.empty)(of => effectRow(zonked(of)))

  /** Types concretized in `sc` after zonking their solved variables. */
  private[backend] def concreteTypes(ts: List[Type], sc: Scope): List[Type] =
    ts.map(t => typeAt(unit.typing.fold(t)(_.unifier.zonk(t)), sc))

  /** The `Cleanup` entries of `row`: the evidence a function value takes as hidden arguments. */
  private[backend] def cleanupRow(row: EffectRow): EffectRow =
    EffectRow(row.effects.filter(e => isCleanupEffect(e.sym)))

  /** Whether code of row `fx` does no more than give its value ([[fixed.core.SymbolTable.silent]]): a row variable is
    * one that was solved to such effects only, or was left to what no value ever had.
    */
  private[backend] def silent(fx: EffectRow): Boolean =
    def none(t: Type): Boolean = unit.typing.fold(t)(_.unifier.resolve(t)) match
      case Type.TypeVar(_) | Type.UnitType => true
      case Type.TupleType(items)           => items.forall(none)
      case Type.TypeRef(sym, _)            => symbols.silent(sym)
      case _                               => false
    fx.effects.forall(e => symbols.silent(e.sym) || isRowVariable(e) && e.args.forall(none))

  private[backend] def isRowVariable(e: fixed.core.EffectBound): Boolean = symbols(e.sym).kind == SymKind.TypeParam

  /** Whether any function value's effect row needs evidence of a handler installed at run time. False in programs
    * whose function values only perform abortive or linear operations, so capturing handlers need no evidence stack.
    * What a package calls, or is called by, may have such function values. */
  private[backend] lazy val evidenceNeeded: Boolean =
    def effectNeeds(e: fixed.core.EffectBound): Boolean =
      if isRowVariable(e) then true
      else
        val effect = e.sym
        !ruleEffect(effect) && !isCleanupEffect(effect) && nonAbortiveOps(effect).nonEmpty
    def typeNeeds(t: Type): Boolean =
      t match
        case Type.ArrowType(lhs, res, fx) =>
          fx.effects.exists(effectNeeds) || typeNeeds(lhs) || typeNeeds(res)
        case Type.TupleType(ts)     => ts.exists(typeNeeds)
        case Type.TypeRef(_, args)  => args.exists(typeNeeds)
        case Type.Generic(_, _, fn) => typeNeeds(fn)
        case Type.Layer(_, args, _) => args.exists(typeNeeds)
        case _                      => false
    def walk(t: Tree, value: Boolean): Boolean = t match
      case f: Trees.FnDecl =>
        unit.typeOf(f).exists(typeNeeds) || f.body.exists(walk(_, value = true))
      case l: Trees.LambdaExpr => unit.typeOf(l).exists(typeNeeds) || walk(l.body, value = true)
      case a: Trees.Apply      => walk(a.fn, value = false) || a.args.exists(walk(_, value = true))
      case p: Trees.Pipe       => walk(p.lhs, value = true) || walk(p.rhs, value = false)
      case m: Trees.MethodCall => walk(m.receiver, value = true) || m.args.getOrElse(Nil).exists(walk(_, value = true))
      case s: Trees.StaticCall => s.args.getOrElse(Nil).exists(walk(_, value = true))
      case id: Trees.Ident     =>
        (value && fnNamed(id.name).isEmpty && unit.typeOf(id).exists(typeNeeds)) ||
        Trees.children(id).exists(walk(_, value = true))
      case other =>
        (value && unit.typeOf(other).exists(typeNeeds)) || Trees.children(other).exists(walk(_, value = true))
    unit.packageName.nonEmpty || unit.tree.exists {
      case f: Trees.FnDecl => f.body.exists(walk(_, value = true))
      case t               => walk(t, value = true)
    }

  /** Whether this program has any handler clause that lowers through a yield. */
  private[backend] lazy val anyCapturingClause: Boolean =
    unit.tree.exists(t =>
      Trees.subtrees(t).exists {
        case c: Trees.OperationClause =>
          val (_, effect) = clauseEffect(c)
          !Members.abortive(symbols, effect, c.op) && !verifiedLinearClause(c)
        case _ => false
      }
    )

  /** Whether the typer verified clause `c` as a linear tail resume. */
  private[backend] def verifiedLinearClause(c: Trees.OperationClause): Boolean =
    unit.quantities.exists(_.clauseVerified(c))

  /** The typer information and resolved effect of an operation clause. */
  private[backend] def clauseEffect(c: Trees.OperationClause): (Option[ClauseInfo], SymbolId) =
    val info = unit.typing.flatMap(_.types.clauseOf(c))
    (info, info.map(_.effect).orElse(globals.get(c.effect)).getOrElse(SymbolId.Root))

  /** Whether the callback `t`'s effect row may perform a non-abortive operation that is not verified linear, so
    * that a derived `map` or `unfold` must not keep holes live across its call. An open row variable counts when
    * the program has a capturing clause at all (otherwise no pass lowers a yield and the generated code is unchanged).
    */
  private[backend] def rowMayCapture(t: Tree, sc: Scope): Boolean = rowMayCapture(rowOf(t), sc)

  /** Whether an effect row `row`, read at `sc`'s types, may perform a capturing operation. */
  private[backend] def rowMayCapture(row0: EffectRow, sc: Scope): Boolean =
    val row = row0.map(x => typeAt(x, sc))
    row.effects.exists { e =>
      if isRowVariable(e) then unit.packageName.nonEmpty || anyCapturingClause
      else namedMayCapture(e)
    }

  /** Whether a named effect in `row` may perform a capturing operation; row variables are not counted. */
  private[backend] def rowMayCaptureNamed(row0: EffectRow, sc: Scope): Boolean =
    row0.map(x => typeAt(x, sc)).effects.exists(e => !isRowVariable(e) && namedMayCapture(e))

  private def namedMayCapture(e: fixed.core.EffectBound): Boolean =
    val effect = e.sym
    if ruleEffect(effect) || isCleanupEffect(effect) then false
    else
      val ak = LinearEffects.argsKey(symbols, e.args)
      nonAbortiveOps(effect).exists(d => opMayCapture(effect, ak, d.name))

  /** Whether a clause that captures may answer operation `op` of `effect`, at the arguments `ak`: not if it is declared
    * linear, nor if all its clauses resume last. A package has all the clauses of an effect only if it declares it and
    * keeps it private (`spec/effects.md` Rule E3.5.c).
    */
  private[backend] def opMayCapture(effect: SymbolId, ak: String, op: String): Boolean =
    val here = unit.packageName.isEmpty || unit.items.exists {
      case e: Trees.EffectDecl => !e.isPublic && globals.get(e.name).contains(effect)
      case _                   => false
    }
    !unit.quantities.exists(q =>
      if here then q.operationLinear(effect, ak, op) else q.isOperationDeclaredLinear(effect, op)
    )

  /** The effects the row variables of `row`, not yet at `sc`'s types, stand for here, with those of each cleanup, and
    * whether a variable of the enclosing function is left. What that one stands for is not among them, also where `sc`
    * is a clone that knows it: its handlers are the current ones.
    */
  private def solution(row: EffectRow, sc: Scope): (EffectRow, Boolean) =
    def parts(t: Type): (List[fixed.core.EffectBound], Boolean) =
      t match
        case Type.TypeVar(id) if id < 0 => (Nil, true)
        case _: Type.TypeVar            => zonked(t) match
            case _: Type.TypeVar => (Nil, false)
            case solved          => parts(solved)
        case Type.TupleType(items) =>
          val each = items.map(parts)
          (each.flatMap(_._1), each.exists(_._2))
        case Type.TypeRef(sym, List(of)) if isCleanupEffect(sym) =>
          (Resources.cleanupRow(symbols, typeAt(zonked(of), sc)).filterNot(e => isCleanupEffect(e.sym)), false)
        case Type.TypeRef(sym, args) if symbols(sym).kind == SymKind.Effect =>
          (List(fixed.core.EffectBound(sym, args)), false)
        case Type.TypeRef(sym, _) if symbols(sym).kind == SymKind.TypeParam => (Nil, true)
        case _                                                              => (Nil, false)
    val all = row.effects.filter(isRowVariable).flatMap(_.args.headOption).map(parts)
    (EffectRow(all.flatMap(_._1)), all.exists(_._2))

  /** `row` with what its row variables stand for, and the variables only where one of the enclosing function is left. */
  private[backend] def expanded(row: EffectRow, sc: Scope): EffectRow =
    val (variables, named) = row.effects.partition(isRowVariable)
    val (solved, open) = solution(row, sc)
    EffectRow(named ++ solved.effects ++ (if open then variables else Nil))

  /** The operations of `row` that a function value looks up in the current handlers (`fx_ev_get`). */
  private def handlerSlots(row: EffectRow, sc: Scope): List[EvidenceSlot] =
    evidenceSlots(row, sc).filterNot(slot => isCleanupEffect(slot.effect))

  private[backend] def slotId(slot: EvidenceSlot): List[Atom] =
    val op = evidenceOperations(slot.effect).indexOf(slot.op)
    List(instanceId(slot.effect, slot.args), Atom.IntC(BigInt(op), CType.Int(64, signed = true)))

  private val handlers = CType.Boxed

  /** `call`, of a callee of row `row` at the call's types, with the current handlers set to those the callee looks
    * up: those of the effects its row variables stand for, which the function values it calls perform, and, for a
    * function `value`, those its row names. They are left as they are where that changes nothing.
    */
  private[backend] def underHandlers(row: EffectRow, sc: Scope, at: Span, value: Boolean)(call: K => Expr)(k: K): Expr =
    handled(row, sc, at, value)(_ => call)(k)

  /** `call` of a capability's or a derived member, `m`, whose arguments it lowers too: a function value that they call
    * has the handlers of the scope that `call` gets.
    */
  private[backend] def memberCall(m: Trees.MemberCall, sc: Scope)(call: Scope => K => Expr)(k: K): Expr =
    val row = unit.typing.flatMap(_.types.methodSignature(m)).fold(EffectRow.empty)(effectRow)
    if row.effects.exists(isRowVariable) then handled(row, sc, m.span, value = false)(call)(k) else call(sc)(k)

  private def handled(row: EffectRow, sc: Scope, at: Span, value: Boolean)(call: Scope => K => Expr)(k: K): Expr =
    val (solved, open) = solution(row, sc)
    val groups = List(handlerSlots(solved, sc), if value then handlerSlots(row, sc) else Nil).filter(_.nonEmpty)
    if groups.isEmpty && (!open || sc.rest.isEmpty) then call(sc)(k)
    else
      val saved = fresh("handlers", handlers)
      def put(slots: List[EvidenceSlot], rest: Atom.Var, body: Expr): Expr =
        slots.foldRight(body) { (slot, next) =>
          val clause = evidenceAt(slot, slot.key, sc, at)
          Expr.Let(fresh("put", CType.Unit), runtime("fx_ev_put", slotId(slot) ++ List(clause, rest)), next)
        }
      def bracketed(in: Scope) = groups.foldRight(
        call(in)(r => Expr.Let(fresh("left", CType.Unit), runtime("fx_ev_leave", List(saved)), k(r)))
      ) { (slots, body) =>
        val rest = fresh("rest", handlers)
        Expr.Let(rest, runtime("fx_ev_now", Nil), put(slots, rest, body))
      }
      withRest(sc)(in => Expr.Let(saved, runtime("fx_ev_enter", in.rest.toList), bracketed(in)))

  /** What a function value of row `fx` reads on entry: its `Cleanup` evidence comes as hidden parameters, and the
    * clause of each other operation from the current handlers.
    */
  final private[backend] class Entry(fx: EffectRow, sc: Scope):
    private val slots = evidenceSlots(fx, sc).map(slot => slot -> evidenceVar(slot))
    private val (cleanups, looked) = slots.partition((slot, _) => isCleanupEffect(slot.effect))
    private val rest = Option.when(looked.nonEmpty && fx.effects.exists(isRowVariable))(fresh("rest", handlers))
    val hidden: List[Atom.Var] = cleanups.map(_._2)
    def isEmpty: Boolean = slots.isEmpty

    def scope(in: Scope): Scope =
      val held = slots.map((slot, v) => slot.key -> v)
      in.copy(evidence = in.evidence.filter((key, _) => key.endsWith("|cleanup")) ++ held, rest = rest)

    def read(body: Expr): Expr =
      val after = rest.fold(body) { v =>
        val now = fresh("now", handlers)
        val steps = looked.map(_._1).zip(List.fill(looked.size - 1)(fresh("rest", handlers)) :+ v)
        val (chain, _) = steps.foldLeft(((e: Expr) => e, now)) { case ((build, known), (slot, next)) =>
          ((e: Expr) => build(Expr.Let(next, runtime("fx_ev_rest", known :: slotId(slot)), e)), next)
        }
        Expr.Let(now, runtime("fx_ev_now", Nil), chain(body))
      }
      looked.foldRight(after) { case ((slot, v), next) =>
        Expr.Let(v, runtime("fx_ev_get", slotId(slot) ++ lateArgs(slot.key, sc)), next)
      }

  /** Lower a call whose evidence comes from `ref`, prepending it to the call arguments. A call of a generic version
    * (`generic`, [[GenericCallee]]) passes the evidence of that version's own slots ([[genericEvidenceArgs]]).
    * `callee`: the top-level function that `ref` names.
    */
  private[backend] def callEvidenceWith(
      ref: Tree,
      args: List[Tree],
      at: Tree,
      sc: Scope,
      generic: Option[GenericCallee] = None,
      value: Boolean = false,
      callee: Option[SymbolId] = None
  )(k: K)(make: List[Atom] => Rhs): Expr =
    val called = callRow(arrowOfType(typeOf(ref, sc)).fx, at, sc, callee.map(_ -> ref))
    val row = generic.fold(called)(_.instantiated)
    withCleanupEvidence(row, sc, at.span) { scc =>
      val taken = if value then cleanupRow else identity[EffectRow]
      val evs = generic.fold(evidenceArgs(taken(row), scc, at.span))(g =>
        genericEvidenceArgs(g.copy(row = taken(g.row)), scc, at.span)
      )
      all(args, sc)(as => callThenClean(make(evs ++ as), at, args, as, sc, rowOf(ref))(k))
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

  private[backend] def markYieldClosure(a: Atom): Unit =
    if unit.packageName.nonEmpty then
      a match
        case v: Atom.Var => yieldClosures += v.name
        case _           => ()

  /** Closure variables whose function type has an open row variable may perform a capturing operation once a
    * caller fixes that row; in a package, mark them as possible yield sources before any copy renames them.
    * A named row variable can be fixed by any caller; an unnamed one only by a caller outside the package, so
    * it counts only when its owner is an exported function of the package. The typer's placeholder
    * ([[fixed.typer.Rows.key]]) belongs to no function, so it counts.
    */
  private[backend] def markRowVariableClosures(): Unit =
    def exposed(e: fixed.core.EffectBound): Boolean =
      isRowVariable(e) && {
        val owner = symbols(e.sym).owner
        !symbols.isUnnamedRow(e.sym) || owner == SymbolId.Prelude || exported(symbols(owner).name)
      }
    if unit.packageName.nonEmpty then
      types.foreach {
        case (name, Type.ArrowType(_, _, fx)) if fx.effects.exists(exposed) => yieldClosures += name
        case _                                                              => ()
      }
