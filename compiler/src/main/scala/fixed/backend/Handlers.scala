package fixed.backend

import fixed.ast.{Tree, Trees}
import fixed.backend.Atom.Var
import fixed.core.{SymbolId, Type, TypeF, render}
import fixed.qtt.LinearEffects
import fixed.typer.{ClauseInfo, Members}
import fixed.util.DiagCode

/** Effect operations and `handle` (slice §4.6; Rules E3.5, PR9.2): abortive operations record
  * `fx_abort` and unwind to their handler; verified linear operations call their clause closure
  * directly and receive its value, with no continuation.
  */
private[backend] trait Handlers:
  this: Lower =>

  private[backend] def effectId(effect: SymbolId): Atom =
    failureId(BigInt(effectCode(effect)), symbols.render(Type.TypeRef(effect, Nil)))

  /** The name of each failure id this program raises or catches, for `e.effectName()` of a suppressed failure. */
  private val failureNames = scala.collection.mutable.LinkedHashMap.empty[BigInt, String]

  /** The canonical identity ([[InstanceIds.canonical]]) of each failure id this program raises or catches, for the
    * collision checks of [[InstanceIds]]: here, and at link time across packages (`; fx.failure` lines of its IR).
    */
  private[backend] val failureKeys = scala.collection.mutable.LinkedHashMap.empty[BigInt, String]

  private def failureId(id: BigInt, name: String): Atom =
    failureNames.getOrElseUpdate(id, name)
    Atom.IntC(id, CType.Int(64, signed = true))

  /** Record `key` for `id`; a second key for one id is a collision, refused rather than a catch of the wrong instance. */
  private def keyed(id: BigInt, key: String): BigInt =
    failureKeys.get(id) match
      case Some(other) if other != key =>
        problems += problem(
          DiagCode.B005,
          fixed.util.Span.NoSpan,
          s"the effect instances `$other` and `$key` have the same run-time identity ${InstanceIds.show(id)}"
        )
      case _ => failureKeys(id) = key
    id

  /** The effect part of a failure id (`spec/effects.md` Rule E4.2): a prelude effect's symbol, the same in every
    * module the compiler builds, else derived from the effect's package-qualified name ([[InstanceIds]]), so that
    * modules compiled apart agree on it.
    */
  private def effectCode(effect: SymbolId): Long =
    if symbols.preludeName(effect).nonEmpty then effect.toInt.toLong
    else
      val key = InstanceIds.qualified(symbols, unit.packageName)(effect)
      keyed(BigInt(InstanceIds.effectCode(key)), key).toLong

  /** The run-time identity of a failure of `effect` at the `of` arguments `args` (`spec/effects.md` Rule E4.2): the
    * effect part ([[effectCode]]) in the low 32 bits, and in the high 32 bits the instance's tag, derived from the
    * canonical, package-qualified spelling of the effect and its arguments ([[InstanceIds.canonical]]: symbols, not
    * layouts, so two types of one layout get two tags, and two types of one name in two packages do too). So every
    * module compiled apart gives one instance one id, whatever it meets first; a tag that two instances would share
    * is refused here and at link time ([[keyed]]). The tag is 0, "instance not known", for an effect with no `of`
    * argument and for arguments that are not all known here (a type parameter of a version shared by its instances,
    * `--no-specialise`). The runtime's catch reads it (`fx_abort_catch`): an untagged catch takes every instance of
    * its effect, a tagged one its own instance only, and it ends the program (status 104) on an untagged failure of
    * its effect rather than guess the instance.
    */
  private[backend] def instanceId(effect: SymbolId, args: List[Type]): Atom =
    instanceTag(effect, args).fold(effectId(effect)) { tag =>
      failureId((BigInt(tag) << 32) | BigInt(effectCode(effect)), symbols.render(Type.TypeRef(effect, args)))
    }

  /** Whether `t` names no type parameter and no unsolved variable: its own instance, at every call. */
  private def closedType(t: Type): Boolean = !t.any {
    case _: TypeF.TypeVarF                                                           => true
    case TypeF.TypeRefF(sym, _) if symbols(sym).kind == fixed.core.SymKind.TypeParam => true
  }

  private def instanceTag(effect: SymbolId, args: List[Type]): Option[Long] =
    Option.when(args.nonEmpty && args.forall(closedType)) {
      val instance = Type.TypeRef(effect, args)

      /** A program's ids never leave it, so a form with no portable spelling keeps its module-local one there. */
      val key = InstanceIds.canonical(symbols, unit.packageName)(instance).getOrElse {
        if unit.packageName.isDefined then
          problems += problem(
            DiagCode.B005,
            fixed.util.Span.NoSpan,
            s"the effect instance `${symbols.render(instance)}` has no name that packages compiled apart agree on"
          )
        s"local:$instance"
      }
      val tag = InstanceIds.tag(key)
      keyed((BigInt(tag) << 32) | BigInt(effectCode(effect)), key)
      tag
    }

  /** An effect operation: abortive operations abort (`Aborts`); verified linear operations call the
    * clause closure held in the current scope's evidence for the call site.
    */
  private[backend] def operation(s: Trees.StaticCall, effect: SymbolId, sc: Scope)(k: K): Expr =
    val name = symbols.preludeName(effect)
    val arithKind = Map("Overflow" -> 0, "DivideByZero" -> 1, "OutOfBounds" -> 2).get(name)
    if Members.abortive(symbols, effect, s.method) then
      if name == "Decode" && s.method == "invalidUtf8" then
        all(s.args.getOrElse(Nil), sc) { as =>
          val off = as.headOption.getOrElse(Atom.IntC(0, CType.Int(64, signed = false)))
          val call = Rhs.Call("fx_abort_decode", List(effectId(effect), off), runtime = true)
          Expr.Let(fresh("abort", CType.Unit), call, k(Atom.UnitC))
        }
      else
        arithKind.fold(payloadAbort(s, effect, sc)(k)) { kind =>
          val at =
            List(effectId(effect), Atom.IntC(BigInt(kind), CType.Int(32, signed = true)), Atom.StrC(position(s.span)))
          Expr.Let(fresh("abort", CType.Unit), Rhs.Call("fx_abort_arith", at, runtime = true), k(Atom.UnitC))
        }
    else
      val args = s.args.getOrElse(Nil)
      val ak = LinearEffects.argsKey(symbols, operationArgs(s, effect, sc))
      val key = evidenceKey(effect, ak, s.method)
      sc.evidence.get(key) match
        case Some(ev) =>
          all(args, sc)(as => bind(Rhs.CallClosure(ev, as), s, sc)(k))
        case None =>
          problems += problem(
            DiagCode.B002,
            s.span,
            s"`${s.qualifier}.${s.method}`: only abortive or verified linear operations are supported"
          )
          k(Atom.UnitC)

  /** Record the effect and its payload. The runtime keeps the payload in a pointer-sized field, so an
    * immediate or a slot travels there as its 64 bits, and the handler clause takes it back at its type
    * ([[handle]]). The payload's value witness goes with it: `ref` for a reference, the slot's own for a
    * value of parameter type, `imm8` for bits that hold no reference; the runtime releases through it a
    * payload no clause takes, such as a suppressed failure's (`docs/plans/resource-ownership.md`).
    */
  private def payloadAbort(s: Trees.StaticCall, effect: SymbolId, sc: Scope)(k: K): Expr =
    val args = s.args.getOrElse(Nil)
    all(args, sc) { as =>
      val (payload, u) = (as.headOption.getOrElse(Atom.StrC("")), fresh("abort", CType.Unit))
      val id = instanceId(effect, operationArgs(s, effect, sc))

      val source = args.headOption.map(typeOf(_, sc))

      /** A payload whose type has a release must reach a clause that runs it, never a free (Rule Q7.6.b). */
      val owned = source.exists(t => closedType(t) && needsCleanup(t))
      def abort(p: Atom, w: Atom) =
        Expr.Let(
          u,
          Rhs.Call(if owned then "fx_abort_owned" else "fx_abort", List(id, p, w), runtime = true),
          k(Atom.UnitC)
        )
      val witness = payload match
        case v: Atom.Var if v.tpe.slot                              => Core.witnessOf(v).get
        case _ if payload.tpe.flat && payload.tpe.words.sizeIs == 1 => witnessAtom(source.get)
        case _ => Atom.StaticWitness(if payload.tpe.boxed || payload.tpe.flat then "ref" else "imm8")
      if payload.tpe.boxed then abort(payload, witness)
      else if flat && payload.tpe.slot then
        val fits = fresh("w.fit", CType.Witness)
        val (there, bits) = (fresh("fitted", CType.Slot(fits.name)), fresh("payload", CType.Boxed))
        Expr.Let(
          fits,
          Rhs.Call(Accessors.fits, List(witness, one), runtime = true),
          Expr.Let(
            there,
            Rhs.Call(Accessors.fit, List(payload, witness, one), runtime = true),
            Expr.Let(bits, Rhs.Move(there), abort(bits, fits))
          )
        )
      else if payload.tpe.immediate || payload.tpe.slot || payload.tpe.flat ||
        payload.tpe == CType.Int(64, signed = false)
      then
        val bits = fresh("payload", CType.Boxed)
        Expr.Let(bits, Rhs.Move(payload), abort(bits, witness))
      else unsupported(s.span, "an abortive operation with a scalar payload", k)
    }

  /** `handle subject: clauses`. The subject runs as its own function under a `Catch` boundary; an
    * abortive clause dispatches on the runtime's abort flag, and each verified linear clause is a
    * closure installed as that operation's evidence for the subject.
    */
  private[backend] def handle(h: Trees.HandleExpr, sc: Scope)(k: K): Expr =
    val arithmetic = Set("Overflow", "DivideByZero")
    arithHandled ++= h.operationClauses.flatMap(c => globals.get(c.effect).map(symbols.preludeName)).filter(arithmetic)
    val clauses = h.operationClauses.map { c =>
      val info = unit.typing.flatMap(_.types.clauseOf(c))
      val effect = info.map(_.effect).orElse(globals.get(c.effect)).getOrElse(SymbolId.Root)
      (c, info, effect)
    }
    val abortiveClauses =
      clauses.collect { case (c, info, effect) if Members.abortive(symbols, effect, c.op) => (c, info) }
    val linearClauses = clauses.flatMap { case (c, infoOpt, effect) =>
      if Members.abortive(symbols, effect, c.op) then None
      else
        infoOpt match
          case Some(info) if unit.quantities.exists(_.clauseVerified(c)) => Some(c -> info)
          case _                                                         =>
            problems += problem(
              DiagCode.B002,
              c.span,
              s"`${c.effect}.${c.op}`: a handler clause that is not a verified linear tail resume is not supported"
            )
            None
    }
    val subjectType = typeOf(h.subject, sc)
    val depth = fresh("caught", CType.Int(64, signed = true))
    def finish(evMap: Map[String, Var]): Expr =
      val subjectScope = sc.copy(evidence = (sc.evidence -- evMap.keySet) ++ evMap)
      val code = s"handle.${ids.next()}"
      val body = owner.withValue(code)(tail(h.subject, subjectScope))
      val captures = this.captures(body, Nil)
      fns(code) = Fn(code, captures, ctype(subjectType, h.span), body)
      val v = named(h.returnClause.map(_.param), "subject", subjectType, h.span)
      val resultType = ctype(typeOf(h, sc), h.span)
      val returned =
        h.returnClause.fold(Expr.Ret(v): Expr) { rc =>
          def body(cs: Scope) = tailCleaned(rc.body, cs, Some(rc), None, resultType)
          rc.param match
            case p: Trees.WildcardPat if dropsPart(p, subjectType, sc) =>
              droppedValue(v, subjectType, sc, p.span)(body(sc))
            case p => bindPattern(p, Scrutinee(v, subjectType), sc)(body)
        }
      val normal = guarded("fx_aborting", Expr.Ret(Atom.UnitC), returned, resultType)
      val dispatch = abortiveClauses.foldRight(normal) { case ((c, info), otherwise) =>
        /** A clause that picked one of several instances (Rule E6.1.a) catches that instance only ([[instanceId]]). */
        val picked = info.filter(_.picked).map(i => concreteTypes(i.args, sc))
        globals.get(c.effect) match
          case Some(effect) if picked.exists(as => instanceTag(effect, as).isEmpty) =>
            unsupportedThen(c.span, "a clause that picks an effect instance whose type is not known here", otherwise)
          case Some(effect) =>
            val id = picked.fold(effectId(effect))(instanceId(effect, _))
            val caught = Rhs.Call("fx_abort_catch", List(id, depth), runtime = true)
            val payload = c.params.headOption match
              case Some(p @ Trees.BinderPat(_, _)) if ctype(typeOf(p, sc), p.span).boxed =>
                named(Some(p), "payload", typeOf(p, sc), p.span)
              case _ => fresh("payload", CType.Boxed)

            /** The payload at its type: a cell as it is, else from its 64 bits ([[operation]]). */
            /** The clause owns the payload: what its binders still hold at its end is cleaned there, also when the body
              * aborts ([[tailCleaned]], the analysis's exit plan for the clause).
              */
            def body(cs: Scope) = tailCleaned(c.body, cs, Some(c), None, resultType)
            def bound(p: Tree, cs: Scope) =
              val (pt, ct) = (typeOf(p, sc), ctype(typeOf(p, sc), p.span))
              def bind(v: Var) = p match
                case _: Trees.WildcardPat if dropsPart(p, pt, cs) => droppedValue(v, pt, cs, p.span)(body(cs))
                case _                                            => bindPattern(p, Scrutinee(v, pt), cs)(body)
              if ct.boxed then bind(payload)
              else if flat && ct.slot then
                val w = witnessAtom(pt)
                val fits = fresh("w.fit", CType.Witness)
                val (there, x) = (fresh("fitted", CType.Slot(fits.name)), fresh("caught", ct))
                Expr.Let(
                  fits,
                  Rhs.Call(Accessors.fits, List(w, one), runtime = true),
                  Expr.Let(there, Rhs.Move(payload), Expr.Let(x, Accessors.unfit(there, w, 1), bind(x)))
                )
              else
                val x = fresh("caught", ct)
                Expr.Let(x, Rhs.Move(payload), bind(x))

            /** The clause takes the payload and, if it reads them, a snapshot of the suppressed failures
              * ([[suppressedSnapshot]]), then releases the caught failure's record: what its parameter did not take and
              * the suppressed failures (`fx_abort_caught_end`). So the record never outlives the clause's entry, and
              * an abort in the clause, or a nested clause, finds nothing of it left. A clause left by an abort before
              * it is released by the next catch or clause end below it.
              */
            val ended = fresh("ended", CType.Unit)
            def end(rest: Expr) = Expr.Let(ended, Rhs.Call("fx_abort_caught_end", List(depth), runtime = true), rest)
            val receives = info.exists(_.receives)
            val clause =
              c.params.headOption.fold(suppressedSnapshot(receives, c, sc)(cs => owe(c, cs)(end(body(cs))))) {
                p =>
                  Expr.Let(
                    payload,
                    Rhs.Call("fx_abort_payload", Nil, runtime = true),
                    suppressedSnapshot(receives, c, sc)(cs => owe(c, cs)(end(bound(p, cs))))
                  )
              }
            guardedBy(caught, clause, otherwise, resultType)
          case None => unsupportedThen(c.span, s"effect `${c.effect}`", otherwise)
      }
      val handled =
        Expr.Let(v, Rhs.Catch(code, captures), bind(Rhs.If(Atom.BoolC(true), dispatch, Expr.Ret(Atom.UnitC)), h, sc)(k))
      if abortiveClauses.isEmpty then handled
      else Expr.Let(depth, Rhs.Call("fx_abort_caught_depth", Nil, runtime = true), handled)
    def install(rest: List[(Trees.OperationClause, ClauseInfo)], evMap: Map[String, Var]): Expr =
      rest match
        case Nil                   => finish(evMap)
        case (c, info) :: tailRest =>
          linearClause(c, info, sc) { ev =>
            val args = concreteTypes(info.args, sc)
            val key = evidenceKey(info.effect, LinearEffects.argsKey(symbols, args), c.op)
            install(tailRest, if evMap.contains(key) then evMap else evMap.updated(key, ev))
          }
    install(linearClauses, Map.empty)

  /** `rest` after abortive clause `c` takes the payloads suppressed on its caught failure from the record (Rule Q7.6.b,
    * `fx_abort_obligations`), so that ending the record frees none of them: the clause releases them where it ends,
    * normally or by an abort ([[tailCleaned]], [[releaseObligations]]), those of an instance its subject can raise by
    * their release, any other instance with a release by ending the program (`fx_obligation_orphan`), and the rest
    * by their witness. A program none of whose failures carries a mandatory payload leaves them to the record.
    */
  private def owe(c: Trees.OperationClause, sc: Scope)(rest: => Expr): Expr =
    val all = ownershipTable.toList.flatMap(_.suppressible)
    if !ownershipTable.exists(_.resourceFailures) then rest
    else
      val owed = ownershipTable.toList.flatMap(_.suppressedCleanups(c))
      def id(e: fixed.core.EffectBound) = instanceId(e.sym, e.args.map(typeAt(_, sc)))
      val base = typed(fresh("owed", i64), Type.PrimType("i64"), c.span)
      obligationPlans(base.name) = (
        owed.map((e, t) => id(e) -> typeAt(t, sc)),
        all.filterNot((e, _) => owed.exists(_._1 == e)).map((e, _) => id(e))
      )
      clauseObligations.put(c, base)
      Expr.Let(base, Rhs.Call("fx_abort_obligations", Nil, runtime = true), rest)

  /** The words of an abort payload. */
  private val one = Atom.IntC(1, CType.Int(64, signed = true))

  /** The name in a clause's scope of its snapshot of suppressed failures: no source name can be it. */
  private val snapshotName = "$suppressed"

  /** The suppressed-failure intrinsic `t` is, if it is one (`fixed.typer.Suppressed`). */
  private[backend] def suppressedIntrinsic(t: Tree): Option[String] =
    unit.resolutionOf(t).collect { case fixed.typer.Resolution.Intrinsic(n) => n }

  private val i64 = CType.Int(64, signed = true)
  private lazy val entryType: Type = Type.TypeRef(symbols.prelude("SuppressedFailure"), Nil)
  private lazy val entryListType: Type = Type.TypeRef(symbols.prelude("List"), List(entryType))
  private def variantTag(data: String, variant: String): Int =
    symbols.variantsOf(symbols.prelude(data)).indexWhere(_.name == variant)

  /** `rest` in the clause's scope; where the clause reads its caught failure's suppressed failures (`receives`), that
    * scope holds their snapshot, built before the record is released: a `List of SuppressedFailure`, one cell per
    * entry in occurrence order, each holding its own share of the payload and the tagged effect id
    * (`fx_suppressed_entry`). Every `Fail.suppressed()` of the clause is that list, so repeated reads agree, a nested
    * clause has its own, and the list is an ordinary owned value, kept or dropped as any other.
    */
  private def suppressedSnapshot(receives: Boolean, c: Trees.OperationClause, sc: Scope)(rest: Scope => Expr): Expr =
    if !receives then rest(sc)
    else
      val lt = ctype(entryListType, c.span)
      val (n, nil) = (fresh("suppressed", i64), fresh("nil", lt))
      val list = typed(fresh("suppressed", lt), entryListType, c.span)
      Expr.Let(
        n,
        Rhs.Call("fx_abort_suppressed_count", Nil, runtime = true),
        Expr.Let(
          nil,
          Rhs.Con(variantTag("List", "Nil"), Nil),
          Expr.Let(
            list,
            Rhs.Call(suppressedList(lt, c.span), List(n, nil), runtime = false),
            rest(sc.bind(snapshotName, list))
          )
        )
      )

  /** `suppressed.list(i, acc)`: entries `0` to `i - 1` of the innermost caught record consed onto `acc`, the last
    * first, by a self tail call (constant stack, Rule PR7.3).
    */
  private def suppressedList(lt: CType, span: fixed.util.Span): String =
    val name = "suppressed.list"
    instance(name) {
      val i = typed(fresh("i", i64), Type.PrimType("i64"), span)
      val acc = typed(fresh("acc", lt), entryListType, span)
      val (done, out, j) = (fresh("done", CType.Bool), fresh("out", lt), fresh("j", i64))
      val (e, cell, rec) = (fresh("entry", CType.Boxed), fresh("cell", lt), fresh("rec", lt))
      val previous = Rhs.Prim(PrimOp.Sub, List(i, Atom.IntC(1, i64)))
      val step = Expr.Let(
        j,
        previous,
        Expr.Let(
          e,
          Rhs.Call("fx_suppressed_entry", List(j), runtime = true),
          Expr.Let(
            cell,
            Rhs.Con(variantTag("List", "Cons"), List(e, acc)),
            Expr.Let(rec, Rhs.Call(name, List(j, cell), runtime = false), Expr.Ret(rec))
          )
        )
      )
      val body = Expr.Let(
        done,
        Rhs.Prim(PrimOp.Eq, List(i, Atom.IntC(0, i64))),
        Expr.Let(out, Rhs.If(done, Expr.Ret(acc), step), Expr.Ret(out))
      )
      Fn(name, List(i, acc), lt, body)
    }

  /** `Fail.suppressed()`: the snapshot of the clause the typer found it in ([[suppressedSnapshot]]). */
  private[backend] def suppressedLookup(s: Trees.StaticCall, sc: Scope)(k: K): Expr =
    val outside = "`Fail.suppressed()` in code its clause does not lower inline"
    sc.env.get(snapshotName).fold(unsupported(s.span, outside, k))(k)

  private val effectNames = "suppressed.effect"

  /** `e.effectName()` and `e.payload()` on a suppressed failure `e` (`fixed.typer.Suppressed`). */
  private[backend] def suppressedEntry(m: Trees.MethodCall, name: String, sc: Scope)(k: K): Expr =
    if name == "effectName" then
      val _ = instance(effectNames) {
        Fn(effectNames, List(fresh("id", i64)), ctype(typeOf(m, sc), m.span), Expr.Ret(Atom.StrC("")))
      }
      expr(m.receiver, sc) { r =>
        val id = fresh("effect", i64)
        Expr.Let(
          id,
          Rhs.Call("fx_suppressed_effect", List(r), runtime = true),
          bind(Rhs.Call(effectNames, List(id), runtime = false), m, sc)(k)
        )
      }
    else
      val result = typeOf(m, sc)
      dataOf(result).flatMap(_._2.headOption) match
        case Some(e) if !known(e) =>
          val at = symbols.render(e)
          unsupported(m.span, s"`payload()` at $at, whose instance code shared by its instances does not know,", k)
        case Some(e) => projection(m, e, result, sc)(k)
        case None    => unsupported(m.span, s"`payload()` as a ${symbols.render(result)}", k)

  /** `e.payload()` at `Maybe of E`: `Just` of a share of the payload where `e` is a failure of exactly the instance
    * `Fail of E` (its tagged id, never its layout), else `Nothing` (`fx_suppressed_is`, `fx_suppressed_payload`).
    */
  private def projection(m: Trees.MethodCall, e: Type, result: Type, sc: Scope)(k: K): Expr =
    val id = instanceId(symbols.prelude("Fail"), List(e))
    val (rt, ct) = (ctype(result, m.span), ctype(e, m.span))
    expr(m.receiver, sc) { r =>
      val (is, p, x) = (fresh("is", CType.Bool), fresh("payload", CType.Boxed), fresh("payload", ct))
      val (just, nothing) = (fresh("just", rt), fresh("nothing", rt))
      def justOf(v: Atom) = Expr.Let(just, Rhs.Con(variantTag("Maybe", "Just"), List(v)), Expr.Ret(just))
      val yes = Expr.Let(
        p,
        Rhs.Call("fx_suppressed_payload", List(r), runtime = true),
        if ct.boxed then justOf(p) else Expr.Let(x, Rhs.Move(p), justOf(x))
      )
      val no = Expr.Let(nothing, Rhs.Con(variantTag("Maybe", "Nothing"), Nil), Expr.Ret(nothing))
      Expr.Let(is, Rhs.Call("fx_suppressed_is", List(r, id), runtime = true), bind(Rhs.If(is, yes, no), m, sc)(k))
    }

  /** The body of `suppressed.effect`, once the program's failure ids are all known (after it is lowered). */
  private[backend] def finishSuppressed(): Unit =
    fns.get(effectNames).foreach { f =>
      List("Overflow", "DivideByZero", "Decode", "OutOfBounds").flatMap(symbols.prelude.get).foreach(effectId)
      val id = f.params.head
      val body = failureNames.toList.foldRight(Expr.Ret(Atom.StrC("an effect of other code")): Expr) {
        case ((key, name), otherwise) =>
          val (is, out) = (fresh("is", CType.Bool), fresh("name", f.ret))
          Expr.Let(
            is,
            Rhs.Prim(PrimOp.Eq, List(id, Atom.IntC(key, i64))),
            Expr.Let(out, Rhs.If(is, Expr.Ret(Atom.StrC(name)), otherwise), Expr.Ret(out))
          )
      }
      fns(effectNames) = f.copy(body = body)
    }

  /** The closure of a verified linear operation clause: its parameters are the operation's
    * arguments; its body returns the value of the clause's direct tail `resume`.
    */
  private def linearClause(c: Trees.OperationClause, info: ClauseInfo, sc: Scope)(k: Var => Expr): Expr =
    val types = info.paramTypes.map(t => typeAt(t, sc))
    val params = c.params.zip(types).map { (p, t) =>
      val base = p match
        case Trees.BinderPat(n, _) => n
        case _                     => "p"
      typed(fresh(base, ctype(t, p.span)), t, p.span)
    }
    val ret = typeAt(info.result, sc)
    def bindParams(ps: List[Tree], vs: List[Var], ts: List[Type], scope: Scope)(rest: Scope => Expr): Expr =
      (ps, vs, ts) match
        case (p :: ps1, v :: vs1, t :: ts1) =>
          bindPattern(p, Scrutinee(v, t), scope) { inner => bindParams(ps1, vs1, ts1, inner)(rest) }
        case _ => rest(scope)
    closure(
      params,
      inLinearClause.withValue(true)(
        bindParams(c.params, params, types, sc)(inner => tail(c.body, inner))
      ),
      ctype(ret, c.span),
      handler = true
    )(k)

  /** A variable for a value a clause binds whole: named as its pattern names it, so that a message about it does, else
    * `base`. Its type is for messages only (`fipTypes`): in `types`, demand inference would pair a constructor with the
    * cell of a subject that aborted, which is null.
    */
  private def named(p: Option[Tree], base: String, t: fixed.core.Type, span: fixed.util.Span): Atom.Var =
    p match
      case Some(Trees.BinderPat(n, at)) =>
        val x = fresh(n, ctype(t, at))
        fipTypes(x.name) = t
        x
      case _ => fresh(base, ctype(t, span))

  private def guarded(test: String, yes: Expr, no: Expr, rt: CType): Expr =
    guardedBy(Rhs.Call(test, Nil, runtime = true), yes, no, rt)

  private def guardedBy(test: Rhs, yes: Expr, no: Expr, rt: CType): Expr =
    val (flag, out) = (fresh("flag", CType.Bool), fresh("out", rt))
    Expr.Let(flag, test, Expr.Let(out, Rhs.If(flag, yes, no), Expr.Ret(out)))
