package fixed.backend

import scala.collection.mutable

import fixed.ast.Trees
import fixed.backend.Atom.Var
import fixed.core.{SymKind, Type}
import fixed.typer.Resolution
import fixed.util.Span

/** Closures and nested functions (`spec/compilation_model.md`): a closure's code takes the closure first and loads
  * its captures from it; a nested `fn` is a closure bound to its name. In its own body, and in the functions nested
  * in it, a call of it by name is a direct call of a copy of its code, `code@direct` ([[Steps.direct]]), with the
  * closure that body already holds: a tail self-call is then a jump, and a `fip fn` gets the verdict of its
  * top-level twin.
  */
private[backend] trait Nested:
  this: Lower =>

  /** The code of each nested function, by the variable that holds its closure in its own body. */
  private val selfCode = mutable.Map.empty[String, String]

  /** The effect row of each nested function, by its own closure variable. */
  private val selfRows = mutable.Map.empty[String, fixed.core.EffectRow]

  /** The codes a call by name reached: each gets its direct copy ([[closure]]). */
  private val calledByName = mutable.Set.empty[String]

  /** Whether `v` holds the closure of a nested function in its own body, or in one nested in it. */
  private[backend] def selfCalled(v: Var): Boolean = selfCode.contains(v.name)

  /** Call `t` of the nested function whose closure `env` holds: the direct copy of its code, with `env`. */
  private[backend] def selfCall(sc: Scope, closure: Var)(t: Trees.Apply | Trees.Pipe, k: K): Expr =
    val code = Steps.direct(selfCode(closure.name))
    calledByName += selfCode(closure.name)
    val row = selfRows.getOrElse(closure.name, fixed.core.EffectRow.empty)
    val evs = evidenceArgs(cleanupRow(row), sc, t.span)
    all(callParts(t)._2, sc)(as =>
      underHandlers(row, sc, t.span, value = true)(
        bind(Rhs.Call(code, closure :: evs ++ as, runtime = false), t, sc)
      )(k)
    )

  /** A closure over `body`: a code function taking the closure first, then `params`. Its captures
    * ([[captures]]) are loaded from the closure on entry. With `pure`, its code is in `pureCode`, and with `reads`, a
    * row of `OutOfBounds` alone, where no read in the body needs its test ([[Arrays.safeReads]]); with `fip`, the
    * contract, name and position of a nested `fip fn`, it is in `nestedFips`, unless it captures a witness or a
    * table: code of a generic function's baseline version, which is checked through its clones.
    */
  private[backend] def closure(
      params: List[Var],
      body: => Expr,
      ret: CType,
      pure: Boolean = false,
      self: Option[Var] = None,
      fip: Option[(Trees.Fip, (String, Span))] = None,
      name: Option[String] = None,
      codeName: Option[String] = None,
      diag: Option[String] = None,
      handler: Boolean = false,
      reads: Boolean = false
  )(k: Var => Expr): Expr =
    val code = codeName.getOrElse(s"lambda.${ids.next()}")
    if handler then handlerCodes += code
    name.foreach(nestedNames(code) = _)
    diag.foreach(diagNames(code) = _)
    self.foreach { s =>
      selfCode(s.name) = code
      if diverging(s.name) then diverging += code
    }
    val lowered = owner.withValue(code)(body)
    if pure || reads && Arrays.safeReads(lowered) then pureCode += code
    val captures = this.captures(lowered, self.toList ++ params)
    val witnessed = captures.exists(c => c.ctype == CType.Witness || c.ctype == CType.Table)
    fip.filterNot(_ => witnessed).foreach { case (level, (name, at)) =>
      nestedFips(code) = (level, name, at)
      if checking then (code :: Option.when(calledByName(code))(Steps.direct(code)).toList).foreach(fips(_) = level)
    }
    val env = self.getOrElse(fresh("env", CType.Boxed))
    val slots = Layout.placed(captures.map(_.ctype), flat)
    val loaded = captures.zip(slots).foldRight(lowered)((cs, acc) => Expr.Let(cs._1, Layout.read(env, cs._2), acc))
    fns(code) = Fn(code, env :: params, ret, loaded)
    if calledByName(code) then fns(Steps.direct(code)) = Fn(Steps.direct(code), env :: params, ret, loaded)
    val x = fresh("closure", CType.Boxed)
    Expr.Let(x, Rhs.Closure(code, captures), k(x))

  /** What a function lifted out of `body`, with parameters `params`, takes from its creator: the
    * variables `body` uses but does not bind, and the witnesses of the slots among `params` and the
    * variables `body` binds, through which reference counting may drop them.
    */
  private[backend] def captures(body: Expr, params: List[Var]): List[Var] =
    val bound = params ++ Core.lets(body).map(_._1)

    /** Witnesses first: captures load in order, and copying a slot needs its witness loaded. */
    outside(body.freeVars ++ bound.flatMap(Core.witnessOf) -- bound, bound.toSet).toList.sortBy(v =>
      (v.ctype != CType.Witness, v.name)
    )

  /** `e`, a lane of a `par`, as a call of its own function, as a `handle` subject has one: [[Forks]] knows it by its name. */
  private[backend] def lane(e: fixed.ast.Tree, l: Trees.Lane, sc: Scope)(k: K): Expr =
    val code = Forks.laneName(l.of.start, ids.next(), Trees.tabulates(e))
    val body = owner.withValue(code)(tail(e, sc))
    val shared = captures(body, Nil)
    fns(code) = Fn(code, shared, ctype(typeOf(e, sc), e.span), body)
    spans(code) = e.span
    bind(Rhs.Call(code, shared, runtime = false), e, sc)(k)

  /** A nested `fn` is a closure bound to its name, also in its own body. A generic one takes the hidden parameters of
    * its own type parameters before its declared ones, which each call passes ([[nestedCall]]); it is only called.
    * A `fip fn` one is checked as its code; a generic one is not, having no instance of its own (`W114`).
    */
  private[backend] def nestedFn(f: Trees.FnDecl, sc: Scope)(k: Scope => Expr): Expr =
    unit.resolutionOf(f).collect { case Resolution.NestedFn(id) => symbols(id) } match
      case Some(d) =>
        val ps = symbols.membersOf(d.id).filter(_.kind == SymKind.ValueParam).toList
        val written = TypeOps.signature(d.info)._2
        val ret = concrete(written, sc.sigma, sc.bounds)
        returned(f.body, written, sc)
        val hidden = symbols.typeParamsOf(d.id).flatMap(p => hiddenOf(Type.TypeRef(p, Nil)))
        val fx = inferredRow(effectRow(d.info), d.id)
        val entry = Entry(fx, sc)
        val env = fresh("env", CType.Boxed)

        /** `f`'s name, bound to closure `c` in `in`; in its own body `c` is the closure the code receives. */
        def named(c: Var, in: Scope) =
          val bound = in.bind(f.name, c)
          if hidden.isEmpty then bound else bound.copy(generic = bound.generic.updated(c, d.id))
        val baseInner = entry.scope(named(env, sc)).copy(pending = Nil)
        val (params, inner) =
          withParams(ps.map(p => p.name -> ctype(concrete(p.info, sc.sigma, sc.bounds), f.span)), baseInner)
        params.zip(ps).zip(f.params).foreach { case ((v, p), q) =>
          (if checking then types else fipTypes) (v.name) = concrete(p.info, sc.sigma, sc.bounds)
          if f.fip.isDefined || checking then spans(v.name) = q.span
        }
        selfRows(env.name) = fx
        if diverges(fx) then diverging += env.name
        closure(
          hidden ++ entry.hidden ++ params,
          entry.read(f.body.fold(Expr.Ret(Atom.UnitC))(tail(_, inner))),
          ctype(ret, f.span),
          self = Some(env),
          fip = f.fip.filter(_ => hidden.isEmpty && entry.isEmpty).map(_ -> (f.name, f.span)),
          name = Some(f.name),
          diag = Some(s"${f.name} @ ${diagLocation(f.span)}")
        )(c => k(named(c, sc)))
      case None => unsupportedThen(f.span, s"nested fn `${f.name}`", k(sc.bind(f.name, fresh(f.name, CType.Boxed))))

  /** A call of generic nested function `c`: the hidden arguments of its type parameters at the call's types first. */
  private[backend] def nestedCall(c: Var, t: Trees.Apply | Trees.Pipe, sc: Scope)(k: K): Expr =
    val id = sc.generic(c)
    val (ref, args) = callParts(t)
    val sigma = solvedAt(id, ref, sc)
    val pairs = symbols.typeParamsOf(id).map(p => Type.TypeRef(p, Nil) -> sigma(p))
    checkEntries(pairs).flatMap(_ => hiddenArgs(pairs)) match
      case Left(why) => unsupported(t.span, s"a call of nested fn `${symbols(id).name}` ($why)", k)
      case Right(ws) =>
        val own = GenericCallee(inferredRow(effectRow(symbols(id).info), id), sc, sigma)
        callEvidenceWith(ref, args, t, sc, Some(own), value = true)(k)(as => Rhs.CallClosure(c, ws ++ as))
