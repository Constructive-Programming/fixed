package fixed.typer

import scala.collection.immutable.IntMap

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, EffectBound, EffectRow, Elem, Proto, SymKind, SymbolId, Type, render}
import fixed.util.{DiagCode, Span, mapAccum}

/** `op` on a value of type `value`, typed in `owner`, needs capability `cap` if `value` is abstract
  * (P6 D10).
  */
final case class BoundCheck(value: Type, cap: SymbolId, op: String, span: Span, owner: SymbolId)

/** The bidirectional body typer (§5.2, §3.7–§3.9). Each routine records the tree's type in the
  * side table and returns it; constructs not handled yet report a `T005` warning.
  */
object Typer:

  private val i64 = Type.PrimType("i64")
  private val f64 = Type.PrimType("f64")
  private[typer] val bool = Type.PrimType("bool")

  /** Type an expression against prototype `pt`. */
  def typedExpr(s: TyperState, tree: Tree, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val (s1, t) = tree match
      case _: Trees.IntLit             => literal(s, i64)
      case _: Trees.FloatLit           => literal(s, f64)
      case _: Trees.StringLit          => (s, Type.TypeRef(s.symbols.prelude("String"), Nil))
      case _: Trees.CharLit            => (s, Type.PrimType("char"))
      case _: Trees.BoolLit            => (s, bool)
      case _: Trees.UnitLit            => (s, Type.UnitType)
      case t @ Trees.Ident(name, span) =>
        val (s1, ty) = typedIdent(s, name, span)
        (Ranges.ident(s1, t), ty)
      case Trees.TupleExpr(elems, _) =>
        val (s2, ts) = typedAll(s, elems)
        Namer.tupleArity(ts.size) match
          case Some(m) => (s2.error(DiagCode.T031, tree.span, m), Type.NeverType)
          case None    => (s2, Type.TupleType(ts))
      case t: Trees.BinOp            => typedBinOp(s, t, pt)
      case t: Trees.UnaryOp          => typedUnaryOp(s, t, pt)
      case t: Trees.Apply            => typedApply(s, t)
      case Trees.Block(stmts, _)     => typedBlock(s, stmts, pt)
      case t: Trees.LetExpr          => (typedLet(s, t)._1, Type.UnitType)
      case _: Trees.Error            => (s, Type.NeverType)
      case Trees.ListExpr(elems, _)  => typedList(s, elems)
      case t: Trees.IfExpr           => typedIf(s, t, pt)
      case Trees.DoExpr(stmts, _)    => typedBlock(s, stmts, pt)
      case t: Trees.MatchExpr        => Patterns.typedMatch(s, t, pt)
      case t: Trees.HandleExpr       => typedHandle(s, t, pt)
      case Trees.Resume(value, span) => typedResume(s, value, span)
      case u: Trees.Unreachable      =>
        val s1 = u.message.fold(s)(lit => Interpolation.check(s, lit))
        (s1, Type.NeverType)
      case Trees.Pipe(lhs, rhs, span)                     => typedPipe(s, lhs, rhs, span)
      case t: Trees.Ascribed                              => Ascriptions.typed(s, t)
      case t: Trees.LambdaExpr                            => typedLambda(s, t, pt)
      case t: Trees.MethodCall                            => typedMethodCall(s, t, pt = pt)
      case t: Trees.StaticCall if Suppressed.lookup(s, t) => Suppressed.typedLookup(s, t)
      case t: Trees.StaticCall                            => typedStaticCall(s, t, pt)
      case t: Trees.ForallExpr                            => PropTyper.typedForall(s, t)
      case t: Trees.Implies                               => PropTyper.typedImplies(s, t)
      case t: Trees.PropDecl                              => PropTyper.typedProp(s, t, pt)
      case other => (s.unsupported(other.span, other.getClass.getSimpleName), Type.NeverType)
    val recorded = check(s1, tree.span, t, pt, tree).record(tree, t)
    val checked = recorded.copy(types = recorded.types.withContext(tree, ctx))
    tree match
      case _: Trees.IntLit => (Ranges.literal(checked, tree, t), t)
      case _               => (checked, t)

  /** Reconcile an inferred type with the prototype; a function value's row meets the expected one. */
  private def check(s: TyperState, span: Span, t: Type, pt: Proto, tree: Tree): TyperState =
    t match
      case Type.ArrowType(_, _, fx) if fx.effects.exists(Resources.isCleanup(s.symbols, _)) =>
        s.types.recordCallback(tree, pt.expected.map(s.unifier.resolve))
      case _ => ()
    pt.expected.fold(s) { e =>
      val met = s.unifier.resolve(e)
      Effects.meet(unify(s, span, e, t), span, met, t, tree)
    }

  private[typer] def unify(s: TyperState, span: Span, expected: Type, actual: Type): TyperState =
    solve(
      s,
      span,
      s.unifying.unify(expected, actual, Members.isNumeric(s, _))
    )(mismatch(s, expected, actual))

  /** `expected X, got Y`. Where both print the same (two anonymous bounds `is Show`), each
    * anonymous bound is named by the value parameter of its signature that has it: "the type of
    * `a` (is Show)", or "the `is Show` in the type of `a`" when it is part of that type, with
    * " of `Cap.method`" in a capability member's signature (whose names a satisfies body's bounds
    * carry); where they still print the same, by its position among the signature's anonymous
    * bounds ("#2"). A literal not solved yet prints as its default: "expected u64, got f64";
    * the variable of a bounded parameter prints as its bound.
    */
  private def mismatch(unsolved: TyperState, expected: Type, actual: Type): String =
    val u = unsolved.unifier
    val s = unsolved.copy(unifier = u.copy(choices = u.choices ++ u.varBounds.keys).applyDefaults)
    def anonymous(u: Type): List[SymbolId] = u match
      case Type.TypeRef(id, _) if Members.anonymousParam(s, id) => List(id)
      case other                                                => other.children.flatMap(anonymous)
    def named(t: Type, numbered: Boolean): String =
      val zonked = s.unifier.zonk(t)
      val table = anonymous(zonked).distinct.foldLeft(s.symbols) { (tb, id) =>
        val (bound, owner) = (s.symbols(id).name, s.symbols(s.symbols(id).owner))
        val member = owner.kind == SymKind.Method || owner.kind == SymKind.StaticMethod
        val where = if member then s" of `${s.symbols(owner.owner).name}.${owner.name}`" else ""
        val position = s.symbols.typeParamsOf(owner.id).filter(Members.anonymousParam(s, _)).indexOf(id) + 1
        val nth = if numbered then s" #$position" else ""
        val params = s.symbols.membersOf(owner.id).filter(_.kind == SymKind.ValueParam).toList
        val text = params.find(_.info == Type.TypeRef(id, Nil)).map(p => s"the type of `${p.name}`$where ($bound$nth)")
          .orElse(params.find(p => Members.mentions(p.info, Type.TypeRef(id, Nil))).map(p =>
            s"the `$bound$nth` in the type of `${p.name}`$where"
          ))
        text.fold(tb)(tb.rename(id, _))
      }
      table.render(zonked)
    val (e, a) = (show(s, expected), show(s, actual))
    lazy val (ne, na) = (named(expected, false), named(actual, false))
    if e != a then s"expected $e, got $a"
    else if ne != na then s"expected $ne, got $na"
    else s"expected ${named(expected, true)}, got ${named(actual, true)}"

  /** Adopt the unifier from `result`, moving the obligations it recorded to the state with `span`,
    * or report `T002` with `message`.
    */
  private def solve(s: TyperState, span: Span, result: Either[?, Unifier])(message: => String): TyperState =
    result.fold(
      _ => s.error(DiagCode.T002, span, message),
      u =>
        if u.obligations.isEmpty then s.copy(unifier = u)
        else
          val pending = s.copy(
            unifier = u.copy(obligations = Nil),
            obligations = u.obligations.map((v, b) => (v, b, span)) ++ s.obligations
          )
          u.obligations.foldLeft(pending) { case (si, (value, bound)) => Satisfaction.adoptRows(si, value, bound) }
    )

  private def show(s: TyperState, t: Type): String = s.symbols.render(s.unifier.zonk(t))

  /** Numeric literals are polymorphic (`spec/type_system.md`): a fresh `Numeric` variable defaulting to `default`. */
  private def literal(s: TyperState, default: Type): (TyperState, Type) =
    val (u, v) = s.unifier.fresh(numeric = true, default = Some(default))
    (s.copy(unifier = u), v)

  private def typedIdent(s: TyperState, name: String, span: Span)(using ctx: Context): (TyperState, Type) =
    ctx.lookup(name) match
      case None     => (s.error(DiagCode.T001, span, s"not found: $name"), Type.NeverType)
      case Some(id) =>
        val d = s.symbols(id)
        d.kind match
          case SymKind.ValueParam | SymKind.Local => (s, d.info)
          case SymKind.Fn                         =>
            Members.instantiate(Ranges.reference(s, id, span), d.info, Members.Subst(IntMap.empty, Set(id)))
          case _ => (s.error(DiagCode.T008, span, s"$name is not a value"), Type.NeverType)

  private def typedAll(s: TyperState, trees: List[Tree])(using Context): (TyperState, List[Type]) =
    mapAccum(s, trees)(typedExpr(_, _, Proto.Wildcard))

  private def typedBinOp(s: TyperState, t: Trees.BinOp, pt: Proto)(using ctx: Context): (TyperState, Type) =
    import Trees.BinOperator.*
    t.op match
      case Add | Sub | Mul | Div | Mod =>
        val (s1, l) = typedExpr(s, t.lhs, pt)
        val s2 = numeric(s1, t.lhs.span, l)
        val rhsProto = if s2.errors > s1.errors then Proto.Wildcard else Proto.ExpectedType(l)
        (Ranges.operation(typedExpr(s2, t.rhs, rhsProto)._1, t, l), l)
      case Lt | Le | Gt | Ge | Eq | Neq =>
        val (s1, l) = typedExpr(s, t.lhs, Proto.Wildcard)
        val (s2, _) = typedExpr(s1, t.rhs, Proto.ExpectedType(l))

        /** `==` and `!=` are `Eq.eq`; `<` and `>` are `StrictPartialOrd`'s, `<=` and `>=` `PartialOrd`'s (`spec/stdlib.md`
          * §4.7, §4.8).
          */
        val cap = s2.symbols.prelude.get(t.op match
          case Eq | Neq => "Eq"
          case Lt | Gt  => "StrictPartialOrd"
          case _        => "PartialOrd")
        (cap.fold(s2)(c => requireBound(s2, BoundCheck(l, c, t.op.symbol, t.span, ctx.owner))), bool)
      case And | Or =>
        val (s1, _) = typedExpr(s, t.lhs, Proto.ExpectedType(bool))
        val (s2, _) = typedExpr(s1, t.rhs, Proto.ExpectedType(bool))(using PropTyper.rightOperand(t))
        (s2, bool)

  private def typedUnaryOp(s: TyperState, t: Trees.UnaryOp, pt: Proto)(using Context): (TyperState, Type) =
    t.op match
      case Trees.UnaryOperator.Neg =>
        val (s1, ty) = typedExpr(s, t.operand, pt)
        (Ranges.operation(numeric(s1, t.operand.span, ty), t, ty), ty)
      case Trees.UnaryOperator.Not =>
        Negation(typedExpr(s, t.operand, Negation.proto(s, pt)), t, Negation.proto(s, pt))

  private def numeric(s: TyperState, span: Span, t: Type): TyperState =
    solve(
      s,
      span,
      s.unifier.requireNumeric(t, Members.isNumeric(s, _))
    )(s"expected a Numeric operand, got ${show(s, t)}")

  private def sinkName(s: TyperState, fn: Tree)(using ctx: Context): Option[String] =
    fn match
      case Trees.Ident(name, _) =>
        ctx.lookup(name).filter(id =>
          s.symbols(id).owner == SymbolId.Prelude && s.symbols.prelude.get(name).contains(id)
        )
          .map(_ => name)
      case _ => None

  private def checkTrace(s: TyperState, before: Int, sink: Option[String], arg: Tree)(using ctx: Context): TyperState =
    if !sink.contains("trace") then s
    else
      arg match
        case lit: Trees.StringLit        => Interpolation.check(s, lit)
        case other if s.errors == before =>
          s.error(DiagCode.T002, other.span, "the message of `trace` must be a string literal")
        case _ => s

  private def typedApply(s: TyperState, t: Trees.Apply)(using ctx: Context): (TyperState, Type) =
    val named = t.fn match
      case n: Trees.Ident => Some(n.span)
      case _              => None
    val sink = sinkName(s, t.fn)
    val (s1, fnType) = typedExpr(s, t.fn, Proto.Wildcard)(using ctx.copy(callee = named))
    val (s2, ty) = applyArgs(s1, fnType, Some(t.args), t.span)
    val s3 = t.args match
      case List(a) => checkTrace(s2, s1.errors, sink, a)
      case _       => s2
    (Ranges.established(Ranges.builderCall(s3, t), t), ty)

  /** Apply a function type to `args`; `None` is a member selected without `(...)`, which reads a
    * zero-parameter member.
    */
  private def applyArgs(s: TyperState, fnType: Type, args: Option[List[Tree]], span: Span)(using
      Context
  ): (TyperState, Type) =
    (s.unifier.resolve(fnType), args) match
      case (Type.ArrowType(Type.TupleType(Nil), rhs, fx), None) => (Effects.perform(s, fx, span), rhs)
      case (other, None)                                        => (s, other)
      case (Type.ArrowType(lhs, rhs, fx), Some(as))             =>
        val params = Members.params(lhs)
        val s1 = Effects.perform(s, fx, span).copy(unjoined = s.unjoined ++ Effects.unjoined(s, params))
        if params.size != as.size then
          (s1.error(DiagCode.T006, span, s"expected ${params.size} argument(s), got ${as.size}"), rhs)
        else (params.zip(as).foldLeft(s1) { case (si, (p, a)) => typedExpr(si, a, Proto.ExpectedType(p))._1 }, rhs)
      case (Type.NeverType, _) => (s, Type.NeverType)
      case (other, _)          => (s.error(DiagCode.T007, span, s"${show(s, other)} is not a function"), Type.NeverType)

  /** `[a, b, ...]`: a `List` of the elements' common type. */
  private def typedList(s: TyperState, elems: List[Tree])(using ctx: Context): (TyperState, Type) =
    val (s0, elem) = s.fresh
    val s1 = elems.foldLeft(s0)((si, e) => typedExpr(si, e, Proto.ExpectedType(elem))._1)
    (s1, Type.TypeRef(s1.symbols.prelude("List"), List(elem)))

  /** `if c: a else: b` — `c` is `bool`; both branches meet the prototype (or the first branch's type
    * unless it is `!`, which fits any and decides none, §5.6).
    */
  private def typedIf(s: TyperState, t: Trees.IfExpr, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val (s1, _) = typedExpr(s, t.cond, Proto.ExpectedType(bool))
    val (s2, thenType) = typedExpr(s1, t.thenBranch, pt)(using ctx.knowing(t.cond))
    val decided = Some(thenType).filter(s2.unifier.resolve(_) != Type.NeverType)
    val negated = Trees.UnaryOp(Trees.UnaryOperator.Not, t.cond, t.cond.span)
    val (s3, elseType) = typedExpr(s2, t.elseBranch, pt.orExpect(decided))(using ctx.knowing(negated))
    (s3, pt.orElse(decided.getOrElse(elseType)))

  /** A lambda. Against an expected function type of the same arity, parameters take its parameter
    * types and the body its result type; otherwise they are fresh variables.
    */
  private def typedLambda(s: TyperState, t: Trees.LambdaExpr, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val expected = pt.expected.fold(Type.NeverType)(s.unifier.resolve)
    val (expectedParams, expectedResult) = expected match
      case Type.ArrowType(lhs, rhs, _) =>
        val ps = Members.params(lhs)
        (Option.when(ps.size == t.params.size)(ps), Some(rhs))
      case _ => (None, None)
    val withExpected = expectedParams.fold(t.params.map(_ -> Option.empty[Type]))(ps => t.params.zip(ps.map(Some(_))))
    val (s1, inner, paramTypes) = withExpected.foldLeft((s, ctx, List.empty[Type])) {
      case ((si, ci, acc), (p, expectedParam)) =>
        val (si1, declared) = expectedParam match
          case Some(e) => (si, e)
          case None    =>
            si.fresh
        val si2 = p.typeAnn.fold(si1) { ann =>
          val (table, annotated, diags) = Namer.translate(si1.symbols, ci.frames, ci.owner, ann)
          unify(si1.copy(symbols = table).report(diags), p.span, annotated, declared)
        }
        val (table, id) = si2.symbols.enter(p.name, ci.owner, SymKind.Local, declared, p.span)
        (
          si2.reservedName(p.name, p.span).copy(symbols = table).record(p, declared),
          ci.bind(p.name, id),
          acc :+ declared
        )
    }
    val bodyProto = expectedResult.fold(Proto.Wildcard)(Proto.ExpectedType(_))
    val known = Ranges.lambda(t, inner)
    val (s2, bodyType, row) = Effects.isolated(s1)(typedExpr(_, t.body, bodyProto)(using known))
    val _ = s2.types.withElements(t, Elem(t.body, known))

    /** The body was already checked against an expected result; report its mismatch once. */
    val result = expectedResult.getOrElse(bodyType)
    (s2, Type.ArrowType(Type.TupleType(paramTypes), result, Effects.rowOf(row)))

  /** `recv.m(args)` / `recv.m`: an instance member of the receiver's type, chosen by [[choose]];
    * `only`: among the members of that capability's chain (a qualified call).
    */
  private def typedMethodCall(
      s: TyperState,
      t: Trees.MethodCall,
      only: Option[SymbolId] = None,
      pt: Proto = Proto.Wildcard
  )(using ctx: Context): (TyperState, Type) =
    t.receiver match
      case Trees.Ident("builtin", _) if only.isEmpty && ctx.lookup("builtin").isEmpty               => intrinsic(s, t)
      case Trees.Ident(p, _) if only.isEmpty && ctx.lookup(p).isEmpty && Satisfaction.primitives(p) =>
        primitiveMember(s, p, t)
      case receiver =>
        val (s1, recv) = typedExpr(s, receiver, Proto.Wildcard)
        s1.unifier.resolve(recv) match
          case Type.NeverType => (s1, Type.NeverType)
          case resolved       =>
            only.fold(Members.candidates(s1, resolved, t.method))(Members.qualified(s1, resolved, _, t.method)) match
              case Nil if only.isEmpty && introduced(s1, t, resolved).isDefined =>
                val s2 = introduced(s1, t, resolved).getOrElse(s1)
                chosen(s2, t, resolved, Members.candidates(s2, s2.unifier.resolve(resolved), t.method))
              case Nil if only.isEmpty && Suppressed.entryMethod(s1, resolved, t) => Suppressed.typedEntry(s1, t, pt)
              case Nil                                                            =>
                literalMember(s1, t, resolved, only)
                  .getOrElse(only.fold(missing(s1, t, resolved))(lacking(s1, t, resolved, _)))
              case candidates => chosen(s1, t, resolved, candidates)

  /** `c.m(args)` on a choice point whose bound lacks `m` (`spec/type_system.md` §6.5.1): the one capability in scope that
    * declares `m` joins the bound, as when `c` is passed where that capability is wanted.
    */
  private def introduced(s: TyperState, t: Trees.MethodCall, resolved: Type): Option[TyperState] =
    (resolved, Members.introducing(s, t.method)) match
      case (Type.TypeVar(id), List(cap)) if s.unifier.choices(id) =>
        val at = Type.CapRef(cap, s.symbols.typeParamsOf(cap).map(Type.TypeRef(_, Nil)))
        val (s1, bound) = Members.instantiate(s, at, Members.Subst(IntMap.empty, Set(cap)))
        val (u, v) = s1.unifier.choice(List(bound))
        s1.copy(unifier = u).tryUnify(resolved, v)
      case _ => None

  /** `x.m(args)` (or `C.m(x, args)`, `only` being `C`) on a numeric literal not solved yet, whose
    * `Numeric` lacks `m` (Rule 5.7): the capabilities of the literal's default type that declare `m`
    * (or `C`, where the default type has it) become bounds of its variable, and the call is typed
    * through them. A later use may still solve the variable; the type it is solved to, or the
    * default, must satisfy them (a deferred [[BoundCheck]], `T010` at the call).
    *
    * ponytail: a capability with arguments is left out (`T001`): the deferred check compares the
    * capability alone, so `i64 satisfies Conv of u8` would let a later `u8 satisfies Conv of u16`
    * through. Admitting them needs the arguments checked at the solution.
    */
  private def literalMember(s1: TyperState, t: Trees.MethodCall, resolved: Type, only: Option[SymbolId])(using
      ctx: Context
  ): Option[(TyperState, Type)] =
    def plain(c: SymbolId) = s1.symbols.typeParamsOf(c).isEmpty
    for
      case Type.TypeVar(id) <- Some(resolved)
      default <- s1.unifier.defaults.get(id)
      ids = only.fold(Members.declaring(s1, default, t.method))(c =>
        List(c).filter(Satisfaction.holds(s1, default, _, Nil).nonEmpty)
      )
      caps = ids.filter(plain)
      if caps.nonEmpty
      bounded =
        TyperState.lenses.varBounds.modify(_.updated(id, s1.unifier.boundsOf(id) ++ caps.map(Type.CapRef(_, Nil))))(s1)
      checked = caps.map(memberBound(resolved, t, _)).foldLeft(bounded)(requireBound(_, _))
      candidates = only.fold(Members.candidates(checked, resolved, t.method))(
        Members.qualified(checked, resolved, _, t.method)
      )
      if candidates.nonEmpty
    yield chosen(checked, t, resolved, candidates)

  /** `p.m(args)`, a member of primitive `p` called by the type: `u8.max`, `u8.parse(s)`, or `Self.m(…)` in its block. */
  private def primitiveMember(s: TyperState, p: String, t: Trees.MemberCall)(using Context): (TyperState, Type) =
    Members.satisfied(s, Type.PrimType(p), t.method) match
      case Nil => (s.error(DiagCode.T001, t.span, s"not found: member ${t.method} of $p"), Type.NeverType)
      case cs  =>
        choose(s, cs, t.span) { c =>
          val (s1, member) = c()
          applyArgs(s1, member, t.args, t.span)
        }._2

  /** `x.m(args)` with `candidates` for `m`: the one [[choose]] takes, recorded for later phases. */
  private def chosen(s1: TyperState, t: Trees.MethodCall, resolved: Type, candidates: List[Members.Candidate])(using
      ctx: Context
  ): (TyperState, Type) =
    def attempt(c: Members.Candidate) =
      val (sj, member) = c()
      sj.types.recordMethod(t, member)
      applyArgs(sj, member, t.args, t.span)(using Ranges.elementArg(sj, resolved, c.origin, t))
    val (winner, (s2, result)) = choose(s1, candidates, t.span, Members.mergesOn(s1, resolved))(attempt)
    val s3 = winner.origin match
      case Resolution.CapMember(cap, m) if Members.autoDerivedCap(s2, s2.symbols(m).name).contains(cap) =>
        requireBound(s2, memberBound(resolved, t, cap))
      case Resolution.CapMember(_, m) => Ranges.read(Ranges.member(s2, m, resolved, t), m, t)
      case _                          => s2
    val recorded = s3.types.resolved(t, winner.origin).instantiated(t, winner.at)
    (Ranges.mapped(s3.copy(types = recorded), resolved, winner.origin, t), result)

  /** `x.m(…)` needs capability `cap` of `x`'s type `resolved`. */
  private def memberBound(resolved: Type, t: Trees.MethodCall, cap: SymbolId)(using ctx: Context): BoundCheck =
    BoundCheck(resolved, cap, s".${t.method}", t.span, ctx.owner)

  /** Several capabilities declare `m`, so a choice point does not take one of them by itself. */
  private def severalIntroduce(s: TyperState, t: Trees.MethodCall, resolved: Type): Option[String] =
    val caps = resolved match
      case Type.TypeVar(id) if s.unifier.choices(id) => Members.introducing(s, t.method).map(s.symbols(_).name)
      case _                                         => Nil
    Option.when(caps.sizeIs > 1)(
      s"${caps.map(c => s"`$c`").mkString(", ")} declare `${t.method}`: name one in the bound the value is built at"
    )

  /** `x.m(args)` where nothing on `x`'s type is called `m`: a bound it lacks, or `T001`. */
  private def missing(s1: TyperState, t: Trees.MethodCall, resolved: Type)(using ctx: Context): (TyperState, Type) =
    val needs = memberBound(resolved, t, _)
    resolved match
      case Type.TypeVar(id) if s1.unifier.boundsOf(id).isEmpty && !s1.unifier.numericVars(id) =>
        (s1.unsupported(t.span, s"`.${t.method}` on a receiver of unknown type"), Type.NeverType)
      case _ =>
        Members.autoDerivedCap(s1, t.method) match
          case Some(cap) if Members.abstractType(s1, resolved) =>
            (requireBound(s1, needs(Members.lackedBound(s1, cap, t.method))), Type.NeverType)
          case Some(cap) if Satisfaction.onRequest(s1, cap) =>
            (requireBound(s1, needs(cap)), Type.NeverType)
          case _ =>
            (
              s1.error(
                DiagCode.T001,
                t.span,
                s"not found: member ${t.method} of ${shown(s1, resolved)}",
                s1.symbols.prelude.get("Functor")
                  .filter(s1.symbols.membersOf(_).exists(_.name == t.method))
                  .flatMap(Members.notFunctor(s1.symbols, resolved, _))
                  .orElse(severalIntroduce(s1, t, resolved))
              ),
              Type.NeverType
            )

  /** A qualified call `C.m(x, …)` that no member of `C`'s chain serves on `x`: where `x` lacks `C`,
    * the check [[qualified]] makes reports it; else `T001` (`Stack.top(())`).
    */
  private def lacking(s1: TyperState, t: Trees.MethodCall, resolved: Type, cap: SymbolId): (TyperState, Type) =
    val what = s"`${s1.symbols(cap).name}.${t.method}`"
    resolved match
      case _: Type.TypeVar | _: Type.AppliedVar =>
        (s1.unsupported(t.span, s"$what on a receiver of unknown type"), Type.NeverType)
      case _ if Satisfaction.holds(s1, resolved, cap, Nil).isEmpty => (s1, Type.NeverType)
      case _ => (s1.error(DiagCode.T001, t.span, s"not found: $what on ${shown(s1, resolved)}"), Type.NeverType)

  /** `C.m(x, args)` typed as `x.m(args)` among `C`'s chain, `x` having `C` (Rule 6.2.e); recorded in
    * `TypeTable.qualified` for later phases.
    */
  private def qualified(s: TyperState, t: Trees.StaticCall, cap: SymbolId)(using ctx: Context): (TyperState, Type) =
    t.args.getOrElse(Nil) match
      case Nil =>
        val msg = s"`${t.qualifier}.${t.method}` is an instance member: its first argument is the receiver"
        (s.error(DiagCode.T006, t.span, msg), Type.NeverType)
      case receiver :: rest =>
        val call = Trees.MethodCall(receiver, Trees.Selection(t.method, Some(rest)), t.span)
        val (s1, ty) = typedMethodCall(s, call, Some(cap))
        val r = s1.types.get(receiver).getOrElse(Type.NeverType)
        val s2 = requireBound(s1, BoundCheck(r, cap, s"${t.qualifier}.${t.method}", t.span, ctx.owner))
        (excluded(s2, t, r, call).record(call, ty).copy(types = s2.types.qualify(t, call)), ty)

  /** `W062` where qualified call `t`, typed as `call` on a receiver of type `r`, reaches a member that the receiver's
    * bound excludes ([[Members.excluded]], `spec/type_system.md` Rule 6.2.e).
    */
  private def excluded(s: TyperState, t: Trees.StaticCall, r: Type, call: Trees.MethodCall): TyperState =
    s.types.resolution(call).collect { case Resolution.CapMember(c, m) => (c, m) }
      .flatMap((c, m) => Members.excluded(s, s.unifier.resolve(r), c, m)).fold(s) { (cap, name) =>
        val msg = s"`${t.qualifier}.${t.method}` calls a member the receiver's bound excludes (`-$name` on " +
          s"${s.symbols(cap).name}): drop the exclusion from the bound, or drop the call"
        s.warn(DiagCode.W062, t.span, msg)
      }

  /** The candidate a use of a name takes (`spec/type_system.md` Rule 6.2.b), and its typing by
    * `attempt` (from the state `s` the candidates were found in): in the first tier that has one, the one candidate whose parameter types accept the
    * arguments, typed without the expected result. Several there that the receiver's bound merges (`merges`, step 2)
    * are one member, and the first declared is taken, whatever the order of the sum; several else are
    * `E067`, of type `!` so that no member's result is taken; none in any tier, the first
    * candidate's errors. The winner is typed last, so that the
    * type table holds its typing of the arguments.
    */
  private[typer] def choose(
      s: TyperState,
      candidates: List[Members.Candidate],
      span: Span,
      merges: Merges.Items = Nil
  )(attempt: Members.Candidate => (TyperState, Type)): (Members.Candidate, (TyperState, Type)) =
    val errors = s.typeErrors
    if candidates.sizeIs == 1 then (candidates.head, attempt(candidates.head))
    else
      val tiers = candidates.groupBy(_.tier).toList.sortBy(_._1).map(_._2)
      val tried = tiers.iterator.map(_.map(c => c -> attempt(c))).map(_.filter(_._2._1.typeErrors == errors))
      tried.find(_.nonEmpty) match
        case Some(List((c, _))) => (c, attempt(c))
        case Some(accepted)     =>
          val cs = accepted.map(_._1)
          val (s1, t) = attempt(cs.head)
          (cs.head, merged(s1, cs, merges).fold((ambiguous(s1, cs, span), Type.NeverType))(_ -> t))
        case None => (candidates.head, attempt(candidates.head))

  /** Several candidates `cs` accept the arguments: the state with the merge items used where `merges` join them into
    * one member (step 2 of Rule 6.2.b); none where they do not (`E067`).
    */
  private def merged(s: TyperState, cs: List[Members.Candidate], merges: Merges.Items): Option[TyperState] =
    val ids = cs.map(_.origin).collect { case Resolution.CapMember(_, m) => s.members.identity(m) }
    Option.when(ids.size == cs.size)(ids).flatMap(Merges.joined(_, merges)).map(used =>
      s.copy(mergesUsed = s.mergesUsed ++ used)
    )

  /** `E067`: the members `cs` all answer to one name at this use, and the arguments do not choose
    * one. The hint names the ways out: a qualified call where the members' capabilities differ, a
    * block that renames one in the bound, and a merge item in the bound (Rule 6.2.g).
    */
  private def ambiguous(s: TyperState, cs: List[Members.Candidate], span: Span): TyperState =
    val (name, first) = (cs.head.called, cs.head.cap)
    val caps = cs.map(_.cap.takeWhile(_ != ' '))
    val block = s"rename one in a block of the bound (`{$first ${cs.head.member} -> other}`)"
    val hint =
      if caps.distinct.sizeIs == cs.size then
        val qualified = caps.map(c => s"`$c.$name(x, …)`").mkString(" or ")
        s"qualify the call ($qualified), or $block, or merge them in a block of the bound " +
          s"(`{${caps.last} $name == ${caps.head}.$name}`) where they are equivalent"
      else block
    s.error(
      DiagCode.E067,
      span,
      s"`$name` names ${cs.size} members here, and the arguments do not choose between them: " +
        cs.map(_.shown).mkString(", "),
      Some(hint)
    )

  /** A receiver's type in a message: a numeric literal not solved yet is not `?3`, but its default. */
  private def shown(s: TyperState, t: Type): String =
    t match
      case Type.TypeVar(id) if s.unifier.numericVars(id) =>
        s.unifier.defaults.get(id).fold("a numeric literal")(show(s, _))
      case _ => show(s, t)

  /** `T010`: `clone` on a concrete type that is not `Clone`; a data type has it only on request, and
    * with it only where its arguments have it. The hint names the type to declare it for: the type
    * itself, or the first argument, going inward through types that declare it, that lacks it.
    */
  private def notCloned(s: TyperState, t: Type, cap: SymbolId, span: Span): TyperState =
    def declares(u: Type) = u match
      case Type.TypeRef(id, _) => Satisfaction.declared(s, Type.TypeRef(id, Nil), cap)
      case _: Type.TupleType   => true
      case _                   => false
    def solved(u: Type) = s.unifier.resolve(u) match
      case Type.TypeVar(_) | Type.AppliedVar(_, _) => false
      case _                                       => true
    def lacking(u: Type): Type =
      if !declares(u) then u
      else u.children.filter(solved).find(Satisfaction.holds(s, _, cap, Nil).isEmpty).fold(u)(lacking)
    val zonked = s.unifier.zonk(t)
    val culprit = lacking(zonked)
    val hint = culprit match
      case Type.TypeRef(id, _) if !declares(culprit) && s.symbols.dataNamed(s.symbols(id).name).contains(id) =>
        val where = if culprit == zonked then "declare it: " else s"${show(s, culprit)} inside it does not; declare "
        Some(s"$where`${s.symbols(id).name} satisfies Clone`")
      case _ => None
    s.error(DiagCode.T010, span, s"${show(s, t)} does not satisfy Clone", hint)

  /** P6 D10: `c.op` needs `c.cap` of `c.value`. A type that still holds unsolved variables is
    * checked again when the unit finishes; then a variable never solved is left alone. A type that
    * lacks the capability is `T022` when bounds on abstract types inside it would give it the
    * capability (`List of T` and `Show`: the hint names `T`), and `T010` otherwise.
    */
  private[typer] def requireBound(s: TyperState, c: BoundCheck, last: Boolean = false): TyperState =
    val t = s.unifier.zonk(c.value)
    def lacks(u: Type) = Satisfaction.holds(s, u, c.cap, Nil).isEmpty
    def unsolved(u: Type): Boolean = u match
      case Type.TypeVar(_) | Type.AppliedVar(_, _) => true
      case other                                   => other.children.exists(unsolved)
    def abstracts(u: Type): List[Type] =
      if Members.abstractType(s, u) then List(u).filter(lacks) else u.children.flatMap(abstracts)

    /** `u` with each of `ps` replaced by `!`, which has every capability. */
    def assuming(ps: List[Type])(u: Type): Type = if ps.contains(u) then Type.NeverType else u.mapChildren(assuming(ps))
    t match
      case Type.TypeVar(_) | Type.AppliedVar(_, _) if last => s
      case _ if !last && unsolved(t)                       => s.copy(boundChecks = c :: s.boundChecks)
      case _ if !lacks(t)                                  => s
      case _                                               =>
        val ps = abstracts(t).distinct
        if ps.nonEmpty && !lacks(assuming(ps)(t)) then
          /** The parameter that, alone without the bound, still makes the type lack it. */
          val needed = ps.find(p => lacks(assuming(ps.filterNot(_ == p))(t))).getOrElse(ps.head)
          missingBound(s, c.copy(value = t), needed)
        else if Satisfaction.onRequest(s, c.cap) then notCloned(s, t, c.cap, c.span)
        else if Unifier.isFloat(t) && Floats.operators(c.op) then Floats.byName(s, c, show(s, t))
        else
          val hint = Satisfaction.noOrder(s, t, c.cap)
          s.error(DiagCode.T010, c.span, s"${show(s, t)} does not satisfy ${s.symbols(c.cap).name}", hint)

  /** `T022`, with the bound written out as the hint: on `param` (the type parameter or anonymous
    * bound that lacks it, `c.value` itself or a type inside it), or, for `self` in a capability's
    * own default body, on the capability's `extends` clause.
    */
  private def missingBound(s: TyperState, c: BoundCheck, param: Type): TyperState =
    val r = s.symbols.render
    def written(bounds: List[Type]) = (bounds :+ Type.CapRef(c.cap, Nil)).map(r).mkString(" + ")
    def declared(id: SymbolId) = s.symbols(id).info match
      case Type.IsBound(bs) => bs
      case _                => Nil
    val hint = param match
      case Type.TypeRef(id, _) if Members.anonymousParam(s, id) => s"`is ${written(declared(id))}`"
      case Type.TypeRef(id, _)                                  =>
        val (param, owner) = (s"${s.symbols(id).name} is ${written(declared(id))}", s.symbols(s.symbols(id).owner))
        owner.kind match
          case SymKind.Data                          => s"`data ${owner.name} of ($param)`"
          case SymKind.Method | SymKind.StaticMethod =>
            s"`$param` in the signature of `${s.symbols(owner.owner).name}.${owner.name}`"
          case _ => s"`$param`"
      case Type.IsBound(List(Type.CapRef(cap, _))) if cap == c.owner =>
        s"`cap ${s.symbols(cap).name} extends ${written(declared(cap))}`"
      case Type.IsBound(bs) => s"`is ${written(bs)}`"
      case other            => s"`is ${written(List(other))}`"
    s.error(
      DiagCode.T022,
      c.span,
      s"`${c.op}` on a value of type ${show(s, c.value)} needs the bound `${s.symbols(c.cap).name}`" +
        (if param == c.value then "" else s" on ${show(s, param)}"),
      Some(s"write the bound: $hint")
    )

  /** `x |> f(a, ...)` is `f(x, a, ...)`; `x |> f` is `f(x)`. The spec gives `|>` only a grammar
    * (`spec/syntax_grammar.ebnf` PipeExpr); first-argument insertion is the typer's reading.
    */
  private def typedPipe(s: TyperState, lhs: Tree, rhs: Tree, span: Span)(using ctx: Context): (TyperState, Type) =
    val (fn, args) = rhs match
      case Trees.Apply(f, as, _) => (f, as)
      case other                 => (other, Nil)
    val sink = sinkName(s, fn)
    val (s1, fnType) = typedExpr(s, fn, Proto.Wildcard)
    val (s2, ty) = applyArgs(s1, fnType, Some(lhs :: args), span)
    val s3 = if args.isEmpty then checkTrace(s2, s1.errors, sink, lhs) else s2
    (s3, ty)

  /** `builtin.f(args)`: a host intrinsic placeholder used by the examples; its arguments are typed,
    * its result is left to inference.
    */
  private def intrinsic(s: TyperState, t: Trees.MethodCall)(using Context): (TyperState, Type) =
    val (s1, _) = typedAll(s, t.args.getOrElse(Nil))
    s1.fresh

  /** A type with no unresolved variable, bound or capability. */
  private def concrete(t: Type): Boolean =
    t match
      case _: (Type.IsBound | Type.CapRef | Type.TypeVar | Type.AppliedVar) | Type.NeverType => false
      case other => other.children.forall(concrete)

  /** A bound a concrete type may satisfy, rather than a type of its own. */
  private def isBound(t: Type): Boolean = t match
    case _: (Type.IsBound | Type.CapRef) => true
    case _                               => false

  /** `T.m(args)` / `T.m`: an effect operation, a data constructor or derived `unfold`, a capability's
    * constructor, or a static member of a data type, type parameter or capability.
    */
  private def typedStaticCall(s: TyperState, t: Trees.StaticCall, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val s0 = s.copy(types = s.types.unstatic(t))
    val self = ctx.self.filter(_ => t.qualifier == "Self")
    val owner = self.fold(ctx.lookup(t.qualifier)) {
      case Type.TypeRef(id, _)                  => Some(id)
      case Type.IsBound(Type.CapRef(c, _) :: _) => Some(c)
      case _                                    => None
    }
    (owner, self) match
      case (None, Some(p @ Type.PrimType(n))) if Satisfaction.primitives(n) =>
        val (s1, ty) = primitiveMember(s0, n, t)
        (s1.copy(types = s1.types.staticOn(t, p)), ty)
      case (None, _) => (s0.error(DiagCode.T001, t.span, s"not found: ${t.qualifier}"), Type.NeverType)
      case (Some(id), _) if Members.aliasOwner(s0.symbols, id, t.method).isDefined =>
        /** `Bytes.cons(…)`: the capability's static call at the alias's bound (Rule 5.8.a), a choice point of that bound
          * that the expected type and the uses add to, never a constructor of one data type.
          */
        val bound = Type.IsBound(List(Type.TypeRef(id, Nil)))
        val owner = Members.aliasOwner(s0.symbols, id, t.method).getOrElse(id)
        val (s1, ty) = typedOwned(s0, t, owner, self, Proto.ExpectedType(bound))
        choicePoint(s1, ty)
      case (Some(id), _) =>
        val owner = s0.symbols.capability(id).getOrElse(id)
        val (s1, ty) = typedOwned(s0, t, owner, self, pt)
        val open = pt.expected.map(s1.unifier.resolve).forall {
          case Type.TypeVar(v) => s1.unifier.boundsOf(v).nonEmpty
          case _               => false
        }
        if open && s1.symbols(owner).kind == SymKind.Cap then choicePoint(s1, ty) else (s1, ty)

  /** A static constructor call at a bound where nothing is expected, or an unsolved variable with bounds (the parameter
    * `a: is C + D` of the function it is passed to), is a choice point (`spec/type_system.md` §6.5.1): its type is a
    * variable that carries the bound, so that the uses in the function add what they require (`Updating.tabulate(…)`
    * passed where `RandomAccess` is wanted), and selection reads the bound they leave. A variable without bounds (`R` of
    * `fold`) is solved to the call's own bound instead, so that the call stays the choice of the result it reaches.
    */
  private def choicePoint(s: TyperState, ty: Type): (TyperState, Type) =
    s.unifier.resolve(ty) match
      case Type.IsBound(bs) if bs.nonEmpty =>
        val (u, v) = s.unifier.choice(Members.expandAliases(s.symbols, bs))
        (s.copy(unifier = u), v)
      case _ => (s, ty)

  /** `T.m(args)` where `T` is `owner`, a capability, data type, effect or primitive. */
  private def typedOwned(s0: TyperState, t: Trees.StaticCall, owner: SymbolId, self: Option[Type], pt: Proto)(using
      around: Context
  ): (TyperState, Type) =
    given Context = Ranges.filling(s0, owner, t)
    val s = Floats.built(s0, t.span, Some(owner))
    val layer = pt.expected.map(s.unifier.resolve).collect { case l: Type.Layer => l }
    val resolved = if s.symbols(owner).kind == SymKind.Cap then Satisfaction.constructor(s, owner, t, pt) else None
    val several = if resolved.isEmpty then Members.staticCandidates(s, owner, t.method) else Nil
    val instance = s.symbols(owner).kind == SymKind.Cap &&
      s.members.lookup(owner, SymKind.Method, t.method).nonEmpty
    if resolved.isEmpty && several.isEmpty && instance then qualified(s, t, owner)
    else if several.nonEmpty then
      val (winner, (s2, ty)) = choose(s, several, t.span) { c =>
        val (si, member) = c()
        applyArgs(si, member, t.args, t.span)
      }

      /** `Self.m(…)` is on the body's own `Self`. */
      val s3 = (winner.self, self) match
        case (Some(recv), Some(own)) => unify(s2, t.span, recv, own)
        case _                       => s2
      val types = winner.self.foldLeft(s3.types.resolved(t, winner.origin))(_.staticOn(t, _))
      val s4 = s3.copy(types = types.instantiated(t, winner.at))

      /** A capability's static constructor requirement returns its `Self` bound (`Sequencing.cons`,
            * `Sequencing.empty`). Where the context expects a concrete type, keep that type as the call's
            * result, so later phases select its representation (`Bytes`, not a list for the same bound), while
            * `unify` still checks that the type satisfies the bound. Where it expects a bound that reaches the
            * capability (`is RandomAccess of (f32, u64) + Updating of (f32, u64)` for `Updating.tabulate`), the call is
            * that choice point's constructor and has the expected bound.
            */
      val (s5, resultType) = (pt.expected.map(s4.unifier.resolve), s4.unifier.resolve(ty)) match
        case (Some(expected), actual) if concrete(expected) && isBound(actual) =>
          (unify(s4, t.span, expected, ty), expected)

        /** `Array of ?A`, a constructor's field: the call builds that data type, its arguments solved later. */
        case (Some(expected @ Type.TypeRef(d, _)), actual) if isBound(actual) && s4.symbols(d).kind == SymKind.Data =>
          (unify(s4, t.span, expected, ty), expected)
        case (Some(expected @ Type.IsBound(bs)), actual)
            if isBound(actual) && Members.expandAliases(s4.symbols, bs).sizeIs > 1 &&
              Satisfaction.boundsReach(s4, bs, owner) =>
          /** The call's own capability takes the arguments the bound gives it (`A = u8` for `Updating.tabulate`). */
          val wanted = Members.expandAliases(s4.symbols, bs).collect { case Type.CapRef(c, as) => c -> as }.toMap
          val own = actual match
            case Type.IsBound(own) => own
            case other             => List(other)
          val s4a = own.foldLeft(s4) {
            case (si, Type.CapRef(c, as)) if wanted.get(c).exists(_.sizeIs == as.size) =>
              as.zip(wanted(c)).foldLeft(si)((sj, ab) => unify(sj, t.span, ab._2, ab._1))
            case (si, _) => si
          }
          (s4a, expected)
        case _ => (s4, ty)
      (Ranges.built(s5, owner, t), resultType)
    else staticMember(s, t, owner, resolved.orElse(Members.static(s, owner, t.method, layer)))

  /** `T.m(args)` with `m` found (or not) as `found`. */
  private def staticMember(s: TyperState, t: Trees.StaticCall, owner: SymbolId, found: Option[(TyperState, Type)])(
      using Context
  ): (TyperState, Type) =
    found match
      case Some((s1, member)) =>
        val (s2, ty) = applyArgs(s1, member, t.args, t.span)
        val s3 =
          if s1.symbols(owner).kind == SymKind.Effect then
            s2.copy(operations = OperationCall(t, owner, member) :: s2.operations)
          else if s1.symbols(owner).kind == SymKind.Data && t.method == "unfold" &&
            !s1.symbols.variantsOf(owner).exists(_.name == "unfold") && s2.errors == s1.errors
          then UnfoldTermination.check(s2, owner, t)
          else s2
        (Ranges.built(s3, owner, t), ty)
      case None if s.symbols(owner).info == Type.NeverType => (s, Type.NeverType)
      case None if s.symbols(owner).kind != SymKind.Import =>
        (s.error(DiagCode.T001, t.span, s"not found: ${t.qualifier}.${t.method}"), Type.NeverType)
      case None => (s.unsupported(t.span, s"`${t.qualifier}.${t.method}`"), Type.NeverType)

  /** Statements in order; `let`, nested `fn` and (in `do:`) `pat <- m` extend the scope of what
    * follows. `pat <- m` binds the pattern to the element type of `m` (monadic sequencing). The
    * block's type is its last expression's, or `()` when it ends in a binding or is empty.
    */
  private def typedBlock(s: TyperState, stmts: List[Tree], pt: Proto)(using ctx: Context): (TyperState, Type) =
    val lastStmt = stmts.lastOption
    val (s1, _, last) = stmts.foldLeft((s, ctx, Type.UnitType: Type)) { case ((si, ci, _), stmt) =>
      stmt match
        case b @ Trees.DoBind(pat, expr, _) =>
          val (si1, m) = typedExpr(si, expr, Proto.Wildcard)(using ci)
          val known = Members.elementOf(si1, m)
          val (si2, elem) = known.fold(si1.fresh)((si1, _))

          /** An unknown element type is the pattern's own: no `E090` on top of the error that left it unknown. */
          val (si3, ci1) =
            if known.isEmpty then Patterns.bind(si2.record(b, m), pat, elem)(using ci)
            else Patterns.bindIrrefutable(si2.record(b, m), pat, elem, "a bind")(using ci)
          (si3, ci1, m)
        case let: Trees.LetExpr =>
          val (si1, ci1) = typedLet(si, let)(using ci)
          (si1.record(let, Type.UnitType), ci1, Type.UnitType)
        case fn: Trees.FnDecl =>
          val (si1, ci1) = Patterns.nestedFn(si, fn)(using ci)
          (si1, ci1, Type.UnitType)
        case e =>
          val expect = if lastStmt.exists(_ eq stmt) then pt else Proto.Wildcard
          val (si1, ty) = typedExpr(si, e, expect)(using ci)
          (si1, ci, ty)
    }
    (s1, last)

  /** `let pat = init`: types `init` and binds the pattern's names. */
  private def typedLet(s: TyperState, let: Trees.LetExpr)(using ctx: Context): (TyperState, Context) =
    val (s1, t) = typedExpr(s, let.init, Proto.Wildcard)
    val (s3, ctx1) = Patterns.bindIrrefutable(s1, let.pattern, t, "let binding")
    val bound = let.pattern match
      case Trees.BinderPat(name, _) => ctx1.lookup(name)
      case _                        => None
    (Ranges.components(Ranges.let(s3, let.init, bound), let, ctx1), ctx1)

  /** A `fn` body against its declared return type, its parameters and type variables in scope. */
  def typedFnBody(s: TyperState, id: SymbolId, fn: Trees.FnLike)(using ctx: Context): TyperState =
    fn.body.fold(s) { body =>
      val params = s.symbols.membersOf(id).filter(d => d.kind == SymKind.ValueParam || d.kind == SymKind.TypeParam)
      val inner = Context(ctx.local ++ params.map(d => d.name -> d.id), ctx.global, id)
      val d = s.symbols(id)
      val (ret, fx) = d.info match
        case Type.ArrowType(_, ret, fx) => (Some(ret), fx)
        case _                          => (None, EffectRow.empty)

      /** A `fn -> cap` body is a list of props over `Self`, the value the cap constrains (§3.4). */
      val constrained = ret.collect { case Type.CapType(spec) => spec }
      val (s0, inBody) = constrained.fold((s, inner))(spec => PropTyper.refinementContext(s, inner, spec, fn.span))
      val diverges = fn.returnType.exists { case _: Trees.NeverType => true; case _ => false }
      val (s1, row) = typedResult(s0, body, ret, diverges)(using inBody)
      Ranges.builder(s1, id, body)
      val main = d.name == "main" && d.owner == SymbolId.Root
      EffectTables.found(
        s1,
        id,
        row,
        body
      )(using inBody).checkRow(RowCheck(row, fx, d.name, fn.span, unused = true, runtime = main))
    }

  /** Method `fn`'s body against `sig`, whose parameter types come from elsewhere (a capability's
    * signature): `locals` become `Local` bindings (with `self`) over the scope `ctx`.
    */
  def typedMethodBody(s: TyperState, fn: Trees.FnLike, locals: List[(String, Type)], sig: Type.ArrowType)(using
      ctx: Context
  ): TyperState =
    fn.body.fold(s) { body =>
      val (s1, inner) = s.enterLocals(ctx, locals, body.span)
      val (s2, row) = typedResult(s1, body, Some(sig.rhs), s1.unifier.resolve(sig.rhs) == Type.NeverType)(using inner)
      s2.checkRow(RowCheck(row, sig.fx, fn.name, body.span, unused = false, runtime = false))
    }

  /** A function or method body against its result `ret`, and the effects it performs. Under a result `!`
    * written in the signature (`diverges`), the body must be of type `!` (§5.6): it is typed for itself,
    * since the unifier, which takes `!` also for an expression in error, accepts any value where `!` is
    * expected; a `!` the namer gave an erroneous result type is not written so.
    */
  private def typedResult(s: TyperState, body: Tree, ret: Option[Type], diverges: Boolean)(using Context) =
    val expected = ret.filterNot(_ => diverges).fold(Proto.Wildcard)(Proto.ExpectedType(_))
    val (s0, got, row) = Effects.isolated(s)(typedExpr(_, body, expected))
    val at = body match
      case Trees.Block(stmts, _) if stmts.nonEmpty => stmts.last.span
      case _                                       => body.span
    val s1 = s0.unifier.resolve(got) match
      case _ if !diverges                                      => s0
      case Type.NeverType                                      => s0
      case v @ Type.TypeVar(id) if !s0.unifier.numericVars(id) => unify(s0, at, Type.NeverType, v)
      case other => s0.error(DiagCode.T002, at, s"expected !, got ${shown(s0, other)}; a `-> !` body must not return")
    (s1, row)

  /** `handle subject: clauses` (`spec/effects.md` §6). Operation clauses bind the operation's
    * parameters; inside them `resume(v)` takes the operation's result type and yields the
    * handler's. Its type is the subject's when there is no `return` clause and the subject is not
    * `!`; otherwise it is the expected type, else a fresh variable the clause bodies solve. Where
    * they leave it unconstrained (no bound, not numeric), it becomes `!` unless a later use
    * solves it (a clause returned a lambda's parameter), since then every way out diverges
    * (`Unifier.diverging`). Its row is the subject's minus the effects the clauses name, plus the
    * clause bodies' rows (Rule E6.6).
    */
  private def typedHandle(s: TyperState, h: Trees.HandleExpr, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val effects = h.operationClauses.flatMap(c => ctx.lookup(c.effect).filter(s.symbols(_).kind == SymKind.Effect))
    val scope = HandlerScope(h, effects)
    val scoped = s.copy(
      handlerScopes = scope :: s.handlerScopes,
      handlerEffects = (h, effects) :: s.handlerEffects
    )
    val (scopedDone, subject, raw) = Effects.isolated(scoped)(typedExpr(_, h.subject, Proto.Wildcard))
    val s1 = scopedDone.copy(handlerScopes = scopedDone.handlerScopes.drop(1))

    /** ponytail: row variables solved after the subject (by a later callback) bypass this handler. */
    val performed = raw.flatMap((e, span) => Effects.expand(s1, List(e)).map(_ -> span))
    val (s2, result) = (h.returnClause, pt) match
      case (None, _) if subject != Type.NeverType => (s1, subject)
      case (_, Proto.ExpectedType(e))             => (s1, e)
      case (_, Proto.Wildcard)                    => s1.fresh
    val s3 = h.returnClause.fold(s2) { rc =>
      val (si, ci) = Patterns.bindIrrefutable(s2, rc.param, subject, "a `return` clause")
      val returned = si.copy(handlerScopes = scope :: si.handlerScopes)
      val (sir, _) = typedExpr(returned, rc.body, Proto.ExpectedType(result))(using ci)
      sir.copy(handlerScopes = sir.handlerScopes.drop(1))
    }
    val (typed, handled) = mapAccum(s3, h.operationClauses)(typedClause(_, _, result, performed))
    val names = handled.flatten
    val s4 = Effects.unreachableClauses(typed, h.operationClauses.zip(handled))
    val passed = performed.filterNot((e, _) => names.exists(Effects.handles(typed, _, e)))
    val fresh = pt == Proto.Wildcard && result != subject
    val s5 = s4.unifier.resolve(result) match
      case Type.TypeVar(id) if fresh && s4.unifier.boundsOf(id).isEmpty && !s4.unifier.numericVars(id) =>
        TyperState.lenses.diverging.modify(_.incl(id))(s4)
      case _ => s4
    (Effects.coverage(s5.copy(row = passed ++ s5.row), names, h.span), result)

  /** An operation clause, its parameters bound to the operation's arguments for each instance of
    * the effect the subject performs; the (effect, instance, operation) it handles. Where the subject
    * performs the effect at several `of` arguments that do not unify, the clause handles the one
    * instance its parameters fit, with the types written on them (Rule E6.1.a): the instance is
    * then part of what it handles; a clause that fits several is `E096`. Otherwise the instance is
    * `None`: the clause handles every instance of the effect, unified with its own, as before.
    */
  private def typedClause(s: TyperState, c: Trees.OperationClause, result: Type, performed: List[(EffectBound, Span)])(
      using ctx: Context
  ): (TyperState, Option[Effects.Handled]) =
    ctx.lookup(c.effect).filter(s.symbols(_).kind == SymKind.Effect) match
      case None         => (s.error(DiagCode.T001, c.span, s"not found: effect ${c.effect}"), None)
      case Some(effect) =>
        Members.static(s, effect, c.op, None) match
          case Some((s0, Type.ArrowType(lhs, opResult, fx))) =>
            val params = Members.params(lhs)
            val instance = Type.TupleType(fx.effects.lastOption.fold(Nil)(_.args))
            val (s1, written) = writtenTypes(s0, c)
            val fitted = params.zip(written).collect { case (t, Some(w)) => (t, w) }
            def fit(si: TyperState): Option[TyperState] =
              fitted.foldLeft(Option(si)) { case (acc, (t, w)) => acc.flatMap(_.tryUnify(w, t)) }
            val instances = Effects.instances(s1, effect, performed)
            val (s2, picked) =
              if instances.size < 2 then
                val si = performed.foldLeft(s1) { case (sj, (e, _)) =>
                  if e.sym == effect then unify(sj, c.span, Type.TupleType(e.args), instance) else sj
                }
                (fitted.foldLeft(si) { case (sj, (t, w)) => unify(sj, c.span, w, t) }, None)
              else
                val fits = instances.filter(i => s1.tryUnify(instance, Type.TupleType(i)).flatMap(fit).isDefined)
                fits match
                  case List(one) => (fit(s1.tryUnify(instance, Type.TupleType(one)).get).get, Some(one))
                  case _         =>
                    val shown =
                      (if fits.isEmpty then instances else fits).map(i => Effects.show(s1, EffectBound(effect, i)))
                    val msg =
                      if fits.isEmpty then s"${c.effect}.${c.op} matches none of ${shown.mkString(", ")}"
                      else
                        s"${c.effect}.${c.op} matches ${shown.init.mkString(", ")} and ${shown.last}; write the type of a parameter"
                    val code = if fits.isEmpty then DiagCode.T002 else DiagCode.E096
                    (s1.error(code, c.span, msg), None)
            val s3 =
              if params.size != c.params.size then
                s2.error(
                  DiagCode.T006,
                  c.span,
                  s"${c.effect}.${c.op} takes ${params.size} parameter(s), the clause binds ${c.params.size}"
                )
              else
                val (si, inner) = c.params.zip(params).foldLeft((s2, ctx)) { case ((sj, cj), (p, t)) =>
                  Patterns.bindIrrefutable(sj, p, t, "a handler clause")(using cj)
                }
                val failFail = Suppressed.failClause(s, effect, c.op)
                typedExpr(si, c.body, Proto.ExpectedType(result))(using
                  inner.copy(resume = Some((opResult, result)), receiving = Some((c, failFail)))
                )._1
            val info = ClauseInfo(
              effect,
              zonk(s3, instance),
              c.op,
              c.params.map(p => s3.typeOf(p).getOrElse(Type.UnitType)),
              s3.unifier.zonk(opResult),
              picked.isDefined,
              s3.types.resolution(c).contains(Resolution.Intrinsic(Suppressed.receiver))
            )

            /** A clause in error (`E096`, or no instance fits) handles every instance, so that the row reports nothing more. */
            val handled =
              Effects.Handled(effect, picked.map(_.map(s3.unifier.zonk)), c.op, instances.size >= 2 && picked.isEmpty)
            (s3.copy(types = s3.types.withClause(c, info)), Some(handled))
          case _ => (s.error(DiagCode.T001, c.span, s"not found: operation ${c.effect}.${c.op}"), None)

  /** The types written on a clause's parameters (`HandlerParam`), translated in the clause's scope. */
  private def writtenTypes(s: TyperState, c: Trees.OperationClause)(using
      ctx: Context
  ): (TyperState, List[Option[Type]]) =
    if c.paramTypes.isEmpty then (s, c.params.map(_ => None))
    else
      mapAccum(s, c.paramTypes) {
        case (si, None)    => (si, None)
        case (si, Some(t)) =>
          val (table, ty, diags) = Namer.translate(si.symbols, ctx.frames, ctx.owner, t)
          (si.copy(symbols = table).report(diags), Some(ty))
      }

  private def zonk(s: TyperState, t: Type): List[Type] = s.unifier.zonk(t) match
    case Type.TupleType(items) => items
    case other                 => List(other)

  /** `resume(v)` inside an operation clause; an abortive operation (`-> !`) has nothing to resume. */
  private def typedResume(s: TyperState, value: Option[Tree], span: Span)(using ctx: Context): (TyperState, Type) =
    ctx.resume match
      case None => (s.error(DiagCode.T009, span, "resume outside a handler's operation clause"), Type.NeverType)
      case Some((Type.NeverType, _)) =>
        (
          s.error(DiagCode.T019, span, "resume in the clause of an abortive operation (its result is !)"),
          Type.NeverType
        )
      case Some((opResult, result)) =>
        val s1 =
          value.fold(unify(s, span, opResult, Type.UnitType))(v => typedExpr(s, v, Proto.ExpectedType(opResult))._1)
        (s1, result)
