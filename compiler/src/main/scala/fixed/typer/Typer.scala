package fixed.typer

import scala.collection.immutable.IntMap

import cats.Traverse
import fixed.ast.{Tree, Trees}
import fixed.core.{EffectBound, EffectRow, SymKind, SymbolId, Type, TypeF, render}
import fixed.diagnostics.DiagCode
import fixed.source.Span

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
      case _: (Trees.IntLit | Trees.FloatLit) => literal(s, tree)
      case _: Trees.StringLit                 => (s, Type.TypeRef(s.symbols.prelude("String"), Nil))
      case _: Trees.CharLit                   => (s, Type.PrimType("char"))
      case _: Trees.BoolLit                   => (s, bool)
      case _: Trees.UnitLit                   => (s, Type.UnitType)
      case t: Trees.Ident                     =>
        val (s1, ty) = typedIdent(s, t)
        (Ranges.ident(s1, t), ty)
      case Trees.TupleExpr(elems, _) =>
        val (s2, ts) = typedAll(s, elems)
        Namer.tupleArity(ts.size) match
          case Some(m) => (s2.error(DiagCode.T031, tree.span, m), Type.NeverType)
          case None    => (s2, Type.TupleType(ts))
      case t: Trees.BinOp            => typedBinOp(s, t, pt)
      case t: Trees.UnaryOp          => typedUnaryOp(s, t, pt)
      case t: Trees.Apply            => typedApply(s, t, pt)
      case Trees.Block(stmts, _)     => typedBlock(s, stmts, pt)
      case t: Trees.LetExpr          => (typedLet(s, t)._1, Type.UnitType)
      case _: Trees.Error            => (s, Type.NeverType)
      case Trees.ListExpr(elems, _)  => typedList(s, elems, pt)
      case t: Trees.IfExpr           => typedIf(s, t, pt)
      case Trees.DoExpr(stmts, _)    => typedBlock(s, stmts, pt)
      case t: Trees.MatchExpr        => Patterns.typedMatch(s, t, pt)
      case t: Trees.HandleExpr       => typedHandle(s, t, pt)
      case Trees.Resume(value, span) => typedResume(s, value, span)
      case u: Trees.Unreachable      =>
        (u.message.fold(s)(typedExpr(s, _, Proto.Wildcard)._1), Type.NeverType)
      case Trees.Interpolated(_, args, _) =>
        (typedAll(s, args)._1, Type.TypeRef(s.symbols.prelude("String"), Nil))
      case Trees.Pipe(lhs, rhs, span)           => typedPipe(s, lhs, rhs, span)
      case Trees.Ascribed(e, _: Trees.Lane, _)  => Effects.lane(s)(typedExpr(_, e, pt))
      case Trees.Ascribed(e, b: Trees.Built, _) => typedUnfolded(s, e, b, pt)
      case t: Trees.Ascribed                    =>
        val (s1, ty) = Ascriptions.typed(s, t)
        (Ranges.ascribed(s1, t), ty)
      case t: Trees.LambdaExpr                            => Lambdas.typed(s, t, pt)
      case t: Trees.MethodCall                            => typedMethodCall(s, t, pt = pt)
      case t: Trees.StaticCall if Suppressed.lookup(s, t) => Suppressed.typedLookup(s, t)
      case t: Trees.StaticCall                            => typedStaticCall(s, t, pt)
      case t: Trees.ForallExpr                            => PropTyper.typedForall(s, t)
      case t: Trees.Implies                               => PropTyper.typedImplies(s, t)
      case t: Trees.PropDecl                              => PropTyper.typedProp(s, t, pt)
      case other => (s.unsupported(other.span, other.getClass.getSimpleName), Type.NeverType)
    Generics.adapted(s1, tree, t, pt) match
      case Some(as) =>
        val (s2, at) = typedExpr(s.copy(types = s.types.expand(tree, as)), as, pt)
        (s2.record(tree, at), at)
      case None => typedAs(s1, tree, t, pt)

  /** `tree`, whose own type is `t`, at prototype `pt`. */
  private def typedAs(s1: TyperState, tree: Tree, t: Type, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val recorded = OpenTypes.known(check(s1, tree.span, t, pt, tree).record(tree, t), tree.span, t)
    val checked = recorded.copy(types = recorded.types.withContext(tree, ctx))
    tree match
      case _ if MemberBodies.literal(tree).isDefined          => (Ranges.literal(checked, tree, t), t)
      case c: Trees.StaticCall if checked.types.isTabulate(c) => (checked.copy(open = (c.span, t) :: checked.open), t)
      case _                                                  => (checked, t)

  /** Reconcile an inferred type with the prototype; a function value's row meets the expected one. */
  private def check(s: TyperState, span: Span, t: Type, pt: Proto, tree: Tree): TyperState =
    val expected = pt.expected.map(s.unifier.resolve)
    val own = Option(t.function).collect { case f: Type.ArrowType => f.fx }
    own.foreach(_ => s.types.recordCallback(tree, expected))
    expected.filter(_ != t).fold(s) { e =>
      val (s1, offered) = Rows.open(s, t, offered = true, span)
      val (s2, wide) = Rows.open(s1, e, offered = false, span)
      (own, wide.writtenFunction) match
        case (Some(fx), Type.ArrowType(_, _, bound)) =>
          Effects.meet(unify(s2, span, Rows.rowless(wide), Rows.rowless(offered)), span, bound, fx)
        case _ => unify(s2, span, wide, offered)
    }

  private[typer] def unify(s: TyperState, span: Span, expected: Type, actual: Type): TyperState =
    val result = s.unifying.unify(expected, actual, Members.isNumeric(s, _))
    val escaped = if result.isLeft then OwnerReads.escaped(s, List(expected, actual), span) else None
    escaped.getOrElse(solve(s, span, result, Rows.hint(s, List(expected, actual)))(mismatch(s, expected, actual)))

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
    def anonymous(u: Type): List[SymbolId] =
      u.folded { case TypeF.TypeRefF(id, _) if Members.anonymousParam(s, id) => List(id) }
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
          .orElse(params.find(p => p.info.contains(Type.TypeRef(id, Nil))).map(p =>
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
  private def solve(s: TyperState, span: Span, result: Either[?, Unifier], hint: => Option[String] = None)(
      message: => String
  ): TyperState =
    result.fold(
      _ => s.error(DiagCode.T002, span, message, hint),
      full =>
        val compared = Effects.pairs(s, full.rowPairs, span)
        val u = if full.rowPairs.isEmpty then full else full.copy(rowPairs = Nil)
        if u.obligations.isEmpty then compared.copy(unifier = u)
        else
          val pending = compared.copy(
            unifier = u.copy(obligations = Nil),
            obligations = u.obligations.map((v, b) => (v, b, span)) ++ s.obligations
          )
          u.obligations.foldLeft(pending) { case (si, (value, bound)) => Satisfaction.adoptRows(si, value, bound) }
    )

  private[typer] def show(s: TyperState, t: Type): String = s.symbols.render(s.unifier.zonk(t))

  /** Numeric literals are polymorphic (`spec/type_system.md`): a fresh variable with the default of literal `t`. */
  private def literal(s: TyperState, t: Tree): (TyperState, Type) =
    val default = t match { case _: Trees.FloatLit => f64; case _ => i64 }
    val (u, v) = s.unifier.fresh(numeric = false, default = Some(default))
    (s.copy(unifier = u), v)

  private def typedIdent(s: TyperState, t: Trees.Ident)(using ctx: Context): (TyperState, Type) =
    ctx.lookup(t.name) match
      case None     => (s.error(DiagCode.T001, t.span, s"not found: ${t.name}"), Type.NeverType)
      case Some(id) =>
        val d = s.symbols(id)
        val used = Ranges.reference(s, id, t.span)
        d.kind match
          case SymKind.ValueParam | SymKind.Local => (OwnerReads.performed(used, d, t.span), d.info)
          case SymKind.Fn                         => Members.reference(used, id, t)
          case _ => (s.error(DiagCode.T008, t.span, s"${t.name} is not a value"), Type.NeverType)

  private def typedAll(s: TyperState, trees: List[Tree])(using Context): (TyperState, List[Type]) =
    Traverse[List].mapAccumulate(s, trees)(typedExpr(_, _, Proto.Wildcard))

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
      case Trees.UnaryOperator.Neg if MemberBodies.literal(t).isDefined =>
        val (s1, ty) = literal(s, t.operand)
        (Ranges.operation(s1.record(t.operand, ty), t, ty), ty)
      case Trees.UnaryOperator.Neg =>
        val (s1, ty) = typedExpr(s, t.operand, pt)
        (LiteralChecks.unsigned(s1, t, ty).getOrElse(Ranges.operation(numeric(s1, t.operand.span, ty), t, ty)), ty)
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

  private def checkTrace(s: TyperState, before: Int, sink: Option[String], arg: Tree): TyperState =
    val literal = arg match
      case _: Trees.StringLit    => Some(true)
      case _: Trees.Interpolated => Some(false)
      case _                     => None
    if s.errors != before then s
    else if sink.contains("trace") then
      if literal.isDefined then s
      else s.error(DiagCode.T002, arg.span, "the message of `trace` must be a string literal")
    else if literal.contains(false) then
      s.error(DiagCode.T002, arg.span, "`trace\"…\"` is the prelude's, and this program declares a `trace` of its own")
    else s

  private def typedApply(s: TyperState, t: Trees.Apply, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val named = t.fn match
      case n: (Trees.Ident | Trees.LambdaExpr) => Some(n.span)
      case _                                   => None
    val sink = sinkName(s, t.fn)
    val (s1, fnType) = typedExpr(s, t.fn, Proto.Wildcard)(using ctx.copy(callee = named))
    val (sf, called) = Generics.called(s1, t.fn, fnType)

    /** The step of a plain `unfold` calls members of what `build` returns, so the result comes before the arguments. */
    val s0 = (t.fn, called, pt.expected) match
      case (Trees.Ident(n, _), Type.ArrowType(_, r, fx), Some(e)) if Unfolding.plain(n) =>
        s.choices.rows.get(t.span).foldLeft(unify(sf, t.span, e, r))(Effects.absorb(_, _, fx))
      case _ => sf
    val (s2, ty) = applyArgs(s0, called, Some(t.args), t.span, pt)(using Ranges.passing(s0, t))
    val s3 = t.args match
      case List(a) => checkTrace(s2, s1.errors, sink, a)
      case _       => s2
    (Ranges.established(Ranges.builderCall(LocalCalls.called(s3, t), t), t), ty)

  /** A plain `unfold` ([[Unfolding]]) of the data type `b` names. */
  private def typedUnfolded(s: TyperState, e: Tree, b: Trees.Built, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val (s1, of) = (ctx.self.filter(_ => b.of == "Self"), ctx.lookup(b.of)) match
      case (Some(self), _)  => (s, self)
      case (None, Some(id)) =>
        val (si, args) = Members.builtArgs(s, id, None)
        (si, Type.TypeRef(id, args))
      case (None, None) => (s, Type.NeverType)
    (typedExpr(Codata.expecting(s1, of, pt), e, Proto.ExpectedType(of))._1, of)

  /** Apply a function type to `args`; `None` is a member selected without `(...)`, which reads a
    * zero-parameter member. A result type not known yet is the primitive type that `pt` expects, if it does,
    * before the arguments are typed: the lambdas among them may call its members (Rule 10.2.1).
    */
  private def applyArgs(
      before: TyperState,
      fnType: Type,
      args: Option[List[Tree]],
      span: Span,
      pt: Proto = Proto.Wildcard
  )(using Context): (TyperState, Type) =
    val s = (before.unifier.resolve(fnType), pt.expected.map(before.unifier.resolve)) match
      case (Type.ArrowType(_, r: Type.TypeVar, _), Some(e: Type.PrimType)) => before.tryUnify(r, e).getOrElse(before)
      case _                                                               => before
    (s.unifier.resolve(fnType), args) match
      case (Type.ArrowType(Type.TupleType(Nil), rhs, fx), None) => (Effects.perform(s, fx, span), rhs)
      case (other, None)                                        => (s, other)
      case (Type.ArrowType(lhs, rhs, fx), Some(as))             =>
        val params = Members.params(lhs)
        val s1 = Effects.performWith(s, fx, params.zip(as), span)
        if params.size != as.size then
          (s1.error(DiagCode.T006, span, s"expected ${params.size} argument(s), got ${as.size}"), rhs)
        else (params.zip(as).foldLeft(s1) { case (si, (p, a)) => typedExpr(si, a, Proto.ExpectedType(p))._1 }, rhs)
      case (Type.NeverType, _) => (s, Type.NeverType)
      case (other, _)          => (s.error(DiagCode.T007, span, s"${show(s, other)} is not a function"), Type.NeverType)

  /** `[a, b, ...]`: a `List` of the elements' common type, or of the one that is expected. */
  private def typedList(s: TyperState, elems: List[Tree], pt: Proto)(using ctx: Context): (TyperState, Type) =
    val (s0, elem) = pt.expected.map(s.unifier.resolve) match
      case Some(Type.TypeRef(l, List(e))) if s.symbols.prelude.get("List").contains(l) => (s, e)
      case _                                                                           => s.fresh
    val s1 = elems.foldLeft(s0)((si, e) => typedExpr(si, e, Proto.ExpectedType(elem))._1)
    (s1, Type.TypeRef(s1.symbols.prelude("List"), List(elem)))

  /** `if c: a else: b` — `c` is `bool`; both branches meet the prototype (or the first branch's type
    * unless it is `!`, which fits any and decides none, §5.6).
    */
  private def typedIf(s: TyperState, t: Trees.IfExpr, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val (s1, _) = typedExpr(s, t.cond, Proto.ExpectedType(bool))
    val (s2, thenType) = typedExpr(s1, t.thenBranch, pt)(using ctx.knowing(t.cond))
    val decided = Some(thenType).filter(s2.unifier.resolve(_) != Type.NeverType)
    val (s3, elseType) = typedExpr(s2, t.elseBranch, pt.orExpect(decided))(using ctx.knowing(Passed.negated(t)))
    (s3, pt.orElse(decided.getOrElse(elseType)))

  /** `recv.m(args)` / `recv.m`: an instance member of the receiver's type, chosen by [[Choice.choose]];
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
                chosen(s2, t, resolved, Members.candidates(s2, s2.unifier.resolve(resolved), t.method), pt)
              case Nil if only.isEmpty && Suppressed.entryMethod(s1, resolved, t) => Suppressed.typedEntry(s1, t, pt)
              case Nil                                                            =>
                ValueArguments.read(s1, t, resolved).orElse(literalMember(s1, t, resolved, only))
                  .getOrElse(only.fold(missing(s1, t, resolved))(lacking(s1, t, resolved, _)))
              case candidates => chosen(s1, t, resolved, candidates, pt)

  /** `c.m(args)` on a choice point whose bound lacks `m` (`spec/type_system.md` §6.5.1): the one capability in scope that
    * declares `m` joins the bound, as when `c` is passed where that capability is wanted.
    */
  private def introduced(s: TyperState, t: Trees.MethodCall, resolved: Type): Option[TyperState] =
    (resolved, Members.introducing(s, t.method)) match
      case (Type.TypeVar(id), List(cap)) if s.unifier.choices(id) =>
        val at = Type.CapRef(cap, s.symbols.ownArguments(cap))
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
        Choice.choose(s, cs, t.args, t.span) { c =>
          val (s1, member) = c()
          Ranges.exactly(applyArgs(s1, member, t.args, t.span), t, Type.PrimType(p), c.origin)
        }._2

  /** `x.m(args)` with `candidates` for `m`: the one [[Choice.choose]] takes, recorded for later phases. */
  private def chosen(
      s1: TyperState,
      t: Trees.MethodCall,
      resolved: Type,
      candidates: List[Members.Candidate],
      pt: Proto = Proto.Wildcard
  )(
      using ctx: Context
  ): (TyperState, Type) =
    def attempt(c: Members.Candidate) =
      val (sj, member) = c()
      sj.types.recordMethod(t, member)
      val (sk, taking) = Folds.taking(sj, c.origin, resolved, t)
      applyArgs(sk, member, t.args, t.span, pt)(using
        Folds.passing(sk, c.origin, t)(using
          Ranges.elementArg(sk, resolved, c.origin, t)(using
            MemberFacts.passing(sk, c.origin, Some(t.receiver), t.args)(using taking)
          )
        )
      )
    val (winner, (s2, result)) = Choice.choose(s1, candidates, t.args, t.span, Members.mergesOn(s1, resolved))(attempt)
    val s3 = winner.origin match
      case Resolution.CapMember(cap, m) if Members.autoDerivedCap(s2, s2.symbols(m).name).contains(cap) =>
        requireBound(s2, memberBound(resolved, t, cap))
      case Resolution.CapMember(_, m) => MemberFacts.met(Reads.read(Ranges.member(s2, m, resolved, t), m, t), m, t)
      case _                          => s2
    val recorded = s3.types.resolved(t, winner.origin).instantiated(t, winner.at)
    val called = Ranges.builderCall(s3.copy(types = recorded), t)
    (Folds.folded(Ranges.mapped(called, resolved, winner.origin, t), t), result)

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
      case Type.TypeVar(id) if s1.unifier.boundsOf(id).isEmpty && !s1.unifier.isNumber(id) =>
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

  /** A receiver's type in a message: a numeric literal not solved yet is not `?3`, but its default. */
  private def shown(s: TyperState, t: Type): String =
    t match
      case Type.TypeVar(id) if s.unifier.isNumber(id) =>
        s.unifier.defaults.get(id).fold("a numeric literal")(show(s, _))
      case _ => show(s, t)

  /** P6 D10: `c.op` needs `c.cap` of `c.value`. A type that still holds unsolved variables is
    * checked again when the unit finishes; then a variable never solved is left alone. A type that
    * lacks the capability is `T022` when bounds on abstract types inside it would give it the
    * capability (`List of T` and `Show`: the hint names `T`), and `T010` otherwise.
    */
  private[typer] def requireBound(s: TyperState, c: BoundCheck, last: Boolean = false): TyperState =
    val t = s.unifier.zonk(c.value)
    def lacks(u: Type) = Satisfaction.holds(s, u, c.cap, Nil).isEmpty

    /** A function has no capability, whatever its parts will be: the error is made here, where [[Choice]] sees it. */
    val known = t match
      case _: Type.ArrowType => true
      case _                 => last || Members.settled(t)
    def abstracts(u: Type): List[Type] =
      if Members.abstractType(s, u) then List(u).filter(lacks) else u.children.flatMap(abstracts)

    /** `u` with each of `ps` replaced by `!`, which has every capability. */
    def assuming(ps: List[Type])(u: Type): Type = if ps.contains(u) then Type.NeverType else u.mapChildren(assuming(ps))
    t match
      case Type.TypeVar(_) | Type.AppliedVar(_, _) if last => s
      case _ if !known                                     => s.copy(boundChecks = c :: s.boundChecks)
      case _ if !lacks(t)                                  => s
      case _                                               =>
        val ps = abstracts(t).distinct
        if ps.nonEmpty && !lacks(assuming(ps)(t)) then
          /** The parameter that, alone without the bound, still makes the type lack it. */
          val needed = ps.find(p => lacks(assuming(ps.filterNot(_ == p))(t))).getOrElse(ps.head)
          MissingBounds.missingBound(s, c.copy(value = t), needed)
        else if Satisfaction.onRequest(s, c.cap) then MissingBounds.notCloned(s, t, c.cap, c.span)
        else if Unifier.isFloat(t) && Floats.operators(c.op) then Floats.byName(s, c, show(s, t))
        else
          val hint = Satisfaction.noOrder(s, t, c.cap)
          s.error(DiagCode.T010, c.span, s"${show(s, t)} does not satisfy ${s.symbols(c.cap).name}", hint)

  /** `x |> f(a, ...)` is `f(x, a, ...)`; `x |> f` is `f(x)`. The spec gives `|>` only a grammar
    * (`spec/syntax_grammar.ebnf` PipeExpr); first-argument insertion is the typer's reading.
    */
  private def typedPipe(s: TyperState, lhs: Tree, rhs: Tree, span: Span)(using ctx: Context): (TyperState, Type) =
    val (fn, args) = rhs match
      case Trees.Apply(f, as, _) => (f, as)
      case other                 => (other, Nil)
    val sink = sinkName(s, fn)
    val written = fn match
      case l: Trees.LambdaExpr => Some(l.span)
      case _                   => ctx.callee
    val (s1, fnType) = typedExpr(s, fn, Proto.Wildcard)(using ctx.copy(callee = written))
    val (s0, called) = Generics.called(s1, fn, fnType)
    val (s2, ty) = applyArgs(s0, called, Some(lhs :: args), span)
    val s3 = if args.isEmpty then checkTrace(s2, s1.errors, sink, lhs) else s2
    (s3, ty)

  /** `builtin.f(args)`: a host intrinsic placeholder used by the examples; its arguments are typed,
    * its result is left to inference.
    */
  private def intrinsic(s: TyperState, t: Trees.MethodCall)(using Context): (TyperState, Type) =
    val (s1, _) = typedAll(s, t.args.getOrElse(Nil))
    s1.fresh

  /** A type with no unresolved variable, bound or capability. */
  private[typer] def concrete(t: Type): Boolean =
    !t.unresolved && !t.contains(Type.NeverType)

  /** A bound a concrete type may satisfy, rather than a type of its own. */
  private def isData(s: TyperState, t: Type): Boolean = t match
    case Type.TypeRef(d, _) if s.symbols(d).kind == SymKind.Data => true
    case _                                                       => false

  private[typer] def isBound(t: Type): Boolean = t match
    case _: (Type.IsBound | Type.CapRef) => true
    case _                               => false

  /** `T.m(args)` / `T.m`: an effect operation, a data constructor or derived `unfold`, a capability's
    * constructor, or a static member of a data type, type parameter or capability.
    */
  private def typedStaticCall(s: TyperState, t: Trees.StaticCall, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val s0 = s.copy(types = s.types.unstatic(t))
    val self = ctx.self.filter(_ => t.qualifier == "Self")
    val owner = self.fold(ctx.lookup(t.qualifier)) {
      case Type.TypeRef(id, _)                     => Some(id)
      case Type.IsBound(Type.CapRef(c, _, _) :: _) => Some(c)
      case _                                       => None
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
  private[typer] def choicePoint(s: TyperState, ty: Type): (TyperState, Type) =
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
    val at = pt.expected.map(s.unifier.resolve)
    val resolved = if s.symbols(owner).kind == SymKind.Cap then Satisfaction.constructor(s, owner, t, pt) else None
    val several = if resolved.isEmpty then Members.staticCandidates(s, owner, t.method) else Nil
    val instance = s.symbols(owner).kind == SymKind.Cap &&
      s.members.lookup(owner, SymKind.Method, t.method).nonEmpty
    if resolved.isEmpty && several.isEmpty && instance then qualified(s, t, owner)
    else if several.nonEmpty then
      val (winner, (s2, ty)) = Choice.choose(s, several, t.args, t.span) { c =>
        val (si, member) = c()
        si.types.recordMethod(t, member)
        applyArgs(si, member, t.args, t.span)(using MemberFacts.passing(si, c.origin, None, t.args))
      }

      /** `Self.m(…)` is on the body's own `Self`. */
      val s3 = (winner.self, self) match
        case (Some(recv), Some(own)) => unify(s2, t.span, recv, own)
        case _                       => s2
      val types = winner.self.foldLeft(s3.types.resolved(t, winner.origin))(_.staticOn(t, _))
      val s4 = Ranges.builderCall(s3.copy(types = types.instantiated(t, winner.at)), t)

      /** A capability's static constructor requirement returns its `Self` bound (`Sequencing.cons`,
            * `Sequencing.empty`). Where the context expects a concrete type, keep that type as the call's
            * result, so later phases select its representation (`Bytes`, not a list for the same bound), while
            * `unify` still checks that the type satisfies the bound. Where it expects a bound that reaches the
            * capability (`is RandomAccess of (f32, u64) + Updating of (f32, u64)` for `Updating.tabulate`), the call is
            * that choice point's constructor and has the expected bound.
            */
      val (s5, resultType) = (pt.expected.map(s4.unifier.resolve), s4.unifier.resolve(ty)) match
        /** `Array of ?A`, a constructor's field: the call builds that data type, its arguments solved later. */
        case (Some(expected), actual) if isBound(actual) && (concrete(expected) || isData(s4, expected)) =>
          (unify(s4, t.span, expected, ty), expected)
        case (Some(expected @ Type.IsBound(bs)), actual)
            if isBound(actual) && Members.expandAliases(s4.symbols, bs).sizeIs > 1 &&
              Satisfaction.boundsReach(s4, bs, owner) =>
          /** The call's own capability takes the arguments the bound gives it (`A = u8` for `Updating.tabulate`). */
          val wanted = Members.expandAliases(s4.symbols, bs).collect { case r: Type.CapRef => r }
          val own = actual match
            case Type.IsBound(own) => own
            case other             => List(other)
          val s4a = own.foldLeft(s4) {
            case (si, r: Type.CapRef) =>
              val same = wanted.filter(w => w.sym == r.sym && w.args.sizeIs == r.args.size)
              same.find(w =>
                w.args.zip(r.args).foldLeft(Option(si))((sj, ab) => sj.flatMap(_.tryUnify(ab._1, ab._2))).isDefined
              )
                .orElse(same.lastOption)
                .fold(si)(w => w.args.zip(r.args).foldLeft(si)((sj, ab) => unify(sj, t.span, ab._1, ab._2)))
            case (si, _) => si
          }
          (s4a, expected)
        case _ => (s4, ty)
      (Ranges.built(s5, owner, t), resultType)
    else if Codata.is(s.symbols, owner) && (t.method == "unfold" || t.method == "unfoldN") then
      (
        Codata.refused(s.symbols, owner, t).foldLeft(s)((si, no) => si.error(no.code, no.at, no.what, Some(no.how))),
        Type.NeverType
      )
    else
      Unfolding.refused(t).filter(_ => s.symbols(owner).kind == SymKind.Data)
        .fold(staticMember(s, t, owner, pt, resolved.orElse(Members.static(s, owner, t.method, at)))) {
          (at, what, how) => (s.error(DiagCode.T006, at, what, Some(how)), Type.NeverType)
        }

  /** `T.m(args)` with `m` found (or not) as `found`. */
  private def staticMember(
      s: TyperState,
      t: Trees.StaticCall,
      owner: SymbolId,
      pt: Proto,
      found: Option[(TyperState, Type)]
  )(
      using Context
  ): (TyperState, Type) =
    found match
      case Some((s0, member)) =>
        val s1 = member match
          case Type.ArrowType(_, r, _) => Codata.expecting(s0, r, pt)
          case _                       => s0
        s1.types.recordMethod(t, member)
        val (s2, ty) = applyArgs(s1, member, t.args, t.span)
        val s3 =
          if s1.symbols(owner).kind == SymKind.Effect then
            s2.copy(operations = OperationCall(t, owner, member) :: s2.operations)
          else if Unfolding.layered(t.method).isDefined && s2.choices.endless(t.span) then
            Effects.perform(
              s2.copy(types = s2.types.resolved(t, Resolution.UnprovedUnfold)),
              Effects.diverge(s2),
              t.span
            )
          else s2
        (Ranges.built(s3, owner, t), ty)

      /** In a prop of a refinement capability `Self` is the value, so `Self.width` reads its field. */
      case None if t.qualifier == "Self" && summon[Context].lookup("Self").isDefined =>
        val read = Trees.MethodCall(Trees.Ident("Self", t.span), t.selection, t.span)
        val (s1, ty) = typedMethodCall(s, read)
        (s1.record(read, ty).copy(types = s1.types.qualify(t, read)), ty)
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
      val _ = si.types.withContext(stmt, ci)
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
          (si1.record(let, Type.UnitType), Passed.after(si1, let.init, ci, ci1), Type.UnitType)
        case fn: Trees.FnDecl =>
          val (si1, ci1) = Patterns.nestedFn(si, fn)(using ci)
          (si1, ci1, Type.UnitType)
        case e =>
          val expect = if lastStmt.exists(_ eq stmt) then pt else Proto.Wildcard
          val (si1, ty) = typedExpr(si, e, expect)(using ci)
          (si1, Passed.after(si1, e, ci, ci), ty)
    }
    (s1, last)

  /** `let pat = init`: types `init` and binds the pattern's names. */
  private def typedLet(s: TyperState, let: Trees.LetExpr)(using ctx: Context): (TyperState, Context) =
    val (s1, t) = typedExpr(s, let.init, Proto.Wildcard)(using LocalCalls.initialiser(let))
    val (s3, ctx1) = Patterns.bindIrrefutable(s1, let.pattern, t, "let binding")
    val bound = let.pattern match
      case Trees.BinderPat(name, _) => ctx1.lookup(name)
      case _                        => None
    Ranges.components(Ranges.let(s3, let.init, bound), let, ctx1)

  /** A `fn` body against its declared return type, its parameters and type variables in scope. */
  def typedFnBody(s: TyperState, id: SymbolId, fn: Trees.FnLike)(using ctx: Context): TyperState =
    fn.body.fold(s) { body =>
      val params = s.symbols.membersOf(id).filter(d => d.kind == SymKind.ValueParam || d.kind == SymKind.TypeParam)
      val inner = Context(
        params.foldLeft(ctx)((c, d) => c.bind(d.name, d.id)).local,
        ctx.global,
        id,
        facts = ctx.facts,
        passed = ctx.passed,
        elements = ctx.elements,
        paths = ctx.paths,
        filled = ctx.filled,
        met = ctx.met,
        steady = ctx.steady,
        inside = ctx.inside
      )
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
      val s2 = Ranges.returns(s1, id, body)
      val main = d.name == "main" && d.owner == SymbolId.Root
      EffectTables.found(
        s2,
        id,
        row,
        body,
        if main || s.symbols.isPublic(id) then EffectRow.empty else fx
      )(using inBody).checkRow(RowCheck(row, fx, d.name, fn.span, true, main, fn.isConstant, Effects.groups(s, fn)))
    }

  /** Method `fn`'s body against `sig`, whose parameter types come from elsewhere (capability member `member`'s
    * signature): `locals` become `Local` bindings (with `self`) over the scope `ctx`.
    */
  def typedMethodBody(
      s: TyperState,
      fn: Trees.FnLike,
      member: SymbolId,
      locals: List[(String, Type)],
      sig: Type.ArrowType
  )(using ctx: Context): TyperState =
    fn.body.fold(s) { body =>
      val known = s.bodies.symbolOf(fn)
      val (s0, inner) = known.fold(s.enterLocals(ctx, locals, body.span))(id =>
        Ranges.within(s.copy(symbols = s.symbols.refine(id, sig)), id, locals)
      )
      val s1 = MemberFacts.taking(s0, member, fn, inner)
      val (s2, row) = typedResult(s1, body, Some(sig.rhs), s1.unifier.resolve(sig.rhs) == Type.NeverType)(using
        MemberFacts.implementing(s1, member, fn, inner)
      )
      known.foreach(Ranges.builder(s2, _, body))
      val s3 = MemberFacts.implements(s2, member, fn, sig.rhs)(using inner)
      known.fold(s3)(EffectTables.found(s3, _, row, body, sig.fx)(using inner))
        .checkRow(RowCheck(row, sig.fx, fn.name, body.span, unused = false, runtime = false))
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
      case _ if !diverges                                   => s0
      case Type.NeverType                                   => s0
      case v @ Type.TypeVar(id) if !s0.unifier.isNumber(id) => unify(s0, at, Type.NeverType, v)
      case other => s0.error(DiagCode.T002, at, s"expected !, got ${shown(s0, other)}; a `-> !` body must not return")
    (s1, row)

  /** `handle subject: clauses` (`spec/effects.md` §6). Operation clauses bind the operation's
    * parameters; inside them `resume(v)` takes the operation's result type and yields the
    * handler's. Its type is the subject's when there is no `return` clause and the subject is not
    * `!`; otherwise it is the expected type, else a fresh variable the clause bodies solve. Where
    * they leave it unconstrained (no bound, not numeric), it becomes `!` unless a later use
    * solves it (a clause returned a lambda's parameter), since then every way out diverges
    * (`Unifier.diverging`). Its row is the subject's minus the effects the clauses name, plus the
    * clause bodies' rows (Rule E6.6), which `resume` performs in a function of a clause (Rule E6.4.a).
    */
  private def typedHandle(s: TyperState, h: Trees.HandleExpr, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val (s1, subject, raw) = Effects.isolated(s)(typedExpr(_, h.subject, Proto.Wildcard))

    /** ponytail: row variables solved after the subject (by a later callback) bypass this handler. */
    val performed = raw.flatMap((e, span) => Effects.expand(s1, List(e)).map(_ -> span))
    val (s2, result) = (h.returnClause, pt) match
      case (None, _) if subject != Type.NeverType => (s1, subject)
      case (_, Proto.ExpectedType(e))             => (s1, e)
      case (_, Proto.Wildcard)                    => s1.fresh
    val (s3, _, returns) = Effects.isolated(s2)(sj =>
      h.returnClause.fold(sj -> ()) { rc =>
        val (si, ci) = Patterns.bindIrrefutable(sj, rc.param, subject, "a `return` clause")
        typedExpr(si, rc.body, Proto.ExpectedType(result))(using ci)._1 -> ()
      }
    )

    /** The clauses, whose `resume` performs `more`, and the row of the `handle`: typed again where that row has more. */
    @annotation.tailrec
    def clauses(more: Performed): (TyperState, List[Option[Effects.Handled]], Performed) =
      val (typed, handled, own) = Effects.isolated(s3)(
        Traverse[List].mapAccumulate(_, h.operationClauses)(typedClause(_, _, result, performed, more))
      )
      val passed = performed.filterNot((e, _) => handled.flatten.exists(Effects.handles(typed, _, e)))
      val row = (passed ++ own ++ returns).distinct
      val missing = if moves then Effects.known(typed, row).filterNot((e, _) => more.exists(_._1 == e)) else Nil
      if missing.isEmpty then (typed, handled, row) else clauses(more ++ missing)
    lazy val moves = h.operationClauses.exists(c => Effects.resumesElsewhere(c.body)(_ => true))
    val named = h.operationClauses.flatMap(c => ctx.lookup(c.effect))
    val outside = performed.filterNot((e, _) => named.contains(e.sym)) ++ returns
    val (typed, handled, row) = clauses(if moves then Effects.known(s3, outside) else Nil)
    val names = handled.flatten
    val s4 = Effects.unreachableClauses(typed, h.operationClauses.zip(handled))
    val fresh = pt == Proto.Wildcard && result != subject
    val s5 = s4.unifier.resolve(result) match
      case Type.TypeVar(id) if fresh && s4.unifier.boundsOf(id).isEmpty && !s4.unifier.isNumber(id) =>
        TyperState.lenses.diverging.modify(_.incl(id))(s4)
      case _ => s4
    (Effects.coverage(s5.copy(row = row ++ s5.row), names, h.span), result)

  /** An operation clause, its parameters bound to the operation's arguments for each instance of
    * the effect the subject performs; the (effect, instance, operation) it handles. Where the subject
    * performs the effect at several `of` arguments that do not unify, the clause handles the one
    * instance its parameters fit, with the types written on them (Rule E6.1.a): the instance is
    * then part of what it handles; a clause that fits several is `E096`. Otherwise the instance is
    * `None`: the clause handles every instance of the effect, unified with its own, as before.
    */
  private def typedClause(s: TyperState, c: Trees.OperationClause, result: Type, performed: Performed, more: Performed)(
      using ctx: Context
  ): (TyperState, Option[Effects.Handled]) =
    ctx.lookup(c.effect).filter(s.symbols(_).kind == SymKind.Effect) match
      case None         => (s.error(DiagCode.T001, c.span, s"not found: effect ${c.effect}"), None)
      case Some(effect) =>
        Members.static(s, effect, c.op, None) match
          case Some((s0, Type.ArrowType(lhs, opResult, fx))) =>
            val params = Members.params(lhs)
            val instance = Type.TupleType(fx.effects.lastOption.fold(Nil)(_.args))
            val (s1, written) = Rows.written(s0, c)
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
                  inner.copy(resume = Some((opResult, result, more)), receiving = Some((c, failFail)))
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

  private def zonk(s: TyperState, t: Type): List[Type] = s.unifier.zonk(t) match
    case Type.TupleType(items) => items
    case other                 => List(other)

  /** `resume(v)` inside an operation clause; an abortive operation (`-> !`) has nothing to resume. It performs what the
    * `handle` does (Rule E6.4.a), which only matters where the code around it has a row of its own.
    */
  private def typedResume(s: TyperState, value: Option[Tree], span: Span)(using ctx: Context): (TyperState, Type) =
    ctx.resume match
      case None => (s.error(DiagCode.T009, span, "resume outside a handler's operation clause"), Type.NeverType)
      case Some((Type.NeverType, _, _)) =>
        val why = "resume in the clause of an abortive operation (its result is !)"
        (s.error(DiagCode.T019, span, why), Type.NeverType)
      case Some((opResult, result, performed)) =>
        val s1 =
          value.fold(unify(s, span, opResult, Type.UnitType))(v => typedExpr(s, v, Proto.ExpectedType(opResult))._1)
        (if performed.isEmpty then s1 else s1.copy(row = performed ++ s1.row), result)
