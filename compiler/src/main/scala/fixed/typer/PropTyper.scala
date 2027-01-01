package fixed.typer

import cats.Traverse
import fixed.ast.{PropDecls, Trees}
import fixed.core.{SymKind, SymbolId, SymbolTable, Type, TypeF, render}
import fixed.diagnostics.DiagCode
import fixed.source.Span

/** Typing of `prop` declarations and their bodies (`spec/properties.md` §3–§6): the `forall`
  * quantifier, the `implies` connective, and the props of a `cap`, a `data`, a `satisfies` block
  * and a `fn -> cap` body. A body is `bool`, has quantity 0 and never runs: its integer
  * operations perform nothing, and each must be shown free of `Overflow` and `DivideByZero` by its range goals, under
  * the conditions it is evaluated in, or it is `E103`; of a callee's effects only the arithmetic ones may reach it
  * (Rule P4.2, `E100`).
  */
object PropTyper:

  /** The effects a prop body may perform: an integer operation's own (Rule P4.2). */
  private val arithmeticEffects = List("Overflow", "DivideByZero")

  /** `forall (x1: T1, ...) suchThat c -> body` (Rules P5.2, P5.4.a): each binder is a local of its
    * written type, and `c` and the body are `bool`, so the whole is. `Self` and `Part` in a binder's
    * type stand for the enclosing prop's (Rule 4.4).
    */
  def typedForall(s: TyperState, f: Trees.ForallExpr)(using ctx: Context): (TyperState, Type) =
    val (s1, written) = binderTypes(s, f.binders)
    typedForallAt(s1, f, written)

  /** [[typedForall]] with the binders' types `written` given, as the short form of an equivalence gives them. */
  private def typedForallAt(s1: TyperState, f: Trees.ForallExpr, written: List[Type])(using
      ctx: Context
  ): (TyperState, Type) =
    val self = ctx.lookup("Self").map(id => s1.symbols(id).info)
    val sub = Members.Subst(Members.Subst.of(Nil, Nil), Set.empty, self, self.flatMap(partOf))
    val (s2, inner) = f.binders.zip(written).foldLeft((s1, ctx)) { case ((si, ci), (binder, declared)) =>
      val (sj, t) = Members.instantiate(si, declared, sub)
      sj.record(binder, t).local(ci, binder.name, t, binder.span)
    }
    val s3 = f.suchThat.fold(s2)(c => Typer.typedExpr(s2, c, Proto.ExpectedType(Typer.bool))(using inner)._1)
    val body = f.suchThat.fold(inner)(inner.knowing)
    (Typer.typedExpr(s3, f.body, Proto.ExpectedType(Typer.bool))(using body)._1, Typer.bool)

  /** `a implies b` (Rule P6.2): both sides are `bool`, and so is the whole; `b` is evaluated only where `a` holds, so
    * `a` is a premise of the range goals of `b`'s operations.
    */
  def typedImplies(s: TyperState, i: Trees.Implies)(using ctx: Context): (TyperState, Type) =
    val (s1, _) = Typer.typedExpr(s, i.antecedent, Proto.ExpectedType(Typer.bool))
    (Typer.typedExpr(s1, i.consequent, Proto.ExpectedType(Typer.bool))(using ctx.knowing(i.antecedent))._1, Typer.bool)

  /** The context of the right operand of `a && b` (`a` holds there) or `a || b` (`a` does not), which is evaluated
    * only then (Rule P6.2): in a prop body, whose operations are proved by their premises, `a` or its negation is one.
    */
  def rightOperand(t: Trees.BinOp)(using ctx: Context): Context =
    if !ctx.erased then ctx
    else if t.op == Trees.BinOperator.And then ctx.knowing(t.lhs)
    else ctx.knowing(Trees.UnaryOp(Trees.UnaryOperator.Not, t.lhs, t.lhs.span))

  /** `E103` at an integer operation `t` of a prop body on `ty` whose `checks` (`Overflow`, `DivideByZero`) are not
    * removed (`spec/properties.md` Rule P4.2): on a bounded integer type, not proved; on any other (a type parameter, a
    * choice point), with no range the prover knows. One diagnostic per operation, naming its effects and the ways out;
    * none where an operand is in error already, or where the laws of `Integral` give the operators their meaning
    * (Rule P4.2.a).
    */
  def unprovedArithmetic(s: TyperState, t: fixed.ast.Tree, ty: Type, checks: Resolution.Arith): TyperState =
    if literalAtParameter(s, t, ty) || Members.isIntegral(s, s.unifier.resolve(ty)) then s
    else
      val Resolution.Arith(overflow, zero) = checks
      val op = symbol(t)
      val effects = List(overflow -> "Overflow", zero -> "DivideByZero").collect { case (true, e) => e }
      val shown = s.symbols.render(ty)
      val why =
        if ranged(s, ty) then "the prover does not show that it cannot" else s"$shown has no range the prover knows"
      val message = s"`${op.stripPrefix("unary ")}` on $shown in a prop may perform ${effects.mkString(" and ")}: $why"
      unproved(s, t.span, message, wayOut(op, ranged(s, ty), overflow))

  /** Whether `t` is a negated literal at a type parameter: a literal with its sign, which is a condition of the prop
    * ([[PropLiterals]]), not a negation.
    */
  private def literalAtParameter(s: TyperState, t: fixed.ast.Tree, ty: Type): Boolean = (t, s.unifier.resolve(ty)) match
    case (Trees.UnaryOp(Trees.UnaryOperator.Neg, _: Trees.IntLit, _), Type.TypeRef(id, _)) =>
      s.symbols(id).kind == SymKind.TypeParam
    case _ => false

  /** `E103` at `span` with `message` and the hint `ways`, if any; none where an operand is in error already. */
  private def unproved(s: TyperState, span: Span, message: String, ways: String): TyperState =
    if s.diags.exists(d => d.isError && span.encloses(d.span)) then s
    else s.error(DiagCode.E103, span, message, Option.when(ways.nonEmpty)(ways))

  /** Whether `ty` is a bounded integer type, whose range the prover knows. */
  private def ranged(s: TyperState, ty: Type): Boolean = s.unifier.resolve(ty) match
    case Type.PrimType(n) => fixed.prover.VarType.integer(n).isDefined
    case _                => false

  /** The spelling of operator `t`, `unary -` for a negation. */
  private def symbol(t: fixed.ast.Tree): String = t match
    case Trees.BinOp(o, _, _, _) => o.symbol
    case _                       => "unary -"

  /** `Numeric`'s member without `Overflow` named after each operator (Rule E3.6.i). */
  private val members = Map("+" -> "Add", "-" -> "Sub", "*" -> "Mul", "/" -> "Div", "%" -> "Rem", "unary -" -> "Negate")

  /** The ways out of `E103` for `op`: a bound on a bounded integer type, and a member without `Overflow`. */
  private def wayOut(op: String, ranged: Boolean, overflow: Boolean): String =
    val bound = Option.when(ranged)(
      if overflow then "state the operands' bounds with `implies` (`x < 255 implies x + 1 > x`)"
      else "state that the divisor is not zero with `implies` (`n > 0 implies m % n < n`)"
    )
    val member =
      Option.when(overflow)(s"write the operation as Numeric's `wrapping${members(op)}` or `saturating${members(op)}`")
    (bound.toList ++ member).mkString(", or ")

  /** A `prop` declaration: its body is `bool`, typed with an empty row in an erased context
    * ([[Context.erased]]); a callee's effect other than an arithmetic one is `E100` (Rule P4.2). The declaration has the enclosing
    * refinement cap's type in a `fn -> cap` body, and `()` elsewhere.
    */
  def typedProp(s: TyperState, p: Trees.PropDecl, pt: Proto)(using ctx: Context): (TyperState, Type) =
    val erased = ctx.copy(erased = true)
    def body(si: TyperState) = p.body match
      case e: Trees.Equivalence =>
        val msg = "the short form of an equivalence is written in a satisfaction (`prop m == Other.n`)"
        (si.error(DiagCode.E069, e.span, msg), Typer.bool)
      case l: Trees.LawRef =>
        (
          si.error(DiagCode.T001, l.span, s"`assume prop ${l.name}` without a body assumes a law in a satisfaction"),
          Typer.bool
        )
      case other => Typer.typedExpr(si, other, Proto.ExpectedType(Typer.bool))(using erased)
    val self = ctx.lookup("Self").map(id => s.symbols(id).info)
    val (s1, _, row) = Effects.isolated(s.copy(propSelf = self))(body)
    val s2 = noEffects(s1.copy(propSelf = s.propSelf), p.body, row)
    val t = pt.expected.collect { case c: Type.CapType => c }.getOrElse(Type.UnitType)
    (s2.record(p, t), t)

  /** `E100` for every prop of `items` declared outside a prop's home (Rule P4.3.a): in an ordinary `fn` body, in a
    * nested `fn`, below a statement of a refinement-cap body, or inside another prop; and `T003` for a second prop of
    * one name in one home, since a status, a premise and a line of `props.lock` name a prop. Such a prop never reaches
    * the prover.
    */
  def misplaced(s: TyperState, items: List[fixed.ast.Tree]): TyperState =
    val declared = PropDecls.declared(items)
    val homed = declared.map(_._2).toSet
    val outside = items.flatMap(Trees.subtrees).collect { case p: Trees.PropDecl if !homed(p) => p }
    val again = declared.groupBy(_._1).values.flatMap(_.tail).toList.sortBy(_._2.span.start)
    val s1 = outside.foldLeft(s) { (si, p) =>
      si.error(
        DiagCode.E100,
        p.span,
        "prop outside the top level and a capability, data, satisfies or refinement-cap body",
        Some("express the property as an invariant on a result type (e.g. `is Sorted`, `cap of A`)")
      )
    }
    again.foldLeft(s1)((si, d) => si.error(DiagCode.T003, d._2.span, s"duplicate definition: prop ${d._1}"))

  /** Where props are typed: `Self`, the value parameters, and the capabilities called unqualified. */
  final private case class Ambient(self: Type, values: List[(String, Type)], caps: List[SymbolId], span: Span)

  /** The scope of a declaration's props: `owner`'s, with its type parameters `params`. */
  private def inScope(s: TyperState, owner: SymbolId, params: List[SymbolId]): Context =
    Context(typeLocals(s, params), s.symbols.scope, owner)

  /** The context of a `fn -> cap` body (Rule P3.4): `Self` is the constrained value, and the
    * members of the capabilities it extends are callable unqualified.
    */
  def refinementContext(s: TyperState, ctx: Context, constrained: Option[Type], span: Span): (TyperState, Context) =
    val (s1, self) = constrained.fold(s.fresh)(t => (s, t))
    ambient(s1, ctx, Ambient(self, Nil, capsOf(s1, self), span))

  /** A capability's props: `Self` is the satisfying type, `Part` its first parameter, and the
    * capability's own value parameters and members are in scope (Rule P3.1).
    */
  def capProps(s: TyperState, d: Trees.CapDecl): TyperState =
    capNamed(s, d.name) { cap =>
      val params = s.symbols.typeParamsOf(cap)
      val self =
        if d.valueParams.nonEmpty then
          d.ofParams match
            case List(Trees.PrimitiveType(n, _)) => Type.PrimType(n)
            case List(p)                         =>
              val target = p match
                case Trees.TypeRef(n, _, _)    => Some(n)
                case Trees.NamedAlias(n, _, _) => Some(n)
                case _                         => None
              target.flatMap(n => params.find(s.symbols(_).name == n).map(Type.TypeRef(_, Nil)))
                .getOrElse(capSelf(s.symbols, cap))
            case Nil if d.extendsList.nonEmpty => s.symbols(cap).info
            case _                             => capSelf(s.symbols, cap)
        else capSelf(s.symbols, cap)
      props(
        s,
        PropDecls.declaredIn(d.body),
        Ambient(self, valueParams(s, cap), List(cap), d.span),
        inScope(s, cap, params).copy(self = Some(self))
      )
    }

  /** `Self` in a capability's props: its bound at its own parameters, the type a satisfaction must uphold. */
  private[fixed] def capSelf(symbols: SymbolTable, cap: SymbolId): Type =
    Type.IsBound(List(Type.CapRef(cap, symbols.ownArguments(cap))))

  /** The props `items` declare at the top level (Rule P4.3.b): each owns the type
    * parameters its binders introduce, and no other prop or declaration names it.
    */
  def topLevel(s: TyperState, items: List[fixed.ast.Tree]): TyperState =
    PropDecls.declaredIn(items).foldLeft(s) { (si, p) =>
      val (table, owner) = si.symbols.enter(p.name, SymbolId.Root, SymKind.Local, Type.UnitType, p.span)
      typedProp(si.copy(symbols = table), p, Proto.Wildcard)(using Context(Map.empty, table.scope, owner))._1
    }

  /** A data invariant: `Self` is the data type, and its `of` value parameters are in scope
    * (Rule P3.2).
    */
  def dataProps(s: TyperState, d: Trees.DataDecl): TyperState =
    s.symbols.dataNamed(d.name).fold(s) { data =>
      val params = s.symbols.typeParamsOf(data)
      val self = Members.declaredSelf(s.symbols, data)
      val ambient = Ambient(self, valueParams(s, data), Nil, d.span)
      props(s, PropDecls.declaredIn(d.props), ambient, inScope(s, data, params))
    }

  /** A satisfaction's props: `Self` is the satisfying type and the capability's members are in
    * scope (`spec/type_system.md` §8.3).
    */
  def satisfiesProps(s: TyperState, d: Trees.SatisfiesDecl): TyperState =
    d.capRef match
      case Trees.CapRef(name, _, _) =>
        capNamed(s, name) { cap =>
          val (self, s1, inner) = satisfying(s, cap, d.typeName, Nil, d.span)
          PropDecls.declaredIn(d.mappings).foldLeft(s1)((si, p) => satisfactionProp(si, p, cap, self)(using inner))
        }
      case _ => s

  /** The type `typeName` as it satisfies `cap`, and the scope of props of it, with the parameters `values`. */
  private def satisfying(s: TyperState, cap: SymbolId, typeName: String, values: List[(String, Type)], at: Span) =
    val data = s.symbols.dataNamed(typeName)
    val params = data.fold(Nil)(s.symbols.typeParamsOf)
    val self = data.fold(Type.PrimType(typeName))(id => Type.TypeRef(id, params.map(Type.TypeRef(_, Nil))))
    val (s1, inner) = ambient(s, inScope(s, cap, params), Ambient(self, values, List(cap), at))
    (self, s1, inner)

  /** The prop `p` of the capability `cap`, typed of the type `typeName` that satisfies it ([[MemberLaws]]). */
  private[typer] def upheld(s: TyperState, p: Trees.PropDecl, cap: SymbolId, typeName: String): TyperState =
    val (_, s1, inner) = satisfying(s, cap, typeName, valueParams(s, cap), p.span)
    typedProp(s1, p, Proto.Wildcard)(using inner)._1

  /** A prop of a satisfaction of `cap` by `self`; the short form of an equivalence typed as its written-out form
    * (`spec/type_system.md` Rule 6.2.h), which the type table records for later phases.
    */
  private def satisfactionProp(s: TyperState, p: Trees.PropDecl, cap: SymbolId, self: Type)(using
      ctx: Context
  )
      : TyperState =
    p.body match
      case e: Trees.Equivalence =>
        Merges.expansion(s, e, cap, self).fold(
          identity,
          { (forall, types) =>
            val s1 = s.copy(types = s.types.expand(e, forall))
            val erased = ctx.copy(erased = true)
            val (s2, _, row) = Effects.isolated(s1)(typedForallAt(_, forall, types)(using erased))
            noEffects(s2, forall, row).record(p, Type.UnitType)
          }
        )
      case l: Trees.LawRef => lawOf(s, l, cap, self)
      case _               => clash(typedProp(s, p, Proto.Wildcard)._1, p, cap, self)

  /** `T001` or `E067` unless `l` names one law that a satisfaction of `cap` by `self` discharges ([[law]]). */
  private def lawOf(s: TyperState, l: Trees.LawRef, cap: SymbolId, self: Type): TyperState =
    law(s, l, cap, self).fold(
      (code, msg) => s.error(code, l.span, msg, Some("write `assume prop` with a law's name")),
      _ => s
    )

  /** The laws a satisfaction of `cap` by `self` discharges (`spec/stdlib.md` §4.7, Rule S4.8.a), as capability and law
    * names: those of the prelude's and the imported packages' capabilities that `cap` reaches, `Eq`'s only where `self`
    * declares its `eq`.
    */
  def discharged(s: TyperState, cap: SymbolId, self: Type): List[(String, String)] =
    lawsReached(s, cap).filter((name, _) => name != "Eq" || declaresEq(s, self)).flatMap((name, props) =>
      props.map(name -> _.name)
    )

  /** Whether the data type `self` declares its `eq` (whatever its arguments), or a program's satisfaction writes the
    * `eq` of the primitive type `self`.
    */
  def declaresEq(s: TyperState, self: Type): Boolean = self match
    case Type.TypeRef(id, _) => s.declaredEq.exists { case Type.TypeRef(d, _) => d == id; case _ => false }
    case p: Type.PrimType    => s.declaredEq(p)
    case _                   => false

  /** The one law of [[discharged]] or of the program's own capabilities that `cap` reaches that `l` names, by its name
    * and, where written, its capability's; else the code and the message: none (`T001`), or two capabilities that name it alike (`E067`).
    */
  def law(s: TyperState, l: Trees.LawRef, cap: SymbolId, self: Type): Either[(DiagCode, String), (String, String)] =
    val own =
      for
        (c, d) <- s.ownLaws if s.members.closure(cap).contains(c.toInt)
        p <- PropDecls.declaredIn(d.body) if !p.assumed
      yield d.name -> p.name
    val all = discharged(s, cap, self) ++ own
    all.filter((c, n) => n == l.name && l.cap.forall(_ == c)) match
      case List(one) => Right(one)
      case Nil       =>
        val laws = all.map((c, n) => s"$c.$n").mkString(", ")
        val where = if laws.isEmpty then "the satisfaction discharges no law" else s"it discharges $laws"
        Left((DiagCode.T001, s"`assume prop ${l.cap.fold("")(_ + ".")}${l.name}`: no such law; $where"))
      case many =>
        val named = many.map((c, n) => s"`assume prop $c.$n`").mkString(" or ")
        Left((DiagCode.E067, s"`assume prop ${l.name}` names a law of several capabilities: write $named"))

  /** Where the satisfaction `d` of `cap` by `self` writes `assume prop` for the law `named`, as capability and law. */
  def assumption(s: TyperState, d: Trees.SatisfiesDecl, cap: SymbolId, self: Type, named: (String, String))
      : Option[Span] =
    PropDecls.declaredIn(d.mappings).collectFirst {
      case p @ Trees.PropDecl(_, l: Trees.LawRef, _, _) if law(s, l, cap, self).contains(named) => p.span
    }

  /** The prelude's capabilities with laws, and those of the packages imported, that `cap` reaches, each with them. */
  private def lawsReached(s: TyperState, cap: SymbolId): List[(String, List[Trees.PropDecl])] =
    val reached = s.members.closure(cap)
    TyperPhase.preludeLaws.filter(d => s.symbols.prelude.get(d.name).exists(c => reached.contains(c.toInt)))
      .map(d => d.name -> PropDecls.declaredIn(d.body)) ++
      s.imported.filter(l => reached.contains(l.cap.toInt)).map(l => l.decl.name -> l.props)

  /** `T003` for a prop of a satisfaction of `cap` by `self` with the qualified name of a law the type discharges
    * (`Rev satisfies PartialOrd` with `prop transitive` is `Rev.PartialOrd.transitive`, `spec/stdlib.md` Rule S4.8.a),
    * which names one prop.
    */
  private def clash(s: TyperState, p: Trees.PropDecl, cap: SymbolId, self: Type): TyperState =
    if !discharged(s, cap, self).contains((s.symbols(cap).name, p.name)) then s
    else
      s.error(
        DiagCode.T003,
        p.span,
        s"prop ${p.name} takes the name of a law of ${s.symbols(cap).name}",
        Some("rename the prop")
      )

  /** `E100` for each effect of a prop body's `row` but an integer operation's own, and `E103` for each call of `body`
    * whose row keeps one of those (Rule P4.2): nothing in a prop may abort.
    */
  private def noEffects(s: TyperState, body: fixed.ast.Tree, row: List[(fixed.core.EffectBound, Span)]): TyperState =
    val (arithmetic, other) =
      Effects.performed(s, row).filterNot((e, _) => s.symbols.silent(e.sym))
        .partition((e, _) => arithmeticEffects.contains(s.symbols.preludeName(e.sym)))
    val s1 = other.foldLeft(s) { case (si, (effect, span)) =>
      si.error(DiagCode.E100, span, s"effect ${Effects.show(si, effect)} performed in prop body")
    }
    val calls = Trees.subtrees(body).collect { case c @ (_: Trees.Apply | _: Trees.MemberCall) => c.span -> c }.toMap
    arithmetic.groupMap(_._2)(e => s.symbols.preludeName(e._1.sym)).toList.sortBy(_._1.start).foldLeft(s1) {
      case (si, (span, fx)) => unprovedCall(si, span, calls.get(span), arithmeticEffects.filter(fx.contains))
    }

  /** `E103` at the call `t` at `span` of a prop body whose row keeps the arithmetic `effects` (Rule P4.2), with the
    * ways out of the operator a member of `Numeric` stands for.
    */
  private def unprovedCall(s: TyperState, span: Span, t: Option[fixed.ast.Tree], effects: List[String]): TyperState =
    val (subject, ways) = t match
      case Some(Trees.Apply(Trees.Ident(f, _), _, _)) => (s"the call of `$f`", calleeBounds)
      case Some(m: Trees.MethodCall)                  =>
        val operator = s.types.resolution(m).collect { case Resolution.CapMember(_, id) => id }
          .flatMap(Ranges.operator(s, _, m)).map(symbol)
        val receiver = s.typeOf(m.receiver).exists(ranged(s, _))
        (s"the call of `${m.method}`", operator.fold(calleeBounds)(wayOut(_, receiver, effects.contains("Overflow"))))
      case Some(m: Trees.MemberCall) => (s"the call of `${m.method}`", calleeBounds)
      case _                         => ("this expression", calleeBounds)
    val message = s"$subject in a prop may perform ${effects.mkString(" and ")}: " +
      "the prover does not show that it cannot, and nothing in a prop may abort"
    unproved(s, span, message, ways)

  /** The way out of `E103` at a call of a function. */
  private val calleeBounds = "state with `implies` the bounds under which the callee performs nothing"

  /** `f` on the capability `name`, or the state unchanged when the scope has no such capability. */
  private def capNamed(s: TyperState, name: String)(f: SymbolId => TyperState): TyperState =
    s.symbols.scope.get(name).flatMap(s.symbols.capability).fold(s)(f)

  /** Type the props `ps` in the ambient `a`, over the scope `ctx`. */
  private def props(s: TyperState, ps: List[Trees.PropDecl], a: Ambient, ctx: Context): TyperState =
    val (s1, inner) = ambient(s, ctx, a)
    ps.foldLeft(s1)((si, p) => typedProp(si, p, Proto.Wildcard)(using inner)._1)

  /** `ctx` with `Self`, `self`, the declaration's value parameters and the members of `caps` bound,
    * each a local of its value type: a prop calls `size`, not `self.size`.
    */
  private def ambient(s: TyperState, ctx: Context, a: Ambient): (TyperState, Context) =
    val (s1, members) = a.caps.flatMap(methodNames(s, _)).distinct.foldLeft((s, List.empty[(String, Type)])) {
      case ((si, acc), name) =>
        Members.candidates(si, a.self, name).headOption match
          case Some(candidate) =>
            val (sj, t) = candidate()
            (sj, (name -> valueType(sj, t)) :: acc)
          case None => (si, acc)
    }
    val locals = members.reverse ++ a.values ++ List("Self" -> a.self, "self" -> a.self)
    s1.enterLocals(ctx, locals, a.span)

  /** A member's value: a zero-parameter member's result, else its signature. */
  private def valueType(s: TyperState, t: Type): Type = s.unifier.resolve(t) match
    case Type.ArrowType(Type.TupleType(Nil), ret, _) => ret
    case other                                       => other

  /** The method names of `cap` and everything it `extends`, as `cap` names them (Rule 6.2.f). */
  private def methodNames(s: TyperState, cap: SymbolId): List[String] =
    s.members.names(cap, Some(SymKind.Method)).toList.sorted

  /** The capabilities `self` is bounded by, directly or through its type's. */
  private[typer] def capsOf(s: TyperState, self: Type): List[SymbolId] =
    val bounds = s.unifier.resolve(self) match
      case Type.IsBound(bs)                                               => Members.expandAliases(s.symbols, bs)
      case Type.CapRef(c, _, _)                                           => List(Type.CapRef(c, Nil))
      case Type.TypeRef(id, _) if s.symbols(id).kind == SymKind.TypeParam => Members.boundsOf(s, id)
      case other                                                          => s.symbols.satisfactionsOf(other)
    bounds.collect { case Type.CapRef(c, _, _) => c }

  /** What `Part` stands for at `self`: a capability's first parameter, or a type's element. */
  private def partOf(self: Type): Option[Type] = self match
    case Type.TypeRef(_, args)                       => Satisfaction.typeArgs(args).lastOption
    case Type.CapRef(_, args, _)                     => args.headOption
    case Type.IsBound(List(Type.CapRef(_, args, _))) => args.headOption
    case _                                           => None

  /** The `of` value parameters of a `cap` or `data` declaration (`lo`, `hi`). */
  private def valueParams(s: TyperState, owner: SymbolId): List[(String, Type)] =
    s.symbols.membersOf(owner).filter(_.kind == SymKind.ValueParam).map(d => d.name -> d.info).toList

  /** `owner`'s type parameters, in scope for the types a prop binder writes. */
  private def typeLocals(s: TyperState, params: List[SymbolId]): Map[String, SymbolId] =
    params.map(p => s.symbols(p).name -> p).toMap

  /** The binders' written types, in which a name written twice is one type variable, as in a signature. */
  private def binderTypes(s: TyperState, binders: List[Trees.FnParam])(using ctx: Context): (TyperState, List[Type]) =
    val (table, types, diags) = Namer.translateAll(s.symbols, ctx.frames, ctx.owner, binders.map(_.typeAnn))
    Traverse[List].mapAccumulate(s.copy(symbols = table).report(diags), binders.zip(types)) { case (si, (b, t)) =>
      if t.any { case TypeF.ArrowTypeF(_, _, row) => row.effects.nonEmpty } then
        val message = s"the function `${b.name}` that `forall` binds has effects, and nothing in a prop may perform one"
        val hint = "write its type without a `with` clause"
        si.error(DiagCode.E100, b.span, message, Some(hint)) -> Rows.rowless(t)
      else Rows.inferred(si, t)
    }
