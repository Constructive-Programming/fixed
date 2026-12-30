package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Argument, Context, Denotation, Met, SymKind, SymbolId, SymbolicTerm, Type, render}
import fixed.typer.Ranges.{after, establish, passed, returning, run, unproved, usedAsValue, valueParams}

/** The refinements that a capability writes on a member's parameters and on its result (`spec/effects.md` Rule E3.6.e):
  * a call establishes the former and may use the latter, a body the reverse. They are those of the capability that
  * first declares the member; one that restates it adds none ([[restated]]).
  */
object MemberFacts:

  /** Call `t` of capability member `member` establishes the refinements of the member's parameters on its arguments, as
    * [[established]] does for a `fn`: `self` in one is the receiver, each of whose `at` that ran before, or in an
    * argument, had its position in range for a refinement that names it ([[RangeGoal]]). In a prop body too, since the built-in
    * `set` tests nothing; but not in the prelude's laws, whose index type is a parameter, and which never run.
    */
  def met(s: TyperState, member: SymbolId, t: Trees.MethodCall)(using ctx: Context): TyperState =
    val (id, params) = declared(s, member)
    params.filter(s.symbols.refinementsOf(_).nonEmpty) match
      case Nil                            => s
      case _ if s.inPrelude && ctx.erased => s
      case p :: _ if t.args.isEmpty       =>
        usedAsValue(s, p, id, t.span)
      case refined =>
        val args = selfArgument(s, id, t.receiver, ctx) ++
          passed(params, t.args.toList.flatten)
        val known = t.args.toList.flatten.foldLeft(after(t.receiver, ctx))((c, a) => after(a, c))
        val asked = args.filter((p, _, _) => refined.contains(p)).flatMap((p, a, _) =>
          val (own, others) = s.symbols.refinementsOf(p).partition(ofSelf(s, _).nonEmpty)
          List((p, a, own, Some(t.receiver)), (p, a, others, None))
        )
        asked.foldLeft(s) { case (si, (p, a, rs, receiver)) =>
          val of = si.typeOf(a).filter { case _: Type.TypeVar => false; case _ => true }
          establish(si, Met(rs, args), of.getOrElse(si.symbols(p).info), a, receiver)(using known)
        }

  /** The member that first declares `member`, with its value parameters. */
  private def declared(s: TyperState, member: SymbolId): (SymbolId, List[SymbolId]) =
    val id = s.members.identity(member)
    (id, valueParams(s, id))

  /** The `self` that a refinement of `member`'s parameters or of its result names, as `receiver`. */
  private def selfArgument(s: TyperState, member: SymbolId, receiver: Tree, ctx: Context): List[Argument] =
    selves(s, member).map((_, receiver, ctx.local))

  private def selves(s: TyperState, member: SymbolId): List[SymbolId] =
    stated(s, member).flatMap(ofSelf(s, _)).distinct

  /** The refinements that `member` writes: on its result, its parameters and those of their function types. */
  private def stated(s: TyperState, member: SymbolId): List[Type.RefinementType] =
    (member :: Callbacks.withInputs(s, valueParams(s, member))).flatMap(s.symbols.refinementsOf)

  /** The context of the arguments `args` of a call of `origin`, on `receiver` where it has one ([[Callbacks.passing]]). */
  def passing(s: TyperState, origin: Resolution, receiver: Option[Tree], args: Option[List[Tree]])(using
      ctx: Context
  ): Context = origin match
    case Resolution.CapMember(_, member) =>
      val (id, params) = declared(s, member)
      val self = receiver.toList.flatMap(selfArgument(s, id, _, ctx))
      Callbacks.passing(s, passed(params, args.toList.flatten) ++ self)
    case _ => ctx

  /** The `self` that `r` names. */
  private def ofSelf(s: TyperState, r: Type.RefinementType): Option[SymbolId] =
    r.valueArgs.collectFirst { case SymbolicTerm.BoundVar(p) if s.symbols(p).kind == SymKind.Local => p }

  /** The member that first declares `member`, its parameters, and the arguments of a call that the body `fn` in the
    * scope `in` stands for.
    */
  private def own(s: TyperState, member: SymbolId, fn: Trees.FnLike, in: Context) =
    val (id, params) = declared(s, member)
    val args = passed(params, fn.params.map(p => Trees.Ident(p.name, p.span)))(using in)
    (id, params, selfArgument(s, id, Trees.Ident("self", fn.span), in) ++ args)

  /** The context of the body `fn` of capability member `member`: its parameters meet the member's refinements, but
    * those that name `self`, which a call may prove from an `at` that a program's own type need not stop ([[met]]).
    */
  def implementing(s: TyperState, member: SymbolId, fn: Trees.FnLike, inner: Context): Context =
    val (_, params, args) = own(s, member, fn, inner)
    inner.copy(met = inner.met ++ params.zip(fn.params).flatMap((p, a) =>
      val rs = s.symbols.refinementsOf(p).filter(r => ofSelf(s, r).isEmpty || OwnSizes.stops(s, inner))
      inner.local.get(a.name).filter(_ => rs.nonEmpty).map(_ -> Met(rs, args))
    ))

  /** `s` where the functions that the body `fn` of `member` takes have the refinements the member states of them
    * ([[Callbacks.implementing]]).
    */
  def taking(s: TyperState, member: SymbolId, fn: Trees.FnLike, inner: Context): TyperState =
    val (id, params) = declared(s, member)
    Callbacks.implementing(s, params, selves(s, id), fn, inner)

  /** What call `t` states of its result: the refinements that the `fn` it names establishes, or that each body of the
    * member it calls does ([[implements]]), as the capability that first declares the member writes them
    * ([[Declarations]]). None in a prop body, where nothing establishes those of the callee's parameters.
    */
  private[typer] def promised(s: TyperState, t: Tree)(using ctx: Context): Option[Met] =
    def stated(id: SymbolId, args: List[Argument]) =
      Option(s.symbols.refinementsOf(id)).filter(_.nonEmpty).map(Met(_, args))
    def ofMember(member: SymbolId, args: Option[List[Tree]], self: SymbolId => List[Argument]) =
      val (id, params) = declared(s, member)
      Option.when(params.sizeCompare(args.toList.flatten) == 0)(self(id) ++ passed(params, args.toList.flatten))
        .flatMap(stated(id, _))
    (t, s.types.resolution(t)) match
      case _ if ctx.erased                                              => None
      case (c: Trees.StaticCall, Some(Resolution.CapMember(_, member))) =>
        ofMember(member, c.args, _ => Nil)
      case (c: Trees.StaticCall, _)                                     => s.types.qualified(c).flatMap(promised(s, _))
      case (m: Trees.MethodCall, Some(Resolution.CapMember(_, member))) =>
        val element = if s.memberOf(m).contains("DenseIndexed" -> "at") then Elements.of(s, m.receiver) else Nil
        if element.nonEmpty then Some(Elements.single(Met(element.flatMap(_.refinements), element.flatMap(_.args))))
        else ofMember(member, m.args, selfArgument(s, _, m.receiver, ctx))
      case _ => run(s, t).flatMap(stated)

  /** `E107` at member `m` where it restates a parent's with a refinement of its own. */
  def restated(s: TyperState, m: Denotation): TyperState =
    val root = s.members.identity(m.id)
    stated(s, m.id).headOption.filter(_ => root != m.id).fold(s)(r =>
      unproved(
        s,
        m.span,
        s"refinement ${s.symbols.render(r)} of ${m.name} is not proved here: ${m.name} restates the member of " +
          s"${s.symbols(s.symbols(root).owner).name}, whose callers and bodies do not establish it",
        Some("write the refinement on the member it restates, or give this one another name")
      )
    )

  /** The body `fn` of capability member `member` returns only values that have the refinements of its result, or is
    * `E107`, in the scope `ctx` of its parameters.
    */
  def implements(s: TyperState, member: SymbolId, fn: Trees.FnLike, ret: Type)(using ctx: Context): TyperState =
    val (id, _, args) = own(s, member, fn, ctx)
    fn.body.fold(s)(returning(s, Met(s.symbols.refinementsOf(id), args), ret, _))
