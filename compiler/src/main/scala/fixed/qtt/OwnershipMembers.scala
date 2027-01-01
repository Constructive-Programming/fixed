package fixed.qtt

import fixed.ast.Tree
import fixed.ast.Trees.{MethodCall, StaticCall}
import fixed.core.{SymKind, SymbolId, Type, render}
import fixed.diagnostics.DiagCode
import fixed.typer.{Members, Resolution}

/** A call of `member` on a value of type parameter `on`, which does not show the body that runs (Rule Q7.6.c, item 1). In
  * a default body of a capability `on` is the capability, for `Self`. `hands`: what of its result may be a part of the
  * value, `None` for a known owner, else a type parameter.
  */
final case class MemberUse(on: SymbolId, member: SymbolId, hands: List[Option[SymbolId]])

/** Calls of members in a walk: whether the body that runs hands on a part of what it only borrows, or, where a type
  * parameter hides the body, what the callers that give the type have to check.
  */
private[qtt] trait WalkMembers extends WalkMoves:

  /** The members that this function calls on values of its type parameters ([[FnSummary.uses]]). */
  protected val uses = collection.mutable.LinkedHashSet.empty[MemberUse]

  /** What of a value that a member of a value of type `of` gives, of type `t`, may be a part of that value: as in
    * [[heldTypes]]. A bound (`is Optional of H`) holds what its arguments do, and a function may have captured `of`.
    */
  protected def handed(t: Type, of: Type): List[Option[SymbolId]] =
    def go(t: Type): List[Option[SymbolId]] = t match
      case _: (Type.ArrowType | Type.Generic)                           => heldTypes(of)
      case _ if types.concrete(t)                                       => List(None)
      case Type.TypeRef(p, Nil) if symbols(p).kind == SymKind.TypeParam => List(Some(p))
      case other                                                        => other.children.flatMap(go)
    go(zonk(t)).distinct

  /** The program's body that `member` runs on a value of type `of`: not the prelude's, whose span names its file. */
  protected def bodyOf(member: SymbolId, of: Option[Type]): Option[SymbolId] =
    for
      s <- unit.typing
      t <- of
      body <- s.bodies.of(s, t, member) if s.symbols(body).span.file.isEmpty
    yield body

  /** A member whose body hands on a part of what it borrows, of a type that stands for an owner at call `m`: whether it
    * is an error.
    */
  protected def handsOn(m: MethodCall, member: SymbolId): Boolean =
    val kept =
      for
        body <- bodyOf(member, typeOf(m.receiver)).toList
        summary <- bodySummary(body).toList
        (p, a) <- summary.params.zip(m.receiver :: m.args.toList.flatten)
        if p.mode == ParamMode.Duplicate && typeOf(a).exists(types.concrete)
      yield (p, a)
    kept.foreach { (p, a) =>
      report(
        DiagCode.E072,
        a.span,
        s"`${m.method}` hands on a part of `${p.name}`, which it only borrows, or drops it with no cleanup, so it cannot take a value that carries an obligation"
      )
    }
    kept.nonEmpty

  /** The type parameter that `t` is, or the capability whose `Self` it is in a default body: the body that a member runs
    * on such a value is not known.
    */
  protected def onUnknown(t: Type): Option[SymbolId] = t match
    case Type.IsBound(Type.CapRef(c, _, _) :: _)                      => Some(c)
    case Type.TypeRef(p, Nil) if symbols(p).kind == SymKind.TypeParam => Some(p)
    case _                                                            => None

  /** `name` calls `member` on a value of type `of`, at `at`: an error where the member hands on a part of it and `of` has
    * an obligation; left to the callers where they give the type.
    */
  protected def used(name: String, of: Type, member: SymbolId, hands: List[Option[SymbolId]], at: Tree): Unit =
    onUnknown(of) match
      case Some(p)                                      => uses += MemberUse(p, member, hands)
      case None if !types.tracked(of)                   => ()
      case None if !keeps(of, member, hands, Set.empty) => ()
      case None if !types.concrete(of)                  => unowed(of)
      case None                                         =>
        report(
          DiagCode.E072,
          at.span,
          s"`$name` calls `${symbols(member).name}` of `${symbols.render(of)}`, which hands on a part of what it only borrows, or drops one with no cleanup, so it cannot take a value that carries an obligation"
        )

  /** A static member called on a type: on `Self` in a default body, a type parameter or a data type. */
  protected def staticUse(s: StaticCall): Unit =
    for
      of <-
        if s.qualifier == "Self" then selfCap.map(c => Type.IsBound(List(Type.CapRef(c, Nil))))
        else scope.get(s.qualifier).map(Type.TypeRef(_, Nil))
      case Resolution.CapMember(_, member) <- unit.resolutionOf(s)
    do used(s.method, of, member, Nil, s)

  /** A value of a capability that no data type satisfies is a structure of its constructor's parameters (`spec/type_system.md`
    * §6.6). It has no cleanup, so it holds no owner.
    */
  protected def bareProduct(s: StaticCall): Unit =
    typeOf(s).foreach {
      case Type.CapRef(cap, args, _) =>
        analysis.represent.fields(cap, args).foreach { (field, of) =>
          unowed(of)
          if types.concrete(of) then
            report(
              DiagCode.E085,
              s.span,
              s"no data type satisfies `${symbols(cap).name}`, so a value of it does not release its `$field`, a `${symbols.render(of)}`, which carries an obligation; declare a data type that satisfies it"
            )
        }
      case _ => ()
    }

  /** What the calls of members in function `s` do at the instantiation `by`, for a call of it at `at`. */
  protected def usesOf(s: FnSummary, by: Map[SymbolId, Type], at: Tree): Unit =
    s.uses.foreach(u => used(s.name, typeAt(u.on, by), u.member, handedAt(u, by), at))

  private def typeAt(p: SymbolId, by: Map[SymbolId, Type]): Type = zonk(by.getOrElse(p, Type.TypeRef(p, Nil)))

  private def handedAt(u: MemberUse, by: Map[SymbolId, Type]): List[Option[SymbolId]] =
    u.hands.flatMap(_.fold(List(None))(p => heldTypes(typeAt(p, by)))).distinct

  /** Whether `member` hands on a part of a value of type `of`. A body of the program shows it, and the members that it
    * calls in turn (`seen` is under way); any other may where its result can hold one.
    */
  private def keeps(
      of: Type,
      member: SymbolId,
      hands: List[Option[SymbolId]],
      seen: Set[(Type, SymbolId)]
  ): Boolean =
    bodyOf(member, Some(of)) match
      case None       => hands.nonEmpty
      case Some(body) =>
        val own = analysis.memberOf.get(body).toList.flatMap(symbols.typeParamsOf).map(Type.TypeRef(_, Nil))
        val args = of match
          case Type.TypeRef(d, as) => symbols.argumentsOf(d, as).toMap
          case _                   => Map.empty
        !seen(of -> member) && bodySummary(body).exists { s =>
          val kept = s.params.filter(_.mode == ParamMode.Duplicate).map(_.name)
          symbols.membersOf(body).exists(p => kept.contains(p.name) && !own.exists(zonk(p.info).contains(_))) ||
          s.projects.exists(symbols(_).kind == SymKind.Cap) || s.uses.exists { u =>
            val by = if symbols(u.on).kind == SymKind.TypeParam then args else args.updated(u.on, of)
            val t = typeAt(u.on, by)
            types.tracked(t) && onUnknown(t).isEmpty && keeps(t, u.member, handedAt(u, by), seen + (of -> member))
          }
        }

  /** The members that an imported function calls, by the bounds of its type parameters `tps`. */
  protected def importedUses(c: ImportedContract, tps: List[SymbolId]): Set[MemberUse] =
    def param(n: String) = tps.find(symbols(_).name == n)
    val all =
      for
        (on, name, hands) <- c.uses
        p <- param(on).toList
        case Type.CapRef(cap, _, _) <- Members.boundsOf(symbols, p)
        s <- unit.typing.toList
        e <- s.members.lookup(cap, SymKind.Method, name)
      yield MemberUse(p, e.member.id, hands.map(param))
    all.toSet
