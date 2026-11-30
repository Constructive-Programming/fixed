package fixed.typer

import fixed.ast.Trees
import fixed.core.{Names, SymKind, SymbolId, Type, render}
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** Two members that are one through a bound, and the equivalences that allow it (`spec/type_system.md` Rules 6.2.c,
  * 6.2.g and 6.2.h; owner's decision of 2026-11-26, "The sum of capabilities", items 3 to 6).
  *
  * A bound's merge item (`{Buffer size == Sized.size}`) makes a use that both members answer to compile; a type passed
  * to the bound must state that the two bodies it gives the members are equivalent ([[Need]]): a satisfaction's prop
  * of the exact shape, in its short form or written out, or a body that delegates to the other member
  * ([[Equivalence]]). A delegation is read here; a prop counts once the static prover finds it `proved` or `assumed`
  * ([[unproved]], after the prover), so no round of typing accepts a merge on a status it does not know.
  */
object Merges:

  /** One body of a member on a type: the member's identity and the capability that labels the body (the qualifier
    * of the call that names it, or the capability of the satisfaction or the default that gives it).
    */
  final case class Side(cap: SymbolId, member: SymbolId)

  /** The bodies `a` and `b` of the type `self` (as [[satisfier]] keys it) are equivalent: by the prop declared at
    * `prop`, or by a delegation (`None`).
    */
  final case class Equivalence(self: Type, a: Side, b: Side, prop: Option[Span])

  /** A use that needs `sides` to be one on `self`: the members of a merge item, compared by identity (`merge`), or the
    * bodies a type gets for one member (Rule 6.2.c), compared by side; reported at `span`, `what` naming the use.
    */
  final case class Need(self: Type, sides: List[Side], merge: Boolean, span: Span, what: String)

  /** Merge items, each as its span and the identities of its two members. */
  type Items = List[(Span, SymbolId, SymbolId)]

  /** What a type's satisfactions are keyed by: its data type at no arguments, or a primitive type. */
  def satisfier(s: TyperState, t: Type): Option[Type] = s.unifier.zonk(t) match
    case r: Type.TypeRef if isData(s, r.sym) => Some(Type.TypeRef(r.sym, Nil))
    case p: Type.PrimType                    => Some(p)
    case _                                   => None

  /** The type a `satisfies` declaration names, as [[satisfier]] keys it: a data type, else a primitive type. */
  def named(symbols: fixed.core.SymbolTable, typeName: String): Type =
    symbols.dataNamed(typeName).fold(Type.PrimType(typeName))(Type.TypeRef(_, Nil))

  /** The capability a `satisfies` declaration names, where it is one. */
  def capOf(s: TyperState, d: Trees.SatisfiesDecl): Option[SymbolId] = d.capRef match
    case r: Trees.CapRef => capNamed(s, r.name)
    case _               => None

  /** The member a qualified call resolved to. */
  private def called(s: TyperState, call: Trees.StaticCall): Option[SymbolId] =
    s.types.qualified(call).flatMap(s.types.resolution).collect { case Resolution.CapMember(_, m) => m }

  /** The identity of the member a body named `name` in a satisfaction of `cap` defines. */
  private def defines(s: TyperState, cap: SymbolId, name: String): Option[SymbolId] =
    s.members.definedBy(cap, SymKind.Method, name).headOption.map(e => s.members.identity(e.member.id))

  /** Whether `edges` join every one of `wanted`. */
  private def connected[A](wanted: Set[A], edges: List[(A, A)]): Boolean =
    @annotation.tailrec
    def grow(reached: Set[A]): Set[A] =
      val next = reached ++ edges.collect { case (a, b) if reached(a) || reached(b) => Set(a, b) }.flatten
      if next == reached then reached else grow(next)
    wanted.nonEmpty && grow(Set(wanted.head)) == wanted

  /** The stand-in for the capability `Substitutive` (owner's decision of 2026-11-27, "Equality", item 4), which the
    * next round builds and whose test replaces this body: whether equal values of `t` cannot be told apart, so that a
    * merge may pick either body. `None` where they cannot; else why they can. Structural: the integer types, `bool`,
    * `char`, `String` and `()`; a tuple of structural types; a data type whose `Eq` is derived and whose every field
    * type, at the type's arguments, is structural, and so is every argument. A float, a type parameter, a bound and a
    * type whose `Eq` a satisfaction declares with a body are not.
    */
  def structural(s: TyperState, t: Type): Option[String] = notStructural(s, s.unifier.zonk(t), Set.empty)

  private val plain = Set("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "bool", "char", "String")

  private def notStructural(s: TyperState, t: Type, seen: Set[SymbolId]): Option[String] = t match
    case Type.PrimType(n) if plain(n)                => None
    case Type.UnitType                               => None
    case Type.TupleType(ts)                          => ts.flatMap(notStructural(s, _, seen)).headOption
    case Type.TypeRef(id, _) if seen(id)             => None
    case r @ Type.TypeRef(id, args) if isData(s, id) => dataNotStructural(s, r, seen + id)
    case Type.PrimType(n)                            => Some(s"$n has no structural equality")
    case other                                       => Some(s"${s.symbols.render(other)} is not a concrete type")

  private def isData(s: TyperState, id: SymbolId) = s.symbols(id).kind == SymKind.Data

  private def dataNotStructural(s: TyperState, t: Type.TypeRef, seen: Set[SymbolId]): Option[String] =
    val name = s.symbols(t.sym).name
    val eq = s.symbols.prelude.get("Eq")
    if s.declaredEq(Type.TypeRef(t.sym, Nil)) then Some(s"$name declares its Eq")
    else if eq.forall(Satisfaction.holds(s, t, _, Nil).isEmpty) then Some(s"${s.symbols.render(t)} has no Eq")
    else
      val fields = s.symbols.variantsOf(t.sym).toList.flatMap(v => Members.fieldTypes(s, t.sym, t.args, v.id)._2)
      (t.args ++ fields).flatMap(notStructural(s, _, seen)).headOption

  /** Each merge item of the sum `bounds` as written (Rule 6.2.g): `E069` where its two members cannot be one (the
    * other is not in the bound, they are one member already, their signatures differ at the bound's arguments, or the
    * result type is not structural, [[structural]]); `W061` where no use takes it.
    */
  def validate(s: TyperState, bounds: List[Type]): TyperState =
    val sum = capRefs(s, bounds)
    val reached = sum.flatMap(r => s.members.closure(r.sym)).toSet
    sum.flatMap(r => r.names.merges.map(r -> _)).foldLeft(s) { case (si, (r, item)) =>
      val o = item.merge.get
      if !reached(o.cap.toInt) then
        si.error(
          DiagCode.E069,
          item.span,
          s"${o.written} is not a member of this bound: ${si.symbols(o.cap).name} is not in it"
        )
      else if si.members.lookup(o.cap, SymKind.Method, o.member).isEmpty then
        si.error(DiagCode.T001, item.span, s"`${o.member}` is not a member of ${si.symbols(o.cap).name}")
      else pair(si, r.sym, item).fold(si)(p => mergeable(si, Type.IsBound(sum), item, p))
    }

  /** `E069` where members `a` and `b`, named by `item` on the bound `recv`, cannot be one. */
  private def mergeable(s: TyperState, recv: Type, item: Names.Item, members: (SymbolId, SymbolId)): TyperState =
    val (a, b) = members
    val (sa, sb) = (signature(s, recv, a), signature(s, recv, b))
    val why =
      if a == b then Some(s"${member(s, a)} is one member already")
      else if sa != sb then
        Some(s"${member(s, a)} and ${member(s, b)} differ in their signatures here: ${show(s, sa)} and ${show(s, sb)}")
      else
        sa.collect { case Type.ArrowType(_, ret, _) => ret }.flatMap(structural(s, _)).map { reason =>
          s"picking either body of ${member(s, a)} and ${member(s, b)} is observable: $reason"
        }
    why.fold(s)(w => s.error(DiagCode.E069, item.span, s"merge item `${written(item)}` cannot hold: $w"))

  private def written(item: Names.Item): String = s"${item.member.getOrElse("")} == ${item.merge.fold("")(_.written)}"

  /** The signature of the member of identity `id` on a receiver of type `recv`, its own type variables numbered. */
  private def signature(s: TyperState, recv: Type, id: SymbolId): Option[Type] =
    val cap = s.symbols(id).owner
    Members.qualified(s, recv, cap, s.symbols(id).name).find(_.identity match
      case (i, _) => i == id
      case _      => false).map { c =>
      val (s1, t) = c()
      canonical(s1.unifier.zonk(t))
    }

  /** `t` with its type variables numbered in order of first occurrence. */
  private def canonical(t: Type): Type =
    val order = scala.collection.mutable.LinkedHashMap.empty[Int, Type]
    def go(u: Type): Type = u match
      case Type.TypeVar(id) => order.getOrElseUpdate(id, Type.TypeVar(-1 - order.size))
      case other            => other.mapChildren(go)
    go(t)

  private def show(s: TyperState, t: Option[Type]): String = t.fold("?")(s.symbols.render)

  /** The written-out form of the short form `e` of an equivalence in a satisfaction of `cap` by `self` (Rule 6.2.h):
    * `prop size == Sized.size` is `forall (self: Ring) -> Buffer.size(self) == Sized.size(self)`, with a binder for
    * each parameter of the members; with the binders' types. `Left` with the state that reports why there is none.
    */
  def expansion(s: TyperState, e: Trees.Equivalence, cap: SymbolId, self: Type)
      : Either[TyperState, (Trees.ForallExpr, List[Type])] =
    val capName = s.symbols(cap).name
    for
      other <- capNamed(s, e.cap)
        .toRight(s.error(DiagCode.T001, e.span, s"not found: capability ${e.cap}"))
      a <- signatureOf(s, self, cap -> e.member, e.span)
      b <- signatureOf(s, self, other -> e.other, e.span)
      params <- Either.cond(
        canonical(Type.TupleType(a._1)) == canonical(Type.TupleType(b._1)),
        a._1,
        s.error(DiagCode.E069, e.span, s"$capName.${e.member} and ${e.cap}.${e.other} take different parameters here")
      )
      _ <- Either.cond(
        !a._2 && !b._2,
        (),
        s.error(DiagCode.E069, e.span, s"prop ${e.member}==${e.cap}.${e.other} $byDelegation")
      )
    yield
      val names = "self" :: params.indices.map(i => s"p${i + 1}").toList
      val binders = names.map(n => Trees.FnParam(Trees.Binding(n, Trees.UnitType(e.span), None), e.span))
      def call(q: String, m: String) =
        Trees.StaticCall(q, Trees.Selection(m, Some(names.map(Trees.Ident(_, e.span)))), e.span)
      val body = Trees.BinOp(Trees.BinOperator.Eq, call(capName, e.member), call(e.cap, e.other), e.span)
      (Trees.ForallExpr(binders, None, body, e.span), self :: params)

  private val byDelegation =
    "cannot state an equivalence: a member whose row is not empty is merged only by a body that delegates to the other"

  /** The parameter types of member `name` of `cap`'s chain on `self`, and whether its row is not empty; `T001` or
    * `T010` where it has none.
    */
  private def signatureOf(s: TyperState, self: Type, member: (SymbolId, String), span: Span)
      : Either[TyperState, (List[Type], Boolean)] =
    val (cap, name) = member
    Members.qualified(s, self, cap, name).headOption match
      case Some(c) =>
        c()._2 match
          case Type.ArrowType(lhs, _, fx) => Right((Members.params(lhs), fx.effects.nonEmpty))
          case _                          => Right((Nil, false))
      case None if Satisfaction.holds(s, self, cap, Nil).isEmpty =>
        Left(s.error(DiagCode.T010, span, s"${s.symbols.render(self)} does not satisfy ${s.symbols(cap).name}"))
      case None => Left(s.error(DiagCode.T001, span, s"`$name` is not a member of ${s.symbols(cap).name}"))

  /** The equivalences satisfaction `d` states (Rule 6.2.h): each prop of the exact shape, in its short form or written
    * out ([[shape]]), whose members have empty rows and a structural result (`E069` otherwise), and each body that
    * delegates to another member ([[delegation]]).
    */
  def stated(s: TyperState, d: Trees.SatisfiesDecl): TyperState =
    capOf(s, d).fold(s) { cap =>
      val self = named(s.symbols, d.typeName)
      val props = d.mappings.collect { case p: Trees.PropDecl => p }.foldLeft(s)((si, p) => fromProp(si, self, p))
      d.mappings.collect { case f: Trees.InstanceMethod => f }.foldLeft(props)((si, f) => delegation(si, cap, self, f))
    }

  /** The equivalence prop `p` states, if it has the exact shape. */
  private def fromProp(s: TyperState, self: Type, p: Trees.PropDecl): TyperState =
    shape(s, s.types.expanded(p.body).getOrElse(p.body)).fold(s) { (a, b, binders, calls) =>
      if !exact(s, self, binders, calls.head) then s
      else
        val why = calls.flatMap(c => s.typeOf(c)).flatMap(structural(s, _)).headOption.map(r => s"the result: $r")
        val row = Option.when(calls.exists(c => rowOf(s, c).nonEmpty))(byDelegation)
        why.map(w => s"cannot state an equivalence: $w").orElse(row).fold(
          s.copy(equivalences = Equivalence(self, a, b, Some(p.span)) :: s.equivalences)
        )(w => s.error(DiagCode.E069, p.span, s"prop ${p.name} $w"))
    }

  /** Whether the binders' types are the satisfaction's `Self` and the parameter types of the member `call` names,
    * none narrower: a prop over fewer values states no equivalence.
    */
  private def exact(s: TyperState, self: Type, binders: List[Type], call: Trees.StaticCall): Boolean =
    val params = capNamed(s, call.qualifier).toList.flatMap(Members.qualified(s, self, _, call.method).headOption)
      .map(_()._2).collect { case Type.ArrowType(lhs, _, _) => Members.params(lhs) }
    params.exists(ps =>
      canonical(Type.TupleType(binders.map(s.unifier.zonk))) == canonical(Type.TupleType(expectedSelf(s, self) :: ps))
    )

  private def capNamed(s: TyperState, name: String): Option[SymbolId] =
    s.symbols.scope.get(name).filter(s.symbols(_).kind == SymKind.Cap)

  /** The type a satisfaction's `Self` is: its data type at its own parameters, or the primitive type. */
  private def expectedSelf(s: TyperState, self: Type): Type = self match
    case Type.TypeRef(id, _) => Type.TypeRef(id, s.symbols.typeParamsOf(id).map(Type.TypeRef(_, Nil)))
    case other               => other

  /** The effects a member call performs, as its callee's signature declares them. */
  private def rowOf(s: TyperState, call: Trees.StaticCall): List[fixed.core.EffectBound] =
    called(s, call).map(s.symbols(_).info).collect { case Type.ArrowType(_, _, fx) => fx.effects }.getOrElse(Nil)

  /** `forall (r: T, p1: P1, …) -> C.m(r, p1, …) == D.n(r, p1, …)`, either side first, no `suchThat`: the two sides,
    * the first binder's type and the two calls. Each side is the member's identity and the qualifier's capability.
    */
  private def shape(s: TyperState, body: fixed.ast.Tree): Option[(Side, Side, List[Type], List[Trees.StaticCall])] =
    body match
      case Trees.ForallExpr(
            binders @ (_ :: _),
            None,
            Trees.BinOp(Trees.BinOperator.Eq, l: Trees.StaticCall, r: Trees.StaticCall, _),
            _
          ) =>
        val names = binders.map(_.name)
        for
          a <- side(s, l, names)
          b <- side(s, r, names)
          if a != b
          ts <- binders.map(s.types.get).foldRight(Option(List.empty[Type]))((t, acc) => t.zip(acc).map(_ :: _))
        yield (a, b, ts, List(l, r))
      case _ => None

  /** The side a qualified call `C.m(r, p1, …)` names, its arguments the binders `names` in order. */
  private def side(s: TyperState, call: Trees.StaticCall, names: List[String]): Option[Side] =
    val args = call.args.getOrElse(Nil).collect { case Trees.Ident(n, _) => n }
    for
      _ <- Option.when(args == names && call.args.exists(_.size == names.size))(())
      cap <- capNamed(s, call.qualifier)
      m <- called(s, call)
    yield Side(cap, s.members.identity(m))

  /** A body of satisfaction of `cap` by `self` that delegates (`fn size = Sized.size(self)`, its parameters passed in
    * order) to a member of another identity: an equivalence read from the body, with no prop.
    */
  private def delegation(s: TyperState, cap: SymbolId, self: Type, f: Trees.InstanceMethod): TyperState =
    val call = f.body match
      case Some(c: Trees.StaticCall)                       => Some(c)
      case Some(Trees.Block(List(c: Trees.StaticCall), _)) => Some(c)
      case _                                               => None
    call.zip(defines(s, cap, f.name)).flatMap((c, id) =>
      side(s, c, "self" :: f.params.map(_.name)).map(Side(cap, id) -> _)
    )
      .filter((a, b) => a.member != b.member)
      .fold(s)((a, b) => s.copy(equivalences = Equivalence(self, a, b, None) :: s.equivalences))

  /** The body that the call `C.m(r, …)` of an equivalence names on `self`, among the satisfactions `items`: the one
    * body a satisfaction of the type writes for the member, or, where two do (Rule 6.2.c), the one of `C`.
    */
  def bodyOf(s: TyperState, items: List[fixed.ast.Tree], self: Type, call: Trees.StaticCall)
      : Option[Trees.InstanceMethod] =
    val label = s.symbols.scope.get(call.qualifier)
    val id = called(s, call).map(s.members.identity)
    val bodies =
      for
        d <- items.collect {
          case d: Trees.SatisfiesDecl if satisfier(s, named(s.symbols, d.typeName)) == satisfier(s, self) => d
        }
        cap <- capOf(s, d).toList
        f <- d.mappings.collect { case f: Trees.InstanceMethod if f.body.isDefined => f }
        if defines(s, cap, f.name) == id
      yield cap -> f
    bodies match
      case List((_, f)) => Some(f)
      case several      => several.collectFirst { case (c, f) if label.contains(c) => f }

  /** The merge items of the bound `bounds` reaches, each as its span and the identities of its two members. */
  def items(s: TyperState, bounds: List[Type]): Items =
    capRefs(s, bounds).flatMap { r =>
      r.names.merges.flatMap(i => pair(s, r.sym, i).map((i.span, _, _)))
    }

  /** The identities of the members merge item `i` on capability `cap` names; none where either is not a member. */
  private def pair(s: TyperState, cap: SymbolId, i: Names.Item): Option[(SymbolId, SymbolId)] =
    for
      m <- i.member
      o <- i.merge
      a <- s.members.lookup(cap, SymKind.Method, m).headOption
      b <- s.members.lookup(o.cap, SymKind.Method, o.member).headOption
    yield (s.members.identity(a.member.id), s.members.identity(b.member.id))

  /** Whether the merge `items` join every one of the members `ids` into one (step 2 of Rule 6.2.b); the items used. */
  def joined(ids: List[SymbolId], items: Items): Option[List[Span]] =
    val used = items.filter((_, a, b) => ids.contains(a) && ids.contains(b))
    Option.when(ids.distinct.sizeIs == ids.size && connected(ids.toSet, used.map((_, a, b) => (a, b))))(used.map(_._1))

  /** The equivalence `need` asks for, among those `found`: connected over its sides. */
  def met(need: Need, found: List[Equivalence]): Boolean =
    def key(side: Side) = if need.merge then (None, side.member) else (Some(side.cap), side.member)
    val wanted = need.sides.map(key).toSet
    connected(wanted, found.filter(_.self == need.self).map(e => (key(e.a), key(e.b))))

  /** A value of type `value` meets the bound entry `r`, which carries merge items, at `span`: a concrete type must
    * state each equivalence ([[Need]], checked against what its satisfactions state by [[finish]] and, for a prop,
    * by [[unproved]] after the prover); a type parameter or a bound must carry the same merge item (`E108`).
    */
  def discharge(s: TyperState, value: Type, r: Type.CapRef, span: Span): TyperState =
    val merges = items(s, List(r))
    if merges.isEmpty then s
    else
      s.unifier.zonk(value) match
        case Type.NeverType | Type.TypeVar(_) => s
        case v                                =>
          satisfier(s, v).fold(abstractValue(s, v, merges, span)) { self =>
            val needs =
              merges.map((_, a, b) => Need(self, List(Side(r.sym, a), Side(r.sym, b)), true, span, shown(s, v)))
            s.copy(needs = needs ++ s.needs)
          }

  /** [[discharge]] for each capability of `bound` (a bound written as an argument of a type, `Box of Ring`). */
  def dischargeBound(s: TyperState, value: Type, bound: Type, span: Span): TyperState =
    capRefs(s, List(bound)).foldLeft(s)((si, r) => discharge(si, value, r, span))

  /** Whether `bound` carries a merge item. */
  def merging(s: TyperState, bound: Type): Boolean = items(s, List(bound)).nonEmpty

  private def capRefs(s: TyperState, bounds: List[Type]): List[Type.CapRef] =
    val flat = bounds.flatMap {
      case Type.IsBound(bs) => bs
      case other            => List(other)
    }
    Members.expandAliases(s.symbols, flat).collect { case r: Type.CapRef => r }

  /** `E108` for each merge item that an abstract value's own bound does not carry. */
  private def abstractValue(s: TyperState, v: Type, merges: Items, span: Span) =
    val own = Members.mergesOn(s, v)
    def carried(a: SymbolId, b: SymbolId) = own.filter((_, x, y) => Set(x, y) == Set(a, b)).map(_._1)
    val passed = s.copy(mergesUsed = s.mergesUsed ++ merges.flatMap((_, a, b) => carried(a, b)))
    merges.filter((_, a, b) => carried(a, b).isEmpty).foldLeft(passed) { case (si, (_, a, b)) =>
      si.error(
        DiagCode.E108,
        span,
        s"${shown(si, v)} is passed where ${member(si, a)} and ${member(si, b)} are one member, " +
          "and its bound does not merge them",
        Some(s"add the merge item to its bound (`{${si.symbols(si.symbols(a).owner).name} ${si.symbols(a).name} == " +
          s"${member(si, b)}}`)")
      )
    }

  private def shown(s: TyperState, t: Type): String = show(s, Some(s.unifier.zonk(t)))

  /** A member as a diagnostic names it: `Sized.size`. */
  private def member(s: TyperState, id: SymbolId): String =
    s"${s.symbols(s.symbols(id).owner).name}.${s.symbols(id).name}"

  /** After the typer's own finish, whose bound checks record the [[Need]]s: `W061` for each merge item of the
    * program that no use took (step 2 of Rule 6.2.b, or an abstract value passed on, [[discharge]]); and, for each
    * need that no satisfaction of its type states at all, `E108` for a merge item, `E068` for two bodies of one
    * member. A need that a prop states waits for its status ([[unproved]]). Appended to the ordered diagnostics.
    */
  def finish(s: TyperState): TyperState =
    val merges = s.symbols.written.collect { case (Type.IsBound(bs), _) => bs }.flatMap(
      capRefs(s, _).flatMap(_.names.merges)
    )
    val failed = s.diags.filter(_.isError).map(_.span).toSet
    val unused =
      merges.distinctBy(_.span).filterNot(i => s.mergesUsed(i.span) || failed(i.span)).sortBy(_.span.start).map(i =>
        Diagnostic(Severity.Warning, DiagCode.W061, i.span, s"merge item `${written(i)}` is never used")
      )
    val unmet = s.needs.reverse.distinct.filterNot(met(_, s.equivalences)).map(diagnostic(s, _, None))
    s.copy(diags = s.diags ++ unused ++ unmet, errors = s.errors + unmet.size)

  /** Whether the type `self` is a viable candidate at a choice point whose bound carries the merge `items` (Rule
    * 6.2.g): every item met by a delegation or by a prop that is `proved` or `assumed` (`usable`).
    */
  def carries(s: TyperState, self: Type, items: Items, usable: Span => Boolean): Boolean =
    val counted = countedBy(s, usable)
    items.forall((at, a, b) =>
      met(Need(self, List(Side(s.symbols(a).owner, a), Side(s.symbols(b).owner, b)), true, at, ""), counted)
    )

  /** The equivalences that count: delegations and props `usable` says are `proved` or `assumed`. */
  private def countedBy(s: TyperState, usable: Span => Boolean): List[Equivalence] =
    s.equivalences.filter(_.prop.forall(usable))

  /** After the static prover: the needs whose equivalences, by delegation or by a prop that is `proved` or `assumed`
    * (`usable`, by the prop's span), do not join their sides; each with the status of the props that state them.
    */
  def unproved(s: TyperState, usable: Span => Boolean, status: Span => Option[String]): List[Diagnostic] =
    val counted = countedBy(s, usable)
    s.needs.reverse.distinct.filter(n => met(n, s.equivalences) && !met(n, counted)).map { n =>
      val props = s.equivalences.filter(e => e.self == n.self).flatMap(_.prop).flatMap(status).distinct
      diagnostic(s, n, Some(props.mkString(", ")))
    }

  /** The diagnostic of a need not met: what is missing, and the props that state it with their statuses. */
  private def diagnostic(s: TyperState, n: Need, statuses: Option[String]): Diagnostic =
    val names = n.sides.map(side => member(s, side.member)).distinct
    val (a, b) = (n.sides.head, n.sides.last)
    val other = if n.merge then s.symbols(b.member).owner else b.cap
    val form = s"`prop ${s.symbols(a.member).name} == ${s.symbols(other).name}.${s.symbols(b.member).name}` " +
      "(or `assume prop`)"
    val counted = statuses.fold("")(st => s"; only a proved or assumed prop counts, and $st")
    if n.merge then
      Diagnostic(
        Severity.Error,
        DiagCode.E108,
        n.span,
        s"${n.what} is passed where ${names.mkString(" and ")} are one member, without a proof that they are " +
          s"equivalent on it$counted",
        Some(s"state it in a satisfaction of ${n.what}: $form, or let one body delegate to the other")
      )
    else
      Diagnostic(
        Severity.Error,
        DiagCode.E068,
        n.span,
        s"${n.what}; a proof that they are equivalent is required$counted",
        Some(s"state it in one of the satisfactions: $form, or keep one body")
      )
