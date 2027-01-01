package fixed.typer

import scala.collection.immutable.BitSet

import fixed.ast.Trees
import fixed.core.*

/** A member reached from a root capability: its declaring `cap`, the arguments `cap` had in the
  * `extends` clause that reached it, in terms of the root's type parameters (`None` at the root:
  * use-site arguments), and the member.
  */
final case class MemberEntry(cap: SymbolId, written: Option[List[Type]], member: Denotation)

/** Each capability's methods and statics flattened over `extends` and aliases, own member first,
  * then supers depth first; memoized (stdlib capabilities across runs). A member is its declaring
  * capability and name, or the parent's member it restates ([[identity]], Rule 6.2).
  */
final class MemberTables private (symbols: SymbolTable):
  /** The obligations of the types of the unit, whose declarations come before its bodies. */
  private[fixed] lazy val owed: Obligations = Obligations(symbols)

  private val built = scala.collection.mutable.HashMap.empty[Int, Map[SymKind, Map[String, List[MemberEntry]]]]

  def lookup(cap: SymbolId, kind: SymKind, name: String): List[MemberEntry] =
    tableOf(cap).get(kind).flatMap(_.get(name)).getOrElse(Nil)

  /** The names of the members of `cap`'s chain as `cap` names them, of `kind` or of both kinds. */
  def names(cap: SymbolId, kind: Option[SymKind] = None): Set[String] =
    tableOf(cap).collect { case (k, byName) if kind.forall(_ == k) => byName.keySet }.flatten.toSet

  private def tableOf(cap: SymbolId): Map[SymKind, Map[String, List[MemberEntry]]] =

    /** A dependency's capability has the prelude for its owner too, and its number is another program's symbol. */
    val shared = symbols(cap).owner == SymbolId.Prelude && !symbols.packageOf.contains(cap.toInt)
    val cache = if shared then MemberTables.stdlib else built
    cache.getOrElseUpdate(cap.toInt, MemberTables.table(symbols, cap))

  private val closures = scala.collection.mutable.HashMap.empty[Int, BitSet]

  /** `closure(cap)`: `cap` and every capability its `extends` chain reaches (spec §6.2). */
  def closure(cap: SymbolId): BitSet =
    closures.getOrElseUpdate(
      cap.toInt,
      BitSet.fromSpecific(MemberTables.reached(symbols, cap, None, BitSet.empty).map(_._1.toInt))
    )

  private val identities = scala.collection.mutable.HashMap.empty[Int, SymbolId]

  /** The member `member` is: the parent's member it restates, through every level, or itself. */
  def identity(member: SymbolId): SymbolId =
    identities.getOrElseUpdate(member.toInt, MemberTables.restated(symbols, symbols(member)).fold(member)(_.id))

  /** The members a body named `name` in a satisfaction of `cap` may define: `cap`'s own, else those
    * of that name its chain reaches, one per identity (several: `E067`).
    */
  def definedBy(cap: SymbolId, kind: SymKind, name: String): List[MemberEntry] =
    val all = lookup(cap, kind, name).distinctBy(e => identity(e.member.id))
    all.filter(_.cap == cap) match
      case Nil => all
      case own => own

object MemberTables:
  def apply(symbols: SymbolTable): MemberTables = new MemberTables(symbols)

  /** The prelude's members of `==` and the order (`Eq.eq`, `StrictPartialOrd.lt`, `PartialOrd.le`, `Ord.compare`). */
  private def ordered(symbols: SymbolTable): List[Denotation] = ladder.flatMap(symbols.preludeMember)

  /** The capabilities of `==` and the order, each with its member. */
  val ladder: List[(String, String)] =
    List("Eq" -> "eq", "StrictPartialOrd" -> "lt", "PartialOrd" -> "le", "Ord" -> "compare")

  /** Each member of [[ordered]] that the satisfaction `d` of `cap` gives a body, by identity (Rule 6.2.a), with the
    * default of a program's capability it is read from where `d` writes none: each such default, where its chain
    * gives the member more than one.
    */
  def orderedBodies(symbols: SymbolTable, members: MemberTables, cap: SymbolId, d: Trees.SatisfiesDecl) =
    val targets = ordered(symbols).map(_.id).toSet
    givenBodies(symbols, members)(cap, d).filter((m, _) => targets(m.id))

  /** Each member, instance or static, that the satisfaction `d` of `cap` gives a body, by identity (Rule 6.2.a), with
    * the default of a program's capability it is read from where `d` writes none: each such default, where its chain
    * gives the member more than one.
    */
  def givenBodies(symbols: SymbolTable, members: MemberTables)(cap: SymbolId, d: Trees.SatisfiesDecl)
      : List[(Denotation, Option[Denotation])] =
    val own = d.mappings.collect {
      case f: Trees.InstanceMethod if f.body.isDefined => SymKind.Method -> f.name
      case f: Trees.StaticMethod if f.body.isDefined   => SymKind.StaticMethod -> f.name
    }.flatMap((k, n) => members.definedBy(cap, k, n).map(e => members.identity(e.member.id) -> None))
    val defaults =
      entries(symbols, cap).filter(e => symbols.hasDefault(e.member.id) && symbols.preludeName(e.cap).isEmpty)
        .map(e => members.identity(e.member.id) -> Some(e.member))
    val written = own.map(_._1).toSet
    (own.distinct ++ defaults.filterNot(e => written(e._1)).distinct).map((id, from) => symbols(id) -> from)

  /** Stdlib capabilities have the same ids and signatures in every unit (indexed once). */
  private val stdlib = scala.collection.concurrent.TrieMap.empty[Int, Map[SymKind, Map[String, List[MemberEntry]]]]

  /** The members of `root`'s chain by kind and by the name they have from `root`: a block in an
    * `extends` clause renames or excludes them (Rule 6.2.f).
    */
  private[typer] def table(symbols: SymbolTable, root: SymbolId): Map[SymKind, Map[String, List[MemberEntry]]] =
    named(symbols, root).groupBy(_._2.member.kind).view.mapValues(_.groupMap(_._1)(_._2)).toMap

  /** Each member `cap`'s chain reaches, own first, then supers depth first, under its name from `cap`. */
  private def named(symbols: SymbolTable, cap: SymbolId): List[(String, MemberEntry)] =
    walk(symbols, cap, None, BitSet.empty)((c, w) =>
      methods(symbols, c).map(m => m.name -> MemberEntry(c, w, m)).toList
    ) {
      (r, inner) =>
        val methods = inner.collect { case (n, e) if e.member.kind == SymKind.Method => n }.toSet
        inner.flatMap((n, e) => r.names.local(n, methods).map(_ -> e))
    }

  /** Over `cap`'s chain depth first: `here` at each capability (with its arguments in terms of the
    * root's parameters), `through` at each `extends` summand over what its chain gave.
    */
  private def walk[A](symbols: SymbolTable, cap: SymbolId, written: Option[List[Type]], seen: BitSet)(
      here: (SymbolId, Option[List[Type]]) => List[A]
  )(through: (Type.CapRef, List[A]) => List[A]): List[A] =
    val params = at(symbols, cap, written)
    val ancestors = seen.incl(cap.toInt)
    here(cap, written) ++ supers(symbols, cap).flatMap {
      case r @ Type.CapRef(sup, args, _) if !ancestors.contains(sup.toInt) =>
        through(r, walk(symbols, sup, Some(args.map(_.substituted(params))), ancestors)(here)(through))
      case _ => Nil
    }

  /** Every member of `cap`'s chain, whatever its name there (a satisfaction defines them all). */
  private[typer] def entries(symbols: SymbolTable, cap: SymbolId): List[MemberEntry] =
    reached(symbols, cap, None, BitSet.empty).flatMap((c, w) => methods(symbols, c).map(MemberEntry(c, w, _)))

  /** The member of `cap` itself that the body `fn` defines; a `Self.fn` body defines a static one. */
  private[fixed] def defined(symbols: SymbolTable, cap: SymbolId, fn: Trees.FnLike): Option[Denotation] =
    symbols.membersOf(cap).find(m => m.kind == kindOf(fn) && m.name == fn.name)

  private[fixed] def kindOf(fn: Trees.FnLike): SymKind = fn match
    case _: Trees.StaticMethod => SymKind.StaticMethod
    case _                     => SymKind.Method

  /** The instance and static methods `cap` declares itself. */
  def methods(symbols: SymbolTable, cap: SymbolId): Iterator[Denotation] =
    symbols.membersOf(cap).filter(m => m.kind == SymKind.Method || m.kind == SymKind.StaticMethod)

  /** `cap` and what its `extends` chain reaches, depth first, with the arguments written there,
    * each in terms of the root's type parameters.
    */
  private[fixed] def reached(symbols: SymbolTable, cap: SymbolId, written: Option[List[Type]], seen: BitSet)
      : List[(SymbolId, Option[List[Type]])] =
    walk(symbols, cap, written, seen)((c, w) => List(c -> w))((_, inner) => inner)

  /** The capabilities `cap` extends, aliases expanded. */
  private[typer] def supers(symbols: SymbolTable, cap: SymbolId): List[Type] =
    symbols(cap).info match
      case Type.IsBound(bs) => Members.expandAliases(symbols, bs)
      case _                => Nil

  /** `cap`'s parameters as an `extends` clause wrote them, if it did. */
  private def at(symbols: SymbolTable, cap: SymbolId, written: Option[List[Type]]): Map[SymbolId, Type] =
    written.fold(Map.empty[SymbolId, Type])(symbols.argumentsOf(cap, _))

  /** The member `m` restates: of its name, kind and [[signature]], reached by its capability's chain;
    * none where `m` would restate two at once, which would merge them.
    */
  private[typer] def restated(symbols: SymbolTable, m: Denotation): Option[Denotation] =
    val same = inherited(symbols, m).collect {
      case (p, at) if signature(symbols, p, at) == signature(symbols, m, Map.empty) =>
        root(symbols, p)
    }.distinct
    same match
      case List(p) => Some(p)
      case _       => None

  private def root(symbols: SymbolTable, m: Denotation): Denotation = restated(symbols, m).fold(m)(root(symbols, _))

  /** The inherited members of `m`'s name with `m`'s parameter types and another signature (`W069`). */
  private[typer] def indistinguishable(symbols: SymbolTable, m: Denotation): List[Denotation] =
    def params(d: Denotation) = Type.TupleType(Members.paramTypes(d.info))
    inherited(symbols, m).collect {
      case (p, at)
          if shape(symbols, p, at)(params(p)) == own(symbols, m)(params(m)) &&
            signature(symbols, p, at) != signature(symbols, m, Map.empty) => p
    }.distinct

  /** The members of `m`'s kind its capability's chain names as `m`, with their parameters there. */
  private def inherited(symbols: SymbolTable, m: Denotation): List[(Denotation, Map[SymbolId, Type])] =
    if symbols(m.owner).kind != SymKind.Cap then Nil
    else
      named(symbols, m.owner).collect {
        case (n, e) if e.cap != m.owner && n == m.name && e.member.kind == m.kind =>
          e.member -> at(symbols, e.cap, e.written)
      }

  private def own(symbols: SymbolTable, m: Denotation): Type => Type = shape(symbols, m, Map.empty)

  /** `m`'s signature and the bounds of its own type parameters, read as [[shape]] reads them. */
  private def signature(symbols: SymbolTable, m: Denotation, at: Map[SymbolId, Type]): Type =
    shape(symbols, m, at)(Type.TupleType(m.info :: symbols.typeParamsOf(m.id).map(symbols(_).info)))

  /** `t`, a type in member `m`'s signature, with the capability's parameters replaced by `at` and
    * `m`'s own type parameters by placeholders numbered in order of first occurrence.
    */
  private def shape(symbols: SymbolTable, m: Denotation, at: Map[SymbolId, Type])(t: Type): Type =
    val named = symbols.typeParamsOf(m.id)
    def own(id: SymbolId) = named.contains(id) || symbols.isUnnamedRow(id)
    val order = scala.collection.mutable.LinkedHashMap.empty[SymbolId, Type]
    def go(u: Type): Type = u match
      case Type.TypeRef(id, Nil) if own(id)         => order.getOrElseUpdate(id, Type.TypeVar(-1 - order.size))
      case Type.TypeRef(id, Nil) if at.contains(id) => at(id)
      case Type.ArrowType(l, r, fx)                 =>
        val row = fx.effects.map(e => if own(e.sym) then e.copy(sym = symbols.prelude(Rows.key)) else e)
        Type.ArrowType(l, r, EffectRow(row)).mapChildren(go)
      case other => other.mapChildren(go)
    go(t)
