package fixed.typer

import scala.collection.immutable.BitSet

import fixed.core.{Denotation, SymKind, SymbolId, SymbolTable, Type}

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
  private val built = scala.collection.mutable.HashMap.empty[Int, Map[SymKind, Map[String, List[MemberEntry]]]]

  def lookup(cap: SymbolId, kind: SymKind, name: String): List[MemberEntry] =
    val cache = if symbols(cap).owner == SymbolId.Prelude then MemberTables.stdlib else built
    cache.getOrElseUpdate(cap.toInt, MemberTables.table(symbols, cap)).get(kind).flatMap(_.get(name)).getOrElse(Nil)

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

  /** Stdlib capabilities have the same ids and signatures in every unit (indexed once). */
  private val stdlib = scala.collection.concurrent.TrieMap.empty[Int, Map[SymKind, Map[String, List[MemberEntry]]]]

  private[typer] def table(symbols: SymbolTable, root: SymbolId): Map[SymKind, Map[String, List[MemberEntry]]] =
    reached(symbols, root, None, BitSet.empty)
      .flatMap { case (cap, written) =>
        methods(symbols, cap).map(m => MemberEntry(cap, written, m))
      }
      .groupBy(_.member.kind)
      .view
      .mapValues(_.groupBy(_.member.name))
      .toMap

  /** The instance and static methods `cap` declares itself. */
  private[typer] def methods(symbols: SymbolTable, cap: SymbolId): Iterator[Denotation] =
    symbols.membersOf(cap).filter(m => m.kind == SymKind.Method || m.kind == SymKind.StaticMethod)

  /** `cap` and what its `extends` chain reaches, depth first, with the arguments written there,
    * each in terms of the root's type parameters.
    */
  private[fixed] def reached(symbols: SymbolTable, cap: SymbolId, written: Option[List[Type]], seen: BitSet)
      : List[(SymbolId, Option[List[Type]])] =
    val here = at(symbols, cap, written)
    val ancestors = seen.incl(cap.toInt)
    (cap, written) :: supers(symbols, cap).flatMap {
      case Type.CapRef(sup, args) if !ancestors.contains(sup.toInt) =>
        reached(symbols, sup, Some(args.map(_.substituted(here))), ancestors)
      case _ => Nil
    }

  /** The capabilities `cap` extends, aliases expanded. */
  private def supers(symbols: SymbolTable, cap: SymbolId): List[Type] =
    symbols(cap).info match
      case Type.IsBound(bs) => Members.expandAliases(symbols, bs)
      case _                => Nil

  /** `cap`'s parameters as an `extends` clause wrote them, if it did. */
  private def at(symbols: SymbolTable, cap: SymbolId, written: Option[List[Type]]): Map[SymbolId, Type] =
    written.fold(Map.empty[SymbolId, Type])(symbols.typeParamsOf(cap).zip(_).toMap)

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

  /** The members of `m`'s name and kind its capability's chain reaches, with their parameters there. */
  private def inherited(symbols: SymbolTable, m: Denotation): List[(Denotation, Map[SymbolId, Type])] =
    if symbols(m.owner).kind != SymKind.Cap then Nil
    else
      reached(symbols, m.owner, None, BitSet.empty).tail.flatMap { (cap, written) =>
        symbols.membersOf(cap).filter(p => p.name == m.name && p.kind == m.kind).map(_ -> at(symbols, cap, written))
      }

  private def own(symbols: SymbolTable, m: Denotation): Type => Type = shape(symbols, m, Map.empty)

  /** `m`'s signature and the bounds of its own type parameters, read as [[shape]] reads them. */
  private def signature(symbols: SymbolTable, m: Denotation, at: Map[SymbolId, Type]): Type =
    shape(symbols, m, at)(Type.TupleType(m.info :: symbols.typeParamsOf(m.id).map(symbols(_).info)))

  /** `t`, a type in member `m`'s signature, with the capability's parameters replaced by `at` and
    * `m`'s own type parameters by placeholders numbered in order of first occurrence.
    */
  private def shape(symbols: SymbolTable, m: Denotation, at: Map[SymbolId, Type])(t: Type): Type =
    val own = symbols.typeParamsOf(m.id)
    val order = scala.collection.mutable.LinkedHashMap.empty[SymbolId, Type]
    def go(u: Type): Type = u match
      case Type.TypeRef(id, Nil) if own.contains(id) => order.getOrElseUpdate(id, Type.TypeVar(-1 - order.size))
      case Type.TypeRef(id, Nil) if at.contains(id)  => at(id)
      case other                                     => other.mapChildren(go)
    go(t)
