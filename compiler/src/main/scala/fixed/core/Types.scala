package fixed.core

/** The typer's internal view of a type (`docs/plans/phase-3-typer.md` §3.3). Names resolve to
  * [[SymbolId]]s, so a `Type` is meaningful only together with its [[SymbolTable]].
  */
enum Type:
  case PrimType(name: String)
  case UnitType
  case NeverType
  case ArrowType(lhs: Type, rhs: Type, fx: EffectRow)

  /** A multi-parameter arrow left-hand side `(A, B)`. */
  case TupleType(elems: List[Type])

  /** `is C + D`; also a type variable's bound, a cap's `extends` chain or an alias chain `u16 + between(1, 9)`. */
  case IsBound(bounds: List[Type])

  /** `cap of T`, `cap extends C` (as `Some(IsBound(...))`) or bare `cap`. */
  case CapType(retType: Option[Type])

  /** A resolved data, type-alias, effect, import or type-variable reference. */
  case TypeRef(sym: SymbolId, args: List[Type])

  /** A capability at its arguments; `names`, its block (`{C m -> n, -k}`), is not part of its identity. */
  case CapRef(sym: SymbolId, args: List[Type])(using val names: Names)
  case SelfType(of: Option[Type])
  case PartType

  /** `between(0, hi)`; value arguments stay symbolic for the prop verifier (M9). */
  case RefinementType(generator: SymbolId, valueArgs: List[SymbolicTerm])

  /** A compile-time value in an `of` list: the `0` of `Bounded of (N, 0, 10)`. */
  case ValueArg(term: SymbolicTerm)

  /** One layer of `data`, recursive fields holding `seed`: a derived `unfold` step's result. */
  case Layer(data: SymbolId, args: List[Type], seed: Type)

  case TypeVar(id: Int)

  /** A type-constructor variable applied to arguments (`M of B` while `M` is unsolved). */
  case AppliedVar(id: Int, args: List[Type])

  /** The types this one is built from. */
  def children: List[Type] =
    this match
      case ArrowType(l, r, fx)  => if fx.effects.isEmpty then List(l, r) else l :: r :: fx.args
      case TupleType(ts)        => ts
      case IsBound(bs)          => bs
      case CapType(r)           => r.toList
      case TypeRef(_, args)     => args
      case CapRef(_, args)      => args
      case SelfType(of)         => of.toList
      case Layer(_, args, seed) => args :+ seed
      case AppliedVar(_, args)  => args
      case _                    => Nil

  /** This type with each type parameter in `by`, applied to no arguments, replaced. */
  def substituted(by: Map[SymbolId, Type]): Type =
    this match
      case TypeRef(p, Nil) if by.contains(p) => by(p)
      case other                             => other.mapChildren(_.substituted(by))

  /** This type with `f` applied to each of its children. */
  def mapChildren(f: Type => Type): Type =
    this match
      case ArrowType(l, r, fx)   => ArrowType(f(l), f(r), if fx.effects.isEmpty then fx else fx.map(f))
      case TupleType(ts)         => TupleType(ts.map(f))
      case IsBound(bs)           => IsBound(bs.map(f))
      case CapType(r)            => CapType(r.map(f))
      case TypeRef(sym, args)    => TypeRef(sym, args.map(f))
      case c @ CapRef(sym, args) => CapRef(sym, args.map(f))(using c.names)
      case SelfType(of)          => SelfType(of.map(f))
      case Layer(d, args, seed)  => Layer(d, args.map(f), f(seed))
      case AppliedVar(id, args)  => AppliedVar(id, args.map(f))
      case other                 => other

/** The block of a summand of a sum of capabilities (`{TaskQueue pop -> popFront, -head}`,
  * `spec/type_system.md` Rule 6.2.f): each item renames a member (`m -> n`), excludes it (`-m`),
  * or renames the capability's one member (`-> n`); these change names only. A merge item
  * (`m == Other.n`, Rule 6.2.g) names nothing: it states that the two members are one through the bound.
  */
final case class Names(items: List[Names.Item]):
  def isEmpty: Boolean = items.isEmpty

  private def renames = items.filter(_.merge.isEmpty)

  /** The merge items of the block. */
  def merges: List[Names.Item] = items.filter(_.merge.nonEmpty)

  /** The name member `m` has through the block, on a summand whose instance methods are named `methods`;
    * `None` where it is excluded.
    */
  def local(m: String, methods: Set[String]): Option[String] =
    renames.find(_.target(methods).contains(m)).fold(Some(m))(_.rename)

  /** The members, named `members`, of a summand whose instance methods are named `methods`, that `name` names through
    * the block.
    */
  def sources(name: String, members: => Set[String], methods: => Set[String]): List[String] =
    if renames.isEmpty then List(name)
    else
      val one = methods
      members.filter(local(_, one).contains(name)).toList.sorted

  /** The block as written, after the capability's name. */
  def shown: String = items.map(i =>
    (i.member, i.rename, i.merge) match
      case (Some(m), _, Some(o))    => s"$m == ${o.written}"
      case (Some(m), Some(n), None) => s"$m -> $n"
      case (Some(m), None, None)    => s"-$m"
      case (None, n, _)             => s"-> ${n.getOrElse("")}"
  ).mkString(", ")

object Names:
  /** The other member of a merge item: member `member` of capability `cap`, written `written`. */
  final case class Merge(cap: SymbolId, member: String, written: String)

  /** `m -> n`, `-m` (no rename), `-> n` (no member: the capability's one), or `m == Other.n` (`merge`). */
  final case class Item(
      member: Option[String],
      rename: Option[String],
      span: fixed.util.Span,
      merge: Option[Merge] = None
  ):
    /** The member the item names: its own, or the one instance method among `methods` of the short form, the
      * capability's own and its inherited ones, static members not counted.
      */
    def target(methods: Set[String]): Option[String] =
      member.orElse(methods.headOption.filter(_ => methods.sizeIs == 1))

  given none: Names = Names(Nil)

final case class EffectBound(sym: SymbolId, args: List[Type])

/** A `with` row (`spec/effects.md` §4): a set of effects, each with its `of` arguments. */
final case class EffectRow(effects: List[EffectBound]):
  /** Every effect's arguments, in order. */
  def args: List[Type] = effects.flatMap(_.args)

  /** This row with `args`'s layout refilled from `flat`, as [[args]] produced it. */
  def withArgs(flat: List[Type]): EffectRow =
    val (_, out) = effects.foldLeft((flat, List.empty[EffectBound])) { case ((rest, acc), e) =>
      val (mine, next) = rest.splitAt(e.args.size)
      (next, EffectBound(e.sym, mine) :: acc)
    }
    EffectRow(out.reverse)

  def map(f: Type => Type): EffectRow = EffectRow(effects.map(e => e.copy(args = e.args.map(f))))

object EffectRow:
  val empty: EffectRow = EffectRow(Nil)

enum SymbolicTerm:
  case LitInt(value: BigInt)
  case LitFloat(value: BigDecimal)
  case LitChar(value: Char)
  case LitBool(value: Boolean)
  case LitString(value: String)
  case BoundVar(sym: SymbolId)
