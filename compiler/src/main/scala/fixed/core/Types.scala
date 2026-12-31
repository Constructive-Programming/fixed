package fixed.core

import cats.syntax.all.*
import cats.{Monoid, Traverse}
import dev.constructive.eo.optics.{Fold, Unfold}
import dev.constructive.eo.schemes.{Basis, Schemes}

/** The typer's internal view of a type (`docs/plans/phase-3-typer.md` §3.3). Names resolve to
  * [[SymbolId]]s, so a `Type` is meaningful only together with its [[SymbolTable]].
  */
enum Type:
  case PrimType(name: String)
  case UnitType
  case NeverType
  case ArrowType(lhs: Type, rhs: Type, fx: EffectRow)

  /** A function type whose type parameters `params`, each with its `bounds`, every call chooses
    * (`spec/type_system.md` Rule 5.1.4): `(is Show) -> String` as the type of a parameter.
    */
  case Generic(params: List[SymbolId], bounds: List[List[Type]], fn: Type)

  /** A multi-parameter arrow left-hand side `(A, B)`. */
  case TupleType(elems: List[Type])

  /** `is C + D`; also a type variable's bound, a cap's `extends` chain or an alias chain `u16 + between(1, 9)`. */
  case IsBound(bounds: List[Type])

  /** `cap of T`, `cap extends C` (as `Some(IsBound(...))`) or bare `cap`. */
  case CapType(retType: Option[Type])

  /** A resolved data, type-alias, effect, import or type-variable reference. */
  case TypeRef(sym: SymbolId, args: List[Type])

  /** A capability at its arguments; `names`, its block (`{C m -> n, -k}`), is not part of its identity. */
  case CapRef(sym: SymbolId, args: List[Type], names: Names = Names.none)
  case SelfType(of: Option[Type])
  case PartType

  /** `between(0, hi)`; value arguments stay symbolic for the prop verifier (M9). `elements`: of an array's elements, not
    * of the array (`Array of u8 is ascii()`).
    */
  case RefinementType(generator: SymbolId, valueArgs: List[SymbolicTerm], elements: Boolean = false)

  /** A compile-time value in an `of` list: the `0` of `Bounded of (N, 0, 10)`. */
  case ValueArg(term: SymbolicTerm)

  /** One layer of `data`, recursive fields holding `seed`: a derived `unfold` step's result. */
  case Layer(data: SymbolId, args: List[Type], seed: Type)

  case TypeVar(id: Int)

  /** A type-constructor variable applied to arguments (`M of B` while `M` is unsolved). */
  case AppliedVar(id: Int, args: List[Type])

  /** The types this one is built from. */
  def children: List[Type] = TypeF.layer(this).toList

  /** This type folded from its parts up, each part first read by `read`: `own` where it has a case for a layer that
    * holds the results of the parts, else those results joined.
    */
  def foldedAs[B](read: Type => Type)(own: PartialFunction[TypeF[B], B])(using B: Monoid[B]): B =
    Schemes.hylo(
      Fold.coalgebra[Type, TypeF, Type](t => TypeF.layer(read(t))),
      Unfold.algebra[B, B, TypeF](own.applyOrElse(_, _.combineAll))
    ).get(this)

  def folded[B: Monoid](own: PartialFunction[TypeF[B], B]): B = foldedAs(identity)(own)

  /** Whether `own` is true of a layer of this type; one it has no case for is true where a part is. */
  def any(own: PartialFunction[TypeF[Boolean], Boolean]): Boolean = folded(own)(using TypeF.or)

  /** Whether this type holds a variable, bound or capability. */
  def unresolved: Boolean = any {
    case _: (TypeF.TypeVarF | TypeF.AppliedVarF[?] | TypeF.IsBoundF[?] | TypeF.CapRefF[?]) => true
    case TypeF.GenericF(_, _, fn)                                                          => fn
  }

  /** Whether `part` is this type or a type in it. */
  def contains(part: Type): Boolean = this == part || children.exists(_.contains(part))

  /** Whether this type names `sym` as a type. */
  def refersTo(sym: SymbolId): Boolean = any { case TypeF.TypeRefF(`sym`, _) => true }

  /** The types on the longest way into this one, itself included. */
  def depth: Int = folded[Int] { case layer => 1 + layer.foldLeft(0)(_ max _) }

  /** This type with each type parameter in `by`, applied to no arguments, replaced. */
  def substituted(by: Map[SymbolId, Type]): Type =
    this match
      case TypeRef(p, Nil) if by.contains(p)                    => by(p)
      case ValueArg(SymbolicTerm.BoundVar(p)) if by.contains(p) => by(p)
      case other                                                => other.mapChildren(_.substituted(by))

  /** This type with each type parameter in `by` replaced by another, also where it is applied. */
  def renamed(by: Map[SymbolId, SymbolId]): Type =
    this match
      case TypeRef(p, args) if by.contains(p) => TypeRef(by(p), args.map(_.renamed(by)))
      case other                              => other.mapChildren(_.renamed(by))

  /** The function type of a generic function, any other type itself. */
  def function: Type =
    this match
      case Generic(_, _, fn) => fn
      case other             => other

  /** The entries of a function's row; none for any other type. */
  def row: List[EffectBound] =
    function match
      case ArrowType(_, _, fx) => fx.effects
      case _                   => Nil

  /** [[function]] as a program writes it: without the `Cleanup of T` that a generic function's row has for each type
    * parameter `T` it owns, the only entries that speak of one.
    */
  def writtenFunction: Type =
    this match
      case Generic(ps, _, ArrowType(l, r, fx)) =>
        ArrowType(
          l,
          r,
          EffectRowF(fx.effects.filterNot(_.args.exists { case TypeRef(p, Nil) => ps.contains(p); case _ => false }))
        )
      case other => other.function

  /** This type with `f` applied to each of its children. */
  def mapChildren(f: Type => Type): Type = TypeF.build(TypeF.layer(this).map(f))

  /** [[mapChildren]] with a state threaded through the children, first to last. */
  def mapAccumChildren[S](s: S)(f: (S, Type) => (S, Type)): (S, Type) =
    val layer = TypeF.layer(this)
    val (last, parts) = Traverse[List].mapAccumulate(s, layer.toList)(f)
    val next = parts.iterator
    (last, TypeF.build(layer.map(_ => next.next())))

/** One layer of a [[Type]]: each case with `A` in place of the types in it, a fold's result for each. */
enum TypeF[+A]:
  case PrimTypeF(name: String) extends TypeF[Nothing]
  case UnitTypeF extends TypeF[Nothing]
  case NeverTypeF extends TypeF[Nothing]
  case ArrowTypeF(lhs: A, rhs: A, fx: EffectRowF[A])
  case GenericF(params: List[SymbolId], bounds: List[List[A]], fn: A)
  case TupleTypeF(elems: List[A])
  case IsBoundF(bounds: List[A])
  case CapTypeF(retType: Option[A])
  case TypeRefF(sym: SymbolId, args: List[A])
  case CapRefF(sym: SymbolId, args: List[A], names: Names)
  case SelfTypeF(of: Option[A])
  case PartTypeF extends TypeF[Nothing]
  case RefinementTypeF(generator: SymbolId, valueArgs: List[SymbolicTerm], elements: Boolean) extends TypeF[Nothing]
  case ValueArgF(term: SymbolicTerm) extends TypeF[Nothing]
  case LayerF(data: SymbolId, args: List[A], seed: A)
  case TypeVarF(id: Int) extends TypeF[Nothing]
  case AppliedVarF(id: Int, args: List[A])

object TypeF:
  given Traverse[TypeF] = Basis.traverse
  given basis: Basis[TypeF, Type] = Basis.derived

  /** `false`, joined by `||`. */
  val or: Monoid[Boolean] = Monoid.instance(false, _ || _)

  def layer(t: Type): TypeF[Type] = basis.projectMap(t, identity)
  def build(l: TypeF[Type]): Type = basis.embedMap(l, identity)

/** The block of a summand of a sum of capabilities (`{TaskQueue pop -> popFront, -head}`,
  * `spec/type_system.md` Rule 6.2.f): each item renames a member (`m -> n`), excludes it (`-m`),
  * or renames the capability's one member (`-> n`); these change names only. A merge item
  * (`m == Other.n`, Rule 6.2.g) names nothing: it states that the two members are one through the bound.
  */
final case class Names(items: List[Names.Item]):
  /** A capability's block is no part of its identity, so any two are equal. */
  override def equals(other: Any): Boolean = other match
    case _: Names => true
    case _        => false
  override def hashCode: Int = 0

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
      span: fixed.source.Span,
      merge: Option[Merge] = None
  ):
    /** The member the item names: its own, or the one instance method among `methods` of the short form, the
      * capability's own and its inherited ones, static members not counted.
      */
    def target(methods: Set[String]): Option[String] =
      member.orElse(methods.headOption.filter(_ => methods.sizeIs == 1))

  val none: Names = Names(Nil)

type EffectBound = EffectBoundF[Type]
val EffectBound = EffectBoundF

/** One effect with its `of` arguments; [[EffectBound]] at types. */
final case class EffectBoundF[+A](sym: SymbolId, args: List[A])
object EffectBoundF:
  given Traverse[EffectBoundF] = Basis.traverse

type EffectRow = EffectRowF[Type]
val EffectRow = EffectRowF

/** A `with` row (`spec/effects.md` §4): a set of effects, each with its `of` arguments; [[EffectRow]] at types. */
final case class EffectRowF[+A](effects: List[EffectBoundF[A]]):
  /** Every effect's arguments, in order. */
  def args: List[A] = effects.flatMap(_.args)

  def map[B](f: A => B): EffectRowF[B] = EffectRowF(effects.map(e => EffectBoundF(e.sym, e.args.map(f))))

object EffectRowF:
  given Traverse[EffectRowF] = Basis.traverse
  val empty: EffectRow = EffectRowF(Nil)

/** Whole-number operators permitted in a refinement argument. */
enum ArithmeticOp(val symbol: String):
  case Add extends ArithmeticOp("+")
  case Sub extends ArithmeticOp("-")
  case Mul extends ArithmeticOp("*")
  case Div extends ArithmeticOp("/")
  case Mod extends ArithmeticOp("%")

/** A value argument in a type. `Op` is arithmetic on whole numbers (`spec/type_system.md` Rule 6.3.3). */
enum SymbolicTerm:
  case LitInt(value: BigInt)
  case LitFloat(value: BigDecimal)
  case LitChar(value: Char)
  case LitBool(value: Boolean)
  case LitString(value: String)
  case BoundVar(sym: SymbolId)
  case Op(op: ArithmeticOp, left: SymbolicTerm, right: SymbolicTerm)

  /** The parameters that the term names. */
  def names: List[SymbolId] = this match
    case BoundVar(p) => List(p)
    case Op(_, l, r) => l.names ++ r.names
    case _           => Nil

  /** The term with `f` of each parameter that it names in its place. */
  def renamed(f: SymbolId => SymbolId): SymbolicTerm = this match
    case BoundVar(p)  => BoundVar(f(p))
    case Op(op, l, r) => Op(op, l.renamed(f), r.renamed(f))
    case literal      => literal
