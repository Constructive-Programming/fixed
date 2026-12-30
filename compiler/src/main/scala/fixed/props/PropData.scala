package fixed.props

import fixed.ast.{Tree, Trees}
import fixed.core.*
import fixed.prover.{DataSort, DataVariant, Prover, Sort, VarType}
import fixed.typer.Program

/** What `Self` stands for in a prop's body (`from`, as the typer recorded it) and in the obligation it serves (`to`): the
  * same for a prop's own obligation, the enclosing prop's when the prop is a premise of another (Rule P7.2).
  */
final private[props] case class Ambient(from: Option[Type], to: Option[Type], params: Map[SymbolId, Type] = Map.empty):
  def resolve(t: Type): Type = if from.contains(t) then to.getOrElse(t) else t.substituted(params)

/** The body `f` of the prelude's member `member` of `==` or an order (by identity, whatever `f` is named), with how
  * `Self` reads in it: a written one as it is, a capability's default with its bound as the satisfying type.
  */
final private[props] case class MemberBody(f: fixed.ast.Trees.InstanceMethod, member: String, ambient: Ambient)

/** The sorts of the types the typer recorded for a prop body, and the shapes of its data types. */
private[props] object PropData:

  def isData(unit: Program, id: SymbolId): Boolean = unit.symbols(id).kind == SymKind.Data

  /** The sort of a type: an integer type or `bool`, a data type by its spelling, or an opaque sort for `Self`, `Part`,
    * a type parameter and a data type that it does not look into ([[closed]]), or an integer without
    * limits for one of these whose bound reaches `Integral`. Any other type is
    * outside the fragment.
    */
  def sortOf(unit: Program, t: Type): Either[String, Sort] = opaqueSort(unit, t).map {
    case Sort.Opaque(n) if unit.typing.exists(fixed.typer.Members.isIntegral(_, t)) => Sort.Unbounded(n)
    case sort                                                                       => sort
  }

  private def opaqueSort(unit: Program, t: Type): Either[String, Sort] = t match
    case Type.PrimType(name)                                               => VarType.named(name).toRight(name)
    case Type.TypeRef(id, _) if closed(unit, id)                           => Right(Sort.Opaque(unit.symbols.render(t)))
    case Type.TypeRef(id, _) if isData(unit, id)                           => Right(Sort.Data(unit.symbols.render(t)))
    case Type.TypeRef(id, _) if unit.symbols(id).kind == SymKind.TypeParam => Right(Sort.Opaque(unit.symbols(id).name))
    case Type.TypeVar(_) | Type.AppliedVar(_, _) | Type.PartType           => Right(Sort.Opaque("Part"))
    case Type.IsBound(_)                                                   => Right(Sort.Opaque(unit.symbols.render(t)))
    case c: Type.CapRef                                                    => opaqueSort(unit, Type.IsBound(List(c)))
    case Type.SelfType(_)                                                  => Right(Sort.Opaque("Self"))
    case other                                                             => Left(unit.symbols.render(other))

  /** Whether the laws of the order of the data type `id` are trusted: `BigDecimal`'s, which the prelude writes
    * (`spec/stdlib.md` Rule S4.15.d).
    */
  def trustedOrder(unit: Program, id: SymbolId): Boolean = unit.symbols.prelude.get("BigDecimal").contains(id)

  /** Whether the prover does not look into the data type `id`, an opaque sort for it: one whose order is trusted, or the
    * built-in array, which has no variants and whose order is derived from its elements (Rule S4.7.f).
    */
  def closed(unit: Program, id: SymbolId): Boolean =
    trustedOrder(unit, id) || unit.symbols.prelude.get("Array").contains(id)

  /** The data types `t` names, at any depth. */
  def dataTypesOf(unit: Program, t: Type): List[SymbolId] = fixed.core.Cardinality.dataRefs(unit.symbols, t)

  /** The data types in `t`, at any depth, each at the arguments it has there. */
  def within(unit: Program, t: Type): List[Type.TypeRef] =
    val inner = t.children.flatMap(within(unit, _))
    t match
      case r: Type.TypeRef if isData(unit, r.sym) => r :: inner
      case _                                      => inner

  /** Whether the data type `id` has an invariant (Rule P3.2). */
  private def guarded(unit: Program, id: SymbolId): Boolean = unit.typing.toList.flatMap(_.invariants)
    .exists((d, ps) => d == id && ps.exists(fixed.typer.Invariants.ofValue(_, unit.symbols(id).name)))

  /** The shapes of the data types `body` names, by spelling, from the types the typer recorded for its subtrees. */
  def shapes(unit: Program, body: Tree, ambient: Ambient): Either[String, Map[String, DataSort]] =
    Trees.subtrees(body).flatMap(t => unit.typeOf(t).map(ambient.resolve)).collect {
      case t @ Type.TypeRef(id, _) if isData(unit, id) && !closed(unit, id) => t
    }.foldLeft[Either[String, Map[String, DataSort]]](Right(Map.empty))((acc, t) => acc.flatMap(shapeOf(unit, t, _)))

  /** `acc` with the shape of `t` and of every data type its fields name. */
  private def shapeOf(
      unit: Program,
      t: Type,
      acc: Map[String, DataSort]
  ): Either[String, Map[String, DataSort]] =
    val name = unit.symbols.render(t)
    t match
      case _ if acc.contains(name)                    => Right(acc)
      case Type.TypeRef(id, _) if closed(unit, id)    => Right(acc)
      case Type.TypeRef(id, args) if isData(unit, id) =>
        val variants = unit.symbols.variantsOf(id).toList
        val fields =
          variants.map(v => unit.symbols.fieldsOf(v.id).toList.map(f => f.name -> fieldType(unit, t, f.info)))
        Prover.all(fields.map(fs => Prover.all(fs.map((n, ft) => sortOf(unit, ft).map(n -> _))))).flatMap { sorts =>
          val shape = DataSort(name, variants.zip(sorts).map((v, fs) => DataVariant(v.name, fs)), guarded(unit, id))
          fields.flatten.map(_._2).filter(dataTypesOf(unit, _).nonEmpty)
            .foldLeft[Either[String, Map[String, DataSort]]](Right(acc.updated(name, shape)))((a, ft) =>
              a.flatMap(shapeOf(unit, ft, _))
            )
        }
      case _ => Left(name)

  /** A field's declared type at the data type `owner`: its `of` parameters replaced by `owner`'s arguments, `Self` by
    * `owner`.
    */
  def fieldType(unit: Program, owner: Type, declared: Type): Type = owner match
    case Type.TypeRef(id, args) =>
      val params = unit.symbols.argumentsOf(id, args)
      def subst(t: Type): Type = t match
        case Type.TypeRef(p, Nil) if params.contains(p) => params(p)
        case Type.SelfType(_)                           => owner
        case other                                      => other.mapChildren(subst)
      subst(declared)
    case _ => declared
