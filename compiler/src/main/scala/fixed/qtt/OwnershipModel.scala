package fixed.qtt

import scala.collection.mutable

import fixed.ast.Tree
import fixed.core.{EffectBound, SymKind, SymbolId, SymbolTable, Type}

/** How a function treats ownership of one argument (`docs/plans/resource-ownership.md`, item 52). Ordered: a later
  * mode is a stronger demand on the caller.
  */
enum ParamMode:
  /** Reads or ignores the argument; the caller keeps the obligation. */
  case Borrow

  /** Moves the obligation on, intact, on every path (into the result, a container or another owner). */
  case Transfer

  /** Takes the obligation and discharges it on at least one path: needs the argument type's cleanup. */
  case Dispose

  /** Uses the value as an owner more than once on one path: rejects any argument that carries an obligation. */
  case Duplicate

  def label: String = toString.toLowerCase

final case class ParamSummary(index: Int, name: String, consume: Boolean, mode: ParamMode, affineOnly: Boolean = false)

/** The ownership contract of one function: per-parameter modes, whether the result may carry an obligation, the type
  * parameters whose `Cleanup of T` it needs (inferred or written) and the concrete effects its own cleanup performs.
  */
final case class FnSummary(
    name: String,
    params: List[ParamSummary],
    returnsOwned: Boolean,
    cleanupTypeParams: List[SymbolId],
    cleanupEffects: List[EffectBound],
    /** Type parameters `T` at which the function projects `e.payload()` (a `Maybe of T`) without a live receiving
      * clause, or has an `Array of T`, itself or through a call: sound only while `T` carries no obligation, so an
      * instantiation at an owner is `E085` (Rule Q7.6.b).
      */
    projects: List[SymbolId] = Nil,
    /** Failure instances with a mandatory payload that may be suppressed on a failure leaving the function, with their
      * payload types: what a clause receiving such a failure may have to release (Rule Q7.6.b), through calls.
      */
    suppresses: List[(EffectBound, Type)] = Nil,
    /** Rigid row variables of this function across which an owner is live, each with the type parameter that the owner
      * is of, or `None` for a known owner. At a type with an obligation, a multi-shot effect there is `E072` at the
      * call.
      */
    nonMultishotRowVars: Set[(SymbolId, Option[SymbolId])] = Set.empty
):
  def cleanupTypeParamNames(symbols: SymbolTable): List[String] = cleanupTypeParams.map(symbols(_).name)

/** How to clean up a value of a type at runtime. It needs no specialization: a type parameter's cleanup is the
  * `Cleanup of T` evidence in scope.
  */
enum TypeCleanup:
  /** Plain data, or a value that is only affine. */
  case NoCleanup

  /** The type satisfies `Resource of E`: call its `release`, which performs `effects`. */
  case Release(data: SymbolId, args: List[Type], effects: List[EffectBound])

  /** Type parameter `param`: call the hidden `Cleanup of param` evidence. */
  case Evidence(param: SymbolId)

  /** A data type whose listed fields need cleanup. */
  case Structural(tpe: Type, variants: List[VariantCleanup])

  /** A recursive field: clean it with the plan of the enclosing `Structural` of the same data type. */
  case Recursive(data: SymbolId, args: List[Type])

/** The fields of one variant that need cleanup, by field index. */
final case class VariantCleanup(variant: SymbolId, fields: List[(Int, TypeCleanup)])

/** One value to clean: `binder` is a `FnParam`, `LambdaParam`, `BinderPat`, the `self` method, or the dropped
  * expression itself.
  */
final case class CleanupItem(binder: Tree, name: String, tpe: Type, plan: TypeCleanup)

/** A type as package interfaces carry it (Rule CM4.3): every named type with its defining module, so that two types
  * of one spelling from different packages stay apart. `module` is `""` for the prelude (and its built-in types),
  * a stdlib module (`std.io`) or the defining package's name; `Param` is a type parameter of the function.
  */
enum PortableType:
  case Param(name: String)
  case Prim(name: String)
  case Unit
  case Tuple(items: List[PortableType])
  case Ref(module: String, name: String, args: List[PortableType])

  def show: String = this match
    case Param(n)           => n
    case Prim(n)            => n
    case Unit               => "()"
    case Tuple(ts)          => ts.map(_.show).mkString("(", ", ", ")")
    case Ref(m, n, Nil)     => if m.isEmpty then n else s"$m::$n"
    case Ref(m, n, List(a)) => s"${Ref(m, n, Nil).show} of ${a.show}"
    case Ref(m, n, as)      => s"${Ref(m, n, Nil).show} of (${as.map(_.show).mkString(", ")})"

  /** Every named reference, this one included. */
  def refs: List[Ref] = this match
    case r @ Ref(_, _, as) => r :: as.flatMap(_.refs)
    case Tuple(ts)         => ts.flatMap(_.refs)
    case _                 => Nil

  def params: List[String] = this match
    case Param(n)      => List(n)
    case Ref(_, _, as) => as.flatMap(_.params)
    case Tuple(ts)     => ts.flatMap(_.params)
    case _             => Nil

/** A dependency's contract for a function, by parameter name, for bodyless stubs of imported functions. `projects`
  * names the type parameters of [[FnSummary.projects]]; `suppresses` holds each [[FnSummary.suppresses]] entry, its
  * instance and payload type with their defining modules. Interface loading validated both, so each resolves.
  */
final case class ImportedContract(
    modes: List[(String, ParamMode, Boolean)],
    cleanupTypeParams: List[String],
    projects: List[String] = Nil,
    suppresses: List[(PortableType.Ref, PortableType)] = Nil,
    nonMultishotRowVars: List[(String, Option[String])] = Nil
)

object ImportedContract:
  /** The symbol of `module`'s exported `name`: the prelude's for `""`, else that stdlib module's or package's. */
  def symbol(symbols: SymbolTable, module: String, name: String): Option[SymbolId] =
    if module.isEmpty then symbols.prelude.get(name) else symbols.modules.get(module).flatMap(_.get(name))

  /** `t` in the importing unit: a type parameter is the stub's own, a reference the exact symbol of its module. */
  def resolve(symbols: SymbolTable, tparams: List[SymbolId], t: PortableType): Option[Type] = t match
    case PortableType.Param(n)      => tparams.find(symbols(_).name == n).map(Type.TypeRef(_, Nil))
    case PortableType.Prim(n)       => Some(Type.PrimType(n))
    case PortableType.Unit          => Some(Type.UnitType)
    case PortableType.Tuple(ts)     => traverse(symbols, tparams, ts).map(Type.TupleType(_))
    case PortableType.Ref(m, n, as) =>
      symbol(symbols, m, n).flatMap(s => traverse(symbols, tparams, as).map(Type.TypeRef(s, _)))

  private def traverse(symbols: SymbolTable, tparams: List[SymbolId], ts: List[PortableType]): Option[List[Type]] =
    ts.foldRight(Option(List.empty[Type]))((x, acc) => acc.flatMap(r => resolve(symbols, tparams, x).map(_ :: r)))

  /** The `(instance, payload)` entries of [[ImportedContract.suppresses]]. Never drops one: an entry that does not
    * resolve to an effect instance passed interface validation wrongly, an internal error.
    */
  def suppressed(
      symbols: SymbolTable,
      pkg: String,
      tparams: List[SymbolId],
      c: ImportedContract
  ): List[(EffectBound, Type)] =
    c.suppresses.map { (e, p) =>
      val entry =
        for
          case Type.TypeRef(sym, as) <- resolve(symbols, tparams, e)
          if symbols(sym).kind == SymKind.Effect
          payload <- resolve(symbols, tparams, p)
        yield (EffectBound(sym, as), payload)
      entry.getOrElse(
        sys.error(
          s"internal: validated suppressed payload `${e.show}` / `${p.show}` of package `$pkg` does not resolve"
        )
      )
    }

  /** The type parameters named by [[ImportedContract.projects]]. */
  def projected(symbols: SymbolTable, tparams: List[SymbolId], c: ImportedContract): List[SymbolId] =
    tparams.filter(t => c.projects.contains(symbols(t).name))

/** Classification of types: which carry obligations, and how to clean them. Memoized per type. */
final private[qtt] class Types(symbols: SymbolTable):
  private val affineCap = symbols.prelude.get("AffineResource")
  private val resourceCap = symbols.prelude.get("Resource")
  private val plans = mutable.HashMap.empty[Type, TypeCleanup]
  private val concretes = mutable.HashMap.empty[Type, Boolean]

  private def isParam(s: SymbolId): Boolean = symbols(s).kind == SymKind.TypeParam

  private def isData(s: SymbolId): Boolean = symbols(s).kind == SymKind.Data

  /** The arguments of `data`'s satisfaction of `cap`, written or inherited through a capability extending it. */
  private def satisfies(data: SymbolId, cap: Option[SymbolId]): Option[List[Type]] =
    cap.flatMap(fixed.typer.Resources.satisfied(symbols, data, _))

  /** The field types of each variant of `data` at `args`. */
  def variants(data: SymbolId, args: List[Type]): List[(SymbolId, List[Type])] =
    val by = symbols.argumentsOf(data, args)
    symbols.variantsOf(data).toList.map(v => v.id -> symbols.fieldsOf(v.id).toList.map(_.info.substituted(by)))

  /** The effects in the `E` of `Resource of E`. */
  def rowOf(t: Type): List[EffectBound] = t match
    case Type.TypeRef(s, args) if symbols(s).kind == SymKind.Effect => List(EffectBound(s, args))
    case Type.IsBound(bs)                                           => bs.flatMap(rowOf)
    case Type.TupleType(ts)                                         => ts.flatMap(rowOf)
    case _                                                          => Nil

  /** The effects `data`'s `release` performs at `args`, if it satisfies `Resource`. */
  def releaseRow(data: SymbolId, args: List[Type]): Option[List[EffectBound]] =
    val by = symbols.argumentsOf(data, args)
    satisfies(data, resourceCap).map(_.flatMap(e => rowOf(e.substituted(by))))

  /** A finite summary over a declaration's own parameters. Only fields that actually store a parameter
    * propagate its ownership. Solve on declarations, before substituting concrete arguments, so even
    * Nest of (Tuple of (T,T)) has a finite graph and phantom parameters never create obligations.
    */
  final private case class Shape(affine: Boolean, release: Boolean, params: Set[SymbolId]):
    def union(other: Shape): Shape = Shape(affine || other.affine, release || other.release, params ++ other.params)

  private val emptyShape = Shape(false, false, Set.empty)

  private def shape(t: Type, summaries: Map[SymbolId, Shape]): Shape = t match
    case Type.TypeRef(p, Nil) if isParam(p) => Shape(false, false, Set(p))
    case Type.TypeRef(d, args) if isData(d) =>
      val summary = summaries.getOrElse(d, emptyShape)
      symbols.argumentsOf(d, args).foldLeft(summary.copy(params = Set.empty)) {
        case (acc, (p, arg)) if summary.params(p) => acc.union(shape(arg, summaries))
        case (acc, _)                             => acc
      }
    case Type.TupleType(ts) => ts.foldLeft(emptyShape)((acc, field) => acc.union(shape(field, summaries)))
    case _                  => emptyShape

  /** The data types, each with the types of its fields. */
  private lazy val stored: List[(SymbolId, List[Type])] =
    symbols.entries.iterator.filter(_.kind == SymKind.Data).map(_.id).toList
      .map(d => d -> symbols.variantsOf(d).flatMap(v => symbols.fieldsOf(v.id).map(_.info)).toList)

  private lazy val shapes: Map[SymbolId, Shape] =
    val definitions = stored.map { (d, fields) =>
      val own = Shape(satisfies(d, affineCap).isDefined, satisfies(d, resourceCap).isDefined, Set.empty)
      (d, own, fields)
    }

    /** One pass over every declaration, each seeing the updates of those before it; repeated until none changes. */
    @scala.annotation.tailrec
    def solve(sums: Map[SymbolId, Shape]): Map[SymbolId, Shape] =
      val next = definitions.foldLeft(sums) { case (acc, (d, own, fields)) =>
        val grown = if own.release then own else fields.foldLeft(own)((s, f) => s.union(shape(f, acc)))
        if acc.getOrElse(d, emptyShape) != grown then acc.updated(d, grown) else acc
      }
      if next == sums then sums else solve(next)
    solve(Map.empty)

  def concrete(t: Type): Boolean = concretes.getOrElseUpdate(
    t, {
      val s = shape(t, shapes)
      s.affine || s.release
    }
  )

  def tracked(t: Type): Boolean =
    val s = shape(t, shapes)
    s.affine || s.release || s.params.nonEmpty

  /** The data types with a function in a field, or in a part of one: codata too, whose observations are functions. */
  private lazy val closures: Set[SymbolId] =
    @scala.annotation.tailrec
    def solve(known: Set[SymbolId]): Set[SymbolId] =
      val next = stored.collect { case (d, fs) if fs.exists(holdsFunction(_, known)) => d }.toSet
      if next == known then known else solve(next)
    solve(Set.empty)

  private def holdsFunction(t: Type, known: Set[SymbolId]): Boolean = t match
    case _: Type.ArrowType     => true
    case Type.TypeRef(d, args) => known(d) || args.exists(holdsFunction(_, known))
    case Type.TupleType(ts)    => ts.exists(holdsFunction(_, known))
    case _                     => false

  /** Whether a value of type `t` may keep a closure. One of a type parameter keeps none that this function made. */
  def keepsClosure(t: Type): Boolean = holdsFunction(t, closures)

  def mandatory(t: Type): Boolean = shape(t, shapes).release

  /** Whether some data type of the program has a release: only then may a type parameter stand for one. */
  lazy val anyRelease: Boolean = shapes.values.exists(_.release)

  def needs(t: Type): Boolean =
    val s = shape(t, shapes)
    s.release || s.params.nonEmpty

  /** A nested application written at the use site (Box of Box of H) shrinks as we enter its
    * fields. A recursive declaration that grows or permutes its arguments instead gets a back edge.
    */
  private def stop(t: Type, seen: Set[Type]): Boolean =
    seen.exists {
      case outer @ Type.TypeRef(d, args) => t match
          case Type.TypeRef(inner, _) if d == inner => outer == t || !args.exists(_.contains(t))
          case _                                    => false
      case _ => false
    }

  def cleanup(t: Type): TypeCleanup = plans.getOrElseUpdate(t, plan(t, Set.empty))

  /** The cleanup of `data` at `args` built from its fields alone, ignoring its own `release`: what a `release`
    * implementation must still discharge of `self`.
    */
  def fieldsCleanup(data: SymbolId, args: List[Type]): TypeCleanup =
    structural(data, args, Set(Type.TypeRef(data, args)))

  private def plan(t: Type, seen: Set[Type]): TypeCleanup = t match
    /** A written pair and the prelude Tuple have the same two fields. Other TupleType arities represent argument
      * lists or rows, not first-class tuple values.
      */
    case Type.TupleType(args @ List(_, _)) =>
      symbols.prelude.get("Tuple").fold[TypeCleanup](TypeCleanup.NoCleanup)(d => structural(d, args, seen))
    case Type.TypeRef(p, Nil) if isParam(p) => TypeCleanup.Evidence(p)
    case Type.TypeRef(d, args) if isData(d) =>
      releaseRow(d, args) match
        case Some(fx)              => TypeCleanup.Release(d, args, fx)
        case None if stop(t, seen) =>
          if needs(t) then TypeCleanup.Recursive(d, args) else TypeCleanup.NoCleanup
        case None => structural(d, args, seen + t)
    case _ => TypeCleanup.NoCleanup

  private def structural(d: SymbolId, args: List[Type], seen: Set[Type]): TypeCleanup =
    val vs = variants(d, args).map((v, fs) =>
      VariantCleanup(v, fs.zipWithIndex.map((f, i) => i -> plan(f, seen)).filter(_._2 != TypeCleanup.NoCleanup))
    )
    if vs.forall(_.fields.isEmpty) || !needs(Type.TypeRef(d, args)) then TypeCleanup.NoCleanup
    else TypeCleanup.Structural(Type.TypeRef(d, args), vs.filter(_.fields.nonEmpty))

  /** The concrete effects and the type parameters' evidence a plan needs. */
  def effects(p: TypeCleanup): (List[EffectBound], List[SymbolId]) = effectsOf(p, Set.empty)

  /** [[effects]], with the types whose `Cleanup of X` is being expanded (`seen`): a release row that names
    * `Cleanup of X` (`H of T satisfies Resource of (Console + Cleanup of T)`) performs the cleanup of `X` at the
    * substituted type, structurally, so `H of String` needs only `Console`; a type met again adds nothing more.
    */
  private val maxExpansion = 8

  private def effectsOf(p: TypeCleanup, seen: Set[Type]): (List[EffectBound], List[SymbolId]) = p match
    case TypeCleanup.Release(_, _, fx) =>
      val (evidence, plain) = fx.partition(fixed.typer.Resources.isCleanup(symbols, _))
      val inner = evidence.flatMap {
        case EffectBound(_, List(Type.TypeRef(q, Nil))) if isParam(q) => List((Nil, List(q)))
        case EffectBound(_, List(x)) if seen(x)                       => Nil

        /** A row that grows its argument (`G of T` naming `Cleanup of G of (T, T)`) never repeats a type: past
          * `maxExpansion` nested expansions the entry stays `Cleanup of X`, which the scope must then declare.
          */
        case e if seen.size >= maxExpansion => List((List(e), Nil))
        case EffectBound(_, List(x))        => List(effectsOf(cleanup(x), seen + x))
        case e                              => List((List(e), Nil))
      }
      ((plain ++ inner.flatMap(_._1)).distinct, inner.flatMap(_._2).distinct)
    case TypeCleanup.Evidence(t)        => (Nil, List(t))
    case TypeCleanup.Recursive(d, args) =>
      val row = fixed.typer.Resources.cleanupRow(symbols, Type.TypeRef(d, args))
      val (evidence, fx) = row.partition(fixed.typer.Resources.isCleanup(symbols, _))
      val params = evidence.collect { case EffectBound(_, List(Type.TypeRef(p, Nil))) if isParam(p) => p }
      (fx ++ evidence.filterNot(_.args.exists { case Type.TypeRef(p, Nil) => isParam(p); case _ => false }), params)
    case TypeCleanup.Structural(_, vs) =>
      val all = vs.flatMap(_.fields.map(f => effectsOf(f._2, seen)))
      (all.flatMap(_._1).distinct, all.flatMap(_._2).distinct)
    case _ => (Nil, Nil)
