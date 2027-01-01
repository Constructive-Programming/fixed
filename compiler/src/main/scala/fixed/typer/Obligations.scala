package fixed.typer

import scala.collection.mutable

import fixed.core.{SymKind, SymbolId, SymbolTable, Type}

/** A finite summary over a declaration's own parameters. Only fields that actually store a parameter
  * propagate its ownership. Solve on declarations, before substituting concrete arguments, so even
  * Nest of (Tuple of (T,T)) has a finite graph and phantom parameters never create obligations.
  */
final private[fixed] case class Owes(affine: Boolean, release: Boolean, params: Set[SymbolId]):
  def union(other: Owes): Owes = Owes(affine || other.affine, release || other.release, params ++ other.params)

/** Which types carry an ownership obligation (`spec/quantities.md` Rule Q7.6). Memoized per type. `represent` gives the
  * type that stands for a bound, where it is known.
  */
final private[fixed] class Obligations(symbols: SymbolTable, represent: Type => Type = identity):
  private val concretes = mutable.HashMap.empty[Type, Boolean]

  private val nothing = Owes(false, false, Set.empty)

  /** Whether `p` is a type parameter; one that a body makes after the declarations is not in `symbols`. */
  private def isParam(p: SymbolId): Boolean = p.toInt >= symbols.nextId || symbols(p).kind == SymKind.TypeParam

  private def shape(t: Type, summaries: Map[SymbolId, Owes]): Owes = t match
    case Type.TypeRef(p, Nil) if isParam(p)                       => Owes(false, false, Set(p))
    case Type.TypeRef(d, args) if symbols(d).kind == SymKind.Data =>
      val summary = summaries.getOrElse(d, nothing)
      symbols.argumentsOf(d, args).foldLeft(summary.copy(params = Set.empty)) {
        case (acc, (p, arg)) if summary.params(p) => acc.union(shape(arg, summaries))
        case (acc, _)                             => acc
      }
    case Type.TupleType(ts) => ts.foldLeft(nothing)((acc, field) => acc.union(shape(field, summaries)))

    /** `Self` in a default body, or a result `is C`: one of the types that satisfy `C`. */
    case Type.CapRef(c, _, _) => Owes(false, false, Set(c))
    case Type.IsBound(bs)     => bs.foldLeft(nothing)((acc, b) => acc.union(shape(b, summaries)))
    case _                    => nothing

  /** The data types, each with the types of its fields. */
  lazy val stored: List[(SymbolId, List[Type])] =
    symbols.entries.iterator.filter(_.kind == SymKind.Data).map(_.id).toList
      .map(d => d -> symbols.variantsOf(d).flatMap(v => symbols.fieldsOf(v.id).map(f => represent(f.info))).toList)

  private lazy val table: Map[SymbolId, Owes] =
    val definitions = stored.map { (d, fields) =>
      val own = Owes(
        satisfies(d, Resources.affineCap(symbols)).isDefined,
        satisfies(d, Resources.resourceCap(symbols)).isDefined,
        Set.empty
      )
      (d, own, fields)
    }

    /** One pass over every declaration, each seeing the updates of those before it; repeated until none changes. */
    @scala.annotation.tailrec
    def solve(sums: Map[SymbolId, Owes]): Map[SymbolId, Owes] =
      val next = definitions.foldLeft(sums) { case (acc, (d, own, fields)) =>
        val grown = if own.release then own else fields.foldLeft(own)((s, f) => s.union(shape(f, acc)))
        if acc.getOrElse(d, nothing) != grown then acc.updated(d, grown) else acc
      }
      if next == sums then sums else solve(next)
    solve(Map.empty)

  def of(t: Type): Owes = shape(t, table)

  def concrete(t: Type): Boolean = concretes.getOrElseUpdate(
    t, {
      val s = of(t)
      s.affine || s.release
    }
  )

  /** Whether some data type of the program carries an obligation of its own. */
  lazy val any: Boolean = table.values.exists(s => s.affine || s.release)

  /** Whether some data type of the program has a release. */
  lazy val anyRelease: Boolean = table.values.exists(_.release)

  private def satisfies(d: SymbolId, cap: Option[SymbolId]) = cap.flatMap(Resources.satisfied(symbols, d, _))
