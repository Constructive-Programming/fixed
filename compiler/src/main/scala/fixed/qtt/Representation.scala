package fixed.qtt

import scala.collection.immutable.BitSet
import scala.collection.mutable

import fixed.ast.Trees
import fixed.core.{Denotation, SymKind, SymbolId, SymbolicTerm, Type}
import fixed.prover.PropVerdict
import fixed.typer.{MemberTables, Members, Merges, Program, Satisfaction}

/** The slice's stand-in for representation selection (M11; slice §4.3): a value typed only by
  * capability bounds is represented by the single data type that has all of them at their
  * arguments, declared or derived, and declares one of them ([[declares]]); the prelude's `Parsed`
  * gives way to a type of the program's (`spec/stdlib.md` Rule S4.9.d), as do `Decoded`, `Raster` and the built-in
  * `Array` (rule 4 of `spec/type_system.md` Rule 6.5.5). No other prelude type does:
  * the prelude's own code builds `Maybe`, `Order` and `Tuple` values whatever the program declares. With no data type declaring it, a product
  * capability (one constructor requirement) is its own auto-flat-struct (`spec/type_system.md`
  * §6.6): one field per constructor parameter, read by the method of the same name. Both rules are
  * deleted when M11 lands.
  */
final class Representation(
    unit: Program,
    props: List[PropVerdict],
    selections: Map[List[SymbolId], SymbolId] = Map.empty
):
  private val symbols = unit.symbols

  /** The data types that a bound may stand for, of the program, the prelude and the stdlib modules, whether in scope or
    * not: a program's declaration of the same name hides a prelude type's name, not its satisfactions. Those that read an
    * array's bytes are none, as only their constructors make them (`spec/stdlib.md` Rule S4.16.j).
    */
  private val topLevelData: List[Denotation] =
    val readers = Set("U16s", "F32s").flatMap(symbols.prelude.get)
    Representation.topData(symbols).filterNot(d => readers(d.id))

  /** `t` with every capability bound replaced by its representation, where one exists. The values of a data type's `of`
    * clause are no part of what represents it: the typer has put each where it is read (Rule 7.3.b), so types that differ
    * in them share their code.
    */
  def apply(t: Type): Type = applyInner(t, useSolved = true)

  private def applyInner(t: Type, useSolved: Boolean): Type =
    t match
      case Type.IsBound(bs)                        => caps(bs).getOrElse(t)
      case c: Type.CapRef                          => caps(List(c)).getOrElse(t)
      case Type.TypeRef(p, Nil) if isFieldParam(p) =>
        placedParams.get(p).map(_.toList) match
          case Some(List(only))  => applyInner(only, useSolved)
          case Some(_ :: _ :: _) => t
          case _                 => caps(Members.boundsOf(symbols, p)).getOrElse(t)
      case Type.TypeVar(id) if id >= 0          => varRep(id, useSolved).getOrElse(t)
      case Type.AppliedVar(id, args) if id >= 0 =>
        varRep(id, useSolved) match
          case Some(Type.TypeRef(d, _)) => Type.TypeRef(d, valuesOf(d) ++ args.map(applyInner(_, useSolved)))
          case _                        => t.mapChildren(applyInner(_, useSolved))
      case Type.ArrowType(l, r, fx) => Type.ArrowType(applyInner(l, useSolved), applyInner(r, useSolved), fx)
      case g: Type.Generic          => g.copy(fn = applyInner(g.fn, useSolved))
      case Type.TypeRef(d, args)    =>
        val values = valuesOf(d)
        Type.TypeRef(d, values ++ args.drop(values.size).map(applyInner(_, useSolved)))
      case other => other.mapChildren(applyInner(_, useSolved))

  /** The values of `d`'s `of` clause, each left open. */
  private def valuesOf(d: SymbolId): List[Type] =
    symbols.valueParamsOf(d).map(p => Type.ValueArg(SymbolicTerm.BoundVar(p)))

  /** The type of each bound set met, or its candidates that give different results with nothing to choose one. */
  private val represented = mutable.HashMap.empty[List[Type], Either[List[Denotation], Type]]

  private def caps(bounds: List[Type]): Option[Type] =
    represented.getOrElseUpdate(bounds, satisfying(bounds)).toOption

  /** The candidates of bound `t` that give different results and that nothing chooses between (`spec/type_system.md`
    * Rule 6.5.5.a), or none.
    */
  def undecided(t: Type): List[Denotation] =
    val bounds = Representation.bounds(t)
    represented.getOrElseUpdate(bounds, satisfying(bounds)).left.getOrElse(Nil)

  /** Solutions of choice-point type variables and any type variables constrained by their bounds once a data
    * representation is chosen for them.
    */
  private lazy val solvedVars: Map[Int, Type] =
    unit.typing.fold(Map.empty[Int, Type]) { s =>
      val chosen = mutable.HashMap.empty[Int, Type]
      val extra = mutable.HashMap.empty[Int, Type]
      s.unifier.varBounds.foreach { case (id, bs) =>
        if bs.nonEmpty && s.unifier.resolve(Type.TypeVar(id)) == Type.TypeVar(id) then
          caps(bs).foreach { rep =>
            chosen(id) = rep
            rep match
              case tr: Type.TypeRef =>
                Members.expandAliases(symbols, bs).foreach {
                  case Type.CapRef(c, cargs, _) if cargs.nonEmpty =>
                    Satisfaction.holds(s, tr, c, cargs).foreach { s1 =>
                      cargs.foreach {
                        case Type.TypeVar(aid) =>
                          val r = s1.unifier.zonk(Type.TypeVar(aid))
                          if Members.settled(r) then extra(aid) = r
                        case _ => ()
                      }
                    }
                  case _ => ()
                }
              case _ => ()
          }
      }
      extra.toMap ++ chosen.toMap
    }

  private def varRep(id: Int, useSolved: Boolean): Option[Type] =
    (if useSolved then solvedVars.get(id) else None).orElse {
      val bs = unit.typing.map(_.unifier.boundsOf(id)).getOrElse(Nil)
      if bs.nonEmpty then caps(bs) else None
    }

  private def isFieldParam(p: SymbolId): Boolean =
    val d = symbols(p)
    d.kind == SymKind.TypeParam && d.owner.toInt >= 0 && symbols(d.owner).kind == SymKind.Variant

  /** `(argumentType, field)` pairs across every variant constructor call in the unit. */
  private lazy val placedArgs: List[(Type, Denotation)] =
    for
      case s: Trees.StaticCall <- unit.items.flatMap(Trees.subtrees)
      case Type.TypeRef(data, _) <- unit.typeOf(s).toList
      variant <- symbols.variantsOf(data).find(_.name == s.method).toList
      (arg, field) <- s.args.toList.flatten.zip(symbols.fieldsOf(variant.id))
      held <- unit.typeOf(arg).toList
    yield held -> field

  /** Concrete types (data or primitive) passed to a variant's field-local choice-point type variable (Rule 4.1.a). */
  private lazy val placedParams: Map[SymbolId, Set[Type]] =
    def concretePlaced(t: Type): Boolean = t match
      case _: Type.PrimType      => true
      case Type.TypeRef(d, args) => symbols(d).kind == SymKind.Data && args.forall(Members.settled)
      case _                     => false
    placedArgs.flatMap { (held, field) =>
      field.info match
        case Type.TypeRef(p, Nil) if isFieldParam(p) && concretePlaced(held) => Some(p -> held)
        case _                                                               => None
    }.groupMap(_._1)(_._2).view.mapValues(_.toSet).toMap

  /** The data types of the values the program gives a field whose type is a bound, by the field's
    * [[Representation.closedBounds]]: each restricts that choice point to its type (`spec/type_system.md` Rule 5.1.2).
    */
  private lazy val placed: Map[List[SymbolId], Set[SymbolId]] =
    placedArgs.collect {
      case (Type.TypeRef(held, _), field) if symbols(held).kind == SymKind.Data =>
        val bound = Members.expandAliases(symbols, Representation.bounds(field.info)).collect { case c: Type.CapRef =>
          c.sym
        }
        Option.when(bound.nonEmpty)(Representation.closedBounds(unit, bound) -> held)
    }.flatten.groupMap(_._1)(_._2).view.mapValues(_.toSet).toMap

  private def satisfying(bounds: List[Type]): Either[List[Denotation], Type] =
    val wanted =
      Members.expandAliases(symbols, bounds).collect { case Type.CapRef(c, args, _) =>
        (c, args.map(applyInner(_, useSolved = false)))
      }

    /** `d` at the arguments its satisfactions bind from the bounds' ([[bound]]), else at the arguments the bounds give
      * its rightmost parameters.
      */
    def at(d: Denotation): Type.TypeRef =
      val params = symbols.typeParamsOf(d.id)
      val bySatisfaction =
        wanted.flatMap((c, args) => bound(d, params, c, args)).foldLeft(Map.empty[SymbolId, Type]) { (acc, m) =>
          m.foldLeft(acc) { case (a, (k, v)) =>
            if a.get(k).exists(Members.settled) && !Members.settled(v) then a else a.updated(k, v)
          }
        }
      val types =
        if params.nonEmpty && params.forall(bySatisfaction.contains) then params.map(bySatisfaction)
        else
          val nonEmpty = wanted.map(_._2).filter(_.nonEmpty)
          val args =
            nonEmpty.find(_.forall(Members.settled)).orElse(nonEmpty.headOption).getOrElse(Nil).takeRight(params.size)
          List.fill(params.size - args.size)(Type.UnitType) ++ args
      Type.TypeRef(d.id, valuesOf(d.id) ++ types)
    val found = topLevelData.filter(d =>
      wanted.exists((c, _) => declares(at(d), c)) && wanted.forall((c, args) => holds(at(d), c, args)) &&
        merged(bounds, Type.TypeRef(d.id, Nil))
    )
    val closedKey = Representation.closedBounds(unit, wanted.map(_._1))
    val overridden = selections.get(closedKey).flatMap(id => found.find(_.id == id))
    overridden match
      case Some(d) => Right(at(d))
      case None    =>
        val fallback = Set("Parsed", "Decoded", "Array", "Raster").flatMap(symbols.prelude.get)
        val preferred = found.filterNot(d =>
          fallback(d.id) && found.exists(other =>
            !fallback(other.id)
          )
        )
        val primitiveSatisfies =
          wanted.nonEmpty && Satisfaction.primitives.exists { p =>
            val pt = Type.PrimType(p)
            wanted.forall((c, args) => unit.typing.exists(Satisfaction.holds(_, pt, c, args).isDefined))
          }
        preferred match
          case List(d) if !primitiveSatisfies => Right(at(d))
          case List(_)                        => Left(Nil)
          case Nil                            =>
            wanted match
              case List((c, args)) if constructor(c).isDefined => Right(Type.CapRef(c, args))
              case _                                           => Left(Nil)
          case many =>
            placed.getOrElse(closedKey, Set.empty).toList.flatMap(id => many.find(_.id == id)) match
              case List(d) => Right(at(d))
              case _       =>
                val differ =
                  many.exists(d => closedKey.exists(c => unit.typing.exists(Satisfaction.rounds(_, d.id, c))))
                Left(if differ then many else Nil)

  /** The parameters of `d` that a satisfaction of `d` binds where it reaches `cap` at `args`: `Array satisfies
    * RandomAccess of (A, u64)` against `RandomAccess of (f32, u64)` binds `A` to `f32`, also through `extends`
    * (`DenseIndexed of (f32, u64)`). A satisfaction whose arguments name no parameter binds none.
    */
  private def bound(
      d: Denotation,
      params: List[SymbolId],
      cap: SymbolId,
      args: List[Type]
  ): Option[Map[SymbolId, Type]] =
    val declared = symbols.satisfactionsOf(Type.TypeRef(d.id, Nil)).collect { case Type.CapRef(c, as, _) => (c, as) }
    declared.flatMap { (root, as) =>
      val outer = symbols.argumentsOf(root, as)
      MemberTables.reached(symbols, root, None, BitSet.empty).collect { case (`cap`, w) =>
        w.fold(as)(_.map(_.substituted(outer)))
      }
    }.collectFirst {
      case written if written.size == args.size =>
        written.zip(args).collect { case (Type.TypeRef(p, Nil), a) if params.contains(p) => p -> a }.toMap
    }.filter(_.nonEmpty)

  /** Viable for merge items only with each equivalence counted (`spec/type_system.md` Rule 6.2.g). */
  private def merged(bounds: List[Type], self: Type): Boolean =
    unit.typing.forall { s =>
      Merges.carries(s, self, Merges.items(s, bounds), at => props.exists(v => v.span == at && v.status.counts))
    }

  private def satisfies(d: Denotation, cap: SymbolId): Boolean =
    val members = unit.typing.map(_.members)
    symbols.satisfactionsOf(Type.TypeRef(d.id, Nil)).exists {
      case Type.CapRef(declared, _, _) => declared == cap || members.exists(_.closure(declared).contains(cap.toInt))
      case _                           => false
    }

  /** `d` has `cap`, declared (directly or through a capability that extends it) or derived (Rule 7.4). */
  private def holds(t: Type.TypeRef, cap: SymbolId, args: List[Type]): Boolean =
    unit.typing.exists(Satisfaction.holds(_, t, cap, args).isDefined)

  /** `d` declares `cap` (or a capability extending it), but for a prelude data type with variants
    * and `Show`, `Eq` or `Ord` (`spec/stdlib.md` §5, "Bare bounds").
    */
  private def declares(t: Type.TypeRef, cap: SymbolId): Boolean =
    val d = symbols(t.sym)
    satisfies(d, cap) && !Representation.isBarePrelude(symbols, d, cap)

  /** A product capability's one constructor requirement, when no data type satisfies the capability. */
  def constructor(cap: SymbolId): Option[Denotation] =
    symbols.membersOf(cap).filter(_.kind == SymKind.StaticMethod).toList match
      case List(ctor) if !topLevelData.exists(satisfies(_, cap)) && symbols(cap).kind == SymKind.Cap => Some(ctor)
      case _                                                                                         => None

  /** The auto-flat-struct fields of product capability `cap` at arguments `args`: names and types. */
  def fields(cap: SymbolId, args: List[Type]): List[(String, Type)] =
    val sigma = symbols.argumentsOf(cap, args)
    constructor(cap).toList.flatMap(ctor =>
      symbols.membersOf(ctor.id).filter(_.kind == SymKind.ValueParam).map(p => p.name -> p.info.substituted(sigma))
    )

object Representation:
  /** The capability bounds that make up type `t`: those of an anonymous bound, or `t` itself. */
  private def bounds(t: Type): List[Type] = t match
    case Type.IsBound(bs) => bs
    case c: Type.CapRef   => List(c)
    case _                => Nil

  /** Every top-level data type of the program, prelude, and stdlib. */
  private[fixed] def topData(symbols: fixed.core.SymbolTable): List[Denotation] =
    symbols.denotations
      .filter(d => d.kind == SymKind.Data && (d.owner == SymbolId.Root || d.owner == SymbolId.Prelude))
      .toList

  /** True for a prelude data type with variants on a bare `Show`/`Eq`/`Ord` bound (`spec/stdlib.md` §5). */
  private[fixed] def isBarePrelude(symbols: fixed.core.SymbolTable, d: Denotation, cap: SymbolId): Boolean =
    d.owner == SymbolId.Prelude && symbols.variantsOf(d.id).nonEmpty &&
      Satisfaction.fromFields(symbols.preludeName(cap))

  /** Canonical sorted `extends`-closure of capability symbols `caps`. */
  private[fixed] def closedBounds(unit: Program, caps: List[SymbolId]): List[SymbolId] =
    val members = unit.typing.map(_.members)
    caps
      .flatMap(c => c :: members.map(_.closure(c).toList.map(SymbolId(_))).getOrElse(Nil))
      .distinct
      .sortBy(_.toInt)
