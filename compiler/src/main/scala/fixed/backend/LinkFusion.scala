package fixed.backend

import scala.collection.mutable

import fixed.backend.Atom.Var
import fixed.core.{SymbolId, Type, render}

/** [[Fusion]] in Core that a link compiles ([[Early]]), where a builder of one package meets a fold of another
  * (`spec/type_system.md` Rule 7.4.b.1, `spec/compilation_model.md` Rule CM8.7). A package fuses what it can before it
  * ships its Core, and says of each derived member that is left what it is ([[LinkFusion.Member]]). Such Core has no symbols:
  * a data type is a [[LinkFusion.Structure]] with a number of its own.
  */
private[backend] trait LinkFusion:
  this: Lower =>

  /** The fields of the variants of each data type of a program that a link compiles: `Self`, one with `Self` in it, or any
    * other, as the unit.
    */
  private[backend] val structures = mutable.Map.empty[SymbolId, List[List[Type]]]

  /** The derived members that are as those of [[derivedKinds]], but take the evidence of a `Cleanup`. */
  private[backend] val cleaningKinds = mutable.Map.empty[String, (Fusion.Kind, SymbolId)]

  /** The evidence that each of [[cleaningKinds]] takes in a program that a link compiles, by number of its parameter, and
    * the closures that do nothing, such as the cleanup of a number.
    */
  private val evidenceAt = mutable.Map.empty[String, List[Int]]
  private[backend] val idle = mutable.Set.empty[String]

  /** Whether derived member `g` called with `as` has nothing to clean on an abort. */
  private[backend] def quiet(g: String, as: List[Atom]): Boolean =
    evidenceAt.get(g).forall(_.forall(i => as.lift(i).exists { case v: Var => idle(v.name); case _ => false }))

  private[backend] def linked(data: SymbolId): Boolean = structures.contains(data)

  /** What function value `g` returns, if it is a closure in view. */
  private[backend] def returned(g: Atom, defs: Map[String, Rhs]): Option[CType] = g match
    case v: Var => defs.get(v.name).collect { case Rhs.Closure(c, _, _) => c }.flatMap(fns.get).map(_.ret)
    case _      => None

  /** The derived members that fusion knows among functions `names`, in package `pkg`. */
  private[backend] def shippedMembers(names: Set[String], pkg: String): Map[String, LinkFusion.Member] =
    val qualified = symbols.qualified(pkg)
    val known = mutable.Map.empty[SymbolId, LinkFusion.Structure]
    def structure(data: SymbolId) = known.getOrElseUpdate(
      data, {
        val self = declaredSelf(data)
        LinkFusion.Structure(
          qualified.render(Type.TypeRef(data, Nil)),
          declaredFields(data).map(_.map(t =>
            if t == self then 's' else if t.refersTo(data) then 'm' else '-'
          ).mkString)
        )
      }
    )
    (derivedKinds ++ cleaningKinds).toMap.collect {
      case (f, (kind, data)) if names(f) => f -> LinkFusion.Member(kind, structure(data), skipping(f), holeless(f))
    }

  /** Fuse the lists of functions `all` of the program, whose derived members are `members`; the functions that run.
    */
  private[backend] def fuseLinked(all: List[Fn], members: Map[String, LinkFusion.Member]): List[Fn] =
    fns ++= all.map(f => f.name -> f)
    if fuseShipped(members) then
      DirectEvidence.promote(fns, yieldClosures)
      val run = Core.reach(Set("main"), fns)
      fns.values.filter(f => run(f.name)).toList
    else all

  /** Fuse the lists of [[fns]], among them functions that a package shipped, whose derived members are `members`; whether
    * any was. The symbol of a data type is that of `known`, by its name, if the program being compiled has one.
    */
  private[backend] def fuseShipped(
      members: Map[String, LinkFusion.Member],
      known: Map[String, SymbolId] = Map.empty
  ): Boolean =
    val numbers =
      members.values.map(_.of.name).toList.distinct.sorted.zipWithIndex.map((n, i) => n -> SymbolId(-1 - i)).toMap ++
        known
    members.foreach { (f, m) =>
      val data = numbers(m.of.name)
      val self = Type.TypeRef(data, Nil)
      structures(data) = m.of.variants.map(_.toList.map {
        case 's' => self
        case 'm' => Type.TupleType(List(self, Type.UnitType))
        case _   => Type.UnitType
      })
      derivedKinds(f) = (m.kind, data)
      if m.skips then skipping += f
      if m.holeless then holeless += f
    }
    for (f, _) <- members; fn <- fns.get(f); at = fn.params.indices.filter(i => cleanupEvidenceVars(fn.params(i).name))
    do evidenceAt(f) = at.toList
    try fuseAll(found = false, lone = false)
    finally structures.clear()

object LinkFusion:

  /** The data type `name`, and a letter for each field of each variant: `s` for `Self`, `m` for a type that mentions it,
    * `-` for another.
    */
  final case class Structure(name: String, variants: List[String])

  /** What a derived member is to [[Fusion]]. */
  final case class Member(kind: Fusion.Kind, of: Structure, skips: Boolean, holeless: Boolean)
