package fixed.typer

import scala.annotation.tailrec
import scala.collection.mutable

import fixed.core.{SymKind, SymbolId, Type}
import fixed.util.Span

import Totality.{Code, Node}

/** The release bodies a cleanup may run, for the totality graph (Rule 7.4.h.1): what cleaning up a value of a type
  * runs, as the `release` bodies of the data types it stores, specialized as calls of them are.
  */
private[typer] trait TotalityReleases extends TotalityTypes:
  protected def codes: collection.Seq[Code]

  /** The types the calls of a function pass for each of its type parameters; `None` once a use does not say. */
  protected def instances: collection.Map[SymbolId, Option[Set[Type]]]

  protected def specializeBody(base: Node, args: Map[SymbolId, Type]): Node
  protected def bodyArgs(t: Type, member: SymbolId): Map[SymbolId, Type]

  /** The calls of a member through a bound, each adding its edges once every call has been walked. */
  protected def bounded: mutable.ArrayBuffer[() => Unit]

  /** The edge of a cleanup the compiler runs in `from` at `at`: none of its arguments decreases. */
  protected def cleanupEdge(from: Code, to: Node, at: Span): Unit

  /** The nodes the types recorded for type parameter `q` give through `follow`, or `unknown` where they are not
    * known.
    */
  protected def viaInstances(q: SymbolId, unknown: => List[Node])(follow: Type => List[Node]): List[Node] =
    instances.get(q) match
      case Some(Some(ts)) => ts.toList.flatMap(follow)
      case _              => unknown

  /** The `release` body of data type `d` (its node for every caller), if the program or the prelude writes one. */
  private def releaseBody(d: SymbolId): Option[Node] =
    codes.collectFirst {
      case Code(n @ Node.Body(Type.TypeRef(`d`, _), m, at), _, _, _, _)
          if at.isEmpty && symbols(m).name == "release" => n
    }

  /** The release bodies the cleanup of a value of type `t` may run (Rule 7.4.h.1): the entries of
    * [[cleanupEntries]], a data type's own `release` at its arguments (specialized as a call of it is), and for a type
    * parameter `t` leaves open, the cleanups of the types recorded for it, or every release where they are not known
    * (a cleanup through unknown dispatch keeps its edges).
    */
  protected def releasesOf(t: Type, seen: Set[SymbolId] = Set.empty): List[Node] =
    cleanupEntries(t).fold(allReleases) {
      _.toList.flatMap {
        case Param(q) if seen(q)       => Nil
        case Param(q)                  => viaInstances(q, allReleases)(releasesOf(_, seen + q))
        case r @ Type.TypeRef(d, args) =>
          releaseBody(d).toList.map {
            case base @ Node.Body(_, m, _) if args != ownArgs(d) => specializeBody(base, bodyArgs(r, m))
            case base                                            => base
          }
        case _ => Nil
      }.distinct
    }

  /** Every release body, each type's and each instantiation's: what a cleanup the check cannot follow may run. */
  private def allReleases: List[Node] = codes.toList.map(_.node).filter(Totality.isRelease(symbols, _))

  private def ownArgs(d: SymbolId): List[Type] = symbols.typeParamsOf(d).map(Type.TypeRef(_, Nil))

  /** What cleaning up a value of type `t` runs, as entries over the type parameters `t` names: a data type with its
    * own `release`, at its arguments (`D of args`), or the cleanup of a type parameter left open (`Param`). Only stored
    * components count: an argument no field stores (`Phantom of H`) runs nothing, and a swapped one
    * (`S(a: B)` of `S of (A, B)`) runs its own. Each data type is summarized once over its own parameters, as the
    * least fixpoint of its fields' entries (as [[Resources.cleanupRow]] does for rows), so recursive, nested and
    * swapped shapes terminate; a release's arguments deeper than [[depth]] give its node for every caller, so growing
    * shapes terminate too. `None` where the fixpoint does not settle within its bound: every release may run.
    */
  private def cleanupEntries(t: Type): Option[Set[Type]] =
    def isData(d: SymbolId) = symbols(d).kind == SymKind.Data
    def ownRelease(d: SymbolId) = Resources.ownReleaseRow(symbols, d).isDefined
    def capped(r: Type): Type =
      r match
        case Type.TypeRef(d, _) if levels(r) > depth => Type.TypeRef(d, ownArgs(d))
        case _                                       => r
    val reachable = mutable.LinkedHashSet.empty[SymbolId]
    val sums = mutable.Map.empty[SymbolId, Set[Type]].withDefaultValue(Set.empty)
    def entries(t: Type): Set[Type] =
      t match
        case Type.TupleType(ts)                               => ts.flatMap(entries).toSet
        case Param(_)                                         => Set(t)
        case Type.Layer(d, args, seed)                        => entries(Type.TypeRef(d, args)) ++ entries(seed)
        case Type.TypeRef(d, _) if isData(d) && ownRelease(d) => Set(capped(t))
        case Type.TypeRef(d, args) if isData(d)               =>
          reachable += d
          val sub = symbols.typeParamsOf(d).zip(args).toMap
          sums(d).flatMap {
            case Param(p) if sub.contains(p) => entries(sub(p))
            case e                           => Set(capped(e.substituted(sub)))
          }
        case _ => Set.empty

    /** One round: each reachable data type's entries from its fields', each seeing those updated before it. Whether
      * one changed.
      */
    def round(): Boolean =
      entries(t)
      reachable.toList.foldLeft(false) { (changed, d) =>
        val next = Resources.fieldTypes(symbols, d).flatMap(entries).toSet
        if next == sums(d) then changed
        else
          sums(d) = next
          true
      }
    val maxRounds = 64
    @tailrec def settled(rounds: Int): Boolean =
      if rounds >= maxRounds then false
      else if !round() then true
      else settled(rounds + 1)
    Option.when(settled(0))(entries(t))

  /** The payload type of the abortive operation of effect instance `e`, if it has one. */
  private def abortPayload(e: fixed.core.EffectBound): Option[Type] =
    Resources.abortivePayload(symbols, e.sym).map(_.substituted(symbols.typeParamsOf(e.sym).zip(e.args).toMap))

  /** Rule 7.4.h.1: a release whose failure may escape it, and so be suppressed on a pending one, reaches the cleanup
    * of that failure's payload; a function that builds an owner reaches its cleanup. These calls are the compiler's,
    * so no argument of theirs decreases.
    */
  protected def escapingPayloads(c: Code): Unit =
    Totality.releasedData(symbols, c.node).foreach { d =>
      val args = symbols.typeParamsOf(d).map(q => c.at.getOrElse(q, Type.TypeRef(q, Nil)))
      Resources.releaseRow(symbols, d, args).toList.flatMap(Resources.rowEntries(symbols, _)).foreach { e =>
        abortPayload(e).foreach(p => bounded += (() => releasesOf(p).foreach(cleanupEdge(c, _, c.fn.span))))
      }
    }
