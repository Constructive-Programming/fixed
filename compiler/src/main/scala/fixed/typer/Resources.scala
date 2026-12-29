package fixed.typer

import scala.annotation.tailrec
import scala.collection.immutable.BitSet
import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.core.{EffectBound, SymKind, SymbolId, SymbolTable, Type}

/** The compiler-recognized resource declarations of the prelude (`docs/plans/resource-ownership.md`):
  * `singular cap AffineResource`, `singular cap Resource of E extends AffineResource` (member `release`, row `E`)
  * and `effect Cleanup of T`, the row entry that stands for the effects of cleaning up a value of type `T`.
  */
object Resources:
  def affineCap(symbols: SymbolTable): Option[SymbolId] = symbols.prelude.get("AffineResource")
  def resourceCap(symbols: SymbolTable): Option[SymbolId] = symbols.prelude.get("Resource")
  def cleanupEffect(symbols: SymbolTable): Option[SymbolId] = symbols.prelude.get("Cleanup")

  /** The `singular` capabilities of the prelude and of `items`, a program's: by symbol, since a program's capability
    * may take the name of a prelude's (Rule 4.3.a).
    */
  def singular(symbols: SymbolTable, items: List[Tree]): Set[SymbolId] =
    def in(scope: Map[String, SymbolId], from: List[Tree]) =
      from.collect { case c: Trees.CapDecl if c.isSingular => scope.get(c.name) }.flatten
    (in(symbols.prelude, Stdlib.prelude) ++ in(symbols.scope, items)).toSet

  /** Whether `e` is a `Cleanup of T` row entry. */
  def isCleanup(symbols: SymbolTable, e: EffectBound): Boolean = cleanupEffect(symbols).contains(e.sym)

  /** The entries of a row argument (`E` of `Resource of E`): a tuple of effects, one effect, or `()`. */
  def rowEntries(symbols: SymbolTable, t: Type): List[EffectBound] = t match
    case Type.TupleType(items)                                            => items.flatMap(rowEntries(symbols, _))
    case Type.UnitType                                                    => Nil
    case Type.TypeRef(sym, args) if symbols(sym).kind == SymKind.Effect   => List(EffectBound(sym, args))
    case Type.TypeRef(sym, Nil) if symbols(sym).kind == SymKind.TypeParam => List(EffectBound(sym, List(t)))
    case _                                                                => Nil

  /** The release row of a direct or inherited bound, with each intervening capability's arguments substituted. */
  def boundReleaseRow(symbols: SymbolTable, bounds: List[Type]): Option[Type] =
    resourceCap(symbols).flatMap { res =>
      Members.expandAliases(symbols, bounds).iterator.flatMap {
        case Type.CapRef(cap, args, _) => MemberTables.reached(symbols, cap, Some(args), BitSet.empty)
        case _                         => Nil
      }.collectFirst { case (`res`, Some(List(row))) => row }
    }

  /** Whether type parameter `tp` has a `Resource of E` bound whose `E` holds a row variable (`T is Resource of E`
    * with the function's own `E`). A row variable takes no evidence, so an explicit `release` on such a `T` runs through
    * the function's `Cleanup of T` evidence, which ownership analysis infers for it (item 52).
    */
  def openReleaseBound(symbols: SymbolTable, tp: SymbolId): Boolean =
    symbols(tp).kind == SymKind.TypeParam && {
      val bounds = symbols(tp).info match
        case Type.IsBound(bs) => bs
        case b                => List(b)
      boundReleaseRow(symbols, bounds).exists(row =>
        rowEntries(symbols, row).exists(e => symbols(e.sym).kind == SymKind.TypeParam)
      )
    }

  /** The `of` parameters of capability `cap` that stand for effect rows (Rule E8.4.a): those a member's `with`
    * clause names as a row variable (`E` of `Resource of E`), or that `cap` passes at such a position of a capability
    * it extends.
    */
  def rowParams(symbols: SymbolTable, cap: SymbolId): Set[SymbolId] =
    def rows(t: Type): List[EffectBound] = t match
      case Type.ArrowType(_, r, fx) => fx.effects ++ rows(r)
      case _                        => Nil
    def go(cap: SymbolId, seen: Set[SymbolId]): Set[SymbolId] =
      val params = symbols.typeParamsOf(cap).toSet
      val named = symbols.membersOf(cap).flatMap(m => rows(m.info)).map(_.sym).filter(params).toSet
      val passed = symbols(cap).info match
        case Type.IsBound(supers) =>
          supers.flatMap {
            case Type.CapRef(d, args, _) if !seen(d) =>
              val inner = go(d, seen + cap)
              symbols.typeParamsOf(d).zip(Satisfaction.typeArgs(args)).collect {
                case (q, Type.TypeRef(p, Nil)) if inner(q) && params(p) => p
              }
            case _ => Nil
          }.toSet
        case _ => Set.empty
      named ++ passed
    go(cap, Set.empty)

  /** Each capability the satisfactions of `t` reach through `extends` (Rule 8.4.e), with its `of` arguments over the
    * satisfying type's own parameters, and the written capability whose satisfaction reaches it: `H satisfies
    * Closeable` with `cap Closeable extends Resource of Console` reaches `Closeable` and `Resource of Console`, and
    * through it `AffineResource`. The arguments follow the chain as [[MemberTables.reached]] substitutes them.
    */
  def reached(symbols: SymbolTable, t: Type): List[(SymbolId, List[Type], SymbolId)] =
    Members.expandAliases(symbols, symbols.satisfactionsOf(t)).flatMap {
      case Type.CapRef(c, args, _) =>
        MemberTables.reached(symbols, c, Some(args), BitSet.empty).map((r, w) => (r, w.getOrElse(Nil), c))
      case _ => Nil
    }

  /** The `of` arguments of the satisfaction of `cap` that data type `data`'s satisfactions reach, written or
    * inherited; singular coherence (`E066`) makes every path to a singular capability agree.
    */
  def satisfied(symbols: SymbolTable, data: SymbolId, cap: SymbolId): Option[List[Type]] =
    reached(symbols, Type.TypeRef(data, Nil)).collectFirst { case (`cap`, args, _) => args }

  /** Whether capability `from`'s chain reaches `cap` (itself included). */
  def reaches(symbols: SymbolTable, from: SymbolId, cap: SymbolId): Boolean =
    from == cap || MemberTables.reached(symbols, from, None, BitSet.empty).exists(_._1 == cap)

  /** Whether some registered satisfaction reaches `cap`, written or through a capability that extends it. */
  def hasSatisfaction(symbols: SymbolTable, cap: SymbolId): Boolean =
    symbols.hasSatisfaction(cap) || symbols.entries.iterator.exists(d =>
      d.kind == SymKind.Cap && d.id != cap && symbols.hasSatisfaction(d.id) && reaches(symbols, d.id, cap)
    )

  /** The `Resource of E` satisfaction of data type `data` applied to `args`, written or inherited through a
    * capability that extends `Resource`: `E`, with the data type's parameters replaced by `args`.
    */
  def releaseRow(symbols: SymbolTable, data: SymbolId, args: List[Type]): Option[Type] =
    resourceCap(symbols).flatMap(res => satisfied(symbols, data, res)).collect { case List(row) =>
      row.substituted(symbols.typeParamsOf(data).zip(args).toMap)
    }

  /** [[releaseRow]] of data type `data` at its own type parameters. */
  def ownReleaseRow(symbols: SymbolTable, data: SymbolId): Option[Type] =
    releaseRow(symbols, data, symbols.typeParamsOf(data).map(Type.TypeRef(_, Nil)))

  /** The effects among `effects` that the `release` of some data type may perform; a row variable stands for any. */
  def released(symbols: SymbolTable, effects: List[SymbolId]): Set[SymbolId] =
    val rows = symbols.entries.iterator.filter(_.kind == SymKind.Data).flatMap(d => ownReleaseRow(symbols, d.id))
    val syms = rows.flatMap(rowEntries(symbols, _)).map(_.sym).toSet
    effects.filter(e => syms(e) || syms.exists(symbols(_).kind == SymKind.TypeParam)).toSet

  /** The types of the fields of every variant of data type `d`. */
  def fieldTypes(symbols: SymbolTable, d: SymbolId): List[Type] =
    symbols.variantsOf(d).toList.flatMap(v => symbols.fieldsOf(v.id).toList.map(_.info))

  /** The payload of the abortive operation of effect `effect` (`fail(payload: T)` of `Fail of T`: `T`), over the
    * effect's own parameters, if it has one: the operation's one parameter.
    */
  def abortivePayload(symbols: SymbolTable, effect: SymbolId): Option[Type] =
    symbols.membersOf(effect).find(m => Members.abortive(symbols, effect, m.name)).flatMap(_.info match
      case Type.ArrowType(Type.TupleType(List(p)), _, _) => Some(p)
      case Type.ArrowType(Type.TupleType(_), _, _)       => None
      case Type.ArrowType(p, _, _)                       => Some(p)
      case _                                             => None)

  /** Rounds and entries of [[cleanupRow]]'s fixpoint before it gives up. finite bounds; only a data type
    * whose cleanup names effects with ever-growing arguments reaches them (polymorphic recursion through a
    * parameterized release row).
    */
  private val maxRounds = 64
  private val maxEntries = 256
  private val maxRowNodes = 8192

  /** Count expanded arguments before hashing or substituting them again. A single effect argument can
    * double on every round even while the number of distinct effects grows only by one.
    */
  private def withinBudget(row: List[EffectBound]): Boolean =
    def visit(left: Int, t: Type): Int = if left < 0 then left else t.children.foldLeft(left - 1)(visit)
    row.iterator.flatMap(_.args).foldLeft(maxRowNodes)(visit) >= 0

  /** The effects cleaning up a value of type `t` performs, structurally (the plan's "Effects and cleanup"):
    * a type satisfying `Resource of E` performs `E` (its `release` accounts for its fields); a data type or
    * tuple performs its fields' cleanup; a type parameter `T` performs `Cleanup of T`; anything else nothing.
    * `resolve` follows solved unification variables.
    *
    * Each data type reachable from `t` is summarized once, over its own parameters (`Box of A` cleans up as
    * `Cleanup of A`), as the least fixpoint of its fields' summaries, so recursive, nested (`Box of Box of H`),
    * swapped (`S(a: A, rest: S of (B, A))`) and growing (`G(next: G of (Box of A))`) shapes terminate without
    * losing an effect; `t` is then the summary of its head with its arguments' cleanup in place of the
    * parameters'. A fixpoint that does not settle within the bounds leaves `Cleanup of t` unexpanded, which
    * only a written `Cleanup of t` then declares.
    */
  def cleanupRow(symbols: SymbolTable, t: Type, resolve: Type => Type = identity): List[EffectBound] =
    val cleanup = cleanupEffect(symbols)
    def isParam(s: SymbolId) = symbols(s).kind == SymKind.TypeParam
    def isData(s: SymbolId) = symbols(s).kind == SymKind.Data
    def fieldTypes(d: SymbolId): List[Type] = Resources.fieldTypes(symbols, d)

    val reachable = mutable.LinkedHashSet.empty[SymbolId]
    def reach(t: Type): Unit = resolve(t) match
      case Type.TupleType(items)              => items.foreach(reach)
      case Type.TypeRef(d, args) if isData(d) =>
        args.foreach(reach)
        if reachable.add(d) then fieldTypes(d).foreach(reach)
      case _ => ()
    reach(t)

    type Sums = Map[SymbolId, List[EffectBound]]
    def instantiate(sums: Sums, t: Type): List[EffectBound] = resolve(t) match
      case Type.TupleType(items)                  => items.flatMap(instantiate(sums, _))
      case p @ Type.TypeRef(s, Nil) if isParam(s) => cleanup.toList.map(EffectBound(_, List(p)))
      case Type.TypeRef(d, args) if isData(d)     =>
        val sub = symbols.typeParamsOf(d).zip(args).toMap
        sums(d).flatMap {
          case EffectBound(c, List(Type.TypeRef(p, Nil))) if cleanup.contains(c) && sub.contains(p) =>
            instantiate(sums, sub(p))
          case EffectBound(p, _) if sub.contains(p) => rowEntries(symbols, resolve(sub(p)))
          case e                                    => List(EffectBound(e.sym, e.args.map(_.substituted(sub))))
        }
      case _ => Nil
    def summary(sums: Sums, d: SymbolId): List[EffectBound] =
      ownReleaseRow(symbols, d) match
        case Some(row) => rowEntries(symbols, row)
        case None      => fieldTypes(d).flatMap(instantiate(sums, _))

    /** One round over the reachable data types, each seeing the summaries updated before it: the new summaries and
      * whether one grew, or `None` once a summary exceeds the bounds.
      */
    def round(sums: Sums): Option[(Sums, Boolean)] =
      reachable.foldLeft(Option((sums, false))) {
        case (Some((acc, changed)), d) =>
          val entries = acc(d) ++ summary(acc, d)
          val next = Option.when(withinBudget(entries))(entries.distinct).filter(_.size <= maxEntries)
          next.map(n => if n.size != acc(d).size then (acc.updated(d, n), true) else (acc, changed))
        case (None, _) => None
      }
    @tailrec def settle(sums: Sums, rounds: Int): Option[Sums] =
      if rounds >= maxRounds then None
      else
        round(sums) match
          case Some((next, true))  => settle(next, rounds + 1)
          case Some((next, false)) => Some(next)
          case None                => None
    settle(Map.empty[SymbolId, List[EffectBound]].withDefaultValue(Nil), 0) match
      case Some(sums) => instantiate(sums, t).distinct
      case None       => cleanup.toList.map(EffectBound(_, List(resolve(t))))
