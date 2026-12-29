package fixed.backend

/** The region of each `fip fn` (`spec/memory_management.md` Rule MM18.1.b; the owner's decision "compositional fip:
  * A", item 62): the `fip fn` and the functions it reaches by direct calls, up to another `fip fn`, whose own code a
  * call of it runs. Each function of a region is copied for it (`h#in[F]`), the region's calls going to the copies, so
  * that [[Consume]]'s borrowing, decided by every caller of a function, is decided for the copies by the region alone:
  * no function outside it calls them. Copies that come out as their original, or as another region's copy, are merged
  * (by partition refinement: same function, same borrowed parameters, callees merged alike); the others keep the name
  * `h#b[<borrowed>]`, numbered where two differ only below. A closure's code and a table entry are not copied: their
  * convention is fixed; one that is a `fip fn` (a nested one's code) is a root, keeping its name.
  */
object Regions:

  /** What [[apply]] builds: the functions with the copies, after [[Consume]]; their borrowed parameters; the memory
    * facts, each copy's its original's; the `fip fn`s, borrowing copies included; and per function kept, the
    * functions it stands for (before the merge), so that a call found in it can be found again in each of them.
    * `spare`: the parameters each function may borrow besides, where [[Frames]] finds them on a frame ([[Consume]]).
    */
  final case class Built(
      fns: List[Fn],
      borrowed: Map[String, Set[Int]],
      spare: Map[String, Set[Int]],
      memory: MemoryTable,
      fips: Map[String, fixed.ast.Trees.Fip],
      members: Map[String, List[String]]
  )

  /** The functions of `a` with the copies its regions need, a borrowing copy `F#lend` of each `fip fn` of `lending`
    * (the owner's ruling on 62-5; it borrows every parameter it only reads, [[Consume.lending]], and is judged as a
    * `fip fn`), and the calls `routed` (function before the merge, the call's variable) going to the borrowing copy of
    * their callee: those whose caller keeps the argument.
    */
  def apply(a: Analysed, lending: Set[String] = Set.empty, routed: Set[(String, String)] = Set.empty): Built =
    val lendTo = (f: String) => if lending(f) then f + lend else f
    val lenders =
      a.fns.filter(f => lending(f.name)).map(f => f.copy(name = lendTo(f.name), body = retarget(f.body, lendTo)))
    val fips = a.fips ++ lenders.map(c => c.name -> a.fips(origin(c.name)))
    val withLenders = a.copy(fns = a.fns ++ lenders, fips = fips)
    val byName = withLenders.fns.map(f => f.name -> f).toMap
    val fip = (f: String) => Consume.fip(withLenders, f)
    val indirect = Core.indirectEntries(a.fns)
    val roots = withLenders.fns.map(_.name).filter(fip)
    val copies = roots.flatMap { r =>
      val region = reach(Set(r), byName, g => !fip(g) && !indirect(g)) - r
      val to = (g: String) => if region(g) then s"$g#in[$r]" else g
      (r :: region.toList.sorted).flatMap(byName.get).map(f =>
        (if f.name == r then f else f.copy(name = to(f.name))) -> retarget(f.body, to)
      )
    }
    val retargeted = copies.map((f, body) => f.copy(body = body))
    val rooted = retargeted.filter(f => byName.contains(f.name)).map(f => f.name -> f).toMap
    val program =
      (withLenders.fns.map(f => rooted.getOrElse(f.name, f)) ++
        retargeted.filterNot(f => byName.contains(f.name))).map(route(_, routed, lendTo))
    val (consumed, borrowed, spare) = Consume(withLenders.copy(fns = program))
    val merged = Merge(consumed, borrowed, origin)
    val names = merged.fns.map(_.name)
    val own = spare.filter((f, _) => origin(f) == f)
    Built(merged.fns, merged.borrowed, own, memory(a.memory, names), fips, merged.members)

  /** `f` with its calls at `routed` going to the borrowing copy of their callee. */
  private def route(f: Fn, routed: Set[(String, String)], to: String => String): Fn =
    f.copy(body = retargetAt(f.body, (x, g) => if routed((f.name, x)) then to(g) else g))

  /** The suffix of a `fip fn`'s borrowing copy, `F#lend`. */
  val lend = "#lend"

  /** The function a copy is a copy of, or `f`. */
  def origin(f: String): String =
    List("#in[", "#b[", lend).map(f.indexOf).filter(_ >= 0).minOption.fold(f)(f.take)

  /** The `fip fn`s of `a` that may have a borrowing copy: called directly, with a counted parameter they only read. */
  def lenders(a: Analysed): Set[String] =
    val indirect = Core.indirectEntries(a.fns)
    a.fns.filter(f => a.fips.contains(f.name) && !indirect(f.name) && !a.nested.contains(Steps.origin(f.name)))
      .filter(f => Consume.read(a.demands, f).nonEmpty).map(_.name).toSet

  /** The functions reachable from `from` by direct calls through functions `through` admits. */
  private def reach(from: Set[String], byName: Map[String, Fn], through: String => Boolean): Set[String] =
    Core.fix(from)(s => s ++ s.flatMap(byName.get).flatMap(g => direct(g.body)).filter(through))

  /** The direct calls of `e`, a `handle` subject included: the call's variable, the callee and the arguments. */
  private[backend] def calls(e: Expr): List[(String, String, List[Atom])] =
    Core.lets(e).collect {
      case (x, Rhs.Call(g, as, false)) => (x.name, g, as)
      case (x, Rhs.Catch(g, as))       => (x.name, g, as)
    }

  /** The functions `e` calls directly. */
  private[backend] def direct(e: Expr): List[String] = calls(e).map(_._2)

  private[backend] def retarget(e: Expr, to: String => String): Expr = retargetAt(e, (_, g) => to(g))

  /** `e` with each direct call going to `to` of its variable and its callee. */
  private[backend] def retargetAt(e: Expr, to: (String, String) => String): Expr =
    Core.mapLets(e) {
      case (x, Rhs.Catch(g, as))       => Rhs.Catch(to(x.name, g), as)
      case (x, Rhs.Call(g, as, false)) => Rhs.Call(to(x.name, g), as, runtime = false)
      case (_, other)                  => other
    }

  /** `m` with each copy's facts taken from its original's. */
  private def memory(m: MemoryTable, names: List[String]): MemoryTable =
    val of = names.filter(n => origin(n) != n).map(n => n -> origin(n))
    def add[V](table: Map[String, V]) = table ++ of.flatMap((c, o) => table.get(o).map(c -> _))
    MemoryTable(add(m.allocations), add(m.escapes), add(m.forks), add(m.framed))

/** The merge of [[Regions]]' copies: the classes of functions that are the same code, refined until stable. */
final private case class Merge(fns: List[Fn], borrowed: Map[String, Set[Int]], members: Map[String, List[String]])

private object Merge:

  def apply(fns: List[Fn], borrowed: Map[String, Set[Int]], origin: String => String): Merge =
    val lent = (f: String) => borrowed.getOrElse(f, Set.empty[Int])
    val classes = refine(numbered(fns.map(f => f.name -> (origin(f.name), lent(f.name)))), fns)
    val groups = fns.map(_.name).groupBy(classes)
    val names = groups.values.toList.flatMap { members =>
      val keep = members.find(m => origin(m) == m).getOrElse(members.min)
      members.map(_ -> keep)
    }.toMap
    val survivors = names.values.toSet.filter(n => origin(n) != n && !Consume.lending(n)).toList.sorted
    val renamed = survivors.groupBy(n => (origin(n), lent(n))).toList.flatMap { case ((o, b), ns) =>
      ns.zipWithIndex.map((n, i) => n -> s"$o#b[${b.toList.sorted.mkString(",")}${if i == 0 then "" else s";$i"}]")
    }.toMap
    val to = (g: String) => names.get(g).map(n => renamed.getOrElse(n, n)).getOrElse(g)
    val kept = fns.filter(f => names.get(f.name).contains(f.name))
    Merge(
      kept.map(f => f.copy(name = to(f.name), body = Regions.retarget(f.body, to))),
      kept.map(f => to(f.name) -> lent(f.name)).toMap,
      names.toList.groupMap((_, k) => to(k))(_._1)
    )

  /** Each key's class, numbered. */
  private def numbered[K](keys: List[(String, K)]): Map[String, Int] =
    val ids = keys.map(_._2).distinct.zipWithIndex.toMap
    keys.map((n, k) => n -> ids(k)).toMap

  /** `cls` split by the classes of each function's callees, in order, until no class splits. */
  @annotation.tailrec
  private def refine(cls: Map[String, Int], fns: List[Fn]): Map[String, Int] =
    val next = numbered(fns.map(f => f.name -> (cls(f.name), Regions.direct(f.body).map(g => cls.getOrElse(g, -1)))))
    if next.values.toSet.size == cls.values.toSet.size then cls else refine(next, fns)
