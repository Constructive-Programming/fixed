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

  /** The functions of `a`, with the copies its regions need, after [[Consume]]; their borrowed parameters; and `a`'s
    * memory facts with each copy's taken from its original.
    */
  def apply(a: Analysed): (List[Fn], Map[String, Set[Int]], MemoryTable) =
    val byName = a.fns.map(f => f.name -> f).toMap
    val fip = (f: String) => Consume.fip(a, f)
    val indirect = Core.indirectEntries(a.fns)
    val roots = a.fns.map(_.name).filter(fip)
    val copies = roots.flatMap { r =>
      val region = reach(Set(r), byName, g => !fip(g) && !indirect(g)) - r
      val to = (g: String) => if region(g) then s"$g#in[$r]" else g
      (r :: region.toList.sorted).flatMap(byName.get).map(f =>
        (if f.name == r then f else f.copy(name = to(f.name))) -> retarget(f.body, to)
      )
    }
    val retargeted = copies.map((f, body) => f.copy(body = body))
    val rooted = retargeted.filter(f => byName.contains(f.name)).map(f => f.name -> f).toMap
    val program = a.fns.map(f => rooted.getOrElse(f.name, f)) ++ retargeted.filterNot(f => byName.contains(f.name))
    val (consumed, borrowed) = Consume(a.copy(fns = program))
    val merged = Merge(consumed, borrowed, origin)
    (merged.fns, merged.borrowed, memory(a.memory, merged.fns.map(_.name)))

  /** The function a copy is a copy of, or `f`. */
  def origin(f: String): String =
    f.indexOf("#in[") match
      case -1 => f.indexOf("#b[") match
          case -1 => f
          case i  => f.take(i)
      case i => f.take(i)

  /** The functions reachable from `from` by direct calls through functions `through` admits. */
  private def reach(from: Set[String], byName: Map[String, Fn], through: String => Boolean): Set[String] =
    Core.fix(from)(s => s ++ s.flatMap(byName.get).flatMap(g => direct(g.body)).filter(through))

  /** The functions `e` calls directly, a `handle` subject included. */
  private[backend] def direct(e: Expr): List[String] =
    Core.lets(e).collect {
      case (_, Rhs.Call(g, _, false)) => g
      case (_, Rhs.Catch(g, _))       => g
    }

  private[backend] def retarget(e: Expr, to: String => String): Expr =
    Core.mapLets(e) {
      case (_, Rhs.Call(g, as, false)) => Rhs.Call(to(g), as, runtime = false)
      case (_, Rhs.Catch(g, as))       => Rhs.Catch(to(g), as)
      case (_, other)                  => other
    }

  /** `m` with each copy's facts taken from its original's. */
  private def memory(m: MemoryTable, names: List[String]): MemoryTable =
    val of = names.filter(n => origin(n) != n).map(n => n -> origin(n))
    def add[V](table: Map[String, V]) = table ++ of.flatMap((c, o) => table.get(o).map(c -> _))
    MemoryTable(add(m.allocations), add(m.escapes), add(m.forks), add(m.framed))

/** The merge of [[Regions]]' copies: the classes of functions that are the same code, refined until stable. */
final private case class Merge(fns: List[Fn], borrowed: Map[String, Set[Int]])

private object Merge:

  def apply(fns: List[Fn], borrowed: Map[String, Set[Int]], origin: String => String): Merge =
    val lent = (f: String) => borrowed.getOrElse(f, Set.empty[Int])
    val classes = refine(numbered(fns.map(f => f.name -> (origin(f.name), lent(f.name)))), fns)
    val groups = fns.map(_.name).groupBy(classes)
    val names = groups.values.toList.flatMap { members =>
      val keep = members.find(m => origin(m) == m).getOrElse(members.min)
      members.map(_ -> keep)
    }.toMap
    val survivors = names.values.toSet.filter(n => origin(n) != n).toList.sorted
    val renamed = survivors.groupBy(n => (origin(n), lent(n))).toList.flatMap { case ((o, b), ns) =>
      ns.zipWithIndex.map((n, i) => n -> s"$o#b[${b.toList.sorted.mkString(",")}${if i == 0 then "" else s";$i"}]")
    }.toMap
    val to = (g: String) => names.get(g).map(n => renamed.getOrElse(n, n)).getOrElse(g)
    val kept = fns.filter(f => names.get(f.name).contains(f.name))
    Merge(
      kept.map(f => f.copy(name = to(f.name), body = Regions.retarget(f.body, to))),
      kept.map(f => to(f.name) -> lent(f.name)).toMap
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
