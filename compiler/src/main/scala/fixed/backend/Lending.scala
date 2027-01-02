package fixed.backend

/** The borrowing copies of `fip fn`s (the owner's ruling on 62-5): a `fip fn` that only reads a parameter gets a copy
  * `F#lend` that borrows it, for the callers that keep the argument, which then pass it with no `dup`; a caller on its
  * last use calls the owning body. A copy is kept only where some call goes to it and it is itself free of every
  * violation, judged as a `fip fn` on its region; where it is not, its callers are refused as before (Rule MM18.3).
  */
object Lending:

  /** An analysis with its regions ([[Regions]]) built and placed, its reference-counted code, and which functions of that
    * lend their result, with the parameters it is a part of ([[Results]]).
    */
  final case class Prepared(
      a: Analysed,
      built: Regions.Built,
      placed: Frames,
      counted: List[Fn] = Nil,
      lends: Map[String, Set[Int]] = Map.empty.withDefaultValue(Set.empty)
  ):
    def lent(f: String): Set[Int] = built.borrowed.getOrElse(placed.origin(f), Set.empty)
    def version(f: String): String = Regions.origin(placed.origin(f))

  /** `exported`: the functions other packages call; `loans`: whether a frame cell may borrow ([[Loans]]);
    * `frameReuse`: whether one may go to a function that rebuilds it in place ([[Frames]]).
    */
  def apply(
      x: Analysed,
      frames: Boolean,
      exported: Set[String] = Set.empty,
      loans: Boolean = true,
      frameReuse: Boolean = true
  ): Prepared =
    def prepare(lending: Set[String], routed: Set[(String, String)]): Prepared =
      val regions = Regions(x, lending, routed)
      val y = x.copy(fips = regions.fips)
      val first =
        if frames then Frames(regions.fns, regions.memory, exported, regions.fips.keySet, frameReuse)
        else Frames.none(regions.fns)
      val borrowed = Consume.onFrames(regions.fns, regions.borrowed, regions.spare, first.framed)
      val byName = regions.fns.map(f => f.name -> f).toMap

      /** Whether every caller is in sight: no package's code, which others call and a link does not compile again. */
      val whole = x.pkg.isEmpty && exported.isEmpty && byName.contains("main")
      val (placed, lent) =
        if frames && loans && whole then
          Loans(regions.fns, first, borrowed, regions.memory, Core.reach(regions.fips.keySet, byName))
        else (first, borrowed)
      Backend.counted(Prepared(y, regions.copy(borrowed = lent), placed), exported)

    @annotation.tailrec
    def settle(lending: Set[String]): Prepared =
      val first = prepare(lending, Set.empty)
      if lending.isEmpty then first
      else
        val sites = FipCalls.kept(first).filter(s => lending(s._3))
        val routed = sites.flatMap { (c, v, _) =>
          val fn = first.placed.origin(c)
          first.built.members.getOrElse(fn, List(fn)).map(_ -> v)
        }
        val second = prepare(lending, routed)
        val used = sites.map(_._3)
        val dropped = lending.filter(l => !used(l) || !free(second, l + Regions.lend))
        if dropped.isEmpty then second else settle(lending -- dropped)

    settle(Regions.lenders(x))

  /** Whether borrowing copy `l` of `p` counts nothing, allocates nothing and refuses no call in what it reaches. */
  private def free(p: Prepared, l: String): Boolean =
    val one = p.a.copy(fips = p.a.fips.filter(_._1 == l))
    FipHeap(one, p.placed).isEmpty && FipCheck.counts(one, p.counted).isEmpty &&
    FipCalls.within(one, p, l).isEmpty
