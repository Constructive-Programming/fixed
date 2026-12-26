package fixed.backend

/** Versions of functions for sources their callers keep (`spec/memory_management.md` Rule PR8.2.a): a function that
  * walks a value and builds its result in the value's cells where it holds them alone (`map`) gets a copy
  * `F#kept[<parameters>]` that borrows it, for the calls whose caller holds the argument beyond the call. Such a walk
  * could reuse nothing: the copy counts and tests none of the cells it walks, and builds new ones. A call on the
  * argument's last use calls `F`, which reuses. A function that only reads what a copy gives it, such as the one `map`
  * calls with each element, has a copy for those calls, which counts nothing either.
  *
  * Borrowing is sound for any parameter, as [[Rc]] duplicates what a function takes out of one; [[walks]] says for which
  * it pays. No function a `fip fn` reaches calls a copy, and none that calls a `fip fn` has one: what it moves out of a
  * cell it owns would be a duplicate there, which a `fip fn` does not take (Rule MM18.3).
  */
object Kept:

  /** Parameter `_2` of function `_1`. */
  private type Param = (String, Int)

  /** A function and the parameters a version of it borrows: none for the function itself. */
  private type Version = (String, Set[Int])

  /** How many parameters of a function its copies borrow, the first that pay: so it has at most three copies. */
  private val most = 2

  private val Copy = """(.*)#kept\[([\d,]+)\]""".r

  private def name(v: Version): String =
    if v._2.isEmpty then v._1 else s"${v._1}#kept[${v._2.toList.sorted.mkString(",")}]"

  /** The parameters function `f` borrows as a copy: none where it is not one. */
  def borrows(f: String): Set[Int] =
    f match
      case Copy(_, at) => at.split(",").map(_.toInt).toSet
      case _           => Set.empty

  /** The function `f` is a copy of, or `f`. */
  def origin(f: String): String =
    f match
      case Copy(g, _) => g
      case _          => f

  /** `fns` with the copies, and the calls that go to them. */
  def apply(fns: List[Fn], fip: String => Boolean, demands: DemandTable): List[Fn] =
    val byName = fns.map(f => f.name -> f).toMap
    val erased = Consume.erased(fns, demands)
    val plain = fns.map(f => f.name -> uses(f, erased)).toMap
    val judged = Core.reach(byName.keySet.filter(fip), byName)
    val eligible = fns.filterNot(f => judged(f.name) || Regions.direct(f.body).exists(fip))
    val read = eligible.flatMap(f => Consume.read(demands, f).map(f.name -> _)).toSet
    val walked = walks(eligible.map(f => plain(f.name)))

    /** The parameters that a copy's calls borrow: those that pay, then those their function only reads. */
    val pays = (walked ++ read).groupBy(_._1).values.flatMap(_.toList.sortBy(p => (!walked(p), p._2)).take(most)).toSet

    /** The calls of the functions themselves leave a parameter that is only read to [[Consume]]: borrowed for every
      * caller, a last use would free the value in a second walk.
      */
    val rebuilt = pays -- read

    /** The code of `v`, its calls that keep an argument going to copies, and the copies it calls. A copy's call of its
      * function in tail position stays in the copy: it is a jump (Rule PR7.3.a).
      */
    def version(v: Version): (Fn, Set[Version]) =
      val (f, own) = (byName(v._1), plain(v._1))
      val source = Consume.lentVars(own, if Forks.lane(f.name) then f.params.indices.toSet else v._2)
      val loops = Consume.tailCalls(f.body, f.name).map((x, _) => x -> v)
      val worth = if v._2.isEmpty then rebuilt else pays
      val to = held(own, source).filter((_, g, i) => worth((g, i)))
        .groupMap((x, g, _) => (x, g))(_._3)
        .map { case ((x, g), at) => x -> (g, Consume.inLoop(plain(g), at.toSet)) } ++ loops
      val body = Regions.retargetAt(newCells(f.body, source), (x, g) => to.get(x).fold(g)(name))
      (f.copy(name = name(v), body = body), to.values.toSet)

    def add(done: Map[Version, Fn], v: Version): Map[Version, Fn] =
      if done.contains(v) then done
      else
        val (f, to) = version(v)
        to.foldLeft(done.updated(v, f))(add)
    val made = fns.map(_.name).filterNot(judged).map(_ -> Set.empty[Int]).foldLeft(Map.empty[Version, Fn])(add)
    fns.map(f => made.getOrElse((f.name, Set.empty), f)) ++
      made.toList.filter(_._1._2.nonEmpty).map(_._2).sortBy(_.name)

  /** The arguments `f` holds beyond a direct call, `lent` being borrowed: (the call's variable, callee, index). */
  private def held(f: Fn, lent: Set[Atom.Var]): List[(String, String, Int)] =
    val holder = Core.lets(f.body).collect { case (x, Accessors.Read(o: Atom.Var, _)) => x -> o }.toMap
    Consume.liveAfter(f.body, lent, holder)

  /** `f` with only what counts as a use of a value: not the cell a `Reuse` names, which has given up what it held by
    * then ([[Rc]]), so that a part moved out of it is not held by it, and not an argument [[Consume]] erases.
    */
  private def uses(f: Fn, erased: Map[String, Set[Int]]): Fn =
    def left(g: String, as: List[Atom]) =
      as.zipWithIndex.map((a, i) => if erased.getOrElse(g, Set.empty)(i) then Atom.UnitC else a)
    f.copy(body = Consume.calls(newCells(f.body, _ => true), left))

  /** `e` with a new cell for each reuse of one of `cells`. */
  private def newCells(e: Expr, cells: Atom.Var => Boolean): Expr =
    Core.mapLets(e) {
      case (_, Rhs.Reuse(c: Atom.Var, tag, fs, _)) if cells(c) => Rhs.Con(tag, fs)
      case (_, rhs)                                            => rhs
    }

  /** The parameters that a copy saves counts on: those walked by a recursion, which passes itself a part of the value on
    * the part's last use, and those passed on whole or in part, on the last use, to one.
    */
  private def walks(fns: List[Fn]): Set[Param] =
    val steps = fns.flatMap { f =>
      val kept = held(f, Set.empty).toSet
      f.params.indices.filter(f.params(_).ctype.counted).flatMap { i =>
        val source = Consume.lentVars(f, Set(i))
        Regions.calls(f.body).flatMap((x, g, as) =>
          as.zipWithIndex.collect {
            case (v: Atom.Var, j) if source(v) && !kept((x, g, j)) => ((f.name, i), (g, j), v != f.params(i))
          }
        )
      }
    }
    val next = steps.groupMap(_._1)(_._2)
    val before = steps.groupMap(_._2)(_._1)
    @annotation.tailrec
    def reached(from: List[Param], by: Map[Param, List[Param]], seen: Set[Param] = Set.empty): Set[Param] =
      from match
        case Nil                  => seen
        case p :: rest if seen(p) => reached(rest, by, seen)
        case p :: rest            => reached(by.getOrElse(p, Nil) ::: rest, by, seen + p)
    reached(steps.collect { case (p, q, true) if reached(List(q), next)(p) => p }.distinct, before)
