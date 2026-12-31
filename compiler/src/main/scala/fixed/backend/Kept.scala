package fixed.backend

/** Versions of functions for sources their callers keep (`spec/memory_management.md` Rule PR8.2.a): a function that
  * walks a value and builds its result in the value's cells where it holds them alone (`map`) gets a copy
  * `F#kept[<parameters>]` that borrows it, for the calls whose caller holds the argument beyond the call. Such a walk
  * could reuse nothing: the copy counts and tests none of the cells it walks, and builds new ones. A call on the
  * argument's last use calls `F`, which reuses. A function that only reads what a copy gives it, such as the one `map`
  * calls with each element, has a copy for those calls, which counts nothing either.
  *
  * Lanes may change no count of a value they share (Rule MM17.1), so what shares one calls a copy wherever that spares
  * the count ([[lendableIn]]), not only where it saves work: a lane of a `par`, a loop that fills an array, a function whose
  * calls of itself are sides of a fork, and every copy, which one of these may have called.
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

  /** How many parameters of a function its copies borrow because it pays, the first that do. */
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

  /** `fns` with the copies, and the calls that go to them. `lanesOnly`: only the copies that lanes need, without
    * which a build mode would refuse a `par` that another takes.
    */
  def apply(fns: List[Fn], fip: String => Boolean, demands: DemandTable, lanesOnly: Boolean): List[Fn] =
    val byName = fns.map(f => f.name -> f).toMap
    val erased = Consume.erased(fns, demands)
    val plain = fns.map(f => f.name -> uses(f, erased)).toMap
    val judged = Core.reach(byName.keySet.filter(fip), byName)
    val eligible = fns.filterNot(f => judged(f.name) || Regions.direct(f.body).exists(fip))
    val read = eligible.flatMap(f => Consume.read(demands, f).map(f.name -> _)).toSet
    val owns = eligible.map(f => plain(f.name))

    /** Those that a function lends its result out of, once it borrows all it is given ([[Results]]). */
    val lends = {
      val unseen = Results.unseen(fns)
      Results(owns, f => byName(f).params.indices.toSet, f => fip(f) || unseen(f)).withDefaultValue(Set.empty)
    }
    val walked = if lanesOnly then Set.empty else walks(owns, lends)

    /** The parameters that a copy's calls borrow: those that pay, then those their function only reads. */
    val pays = (if lanesOnly then Set.empty else walked ++ read).groupBy(_._1).values.flatMap(_.toList.sortBy(p =>
      (!walked(p), p._2)
    ).take(most)).toSet

    /** The calls of the functions themselves leave a parameter that is only read to [[Consume]]: borrowed for every
      * caller, a last use would free the value in a second walk.
      */
    val rebuilt = pays -- read
    val lendable = lendableIn(owns, _ => true, lends)

    /** Those that a call of the function itself leaves uncounted all the way down: the function reads them, and so does
      * whatever it passes them or a part of them to, no text among them may grow in it ([[Consume.growing]]), and no round
      * of a loop gives it a value of its own for one. No copy is needed to lend one.
      */
    val rounds = Consume.Jumps(owns)
    val jumps = (among: Set[Param]) =>
      val lent = among.groupMap(_._1)(_._2)
      rounds(owns.map(f => f.name -> lent.getOrElse(f.name, Set.empty)).toMap).toList.flatMap((f, at) =>
        at.map(f -> _)
      ).toSet
    val settled = Core.fix(read -- Consume.growing(owns))(among => lendableIn(owns, jumps(among), lends))

    /** The parameters that every call of a function lends it, which its lanes would share: those it only passes on, and
      * does not return, as a loop does the array that it fills.
      */
    val stay = lendableIn(owns, _ => true, Results.none)
    val always = eligible.map { f =>
      val again = Regions.calls(f.body).filter(_._2 == f.name).map(_._3)
      val forks = Forks.standing(f).filter(i => again.forall(_(i) == f.params(i)))
      f.name -> (Lanes.standing(f) ++ Reductions.standing(f) ++ forks).filter(i => (stay -- settled)((f.name, i)))
    }.toMap.withDefaultValue(Set.empty)

    /** The code of `v`, its calls that keep an argument going to copies, and the copies it calls. A copy's call of its
      * function in tail position stays in the copy: it is a jump (Rule PR7.3.a). Only where it gives a value of its own
      * for one that the copy borrows, it leaves for the version that owns it.
      */
    def version(v: Version): (Fn, Set[Version]) =
      val (f, own) = (byName(v._1), plain(v._1))
      val source = Consume.lentVars(own, if Forks.lane(f.name) then f.params.indices.toSet else v._2, lends)
      val loops = Consume.tailCalls(f.body, f.name).map((x, _) => x -> (f.name, Consume.inLoop(own, v._2)))
      val shares = Forks.lane(f.name) || Lanes.loop(f).isDefined || Reductions.standing(f).nonEmpty ||
        Forks.standing(f).nonEmpty
      val worth = if v._2.isEmpty then rebuilt else pays
      val spares = if v._2.nonEmpty then lendable else if shares then lendable -- settled else Set.empty
      val kept = held(own, source, lends).groupMap((x, g, _) => (x, g))((_, g, i) => (g, i))
      val to = Regions.calls(f.body).map { (x, g, _) =>
        val (at, rest) = kept.getOrElse((x, g), Nil).partition(worth)
        val lent = (at ++ rest).filter(spares)
        val walk = if at.isEmpty then Set.empty else Consume.inLoop(plain(g), at.map(_._2).toSet)
        x -> (g, walk ++ lent.map(_._2) ++ always(g))
      }.toMap ++ loops
      val body = Regions.retargetAt(newCells(f.body, source), (x, _) => name(to(x)))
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
  private def held(f: Fn, lent: Set[Atom.Var], lends: Results.Lends): List[(String, String, Int)] =
    Consume.liveAfter(f.body, lent, Results.holders(f.body, lends), lends = lends)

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

  /** Each counted parameter of `f`, with the variables that hold it or a part of it. */
  private def sources(f: Fn, lends: Results.Lends): List[(Int, Set[Atom.Var])] =
    f.params.indices.toList.filter(f.params(_).ctype.counted).map(i => i -> Consume.lentVars(f, Set(i), lends))

  /** The parameters whose value a version that borrows them leaves as it is: it reads them and their parts, and passes
    * them only to such parameters and to functions of the runtime that borrow them (Rule PR8.2.b). One that is stored,
    * or given to code that is not known would be duplicated there, and one that is returned, but where the function lends
    * its result out of this parameter alone. The greatest such set `among` those given.
    */
  private def lendableIn(fns: List[Fn], among: Param => Boolean, lends: Results.Lends): Set[Param] =
    val passed = fns.flatMap { f =>
      val lets = Core.lets(f.body)
      sources(f, lends).flatMap { (i, source) =>
        val takes = (as: List[Atom]) => as.flatMap(Core.vars).exists(source)
        val own = lets.filterNot((x, _) => source(x)).flatMap((_, rhs) => Core.branches(rhs))
        val kept = takes((if lends(f.name) == Set(i) then own else f.body :: own).flatMap(FipHeap.tails)) ||
          lets.exists((_, rhs) =>
            rhs match
              case _: Rhs.If | _: Rhs.Switch | _: Rhs.Catch | _: Rhs.Prim | Accessors.Read(_, _) => false
              case Rhs.Call(g, as, runtime) => runtime && takes(RuntimeCalls.args(g, as)._2)
              case other                    => takes(Core.atoms(other))
          )
        val to = Regions.calls(f.body).flatMap((_, g, as) =>
          as.zipWithIndex.filter((a, _) => takes(List(a))).map((a, j) => (a, (g, j)))
        )
        Option.when(!kept && to.forall((a, _) => Core.countedVar(a).isDefined))((f.name, i) -> to.map(_._2))
      }
    }.toMap
    Core.fix(passed.keySet.filter(among))(s => s.filter(passed(_).forall(s)))

  /** The parameters that a copy saves counts on: those walked by a recursion, which passes itself a part of the value on
    * the part's last use, and those passed on whole or in part, on the last use, to one.
    */
  private def walks(fns: List[Fn], lends: Results.Lends): Set[Param] =
    val steps = fns.flatMap { f =>
      val kept = held(f, Set.empty, lends).toSet
      sources(f, lends).flatMap { (i, source) =>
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
