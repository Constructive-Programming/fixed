package fixed.backend

import scala.collection.mutable

import fixed.backend.Frames.{Facts, Use}

/** Frame cells that borrow (`spec/memory_management.md` Rule MM4.2, case 1): a cell that lives no longer than its function,
  * but that [[Frames]] leaves on the heap because it holds a counted reference. It goes to the function's own area and
  * holds the reference without a count, a loan, where the reference surely outlives the cell and all that is read from it.
  *
  * Only in a program whose every caller is in sight, a source program or what a final link compiles whole: a package
  * cannot see who calls it. `fip fn`s, what they reach and the lanes of a `par` neither build such a cell nor take one.
  * Nothing here changes a layout, the runtime or the code of a program that has no such cell.
  *
  * The cells of a function that hold one another stand or fall together, a nest. Its holders are the variables with one of
  * its cells or a part of one, loans and their parts included. A nest lends if:
  *   - its holders are only read, `match`ed, stored whole in a cell of the nest, or passed to a parameter that the callee
  *     borrows and treats the same ([[Node.Reads]]);
  *   - each reference that it borrows is used again after every use of a holder, on every path, so that [[Rc]] has not
  *     dropped it yet and lending keeps nothing alive for longer; or the function itself borrows it.
  *
  * A parameter that is in the way because its function owns it becomes borrowed ([[Node.Lent]]), if every call, a
  * `handle`'s included, passes a value that outlives the call: one that the caller borrows or uses again on every path, a
  * cell of a frame, or a static one. So the call frees it no later than before.
  *
  * Each question is asked once, and only if a nest depends on it: an answer is no, or the other questions that have to be
  * answered yes too. A no then spreads to all that depend on it.
  */
private[backend] object Loans:

  private enum Node:

    /** The nest of function `f` with the cell `x`, its first. */
    case Nest(f: String, x: String)

    /** Parameter `i` of `f`, borrowed, may get a cell that borrows. */
    case Reads(f: String, i: Int)

    /** Parameter `i` of `f` may become borrowed. */
    case Lent(f: String, i: Int)

  /** `placed` with the cells that borrow, and `borrowed` with the parameters that became so. `fns`: the functions as
    * [[Frames]] got them; `judged`: those that `fip fn`s reach.
    */
  def apply(
      fns: List[Fn],
      placed: Frames,
      borrowed: Consume.Borrowed,
      memory: MemoryTable,
      judged: => Set[String]
  ): (Frames, Consume.Borrowed) =
    val some = fns.flatMap(f => candidates(f, placed, memory).map(f.name -> _)).toMap
    if some.isEmpty then (placed, borrowed)
    else
      val kept = some -- judged
      if kept.isEmpty then (placed, borrowed) else Search(placed, borrowed, fns, kept, judged).result

  /** The cells of `f` that live no longer than it and are on the heap, if one of them holds a reference. */
  private def candidates(f: Fn, placed: Frames, memory: MemoryTable): Option[Set[String]] =
    val framed = memory.framed.getOrElse(f.name, Set.empty)
    if framed.isEmpty || Forks.lane(f.name) then None
    else
      val cells = Core.lets(f.body).collect {
        case (x, Rhs.Con(_, as))
            if as.nonEmpty && x.ctype == CType.Boxed && framed(x.name) && placed.area(f.name, x.name).isEmpty =>
          x.name -> as.exists(_.tpe.refs)
      }
      Option.when(cells.exists(_._2))(cells.map(_._1).toSet)

  /** What is used after each point of a function, by every path from there. One walk from the end: each `let` has what the
    * rest of its branch uses, then what follows the branches around it. A path that fails uses what it reaches, no more.
    */
  final private class After(body: Expr):
    private val points = mutable.HashMap.empty[String, List[List[Set[String]]]]
    private val bound = mutable.HashMap.empty[String, List[List[Set[String]]]]

    private def at(names: Iterable[String], after: List[Set[String]]): Unit =
      names.foreach(n => points.updateWith(n)(ps => Some(after :: ps.getOrElse(Nil))))

    private def go(e: Expr, outer: List[Set[String]]): Set[String] =
      e match
        case Expr.Ret(a) =>
          val here = named(List(a))
          at(here, outer)
          here.toSet
        case Expr.Let(x, rhs, b) =>
          val rest = go(b, outer)
          val inside = Core.branches(rhs).map(go(_, rest :: outer))
          val always = inside.reduceOption(_ & _).getOrElse(Set.empty)
          at(List(x.name), rest :: outer)
          bound(x.name) = (rest :: outer) :: bound.getOrElse(x.name, Nil)
          val here = rhs match
            case _: Rhs.Needs           => Nil
            case Rhs.Reuse(_, _, fs, _) => named(fs)
            case _                      => named(Core.atoms(rhs))
          at(here, always :: rest :: outer)
          rest ++ always ++ here
        case Expr.Dup(_, b)  => go(b, outer)
        case Expr.Drop(_, b) => go(b, outer)

    go(body, Nil)

    private def named(as: List[Atom]): List[String] = as.flatMap(Core.vars).map(_.name)

    /** Whether `y` is used on every path after `x` is bound. */
    def follows(y: String, x: String): Boolean = bound.getOrElse(x, Nil).forall(_.exists(_(y)))

    /** Whether `y` is used after every use of `x`, its binding included, on every path. */
    def outlives(y: String, x: String): Boolean = points.getOrElse(x, Nil).forall(_.exists(_(y)))

  final private class Search(
      placed: Frames,
      borrowed: Consume.Borrowed,
      fns: List[Fn],
      cells: Map[String, Set[String]],
      judged: Set[String]
  ):
    private val facts = mutable.HashMap.empty[String, Facts]
    private val byName = fns.map(f => f.name -> f).toMap
    private def factsOf(f: String) = facts.getOrElseUpdate(f, Facts(byName(f)))
    private val after = mutable.HashMap.empty[String, After]
    private def afterOf(f: String) = after.getOrElseUpdate(f, After(byName(f).body))
    private val parts = mutable.HashMap.empty[(String, Option[Int]), Set[String]]
    private val statics = mutable.HashMap.empty[String, Set[String]]
    private val reused = mutable.HashMap.empty[String, Set[String]]
    private def reusedIn(f: String) = reused.getOrElseUpdate(f, Results.reused(byName(f).body).map(_.name))
    private val opens = mutable.HashMap.empty[String, Set[String]]

    /** The variables of `f` with a reference of a type that the code does not know, with several, or with a hole. */
    private def openIn(f: String): Set[String] =
      opens.getOrElseUpdate(
        f,
        Core.lets(byName(f).body).collect { case (x, _) if followed(x) && x.ctype != CType.Boxed => x.name }.toSet
      )
    private lazy val unseen = Core.indirectEntries(fns) + "main"
    private lazy val growing = Consume.growing(fns)

    /** The calls of each function: the caller, the variable bound and the arguments. */
    private lazy val sites: Map[String, List[(String, String, List[Atom])]] =
      fns.flatMap(f => Regions.calls(f.body).map((x, g, as) => g -> (f.name, x, as)))
        .groupMap(_._1)(_._2)

    private def owned(f: String, i: Int): Boolean = !borrowed.get(f).exists(_(i))

    /** The variables of `f` that are its parameter `i` or a part of it, or with none those it borrows. */
    private def partsOf(f: String, i: Option[Int]): Set[String] =
      parts.getOrElseUpdate(
        (f, i),
        Consume.lentVars(byName(f), i.fold(borrowed.getOrElse(f, Set.empty))(Set(_))).map(_.name)
      )

    /** The variables of `f` with a static cell. */
    private def staticIn(f: String): Set[String] = statics.getOrElseUpdate(f, Rc.statics(byName(f).body))

    /** The nest of each cell of `f`, by its first: cells of which one is stored in the other, under any name. */
    private val nests = mutable.HashMap.empty[String, Map[String, Set[String]]]
    private def nestsOf(f: String): Map[String, Set[String]] =
      nests.getOrElseUpdate(
        f, {
          val fs = factsOf(f)
          val mine = cells.getOrElse(f, Set.empty)
          val leader = mutable.HashMap.empty[String, String]
          @annotation.tailrec
          def find(x: String): String =
            leader.get(x) match
              case Some(up) if up != x =>
                leader.get(up).foreach(leader(x) = _)
                find(up)
              case _ => x
          fs.defs.foreach { (z, _) =>
            if mine(z) then
              for
                v <- fs.content(z)
                x <- whole(f, v) if mine(x)
              do leader(find(x)) = find(z)
          }
          mine.groupBy(find)
        }
      )
    private def nestOf(f: String, x: String): Option[String] =
      nestsOf(f).collectFirst { case (first, xs) if xs(x) => first }

    /** The cells that `v` is one of, itself and not a part of one, and what else it may be. */
    private def whole(f: String, v: String): Set[String] =
      def from(z: String): List[String] = factsOf(f).defs.get(z) match
        case Some(Rhs.Move(a))                     => Frames.vars(List(a))
        case Some(r @ (_: Rhs.If | _: Rhs.Switch)) => Frames.vars(Core.branches(r).map(Core.result))
        case _                                     => Nil
      Core.closure(Set(v), from).filter(from(_).isEmpty)

    /** What must hold for `n` to, or none if it does not. */
    private def needs(n: Node): Option[Set[Node]] =
      n match
        case Node.Nest(f, first) => nest(f, nestsOf(f)(first))
        case Node.Reads(f, i)    => reading(f, i).map(_ ++ Option.when(owned(f, i))(Node.Lent(f, i)))
        case Node.Lent(f, i)     => lent(f, i)

    private def all(of: Iterable[Option[Set[Node]]]): Option[Set[Node]] =
      of.foldLeft(Option(Set.empty[Node]))((acc, one) => acc.flatMap(a => one.map(a ++ _)))

    /** What the uses of `holders` in `f` need, all of them reads but for those that `other` has an answer for. */
    private def uses(f: String, holders: Set[String])(other: (String, Use) => Option[Set[Node]]): Option[Set[Node]] =
      val fs = factsOf(f)
      if holders.exists(z => reusedIn(f)(z) || openIn(f)(z)) || !fs.only(holders, holders ++ staticIn(f)) then None
      else
        all(holders.toList.flatMap(z => fs.usesOf(Set(z)).map(z -> _)).distinct.map {
          case (_, Use.Into(_) | Use.Read)                                   => Some(Set.empty)
          case (_, Use.Arg(g, i, _)) if byName.contains(g) && !Forks.lane(g) =>
            Some(Set(Node.Reads(g, i)))
          case (z, use) => other(z, use)
        })

    /** Nothing in `f` keeps parameter `i` or a part of it, but for cells of nests, which borrow it. */
    private def reading(f: String, i: Int): Option[Set[Node]] =
      val p = byName(f).params(i)
      if p.ctype != CType.Boxed || judged(f) then None
      else
        uses(f, factsOf(f).group(Set(p.name))) {
          case (_, Use.In(x)) => nestOf(f, x).map(n => Set(Node.Nest(f, n)))
          case _              => None
        }

    private def nest(f: String, xs: Set[String]): Option[Set[Node]] =
      val fs = factsOf(f)
      val holders = fs.group(xs)
      val roots = xs ++ staticIn(f)
      val loans = xs.toList.flatMap(fs.content).distinct.filterNot(whole(f, _).forall(roots))

      /** Not a part of a cell of the nest, nor one of its cells on some paths only. */
      def loan(y: String) = !holders(y) && !reusedIn(f)(y)
      val plain = xs.forall(x => fs.defs.get(x).forall(Core.atoms(_).forall(a => !followed(a) || a.tpe == CType.Boxed)))
      if loans.isEmpty || !plain || !loans.forall(loan) || jumps(f, holders) then None
      else
        all(
          uses(f, holders) {
            case (z, Use.In(x)) if xs(x) && whole(f, z).forall(roots) => Some(Set.empty)
            case _                                                    => None
          } :: loans.map(owner(f, _, holders))
        )

    /** Whether a reference or a hole's address may flow through `a`. */
    private def followed(a: Atom): Boolean = a.tpe.refs || a.tpe == CType.Hole

    /** Who keeps `y`, which `f` has, alive for as long as `holders` are used. */
    private def owner(f: String, y: String, holders: Set[String]): Option[Set[Node]] =
      if partsOf(f, None)(y) || holders.forall(afterOf(f).outlives(y, _)) then
        Some(Set.empty)
      else param(f, y)

    /** The parameter that `y` is a part of, if it may become borrowed. */
    private def param(f: String, y: String): Option[Set[Node]] =
      byName(f).params.indices.find(i =>
        byName(f).params(i).ctype == CType.Boxed && owned(f, i) && partsOf(f, Some(i))(y)
      ).map(i => Set(Node.Reads(f, i)))

    /** Whether `f` passes one of `holders` to a call in tail position that leads back to it by calls in tail position alone:
      * the frame would have to outlive the call, and the recursion would not run in constant stack any more. Where a call
      * on the way back is in no tail position, each round keeps a frame already.
      */
    private def jumps(f: String, holders: Set[String]): Boolean =
      factsOf(f).ends.exists((_, rhs, last) =>
        last && Frames.vars(Core.atoms(rhs)).exists(holders) && Core.closure(called(rhs), tails)(f)
      )

    /** The functions that `rhs` itself calls, not in a branch; through a closure or a table, any code that either names. */
    private def called(rhs: Rhs): Set[String] =
      rhs match
        case Rhs.Call(g, _, false)                 => Set(g)
        case Rhs.Catch(g, _)                       => Set(g)
        case _: Rhs.CallClosure | _: Rhs.CallTable => unseen
        case _                                     => Set.empty

    /** The functions that `g` calls in tail position. */
    private def tails(g: String): Set[String] =
      if byName.contains(g) then factsOf(g).ends.collect { case (_, rhs, true) => called(rhs) }.flatten.toSet
      else Set.empty

    /** Every call of `f` passes a parameter `i` that outlives it. */
    private def lent(f: String, i: Int): Option[Set[Node]] =
      if unseen(f) || judged(f) || Forks.lane(f) || growing((f, i)) then None
      else all(sites.getOrElse(f, Nil).map((g, x, as) => passed(g, x, as(i))))

    /** What must hold for argument `a` of the call that binds `x` in `g` to outlive that call. */
    private def passed(g: String, x: String, a: Atom): Option[Set[Node]] =
      Frames.vars(List(a)) match
        case Nil    => Some(Set.empty)
        case v :: _ =>
          lazy val held = whole(g, v).filterNot(staticIn(g))
          if partsOf(g, None)(v) || placed.frame.get(g).exists(_(v)) || staticIn(g)(v) || afterOf(g).follows(v, x) then
            Some(Set.empty)
          else
            nestsOf(g).collectFirst {
              case (n, xs) if held.forall(xs) || factsOf(g).group(xs)(v) => Set(Node.Nest(g, n))
            }
              .orElse(param(g, v))

    /** The frames and the borrowed parameters with every nest that lends. */
    def result: (Frames, Consume.Borrowed) =
      val starts = cells.keys.toList.sorted.flatMap(f => nestsOf(f).keys.map(Node.Nest(f, _)))
      val graph = mutable.HashMap.empty[Node, Option[Set[Node]]]
      @annotation.tailrec
      def ask(todo: List[Node]): Unit =
        todo match
          case Nil                            => ()
          case n :: rest if graph.contains(n) => ask(rest)
          case n :: rest                      =>
            val one = needs(n)
            graph(n) = one
            ask(one.fold(rest)(_.toList ++ rest))
      ask(starts)
      val users = graph.toList.flatMap((n, ms) => ms.toList.flatten.map(_ -> n)).groupMap(_._1)(_._2)

      /** Without the parameters that a round of a loop would have to drop ([[Consume.Jumps]]), and what needs them. */
      lazy val loops = Consume.Jumps(fns)
      @annotation.tailrec
      def settle(refused: Set[Node]): (Set[Node], Consume.Borrowed) =
        val no = Core.closure(refused, users.getOrElse(_, Nil))
        val yes = Core.closure(starts.toSet -- no, n => graph(n).getOrElse(Set.empty))
        val more = yes.collect { case Node.Lent(f, i) => f -> i }.groupMap(_._1)(_._2)
        val now = borrowed ++ more.map((f, at) => f -> (borrowed.getOrElse(f, Set.empty) ++ at))
        val still = if more.isEmpty then now else loops(now)
        val lost = more.toList.flatMap((f, at) => at.filterNot(still(f)).map(Node.Lent(f, _)))
        if lost.isEmpty then (yes, now) else settle(no ++ lost)
      val (yes, now) = settle(graph.collect { case (n, None) => n }.toSet)
      val nested = yes.toList.collect { case Node.Nest(f, n) => f -> nestsOf(f)(n) }.groupMapReduce(_._1)(_._2)(_ ++ _)
      if nested.isEmpty then (placed, borrowed)
      else
        val of = placed.fns.flatMap(f => nested.get(placed.origin(f.name)).map(f.name -> _)).toMap
        val held = nested.map((f, xs) => f -> factsOf(f).group(xs))
        (
          placed.copy(
            areas = placed.areas ++ of.map((f, xs) =>
              f -> (placed.areas.getOrElse(f, Map.empty) ++ xs.map(_ -> Frames.Area.Own))
            ),
            frame = placed.frame ++
              of.map((f, _) => f -> (placed.frame.getOrElse(f, Set.empty) ++ held(placed.origin(f)))),
            borrowing = of
          ),
          now
        )
