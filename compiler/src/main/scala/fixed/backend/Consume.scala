package fixed.backend

/** The backend's use of M10's facts that is not reuse (`docs/plans/phase-3.4-qtt.md` §3.6):
  * demand-`0` parameters are erased from function and calls, and `read` parameters are borrowed
  * (`Rc` neither transfers nor drops them, Rule PR8.2) when some caller keeps the argument live
  * after the call, or borrows it itself. Where every call is the argument's last use, borrowing
  * saves nothing and moves the freeing into a second pass, so the parameter stays owned and the
  * callee frees as it reads. Both apply only to functions called directly: a closure's code is called through `CallClosure`, whose convention
  * is fixed, and `main` is called by the runtime. Arguments are atoms, already evaluated by
  * earlier `Let`s, so erasing one never removes an effect (Rule Q6.1.3). A table entry is called
  * only through its table, so it is as indirect as a closure's code. A `fip fn` never borrows: a caller that
  * keeps the value duplicates it before the call (Rule MM18.3, one body). A loop (a function calling
  * itself in tail position, or several calling each other in tail position) borrows a parameter only where it passes a
  * borrowed value back to it ([[Jumps]]): a traversal of a list its caller keeps then counts nothing per step, and no
  * jump of the loop becomes a call with something to free after it; and the loop that
  * fills an array borrows every parameter it reads and hands on whole ([[Lanes.standing]]): owned, it would be freed at
  * the loop's end, no earlier than the caller frees it. So does a function whose calls of itself may run in lanes, which
  * must change no count they share ([[Forks.standing]]). A lane of a `par` borrows all it is given, whatever its demand,
  * and so does a copy for a source its callers keep ([[Kept]], Rule PR8.2.a).
  */
object Consume:

  /** For each function, its borrowed parameters. */
  private[backend] type Borrowed = Map[String, Set[Int]]

  /** The rewritten functions, each function's borrowed parameter indices (after erasure), and those it may borrow
    * besides: what it only reads, but no caller keeps (Rule PR8.2.c). The rewritten functions do not depend on what is borrowed, so
    * [[Frames]] can place cells first and [[Lending]] add those whose every argument is on a frame ([[onFrames]]).
    */
  def apply(a: Analysed): (List[Fn], Map[String, Set[Int]], Map[String, Set[Int]]) =
    val indirect = Core.indirectEntries(a.fns) + "main"
    val needs = (f: Fn) => if indirect(f.name) then Nil else a.demands.params.getOrElse(f.instance, Nil)
    val erased = this.erased(a.fns, a.demands)
    val reading = (f: Fn) => f.params.indices.filter(i => needs(f).lift(i).exists(readOnly)).toSet
    val jumps = Jumps(a.fns)
    val standing = a.fns.map(f => f.name -> (Lanes.standing(f) ++ Reductions.standing(f) ++ Forks.standing(f))).toMap
    val reads = a.fns.map(f => f.name -> (if fip(a, f.name) && !lending(f.name) then Set.empty else reading(f))).toMap

    /** The parameters no part of which is kept: a part that its value outlasts ([[Results.held]]) makes only these borrowed. */
    val whole =
      a.fns.map(f => f.name -> reads(f.name).filter(needs(f)(_).parts.valuesIterator.forall(_ != Demand.Own))).toMap

    val growing = this.growing(a.fns)
    val unseen = Results.unseen(a.fns)
    val none = a.fns.map(_.name -> Set.empty[Int]).toMap

    /** Borrowed (original) indices, grown to a fixpoint from none, without the `owned` ones. What the fixpoint gives and
      * [[Jumps]] refuses is owned from the start of the next: a loop of several functions borrows a value only once each
      * of them does, so to ask after each step would refuse the first. A [[Kept]] copy borrows its source, which does not
      * count as kept where it passes it on, and what its function borrows, decided from the calls of both.
      */
    @annotation.tailrec
    def grow(lent: Borrowed, owned: Borrowed): Borrowed =
      val lends = Results(a.fns, lent, f => unseen(f) || fip(a, f)).withDefaultValue(Set.empty)
      val handed = a.fns.flatMap { f =>
        val vars = lentVars(f, lent(f.name) -- Kept.borrows(f.name), lends)
        val kept = liveAfter(f.body, vars, lends = lends) ++
          liveAfter(f.body, Results.held(f.body, vars, lends), lends = lends).filter((_, g, i) =>
            whole.get(g).exists(_(i))
          )
        val at = kept.toSet
        val all = if growing.isEmpty then kept else passed(f.body)
        (kept ++ all).map(c => (Kept.origin(c._2), c._3) -> at(c))
      }
      val kept = handed.collect { case (p, true) => p }.toSet
      val ending = handed.collect { case (p, false) => p }.toSet
      val next = a.fns.map(f =>
        f.name ->
          ((
            if DiagnosticRuntime.isPrinter(f.name) then reads(f.name)
            else if lending(f.name) then reads(f.name)
            else
              Kept.borrows(f.name) ++ (if Forks.lane(f.name) then f.params.indices.toSet else Set.empty) ++
                reads(f.name).filter(i =>
                  val p = (Kept.origin(f.name), i)
                  kept(p) && !(growing((f.name, i)) && ending(p)) || standing(f.name)(i)
                )
          ) -- owned(f.name))
      ).toMap
      if next != lent then grow(next, owned)
      else
        val jumping = jumps(lent, lends)
        if jumping == lent then lent else grow(none, owned.map((f, at) => f -> (at ++ (lent(f) -- jumping(f)))))
    val lent = grow(none, none)
    def left(of: Borrowed): Borrowed = a.fns.map { f =>
      val kept = f.params.indices.filterNot(erased(f.name))
      f.name -> kept.zipWithIndex.collect { case (i, j) if of(f.name)(i) => j }.toSet
    }.toMap

    /** Not in a caller of a `fip fn`, which has to own what it gives that one (Rule MM18.3). */
    val spare = a.fns.map(f =>
      f.name ->
        (if Regions.direct(f.body).exists(fip(a, _)) then Set.empty
         else reads(f.name).filterNot(i => lent(f.name)(i) || growing((f.name, i))))
    ).toMap
    val drop =
      (f: String, as: List[Atom]) => as.zipWithIndex.filterNot((_, i) => erased.getOrElse(f, Set.empty)(i)).map(_._1)
    val fns = a.fns.map { f =>
      val params = drop(f.name, f.params).collect { case v: Atom.Var => v }
      f.copy(
        params = params,
        body = unread(calls(f.body, drop), f.params.toSet -- params)
      )
    }
    (fns, left(lent), left(spare))

  /** `lent` with the parameters among `spare` that get a cell on a frame at every call, `framed` ([[Frames]]): the frame
    * frees it, so its owner would only test counts (`spec/memory_management.md` Rule PR8.2.c). Not one that a round of a
    * loop would have to drop ([[Jumps]]).
    */
  def onFrames(fns: List[Fn], lent: Borrowed, spare: Borrowed, framed: Set[(String, Int)]): Borrowed =
    val more = spare.map((f, at) => f -> at.filter(i => framed((f, i)))).filter(_._2.nonEmpty)
    if more.isEmpty then lent
    else Jumps(fns)(lent.map((f, at) => f -> (at ++ more.getOrElse(f, Set.empty))))

  /** The parameters, by function and index, that a text ends in as the first of a concatenation, directly or in a
    * function that it is handed to: owned where some call gives them a text for the last time, though they are only read,
    * since the text may grow in place ([[RuntimeCalls.append]]).
    */
  private[backend] def growing(fns: List[Fn]): Set[(String, Int)] =
    val concat = ("fx_str_concat", 0)

    /** Where each variable that `e` does not use again is handed to. */
    def ends(e: Expr, after: Set[Atom]): List[(Atom, (String, Int))] =
      e match
        case Expr.Let(x, rhs, rest) =>
          val live = after ++ rest.freeVars - x
          val here = rhs match
            case Rhs.Call(g, as, runtime) if !runtime || g == concat._1 => as.zipWithIndex.map((a, i) => (a, (g, i)))
            case _                                                      => Nil
          here.filterNot((a, _) => live(a)) ++ Core.branches(rhs).flatMap(ends(_, live)) ++ ends(rest, after)
        case Expr.Dup(_, b)  => ends(b, after)
        case Expr.Drop(_, b) => ends(b, after)
        case Expr.Ret(_)     => Nil
    val handed =
      for
        f <-
          if Core.calls(fns, concat._1) then fns else Nil
        (a, to) <- ends(f.body, Set.empty)
        i = f.params.indexOf(a) if i >= 0
      yield (f.name, i) -> to
    @annotation.tailrec
    def go(found: Set[(String, Int)]): Set[(String, Int)] =
      val next = found ++ handed.collect { case (p, to) if found(to) => p }
      if next == found then found else go(next)
    go(Set(concat))

  /** The parameters erased from each of `fns` and from its calls: those of demand `0`, but not where it is called
    * indirectly.
    */
  private[backend] def erased(fns: List[Fn], demands: DemandTable): Map[String, Set[Int]] =
    val indirect = Core.indirectEntries(fns) + "main"
    fns.map { f =>
      val needs = if indirect(f.name) then Nil else demands.params.getOrElse(f.instance, Nil)
      f.name -> needs.zipWithIndex.collect { case (n, i) if n.root == Demand.Zero && !witness(f, i) => i }.toSet
    }.toMap

  /** Whether `f` is the one body of a `fip fn`, top-level or nested, or a direct copy of a nested one's code: it
    * owns its parameters whatever its callers keep (Rule MM18.3), so that the code built is the code judged.
    */
  private[backend] def fip(a: Analysed, f: String): Boolean = a.fips.contains(f) || a.nested.contains(Steps.origin(f))

  /** Whether `f` is a `fip fn`'s borrowing copy ([[Lending]]): it borrows every parameter it only reads. */
  private[backend] def lending(f: String): Boolean = f.endsWith(Regions.lend)

  /** The counted parameters of `f` its demand only reads: those a borrowing copy borrows. */
  private[backend] def read(demands: DemandTable, f: Fn): Set[Int] =
    val needs = demands.params.getOrElse(f.instance, Nil)
    f.params.indices.filter(i => f.params(i).ctype.counted && needs.lift(i).exists(readOnly)).toSet

  /** The variables of `f` borrowed when its parameters at `lent` are ([[Results.lentParts]]). */
  private[backend] def lentVars(f: Fn, lent: Set[Int], lends: Results.Lends = Results.none): Set[Atom.Var] =
    Results.lentParts(f.body, lent.map(f.params(_)), lends)

  /** The calls in tail position of functions that lead back to their caller by such calls: jumps, one round of a loop. */
  final private[backend] class Jumps(fns: List[Fn]):
    private val tails = fns.map(f => f.name -> atEnd(f.body)).toMap
    private val back = fns.map(f => f.name -> tails(f.name).map(_._2).toSet).toMap
    private val round = fns.flatMap(f => tails(f.name).collect { case (_, g, as) if leads(g, f.name) => (f, g, as) })

    private def leads(from: String, to: String): Boolean =
      @annotation.tailrec
      def go(queue: List[String], seen: Set[String]): Boolean =
        queue match
          case Nil                  => false
          case `to` :: _            => true
          case f :: rest if seen(f) => go(rest, seen)
          case f :: rest            => go(back.getOrElse(f, Set.empty).toList ++ rest, seen + f)
      go(List(from), Set.empty)

    /** `lent` without the parameters that a round gives a value its caller owns: that would be dropped after the call,
      * which would then not be a jump.
      */
    @annotation.tailrec
    def apply(lent: Borrowed, lends: Results.Lends = Results.none): Borrowed =
      val owned = round.flatMap { (f, g, as) =>
        val vars = lentVars(f, lent(f.name), lends)
        lent.getOrElse(g, Set.empty).filterNot(i => Core.countedVar(as(i)).forall(vars)).map(g -> _)
      }.toSet
      if owned.isEmpty then lent else apply(lent.map((g, at) => g -> at.filterNot(i => owned((g, i)))), lends)

  /** The parameters among `lent` whose argument at each self call in tail position (a jump) is
    * borrowed too: an owned one would be dropped after the call, which would then not be a jump.
    */
  @annotation.tailrec
  private[backend] def inLoop(f: Fn, lent: Set[Int]): Set[Int] =
    val (vars, calls) = (lentVars(f, lent), tailCalls(f.body, f.name))
    val ok = lent.filter(i => calls.forall((_, as) => Core.countedVar(as(i)).forall(vars)))
    if ok == lent then lent else inLoop(f, ok)

  /** Each call `f` makes of itself in tail position: its variable and its arguments. */
  private[backend] def tailCalls(e: Expr, self: String): List[(String, List[Atom])] =
    atEnd(e).collect { case (x, `self`, as) => (x, as) }

  /** Each call in tail position of `e`: its variable, its callee and its arguments. */
  private def atEnd(e: Expr): List[(String, String, List[Atom])] =
    e match
      case Expr.Let(x, Rhs.Call(g, as, false), Expr.Ret(y)) if y == x => List((x.name, g, as))
      case Expr.Let(x, rhs, body)                                     =>
        (if body == Expr.Ret(x) then Core.branches(rhs).flatMap(atEnd) else Nil) ++ atEnd(body)
      case Expr.Dup(_, b)  => atEnd(b)
      case Expr.Drop(_, b) => atEnd(b)
      case Expr.Ret(_)     => Nil

  /** Read, with no exclusive part: a part of a borrowed value is borrowed too ([[Results.lentParts]]). */
  private[backend] def readOnly(n: Need): Boolean = n.root == Demand.Read &&
    !n.parts.valuesIterator.contains(Demand.Excl)

  /** A witness parameter is never erased: `Rc` adds `dup` and `drop` calls through it after demand inference. */
  private def witness(f: Fn, i: Int): Boolean = f.params(i).ctype == CType.Witness

  /** The arguments of direct calls, as (the call's variable, callee, parameter index), that stay live after the
    * call, or are in `after`, or are `lent` there: a borrowed parameter or a part of one, or, inside a branch, a
    * variable live after it or a field the branch reads from one, as `Rc` lends them (Rule PR5.4.a), such as a guard's
    * call on a field of the scrutinee its case reads again. With `holder`, the values each variable is a part of, so
    * are the parts of a value that is one of these ([[Kept]]).
    */
  private[backend] def liveAfter(
      e: Expr,
      lent: Set[Atom.Var],
      holder: Map[Atom.Var, List[Atom.Var]] = Map.empty,
      after: Set[String] = Set.empty,
      lends: Results.Lends = Results.none
  ): List[(String, String, Int)] =
    e match
      case Expr.Let(x, rhs, body) =>
        val live = body.freeVars.map(_.name) - x.name ++ after
        def held(v: Atom.Var): Boolean = live(v.name) || lent(v) || holder.get(v).exists(_.exists(held))
        val here = rhs match
          case Rhs.Call(f, as, false) => kept(x.name, f, as, held)
          case Rhs.Catch(f, as)       => kept(x.name, f, as, held)
          case other                  =>
            val inner = Expr.Let(x, other, Expr.Ret(x))
            val used =
              Expr.Let(x, other, Expr.Ret(Atom.UnitC)).freeVars.filter(v => v.ctype.counted && live(v.name))
            Core.branches(other).flatMap(liveAfter(
              _,
              lent ++ Results.lentParts(inner, used.toSet, lends),
              holder,
              live,
              lends
            ))
        here ++ liveAfter(body, lent, holder, after, lends)
      case Expr.Dup(_, b)  => liveAfter(b, lent, holder, after, lends)
      case Expr.Drop(_, b) => liveAfter(b, lent, holder, after, lends)
      case Expr.Ret(_)     => Nil

  /** The counted arguments of the direct calls in `e`, as [[liveAfter]] gives them. */
  private def passed(e: Expr): List[(String, String, Int)] =
    Regions.calls(e).flatMap((x, g, as) => kept(x, g, as, _ => true))

  private def kept(x: String, f: String, as: List[Atom], held: Atom.Var => Boolean): List[(String, String, Int)] =
    as.zipWithIndex.flatMap((a, i) => Core.countedVar(a).filter(held).map(_ => (x, f, i)))

  /** `e` without the moves of the erased parameters `gone` that nothing reads once the calls dropped them (a
    * slot conversion `step = x` before a call of a known closure's helper whose parameter was erased too).
    */
  private def unread(e: Expr, gone: Set[Atom.Var]): Expr =
    if gone.isEmpty then e
    else
      e match
        case Expr.Let(x, Rhs.Move(v: Atom.Var), body) if gone(v) =>
          val rest = unread(body, gone + x)
          if rest.freeVars.contains(x) then Expr.Let(x, Rhs.Move(v), rest) else rest
        case Expr.Let(x, rhs, body) => Expr.Let(x, rhs.mapBranches(unread(_, gone)), unread(body, gone))
        case Expr.Dup(x, b)         => Expr.Dup(x, unread(b, gone))
        case Expr.Drop(x, b)        => Expr.Drop(x, unread(b, gone))
        case r: Expr.Ret            => r

  private[backend] def calls(e: Expr, drop: (String, List[Atom]) => List[Atom]): Expr =
    Core.mapLets(e) {
      case (_, Rhs.Call(f, as, false)) => Rhs.Call(f, drop(f, as), runtime = false)
      case (_, Rhs.Catch(f, as))       => Rhs.Catch(f, drop(f, as))
      case (_, other)                  => other
    }
