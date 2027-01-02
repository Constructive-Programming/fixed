package fixed.backend

import scala.collection.mutable

import fixed.backend.Atom.Var
import fixed.backend.Expr.Let
import fixed.diagnostics.*
import fixed.source.Span

/** Which calls run in parallel lanes (`spec/quantities.md` Rule Q5.13, `docs/plans/parallel-lanes.md`), and the code that
  * does so. Decided on reference-counted code, as [[Lanes]] is, and by what it asks of a lane. Two kinds of calls are the
  * sides of a fork:
  *   - those a function makes of itself, two or more that do not use each other's results, and what it calls between them: a
  *     tree's `fold`, and a program's own recursions;
  *   - the lanes of a `par` (Rule Q5.13.e.1), each a function of its own that lowering gives a name ([[laneName]]). One that
  *     cannot run in parallel is an error ([[refusals]]).
  *
  * The function with the calls offers them to the runtime's `fx_fork`, and makes itself those that the runtime does not take,
  * because the threads have work enough or the calls are too short. If a side may lead back to the fork, the function stays
  * as it is and gets a second version, `f#lanes`, that every other function calls, and so does each function on the way
  * back. Only the second versions fork, and their sides call second versions; what the runtime does not take is a call of
  * `f`: from there on the code is the sequential one. A side that another thread runs builds a result for an area of the
  * caller in one of its own, which the runtime links in (Rule MM17.1).
  */
private[backend] object Forks:

  /** As many sides as the runtime's `MAX_SIDES`; a call after them is an ordinary one. */
  private val most = 8

  /** The runtime call before the call of a function whose sides, where one fails, are all to be done again: the next fork
    * then gives the highest value for each result, and so it does where it runs nothing ([[Reductions]]).
    */
  val retried = "fx_runs"

  /** The name of the `n`th function lowered, for a lane of the `par` at offset `at`, or for the `tabulate` or the `fold`
    * after it, whose steps are the lanes: then `kind` is [[steps]] or [[folds]], else empty.
    */
  def laneName(at: Int, n: Int, kind: String): String = s"par.$at.$kind$n"
  val steps = "steps"
  val folds = "folds"

  /** Whether the steps of what lane `f` is are the lanes: of a `tabulate`, or of a `fold`. */
  def steps(f: String): Boolean = is(f, steps) || folds(f)
  def folds(f: String): Boolean = is(f, folds)
  private def is(f: String, kind: String) = lane(f) && f.startsWith(kind, par(f).length + 1)

  /** Whether `f` is a lane of a `par`, or a copy of one: `par` is a keyword, so no name of a program starts so. */
  def lane(f: String): Boolean = f.startsWith("par.")

  /** The `par` that lane `f` is of. */
  private def par(f: String): String = f.take(f.indexOf('.', "par.".length))

  /** The IR of `dup` or `drop` (`op`) of a value that only its witness says the type of. */
  private def slot(op: String, flat: Boolean): String =
    s"define internal void @\"fx::slot:$op\"(ptr %w, i64 %v) alwaysinline {\n  %k = load i64, ptr %w\n" +
      "  %r = icmp ne i64 %k, 0\n  br i1 %r, label %ref, label %end\nref:\n" +
      s"  call void ${
          if flat then s"@fx_slot_$op(i64 %v, ptr %w)" else s"@fx_ref_$op(i64 %v)"
        }\n  br label %end\nend:\n  ret void\n}\n"

  /** Whether `f` is the read of a side's result, whose first argument is the fork's. */
  def reads(f: String): Boolean = f.startsWith("fx::side:")

  /** A call that is a side, bound to `x`, and the steps before it that it needs or that would fail first. `ahead`: a
    * failure of it does not count until the function has come to the call, which then runs again: something before it that
    * it does not wait for may fail, or a step only says that it does.
    */
  final private case class Side(steps: List[(Var, Rhs)], call: Rhs.Call, x: Var, ahead: Boolean = false)

  /** The sides of a fork; and where the search for more ended before the last call of the function, with why, and whether a
    * call of a function in that place would be one of the sides (`apart`).
    */
  final private case class Found(sides: List[Side], stop: Option[(Var, String)] = None, apart: Boolean = false)

  /** The program with the second versions, `second` of each function that has one, those that cannot abort (`total`),
    * and the IR of the calls that forks make of the runtime (`offers`), with the functions that the IR of each calls
    * (`leads`).
    */
  final case class Built(
      placed: Frames,
      counted: List[Fn],
      total: Set[String],
      second: Map[String, String] = Map.empty,
      offers: Map[String, String] = Map.empty,
      leads: Map[String, List[String]] = Map.empty
  ):
    /** What runs of this where `roots` are called from outside: the functions they reach, and the forks in those. */
    def from(roots: Set[String]): Built =
      val to = counted.map { f =>
        val forks = Core.lets(f.body).collect { case (_, Rhs.Call(g, _, true)) if leads.contains(g) => g }
        f.name -> (Core.callees(f.body) ++ forks.flatMap(leads), forks)
      }.toMap
      val run = Core.fix(roots)(s => s ++ s.flatMap(to.get(_).toList.flatMap(_._1)))
      val made = run.flatMap(to.get(_).toList.flatMap(_._2))
      val offered = offers.filter((g, _) => !leads.contains(g) || made(g))
      copy(counted = counted.filter(f => run(f.name)), offers = offered)

  /** Why the call of `side` in `f` waits for what stands `between` though it reads none of that: it, or one of the steps
    * it runs first, relies on what an earlier one states ([[Needs]]), or it is of code that [[apart]] took
    * out and no lane may run.
    */
  private def stays(check: Lanes.Check, f: Fn, between: List[(Var, Rhs)], side: Side): Option[String] =
    if Needs.Of(f).wait(between, side.steps, side.x) then
      Some("its next call of itself relies on what an earlier one states")
    else
      check.byName.get(side.call.fn).filter(_.name.contains(part))
        .flatMap(check.why(_, None, Some(side.call.args)).refused)
        .map(why => s"an `if` or a `match` between its calls of itself is not for lanes: $why")

  /** What the name of a function that [[apart]] makes has. */
  private val part = ":if."

  /** A call in a function, bound to `x`, of `loop`, a function that calls itself more than once on a path; and why it
    * stays sequential, if so.
    */
  def calls(p: Lending.Prepared): Map[String, List[Lanes.Site]] =
    val why = verdicts(p).view.mapValues(v => (v.refused, v.open.values.headOption, None)).toMap
    val check = Lanes.Check(p)
    val lost = p.counted.filterNot(f => why.contains(f.name)).flatMap(f =>
      searched(f, Some(check))(_ == f.name).flatMap(_.stop).headOption
        .map((at, reason) => f.name -> (Some(reason), None, Some(at.name)))
    )
    val all = why ++ lost
    (for
      f <- p.counted
      case (x, Rhs.Call(g, _, false)) <- Core.lets(f.body) if g != f.name
      (refused, open, at) <- all.get(g)
    yield Lanes.Site(f.name, x.name, g, refused, open, at)).groupBy(_.caller)

  /** The lanes of the `par`s in each function, with why one cannot run in parallel. */
  def lanes(p: Lending.Prepared): Map[String, List[Lanes.Site]] =
    val check = Lanes.Check(p)
    val selves = verdicts(p)
    import check.byName

    /** The lanes that the body of `g` calls. */
    def asks(g: Fn) = Regions.calls(g.body).collect { case (x, g, _) if lane(g) => (x, g) }

    /** Those after it that wait behind a boundary, for the release of what an earlier lane made ([[CleanupPlacement.inTurn]]). */
    def behind(g: Fn): List[(String, String)] =
      Core.lets(g.body).collect { case (_, Rhs.Catch(h, _)) => h }.flatMap(byName.get).flatMap(h =>
        asks(h) ++ behind(h)
      )
    p.counted.map { f =>
      val asked = asks(f)
      val alone = (asked ++ behind(f)).groupBy((_, g) => par(g)).filter(_._2.sizeIs < 2).keySet
      val found = pars(f, check).flatMap(_.map(s => s.x.name -> s)).toMap
      f.name -> asked.filter((_, g) => steps(g) || !alone(par(g))).map((x, g) =>
        if folds(g) then Lanes.Site(f.name, x, g, Reductions.refused(p, g, selves))
        else if steps(g) then Lanes.Site(f.name, x, g, filling(g, check))
        else
          found.get(x).fold(
            Lanes.Site(f.name, x, g, Some("something must run between the lanes, such as the release of a resource"))
          ) { s =>
            val v = judged(check, byName(g), s)
            Lanes.Site(f.name, x, g, v.refused, v.open.values.headOption)
          }
      )
    }.filter(_._2.nonEmpty).toMap

  /** `E113` for each lane of a `par` that cannot run in parallel, in the functions that a program runs: it has the shared
    * version of a generic function also where every call goes to a clone, whose types and callbacks are known.
    */
  def refusals(p: Lending.Prepared): List[Diagnostic] =
    val run = Core.running(p.counted)
    val calls =
      p.counted.filter(f => run(f.name)).flatMap(f => Regions.calls(f.body).map((x, g, _) => g -> (x, f.name)))
        .groupMap(_._1)(_._2)

    /** The calls in the program that lead to one of `from`, functions of the prelude or members that the compiler made:
      * none for the shared version of a member that a package has beside the one its calls run.
      */
    def outside(from: List[String], seen: Set[String]): List[Span] =
      val (own, library) =
        from.flatMap(calls.getOrElse(_, Nil)).map((x, f) => p.a.spans(x) -> f).partition((at, _) => program(at))
      val more = library.map(_._2).distinct.filterNot(seen)
      own.map(_._1) ++ (if more.isEmpty then Nil else outside(more, seen ++ more))
    def program(at: Span) = at != Span.NoSpan && !at.file.exists(_.library) && !p.a.clauses(at)
    def places(s: Lanes.Site): List[(Span, String)] =
      val at = p.a.spans(Steps.origin(Regions.origin(s.loop)))
      val call = p.a.spans(s.x)
      if program(at) then List(at -> "a lane of `par`")
      else
        (if program(call) then List(call) else outside(List(s.caller), Set(s.caller))).map(_ -> "a lane of this call")
    lanes(p).filter((f, _) => run(f)).values.flatten.flatMap(s =>
      for
        why <- s.refused.toList
        (at, what) <- places(s)
      yield Diagnostic(
        Severity.Error,
        DiagCode.E113,
        at,
        s"$what cannot run in parallel: $why",
        Some(
          "a lane may read what is made outside it, and give back a part of it, but not keep a part of it in what it makes"
        )
      )
    ).toList.distinct.sortBy(_.span.start)

  /** Why the steps of a `tabulate` that `par` stands before, and `lane` calls, cannot run in parallel: the first reason of
    * the loops that it runs to fill an array (Rule Q5.13.e.2).
    */
  private def filling(lane: String, check: Lanes.Check): Option[String] =
    val reached = Core.fix(Set(lane))(fs =>
      fs ++ fs.flatMap(check.byName.get).filter(Lanes.loop(_).isEmpty).flatMap(f => Regions.direct(f.body))
    )
    reached.toList.sorted.flatMap(check.byName.get).flatMap(f =>
      Lanes.loop(f).map(l => check.why(f, Some(l.array)).refused)
    ) match
      case Nil => Some("it fills no array in one loop")
      case all => all.flatten.headOption

  /** What lanes may do with `g`, a lane of a `par` that `s` calls. The parent makes the references it gives before the
    * fork, so `s` has no steps of its own then: its arguments are what the parent has.
    */
  private def judged(check: Lanes.Check, g: Fn, s: Side): Lanes.Verdict =
    if s.steps.isEmpty then check.lane(g, s.call.args) else check.why(g, None, Some(s.call.args))

  /** The name of the version of lane `g` whose parent makes the references `gifts` for it. */
  private def givenName(g: String, gifts: Map[Int, Int]): String =
    if gifts.isEmpty then g else s"$g#given${gifts.keys.toList.sorted.mkString(".")}"

  /** `f`, a lane, without the `dup`s of its parameters `gifts`, which its parent does. */
  private def passing(f: Fn, gifts: Map[Int, Int]): Fn =
    val names = Core.lets(f.body).foldLeft(gifts.keySet.map(f.params(_).name)) {
      case (known, (x, Rhs.Move(a: Var))) if known(a.name) => known + x.name
      case (known, _)                                      => known
    }
    def go(e: Expr): Expr =
      e match
        case Let(x, r, b)                    => Let(x, r.mapBranches(go), go(b))
        case Expr.Dup(x, b) if names(x.name) => go(b)
        case Expr.Dup(x, b)                  => Expr.Dup(x, go(b))
        case Expr.Drop(x, b)                 => Expr.Drop(x, go(b))
        case Expr.Ret(_)                     => e
    f.copy(name = givenName(f.name, gifts), body = go(f.body))

  /** The functions with calls of themselves that are sides, and what lanes may do with each. */
  private def verdicts(p: Lending.Prepared): Map[String, Lanes.Verdict] =
    val check = Lanes.Check(p)
    import check.byName
    p.counted.filter(forks(_, Some(check))).map(f =>
      f.name ->
        (if hole(f) then Lanes.Verdict(Some("its result goes into a cell of its caller"), Map.empty)
         else if bare(f, p.placed) then
           Lanes.Verdict(Some("its calls of itself build cells without a count word"), Map.empty)
         else
           val between = sited(f, Some(check))(_ == f.name).flatten.filter(_.call.fn != f.name).distinctBy(_.x)
           val all = check.why(f, None) :: between.map(s => check.why(byName(s.call.fn), None, Some(s.call.args)))
           Lanes.Verdict(all.flatMap(_.refused).headOption, all.flatMap(_.open).toMap))
    ).toMap

  /** The parameters that `f` borrows if it only reads them, whatever its callers do ([[Consume]]): all, if it has sides.
    * The copy a `fip fn` runs owns them as before: a value given up inside a `fip fn` is freed by who reads it.
    */
  def standing(f: Fn): Set[Int] =
    if Regions.origin(f.name) == f.name && !hole(f) && hasSelfFork(f) then f.params.indices.toSet else Set.empty

  private[backend] def hasSelfFork(f: Fn): Boolean = forks(f, None)

  private def forks(f: Fn, check: Option[Lanes.Check]): Boolean = sited(f, check)(_ == f.name).nonEmpty

  /** The lanes of each `par` in `f` that are calls one after another. */
  private def pars(f: Fn, check: Lanes.Check): List[List[Side]] = sited(f, Some(check))(lane)

  /** `f`, and as a function of its own each `if` and `match` in it that keeps two calls of itself in order for no more than
    * what it does: it calls a function, or builds a value and may fail. A call between them is a side.
    */
  def apart(f: Fn): List[Fn] =
    searched(f, None)(_ == f.name).filter(_.apart).flatMap(_.stop).headOption.fold(List(f)) { (x, _) =>
      val (code, copy) = f.name.splitAt(Steps.origin(f.name).length)
      Core.lets(f.body).collectFirst { case (`x`, r) => Let(x, r, Expr.Ret(x)) }.fold(List(f)) { body =>
        val own = Fn(s"$code$part${x.name}$copy", body.freeVars.toList.sortBy(_.name), x.ctype, Needs.own(body))
        val call = Rhs.Call(own.name, own.params, runtime = false)
        own :: apart(f.copy(body = Needs.without(f.body, x, call)))
      }
    }

  /** The forks at the calls in `f` of functions that `first` admits; before there is a `check`, by the code alone. */
  private def sited(f: Fn, check: Option[Lanes.Check])(first: String => Boolean): List[List[Side]] =
    searched(f, check)(first).map(_.sides).filter(_.nonEmpty)

  private def searched(f: Fn, check: Option[Lanes.Check])(first: String => Boolean): List[Found] =
    def in(e: Expr, taken: Set[String]): List[Found] =
      e match
        case Let(x, c @ Rhs.Call(g, _, false), b) if first(g) && !taken(x.name) =>
          val found = sides(f, x, c, b, check)
          found :: in(b, taken ++ found.sides.map(_.x.name))
        case Let(_, r, b)    => Core.branches(r).flatMap(in(_, taken)) ++ in(b, taken)
        case Expr.Dup(_, b)  => in(b, taken)
        case Expr.Drop(_, b) => in(b, taken)
        case Expr.Ret(_)     => Nil
    in(f.body, Set.empty)

  /** Whether `f` puts its result into a cell its caller gives it. */
  private def hole(f: Fn): Boolean = (f.ret :: f.params.map(_.ctype)).contains(CType.Hole)

  /** Whether `f` gets a cell without a count word from a call of itself. */
  private def bare(f: Fn, placed: Frames): Boolean =
    Regions.calls(f.body).exists((x, g, _) => g == f.name && placed.bare.getOrElse(g, Set.empty)(x))

  /** The sides of the fork at the call `c`, bound to `first`: it and those calls in `rest`, what follows it, that belong
    * with it, surely run once it has returned, and need neither its result nor each other's, nor are kept from it by
    * [[stays]]; none if there is no such call. A lane belongs with those of its `par`, a call with those of
    * the same function and the calls of others between them: a tree's `f(value)` between its left and its right. One of them
    * on plain words is a step of the sides that need its result, as `right(i)` in `f(left(i)) + f(right(i))`.
    *
    * An `if` or a `match` that only computes is a step too, and each side that needs it repeats it ([[Between]]). What can
    * fail between them is their steps, which each side runs first, one that ends by an abort of its own included, and
    * checks of the results of earlier sides, as in `sum(l) + v + sum(r)`. A side does not wait for these
    * ([[Side.ahead]]): the function makes them once the sides have run, and a side that failed runs again where its call
    * stands. So what fails first is the same in lanes. Its result is plain words, which need no release if one fails. The
    * same holds of a side before one that needs the result of another function's call, which may fail before both.
    */
  private def sides(f: Fn, first: Var, c: Rhs.Call, rest: Expr, check: Option[Lanes.Check]): Found =
    val own = c.fn
    val byName = check.fold(Map(f.name -> f))(_.byName)
    val names = (as: List[Atom]) => as.flatMap(Core.vars).map(_.name).toSet
    val belongs =
      if lane(c.fn) then (g: String) => lane(g) && par(g) == par(c.fn) && !steps(g) else (g: String) => !lane(g)
    val fits = (r: Rhs.Call, x: Var) =>
      byName.get(r.fn).forall(g => g.params.map(_.ctype) == r.args.map(_.tpe) && g.ret == x.ctype)
    val inner = (r: Rhs) => Core.branches(r).flatMap(_.freeVars).map(_.name).toSet
    def needed(steps: List[(Var, Rhs)], as: List[Atom]): List[(Var, Rhs)] =
      steps.foldLeft((List.empty[(Var, Rhs)], names(as))) { case ((kept, used), (x, r)) =>
        if used(x.name) || Between.checks(r) || Between.quits(r) then
          ((x, r) :: kept, used ++ names(Core.atoms(r)) ++ inner(r))
        else (kept, used)
      }._1

    def again(e: Expr): Boolean = RecursiveInline.hasSelfCall(e, own)

    /** The end of the search at `x`, bound to `r` before `b`, if a call of the function follows, or is in `r`. */
    def ended(x: Var, r: Rhs, b: Expr, late: Boolean, apart: Boolean): Found =
      val inside = Core.branches(r).exists(again) || late && Between.quits(r)
      val why = r match
        case _ if inside                        => "a condition decides whether its next call of itself runs"
        case Rhs.Call(g, _, false) if g == own  => "its next call of itself needs the result of an earlier one"
        case _: Rhs.If | _: Rhs.Switch if apart =>
          "an `if` or a `match` between its calls of itself does more than compute"
        case _: Rhs.If | _: Rhs.Switch =>
          "an `if` or a `match` between its calls of itself needs the result of an earlier one"
        case _: Rhs.Call if late => "a call between its calls of itself needs the result of an earlier one"
        case _                   => "a call between its calls of itself is not for lanes"
      val stop = Option.when(inside || again(b) || r == Rhs.Call(own, Core.atoms(r), false))(x -> why)
      Found(Nil, stop, apart && !inside)

    /** `late`: the variables that hold a result of a side or a part of one; `steps`: the others so far, the last first;
      * `failing`: the first check of a late one so far; `past`: all since the first side, that included.
      */
    def follow(
        e: Expr,
        late: Set[String],
        steps: List[(Var, Rhs)],
        failing: Option[Var],
        past: List[(Var, Rhs)]
    ): Found =
      e match
        case Expr.Ret(_)     => Found(Nil)
        case Expr.Dup(_, b)  => follow(b, late, steps, failing, past)
        case Expr.Drop(_, b) => follow(b, late, steps, failing, past)
        case Let(flag, Rhs.Call(Aborts.test, _, true), Let(_, Rhs.If(c, _, on), _)) if c == flag =>
          follow(on, late, steps, failing, past)
        case Let(x, r: Rhs.Needs, b) => follow(b, late, steps, failing, (x, r) :: past)
        case Let(x, r, b)            =>
          val early = names(Core.atoms(r)).intersect(late).isEmpty
          def after(failing: Option[Var]) = follow(b, late + x.name, steps, failing, (x, r) :: past)
          def step(r: Rhs) = follow(b, late, (x, r) :: steps, failing, (x, r) :: past)
          r match
            case c: Rhs.Call if !c.runtime && belongs(c.fn) && early && fits(c, x) =>
              if failing.isDefined && Core.refsVar(x).isDefined then
                Found(
                  Nil,
                  failing.filter(_ => c.fn == own || again(b)).map(_ ->
                    "arithmetic between its calls of itself may fail")
                )
              else
                val words = c.fn != own && !(x :: c.args).exists(Core.refsVar(_).isDefined)
                val more = if words then step(r) else after(failing)
                val has = (s: Side) => s.steps.exists(_._1 == x)
                val (use, others) = more.sides.partition(has)
                val before = needed(steps, c.args)
                if use.nonEmpty && others.forall(s => Core.refsVar(s.x).isEmpty) then
                  more.copy(sides = more.sides.map(s => s.copy(ahead = s.ahead || !has(s))))
                else
                  val ahead = failing.isDefined || before.exists((_, r) => Between.quits(r))
                  val side = Side(before, c, x, ahead)
                  check.flatMap(stays(_, f, past, side)).fold(
                    more.copy(sides = side :: more.sides.takeWhile(!has(_)))
                  )(why => Found(Nil, Option.when(c.fn == own || again(b))(x -> why)))
            case _: Rhs.If | _: Rhs.Switch if early && Aborts.leavesOne(r) =>
              val on = Core.branches(r).filterNot(Aborts.stops).head
              val test = Var(s"${x.name}.on", CType.Unit) -> Between.deciding(r)
              follow(Aborts.followed(on, x, b), late, test :: steps, failing, past)
            case _ if early && Between.repeats(r) && inner(r).intersect(late).isEmpty => step(Between.repeated(r))
            case _ if Between.quiet(r) => after(failing.orElse(Option.when(Between.checks(r))(x)))
            case _                     =>
              ended(x, r, b, !early, early && Core.branches(r).nonEmpty && inner(r).intersect(late).isEmpty)
    if !fits(c, first) then Found(Nil)
    else
      val found = follow(rest, Set(first.name), Nil, None, List(first -> c))
      val more = found.sides.take(most - 1)
      more.take(more.lastIndexWhere(s => lane(c.fn) || s.call.fn == c.fn) + 1) match
        case Nil  => found.copy(sides = Nil)
        case more => found.copy(sides = Side(Nil, c, first) :: more)

  /** `p` with the forks: in second versions of the functions whose sides lead back to them, in the others in place.
    * `cut`: the program, its loops cut into runs, and the functions that cannot abort.
    */
  def apply(cut: Reductions.Built): Built =
    val (p, total) = (cut.p, cut.total)
    val check = Lanes.Check(p)
    import check.byName
    val selves = verdicts(p).filter(_._2.refused.isEmpty).map((f, v) => f -> v.open.keySet)

    /** On what terms the calls `all` of `f` may run in lanes; none if they may not. */
    def may(f: Fn, all: List[Side]): Option[Terms] =
      if all.head.call.fn == f.name then selves.get(f.name).map(Terms(_, all.map(_ => Map.empty)))
      else
        val each = all.map(s => judged(check, byName(s.call.fn), s))
        Option.when(each.forall(_.refused.isEmpty))(Terms(each.flatMap(_.open.keySet).toSet, each.map(_.gifts)))
    val asked = p.counted.filter(f => pars(f, check).exists(may(f, _).isDefined)).toSet
    val back = asked.map(f => f.name -> loop(f, check)).toMap
    val second = (selves.keySet ++ back.values.flatten).map(f => f -> s"$f#lanes").toMap
    val inPlace = asked.map(_.name) -- second.keySet
    if second.isEmpty && inPlace.isEmpty then Built(p.placed, p.counted, total)
    else
      val to = (g: String) => second.getOrElse(g, g)
      def split(f: Fn) =
        Split(f, to, p, total, back.get(f.name).exists(_.isEmpty), cut.partial(f.name))(may(f, _), check)
      val forked = p.counted.filter(f => second.contains(f.name) || inPlace(f.name)).map(f => f -> split(f))
      val others = p.counted.filterNot(f => inPlace(f.name)).map(f =>
        if second.contains(f.name) then cut.leaves.getOrElse(f.name, f) else f.copy(body = Regions.retarget(f.body, to))
      )
      val drawn = others ++ forked.flatMap((_, s) => s.fn :: s.sides.toList)
      val byNow = drawn.map(f => f.name -> f).toMap
      val passed = forked.flatMap(_._2.passed).distinct.map((g, gifts) => g -> passing(byNow(g), gifts))
      def copied[A](m: Map[String, A]) =
        val all = m ++ second.flatMap((f, n) => m.get(f).map(n -> _))
        all ++ passed.flatMap((g, f) => all.get(g).map(f.name -> _))
      val made = forked.flatMap((f, s) => s.sides.map(_.name -> f.name))
      val placed = p.placed.copy(
        fns = p.placed.fns ++ p.placed.fns.flatMap(f => second.get(f.name).map(n => f.copy(name = n))) ++
          passed.map(_._2),
        areas = copied(p.placed.areas ++ forked.flatMap(_._2.built)),
        frame = copied(p.placed.frame),
        bare = copied(p.placed.bare) ++ made.flatMap((n, f) => p.placed.bare.get(f).map(n -> _)),
        framed = copied(p.placed.framed.groupMap(_._1)(_._2)).toSet.flatMap((f, at) => at.map(f -> _)),
        borrowing = copied(p.placed.borrowing)
      )
      val whole = total ++ second.collect { case (f, n) if total(f) => n } ++ forked.flatMap(_._2.total)
      Built(
        placed,
        drawn ++ passed.map(_._2),
        whole ++ passed.collect { case (g, f) if whole(g) => f.name },
        second,
        forked.flatMap(_._2.offers).toMap.updated(
          "fx_fork",
          "declare i64 @fx_fork(ptr, ptr, i64, i32, ptr, ptr)\n" +
            s"@fx_forked = external ${Lanes.threadLocal}global [${most * Size.most} x i64]\n"
        ),
        forked.flatMap(_._2.leads).toMap
      )

  /** The functions that direct calls lead to from the lanes of the `par`s in `f` and on to `f`, `f` included; none if they do
    * not lead there. A loop whose steps have a `par` calls itself, but no lane does.
    */
  private def loop(f: Fn, check: Lanes.Check): Set[String] =
    val to = check.byName.view.mapValues(g => Regions.direct(g.body).toSet).toMap
    val from = to.toList.flatMap((g, hs) => hs.map(_ -> g)).groupMap(_._1)(_._2)
    val lanes = pars(f, check).flatten.map(_.call.fn).toSet
    def reached(start: Set[String], next: String => Iterable[String]) = Core.fix(start)(s => s ++ s.flatMap(next))
    reached(lanes, to.getOrElse(_, Nil)) & reached(Set(f.name), from.getOrElse(_, Nil))

  /** On what terms lanes may run the sides of a fork: the witnesses that must be an immediate's, and for each side the
    * references that the parent makes for it ([[Lanes.Verdict]]).
    */
  final private case class Terms(open: Set[Var], gifts: List[Map[Int, Int]])

  /** `f` with its forks, under the name `to` gives it: `to` gives the second version of any function that has one. `may`
    * says where lanes may run some calls of `f`, `flat` that no lane of a `par` in it leads back to it, `again` that its
    * caller does all again where a side fails ([[retried]]).
    */
  final private class Split(
      f: Fn,
      to: String => String,
      p: Lending.Prepared,
      whole: Set[String],
      flat: Boolean,
      again: Boolean
  )(
      may: List[Side] => Option[Terms],
      check: Lanes.Check
  ):
    /** The functions of the sides, the areas of the calls in them, and which cannot abort. */
    val sides = mutable.ListBuffer.empty[Fn]
    val built = mutable.ListBuffer.empty[(String, Map[String, Frames.Area])]
    val total = mutable.ListBuffer.empty[String]
    val offers = mutable.LinkedHashMap.empty[String, String]
    val leads = mutable.Map.empty[String, List[String]]

    /** The lanes that sides call in the version whose references the parent makes, and which. */
    val passed = mutable.ListBuffer.empty[(String, Map[Int, Int])]

    val fn: Fn = f.copy(name = to(f.name), body = Regions.retarget(go(f.body, Map.empty), to))

    /** `as`: what each variable of a side that is already forked is bound to instead. */
    private def go(e: Expr, as: Map[String, Rhs]): Expr =
      e match
        case Let(x, _, b) if as.contains(x.name)                            => Let(x, as(x.name), go(b, as))
        case Let(x, r @ Rhs.Call(g, _, false), b) if g == f.name || lane(g) =>
          val all = Forks.sides(f, x, r, b, Some(check)).sides
          (if all.isEmpty then None else may(all)).fold(Let(x, r, go(b, as)))(terms => fork(all, b, as, terms))
        case Let(x, r, b)    => Let(x, r.mapBranches(go(_, as)), go(b, as))
        case Expr.Dup(x, b)  => Expr.Dup(x, go(b, as))
        case Expr.Drop(x, b) => Expr.Drop(x, go(b, as))
        case Expr.Ret(_)     => e

    /** The witness of a result whose number of words only it says. */
    private def sizing(t: CType): Option[Var] = Core.witnessOf(Var("", t)).filter(_ => p.a.flat)

    /** Where the result of `s` goes, as the IR has it: an area of `f`, or none for the heap. */
    private def place(s: Side): Option[String] =
      p.placed.area(f.name, s.x.name).map {
        case Frames.Area.Dest => "%fx.dest"
        case Frames.Area.Own  => if p.placed.takes(f.name) then "%fx.own" else "@fx_frame_a"
      }

    /** The areas among `places` that the IR of a call gets as arguments. */
    private def areas(places: List[Option[String]]): List[Var] =
      places.flatten.filter(_.startsWith("%")).distinct.map(a => Var(a.drop(1), CType.Position))

    private def fork(all: List[Side], rest: Expr, as: Map[String, Rhs], terms: Terms): Expr =
      val open = terms.open
      val (n, at) = (offers.size, s"${f.name}:${offers.size}")
      val got: Var = Var(s"fx.got.$n", CType.Int(64, true))
      val areaOf = all.map(place)
      val bodies = all.lazyZip(terms.gifts).map(run)
      val shares = all.lazyZip(terms.gifts).toList.map((s, gifts) =>
        gifts.toList.sorted.flatMap((i, k) => Core.countedVar(s.call.args(i)).map(_ -> k))
      )
      val held = shares.flatten.flatMap((v, _) => v :: Core.witnessOf(v).toList)
      val vars = (bodies.flatMap(_.freeVars) ++ open ++ held).distinct.sortBy(_.name)
      val runs = all.zip(bodies).zipWithIndex.map { case ((s, b), i) => Fn(s"${f.name}#side$n.$i", vars, s.x.ctype, b) }
      sides ++= runs
      runs.lazyZip(all).lazyZip(areaOf).foreach { (r, s, a) =>
        a.foreach(_ => built += r.name -> Map(s.x.name -> Frames.Area.Dest))
        if whole(s.call.fn) && (s.steps.isEmpty || whole(f.name)) then total += r.name
      }
      offers(s"fx::sides:$at") = offer(at, vars, runs.zip(areaOf), all, open, shares)
      leads(s"fx::sides:$at") = runs.map(_.name)
      val instead = all.lazyZip(areaOf).toList.zipWithIndex.map { case ((s, a), i) =>
        val side = s"fx::side:$at:$i"
        offers(side) = read(side, i, places(all)(i), s, a)
        leads(side) = List(s.call.fn)
        s.x.name -> Rhs.Call(side, got :: s.call.args ++ areas(List(a)) ++ sizing(s.x.ctype), runtime = true)
      }.toMap
      Let(
        got,
        Rhs.Call(s"fx::sides:$at", vars ++ areas(areaOf), runtime = true),
        Let(all.head.x, instead(all.head.x.name), go(rest, as ++ instead))
      )

    /** The code of side `s`: a step that fails skips the call. */
    private def run(s: Side, gifts: Map[Int, Int]): Expr =
      val fn = to(s.call.fn)
      if gifts.nonEmpty then passed += fn -> gifts
      val call: Expr = Let(s.x, s.call.copy(fn = givenName(fn, gifts)), Expr.Ret(s.x))
      s.steps.zipWithIndex.foldRight(call) { case (((x, r), n), b) =>
        Let(x, r, if Aborts.mayAbort(r, p.a.arithmetic.isDefined, whole) then Aborts.check(s.x.ctype, b, n) else b)
      }

    /** The IR of the call that offers the sides `runs`, each with the place of its result, to the runtime, which gets what
      * they use in a record on this stack and runs side `i` through a function that stores its result: how many ran. What
      * only a witness tells is read from it here: which results are references, and whether a lane would change the count of
      * one it shares (`open`). `all`: the sides as `f` calls them. `shares`: the references each side gets, made here
      * before the fork, and dropped after it where the side has no result: it notes in the record that it has one.
      */
    private def offer(
        at: String,
        vars: List[Var],
        runs: List[(Fn, Option[String])],
        all: List[Side],
        open: Set[Var],
        shares: List[List[(Var, Int)]]
    ): String =
      val types = vars.map(v => EmitLLVM.llType(v.ctype))
      val notes = Option.when(shares.exists(_.nonEmpty))(s"[${runs.size} x i8]")
      val env = (types ++ notes).mkString("{ ", ", ", " }")
      val params = types.zipWithIndex.map((t, i) => s"$t %a$i")
      def note(i: Int) = s"  %n$i = getelementptr inbounds $env, ptr %env, i32 0, i32 ${types.size}, i32 $i\n"
      def noted(i: Int) =
        if shares(i).isEmpty then ""
        else
          s"${note(i)}  %x$i = call i1 @fx_aborting()\n  %y$i = xor i1 %x$i, true\n  %z$i = zext i1 %y$i to i8\n" +
            s"  store i8 %z$i, ptr %n$i\n"
      def counted(i: Int, op: String) = shares(i).flatMap { (v, k) =>
        val (value, w) = (s"%a${vars.indexOf(v)}", Core.witnessOf(v))
        val line = w.fold(s"  call void @fx_$op(ptr $value)\n") { w =>
          offers(s"fx::slot:$op") = Forks.slot(op, p.a.flat)
          s"  call void @\"fx::slot:$op\"(ptr %a${vars.indexOf(w)}, i64 $value)\n"
        }
        List.fill(k)(line)
      }.mkString
      val gave = runs.indices.filter(shares(_).nonEmpty).toList
      if gave.nonEmpty then offers(Aborts.test) = s"declare i1 @${Aborts.test}()"
      val dups = gave.map(counted(_, "dup")).mkString + notes.fold("")(t =>
        s"  %notes = getelementptr inbounds $env, ptr %env, i32 0, i32 ${types.size}\n  store $t zeroinitializer, ptr %notes\n"
      )
      val undone = gave.map(i =>
        s"${note(i)}  %m$i = load i8, ptr %n$i\n  %u$i = icmp eq i8 %m$i, 0\n  br i1 %u$i, label %back$i, label %kept$i\n" +
          s"back$i:\n${counted(i, "drop")}  br label %kept$i\nkept$i:\n"
      ).mkString
      def fields(f: (String, Int) => String) = types.zipWithIndex.map { (t, i) =>
        s"  %p$i = getelementptr inbounds $env, ptr %env, i32 0, i32 $i\n${f(t, i)}\n"
      }.mkString
      val first = places(all)
      val cases = runs.zipWithIndex.map { case ((r, a), i) =>
        val ret = EmitLLVM.llType(r.ret)
        val wide = sizing(r.ret).map(w => s"%a${vars.indexOf(w)}")
        val passed = (params ++ wide.map(_ => s"i64 %words$i") ++ a.map(_ => "ptr %dest")).mkString(", ")
        val room = wide.fold("")(_ =>
          s"  %room$i = alloca [${Size.most} x i64]\n  %words$i = ptrtoint ptr %room$i to i64\n"
        )
        val put = wide.fold(s"store $ret %r$i, ptr %to$i")(w =>
          s"call void @fx_slot_store(ptr %to$i, i64 %r$i, ptr $w)"
        )
        val to = s"%to$i = getelementptr inbounds i64, ptr %out, i64 ${first(i)}"
        s"side$i:\n$room  $to\n  %r$i = call $ret ${EmitLLVM.user(r.name)}($passed)\n  $put\n${noted(i)}" +
          s"  ret void\nfree$i:\n${
              if p.lends(all(i).call.fn).isEmpty then freed(r.ret, i, first(i), vars) else ""
            }  ret void\n"
      }
      val sides = runs.indices.flatMap(i => List(s"i64 $i, label %side$i", s"i64 ${-1 - i}, label %free$i")).tail
      def kind(w: Var) = s"%k${vars.indexOf(w)}"
      val tested = open.toList.sortBy(_.name)
      val kinds = tested.map(w =>
        s"  ${kind(w)} = load i64, ptr %a${vars.indexOf(w)}\n"
      ).mkString
      val tests = tested.zipWithIndex.map { (w, i) =>
        s"  %ref$i = icmp ne i64 ${kind(w)}, 0\n  br i1 %ref$i, label %alone, label %may$i\nmay$i:\n"
      }.mkString
      val untested = all.exists(s => whole(s.call.fn))
      val ends = flat && all.head.call.fn != f.name
      val flags = (if untested then 0 else 1) + (if ends then 2 else 0) + (if all.exists(_.ahead) then 4 else 0) +
        (if again then 8 else 0) + (first.last << 8)
      val array = s"[${runs.size} x ptr]"
      val dests = runs.map(_._2)
      val placed = dests.zipWithIndex.map((a, i) =>
        s"  %d$i = getelementptr inbounds $array, ptr %dests, i32 0, i32 $i\n  store ptr ${a.getOrElse("null")}, ptr %d$i\n"
      )
      val (put, dest) =
        if dests.flatten.isEmpty then ("", "null") else (s"  %dests = alloca $array\n${placed.mkString}", "%dests")
      s"@\"fx::site:$at\" = internal global [6 x i64] zeroinitializer\n" +
        s"define internal void @\"fx::run:$at\"(ptr %env, i64 %i, ptr %out, ptr %dest) {\n" +
        fields((t, i) => s"  %a$i = load $t, ptr %p$i") +
        s"  switch i64 %i, label %side0 [ ${sides.mkString(" ")} ]\n" +
        s"${cases.mkString}}\ndefine internal i64 @\"fx::sides:$at\"(" +
        s"${(params ++ areas(dests).map(a => s"ptr %${a.name}")).mkString(", ")}) alwaysinline {\n  %env = alloca $env\n" +
        kinds + tests + put + dups +
        fields((t, i) => s"  store $t %a$i, ptr %p$i") +
        s"  %got = call i64 @fx_fork(ptr @\"fx::run:$at\", ptr %env, i64 ${runs.size}, i32 $flags, " +
        s"ptr @\"fx::site:$at\", ptr $dest)\n${undone}  ret i64 %got\n${
            if tested.isEmpty then "" else "alone:\n  ret i64 0\n"
          }}\n"

    /** The place of the first word of each side's result, and how many words all have. */
    private def places(all: List[Side]): List[Int] =
      all.scanLeft(0)((n, s) =>
        n +
          (if sizing(s.x.ctype).isDefined then Size.most else s.x.ctype.words.size)
      )

    /** The IR that frees the result of side `i`, of type `t`, in `out` from word `first` on, and leaves null there. A side
      * that lends its result ([[Results]]) has none to free.
      */
    private def freed(t: CType, i: Int, first: Int, vars: List[Var]): String =
      val parts = t.words
      val all = parts.map(EmitLLVM.llType).mkString("{ ", ", ", " }")
      s"  %of$i = getelementptr inbounds i64, ptr %out, i64 $first\n" + parts.zipWithIndex.map { (w, k) =>
        val (at, was) = (s"%q$i.$k", s"%v$i.$k")
        val taken =
          s"  $at = getelementptr inbounds $all, ptr %of$i, i32 0, i32 $k\n  $was = load ${EmitLLVM.llType(w)}, ptr $at\n"
        (w, Core.witnessOf(Var("", w))) match
          case (_, Some(kind)) if p.a.flat =>
            val of = s"%a${vars.indexOf(kind)}"
            offers("fx::slot:drop") = Forks.slot("drop", p.a.flat)
            s"  $at.r = alloca [${Size.most} x i64]\n  $was = call i64 @fx_slot_load(ptr %of$i, ptr $of, ptr $at.r)\n" +
              s"  call void @\"fx::slot:drop\"(ptr $of, i64 $was)\n  call void @fx_slot_store(ptr %of$i, i64 0, ptr $of)\n"
          case (_, Some(kind)) =>
            offers("fx::slot:drop") = Forks.slot("drop", flat = false)
            s"$taken  call void @\"fx::slot:drop\"(ptr %a${vars.indexOf(kind)}, i64 $was)\n  store i64 0, ptr $at\n"
          case (CType.Boxed, _) => s"$taken  call void @fx_drop(ptr $was)\n  store ptr null, ptr $at\n"
          case _                => ""
      }.mkString

    /** The IR of `side`, the result of `s`, side `i`: the runtime's if it ran it, from word `first` of the results on, else
      * that of the call, made now.
      */
    private def read(side: String, i: Int, first: Int, s: Side, place: Option[String]): String =
      val (g, ret) = (s.call.fn, EmitLLVM.llType(s.x.ctype))
      val own = s.call.args.zipWithIndex.map((a, j) => s"${EmitLLVM.llType(a.tpe)} %a$j")
      val params = "i64 %got" :: own ++ areas(List(place)).map(a => s"ptr %${a.name}") ++
        sizing(s.x.ctype).toList.flatMap(_ => List("ptr %w", "i64 %to"))
      val wide = sizing(s.x.ctype)
      val args = own ++ wide.map(_ => "i64 %to") ++ Option.when(p.placed.takes(g))(s"ptr ${place.getOrElse("null")}")
      val load = wide.fold(s"load $ret, ptr %p")(_ =>
        "call i64 @fx_slot_load(ptr %p, ptr %w, ptr %room)"
      )
      val room = wide.fold("")(_ => "  %room = inttoptr i64 %to to ptr\n")

      /** A runtime call of type unit gives nothing ([[EmitLLVM]]). */
      val (gives, back) =
        if s.x.ctype == CType.Unit then ("void", (_: String) => "void") else (ret, (v: String) => s"$ret $v")
      s"define internal $gives @\"$side\"(${params.mkString(", ")}) alwaysinline {\n" +
        s"  %ran = icmp ugt i64 %got, $i\n  br i1 %ran, label %read, label %call\nread:\n" +
        s"  %p = getelementptr inbounds [${most * Size.most} x i64], ptr @fx_forked, i64 0, i64 $first\n$room  %v = $load\n" +
        s"  ret ${back("%v")}\ncall:\n  %r = call $ret ${EmitLLVM.user(g)}(${args.mkString(", ")})\n  ret ${back("%r")}\n}\n"
