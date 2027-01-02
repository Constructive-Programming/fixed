package fixed.backend

/** Which loops may run in parallel lanes (`spec/quantities.md` Rule Q5.13, `docs/plans/parallel-lanes.md`), decided on the
  * reference-counted code the emitter gets: by then a callback is compiled into its loop, and every `dup` and `drop`
  * is there to see. The one shape so far is the loop that fills a new array ([[loop]]). It is taken where a lane
  *   - changes no count of a value made outside it (Rule MM17.1): it only reads what its loop borrows, through every
  *     function it passes it to; a lane of a `par` may also put it into its result, whose count the parent then gives
  *     ([[Lanes.Verdict]]);
  *   - has no effect but an abort (Rule Q5.13.a.1): it calls the runtime functions of [[inLane]] only, and nothing
  *     that may diverge;
  *   - calls only code that is known: no closure, no table entry.
  */
private[backend] object Lanes:

  /** The positions, in the parameters of a loop that fills an array, of the array, the next position and the bound. */
  final case class Loop(array: Int, index: Int, bound: Int)

  /** `f` as such a loop: `if i >= n: a else: …; put(a, i, v); f(a, i + 1, n, …)`, the other parameters passed on as they
    * are, and the array and the bound used for nothing else. An element of several words has a put for each, at
    * `i * words + word`.
    */
  def loop(f: Fn): Option[Loop] =
    LoopHints.bounds(f).flatMap { (index, bound) =>
      f.body match
        case Needs.Past(_, Expr.Let(_, _, Expr.Let(r, Rhs.If(_, end, step), Expr.Ret(out)))) if out == r =>
          uncounted(end) match
            case Expr.Ret(a: Atom.Var) =>
              Some(Loop(f.params.indexOf(a), index, bound)).filter(at => at.array >= 0 && fills(f, at, step))
            case _ => None
        case _ => None
    }

  private def fills(f: Fn, at: Loop, step: Expr): Boolean =
    val (a, i, n) = (f.params(at.array), f.params(at.index), f.params(at.bound))
    val lets = Core.lets(step)
    val nexts =
      lets.collect { case (x, Rhs.Prim(PrimOp.Exact(PrimOp.Add), List(`i`, Atom.IntC(one, _)))) if one == 1 => x }
    val again = lets.collect { case (_, Rhs.Call(f.name, as, false)) => as }
    val puts = lets.collect { case (_, Rhs.Call(p, `a` :: at :: _, true)) if p.startsWith("fx_array_put_") => at }
    val firsts = lets.collect { case (x, Rhs.Prim(PrimOp.Exact(PrimOp.Mul), List(`i`, Atom.IntC(n, _)))) =>
      x -> n
    }.toMap
    val own = lets.collect {
      case (x, Rhs.Prim(PrimOp.Exact(PrimOp.Add), List(m: Atom.Var, Atom.IntC(w, _))))
          if firsts.get(m).exists(n => w >= 0 && w < n) =>
        x -> firsts(m)
    }.toMap ++ firsts

    /** All of the lane's own element, whose words are as many for each put. */
    val apart = puts match
      case List(`i`) => true
      case _         =>
        val words = puts.map { case x: Atom.Var => own.get(x); case _ => None }
        words.nonEmpty && words.distinct.sizeIs == 1 && words.head.isDefined
    val uses = Core.operands(step).groupMapReduce(identity)(_ => 1)(_ + _)
    apart && uses.get(a).contains(puts.size + 1) && uses.get(n).contains(1) && again.sizeIs == 1 &&
    again.head.zipWithIndex.forall((x, j) => if j == at.index then nexts.contains(x) else x == f.params(j))

  @annotation.tailrec
  private def uncounted(e: Expr): Expr =
    e match
      case Expr.Dup(_, b)  => uncounted(b)
      case Expr.Drop(_, b) => uncounted(b)
      case _               => e

  /** The parameters that `f`, a loop that fills an array, passes on unchanged: it holds them until it ends, so it
    * borrows those it only reads whatever its callers do ([[Consume]]), and lanes share them.
    */
  def standing(f: Fn): Set[Int] =
    loop(f).fold(Set.empty)(l => f.params.indices.toSet -- Set(l.array, l.index, l.bound))

  /** A call of a loop that fills an array: in `caller`, bound to `x`, of `loop`; and why it stays sequential, if so, with
    * the variable of the code that is the reason, if one is (`by`), or where a witness given at run time is a
    * reference's (`open`).
    */
  final case class Site(
      caller: String,
      x: String,
      loop: String,
      refused: Option[String],
      open: Option[String] = None,
      by: Option[String] = None
  )

  /** A call in `caller` of another function, `f`. */
  final private case class Called(caller: Fn, x: String, f: String, args: List[Atom])

  private def called(p: Lending.Prepared): List[Called] =
    for
      f <- p.counted
      case (x, Rhs.Call(g, as, false)) <- Core.lets(f.body) if g != f.name
    yield Called(f, x.name, g, as)

  /** Every such call of `p`, in order. */
  def sites(p: Lending.Prepared): List[Site] =
    val (check, all) = (Check(p), called(p))
    val to = all.groupBy(_.f)

    /** Whether every call of `f` gives its parameter `i` a constant of at most 1, `deep` callers up at most. */
    def single(f: String, i: Int, deep: Int): Boolean =
      to.getOrElse(f, Nil).forall(c =>
        c.args(i) match
          case Atom.IntC(n, _) => n <= 1
          case x: Atom.Var     => deep > 0 && c.caller.params.contains(x) &&
            single(c.caller.name, c.caller.params.indexOf(x), deep - 1)
          case _ => false
      )
    val why = p.counted.flatMap(f =>
      loop(f).map(l =>
        f.name ->
          (if single(f.name, l.bound, 1) then Some("fills one element at most")
           else
             val v = check.why(f, Some(l.array))
             v.refused.orElse(v.open.values.headOption))
      )
    ).toMap
    all.collect { case Called(f, x, g, _) if why.contains(g) => Site(f.name, x, g, why(g)) }

  /** [[sites]] as a program sees them: the loop's call is in the array's `tabulate`, so each call of that instead. */
  def calls(p: Lending.Prepared): Map[String, List[Site]] =
    val (inner, direct) = sites(p).partition(s => Steps.origin(s.caller).endsWith(Arrays.tabulate))
    val of = inner.map(s => s.caller -> s).toMap
    val outer = called(p).flatMap(c => of.get(c.f).map(_.copy(caller = c.caller.name, x = c.x)))
    (direct ++ outer).groupBy(_.caller)

  /** The loops of `p` that lanes may run. */
  def apply(p: Lending.Prepared): Map[String, Loop] =
    val byName = p.counted.map(f => f.name -> f).toMap
    sites(p).filter(_.refused.isEmpty).flatMap(s => byName.get(s.loop).flatMap(loop).map(s.loop -> _)).toMap

  /** The runtime functions a lane may call: they read their operands, or make, count or release cells of the lane, or use
    * the state each thread has of its own (its free lists, data stacks and pending failure).
    */
  private val inLane: Set[String] =
    Set(
      "fx_array_new",
      Arrays.Part,
      Arrays.Own,
      Arrays.Alone,
      "fx_hole",
      "fx_fill",
      "fx_clone",
      "fx_drop_moved",
      "fx_reuse",
      "fx_reuse_excl",
      "fx_reuse_moved",
      "fx_reuse_excl_moved",
      "fx_reuse_open",
      "fx_reuse_excl_open",
      "fx_unreachable",
      FlatValues.join,
      FlatValues.word,
      FlatValues.joinLent,
      FlatValues.wordLent,
      Accessors.instance,
      Accessors.build,
      Accessors.fit,
      "fx_abort",
      "fx_abort_arith",
      "fx_abort_decode",
      "fx_aborting",
      "fx_abort_catch",
      "fx_abort_payload",
      "fx_abort_caught_end",
      "fx_ev_now",
      "fx_ev_enter",
      "fx_ev_put",
      "fx_ev_leave",
      "fx_ev_get",
      "fx_ev_rest",
      "fx_ev_snapshot",
      "fx_ev_restore",
      "fx_ev_crosses",
      "fx_ev_view",
      "fx_ev_outside",
      "fx_ev_find",
      "fx_ev_go",
      "fx_ev_again",
      "fx_ev_back",
      "fx_prompt_next",
      "fx_yield_start",
      "fx_yield_start_op",
      "fx_yielding",
      "fx_yield_take",
      "fx_yield_put",
      "fx_yield_catch",
      "fx_yield_clause",
      "fx_yield_op",
      "fx_yield_arg",
      "fx_kframe_mark",
      "fx_kframe_alloc",
      "fx_kframe_reset",
      Forks.retried
    ) ++ RuntimeCalls.pure ++ Arrays.accesses

  /** What lanes may do with a function: `refused`, why they may not run it; `open`, the counts they would change of
    * values whose type only a witness gives, by that witness: lanes may run it where each is an immediate's; `gifts`, how
    * many references the parent has to make for it of each parameter, which its code then does not make.
    */
  final case class Verdict(refused: Option[String], open: Map[Atom.Var, String], gifts: Map[Int, Int] = Map.empty)

  /** What `p` lets a lane do. */
  final class Check(val p: Lending.Prepared):
    val byName = p.counted.map(f => f.name -> f).toMap

    /** Whether `f` ends if the functions that it calls do, which are judged on their own: it does not come back to itself,
      * or only as a loop that counts to a bound does.
      */
    private def ends(f: Fn): Boolean =
      def next(g: String) = byName.get(g).toList.flatMap(h => Regions.direct(h.body))
      val others = next(f.name).toSet
      !Core.closure(if Reductions.ends(f) then others - f.name else others, next)(f.name)
    private val dispatched = p.counted.filter(f => Dispatch.calls(f.name)).flatMap(f => Core.callees(f.body))
      .map(Steps.origin).toSet
    private val seen = scala.collection.mutable.Set.empty[(String, Set[Int], Set[Int], Boolean, List[Option[Atom]])]
    private val open = scala.collection.mutable.LinkedHashMap.empty[Atom.Var, String]

    /** The variables of a function that hold values made outside the lane, and what its witnesses are in the function the
      * lanes start in, if that is known; `givers`: those whose `dup` the parent does before the fork, each as the parameter
      * it is.
      */
    final private case class Scope(shared: Set[String], witnesses: Map[String, Atom], givers: Map[String, Int]):
      def outside(a: Atom): Option[Atom.Var] = Core.refsVar(a).filter(v => shared(v.name))
      def held(as: Atom*): Option[String] = as.flatMap(outside).flatMap(counts(_, witnesses)).headOption
      def giver(x: Atom.Var): Option[Int] = givers.get(x.name).filterNot(_ => immediate(x, witnesses))

    /** The references to values made outside that a lane has been given and has to pass on, by the variable that holds
      * each, and how many of each parameter it has taken; `gives`: the value returned holds one; `lends`: it is such a
      * value, or a part of one, and holds none ([[Results]]).
      */
    final private case class Held(
        refs: Map[String, Int],
        taken: Map[Int, Int],
        gives: Boolean = false,
        lends: Boolean = false
    ):
      def has(x: Atom.Var): Boolean = refs.contains(x.name)
      def plus(x: Atom.Var): Held = copy(refs = refs.updated(x.name, refs.getOrElse(x.name, 0) + 1))
      def minus(x: Atom.Var): Held =
        copy(refs = refs.updatedWith(x.name)(_.map(_ - 1).filter(_ > 0)))

    private type Walked = Either[String, Held]

    /** Why no lane may run `f` on what its caller has; `own`: the parameter with the array that lanes fill; `passed`: the
      * arguments, if the lanes start in the caller and not in `f` itself.
      */
    def why(f: Fn, own: Option[Int], passed: Option[List[Atom]] = None): Verdict =
      judged(f, own, passed, giving = false)

    /** [[why]] for `f`, a lane of a `par` called with `args`, which may also put what it shares into its result: each
      * reference it does that with is one that the parent makes before the fork (`gifts`, how many of each parameter). So
      * it is of a value that the lane passes on whole, as often on every path that returns, and whose count nothing in the
      * lane changes or tests.
      */
    def lane(f: Fn, args: List[Atom]): Verdict =
      val passing = judged(f, None, Some(args), giving = true)
      if passing.refused.isEmpty && passing.open.isEmpty then passing
      else
        val read = why(f, None, Some(args))
        if read.refused.isEmpty then read else passing

    private def judged(f: Fn, own: Option[Int], passed: Option[List[Atom]], giving: Boolean): Verdict =
      seen.clear()
      open.clear()
      val literal = (i: Int) => passed.exists(as => Core.refsVar(as(i)).isEmpty)
      val shared = f.params.indices.filter(i => !own.contains(i) && f.params(i).ctype.refs && !literal(i)).toSet
      val from = passed.fold((f.params ++ bound(f.body)).map(w => w -> w))(f.params.zip(_))
      val witnesses = from.collect { case (w, a) if w.ctype == CType.Witness => w.name -> a }.toMap
      val taken = (shared -- p.lent(f.name)).toList.sorted.map(f.params(_))
      val givers = if giving then shared.map(i => f.params(i).name -> i).toMap else Map.empty
      val walked =
        if own.isDefined && p.placed.takes(f.name) then Left("its result goes to the caller's frame")
        else
          taken.flatMap(counts(_, witnesses)).headOption.toLeft(())
            .flatMap(_ => within(f, shared, Set.empty, witnesses, givers))
      Verdict(walked.left.toOption, open.toMap, walked.fold(_ => Map.empty, identity))

    /** What `e` binds before its first branch. */
    private def bound(e: Expr): List[Atom.Var] =
      e match
        case Expr.Let(x, r, b) if Core.branches(r).isEmpty => x :: bound(b)
        case _                                             => Nil

    /** Whether the witness of `x` is known to be an immediate's, which has no count. */
    private def immediate(x: Atom.Var, witnesses: Map[String, Atom]): Boolean =
      Core.witnessOf(x).flatMap(w => witnesses.get(w.name)) match
        case Some(Atom.StaticWitness(n)) => n.startsWith("imm")
        case _                           => false

    /** Why no lane may change the count of `x`: none if its witness is an immediate's. */
    private def counts(x: Atom.Var, witnesses: Map[String, Atom]): Option[String] =
      val why = s"changes the count of ${FipCheck.value(p.a, x)}, which the lanes would share"
      Core.witnessOf(x).flatMap(w => witnesses.get(w.name)) match
        case _ if immediate(x, witnesses) => None
        case Some(w: Atom.Var)            =>
          open.getOrElseUpdate(w, why)
          None
        case _ => Some(why)

    /** Why `f`, whose parameters at `shared` are made outside the lane, may not run in one, or how many references of each
      * parameter the parent has to give it; `passes`: the parameters it owns, which it has to pass on.
      */
    private def within(
        f: Fn,
        shared: Set[Int],
        passes: Set[Int],
        witnesses: Map[String, Atom],
        givers: Map[String, Int] = Map.empty
    ): Either[String, Map[Int, Int]] =
      if !seen.add((f.name, shared, passes, givers.isEmpty, f.params.map(x => witnesses.get(x.name)))) then
        Right(Map.empty)
      else if p.a.diverging(f.instance.takeWhile(c => c != '#' && c != '@')) && !ends(f) then
        Left(closure(f).fold(s"`${p.a.shown(f.instance)}` may diverge")(c => s"closure `$c` may diverge"))
      else
        val start = Held(passes.map(f.params(_).name -> 1).toMap, Map.empty)
        walk(f.body, Scope(shared.map(f.params(_).name), witnesses, givers), start).flatMap(end =>
          Either.cond(end.refs.isEmpty || Aborts.stops(f.body), end.taken, "keeps a value the lanes share")
        ).left.map(why =>
          closure(f).filterNot(_ => why.contains("closure `")).fold(why)(c => s"$why, in closure `$c`")
        )

    /** What `f` prints as, if it is the code of a closure that a call which does not know it may call. */
    private def closure(f: Fn): Option[String] =
      val code = Steps.origin(f.instance)
      Option.when(dispatched(code))(code).flatMap(p.a.diagnosticNames.get)

    /** What a lane holds after `e`, or why `e` may not run in one. */
    private def walk(e: Expr, in: Scope, at: Held): Walked =
      val count = (x: Atom.Var, b: Expr) => in.held(x).toLeft(at).flatMap(walk(b, in, _))
      val bound = (x: Atom.Var, rhs: Option[Rhs], b: Expr, end: Held) =>
        val now = if end.gives then end.plus(x) else end
        walk(b, binding(x, rhs, end.gives || end.lends, in), now.copy(gives = false, lends = false))
      e match

        /** What is returned without a reference for it is lent: the count is right already. */
        case Expr.Ret(a) if in.outside(a).exists(!at.has(_)) => Right(at.copy(lends = true))
        case Expr.Ret(a)                                     => moved(List(a), in, at)
        case Expr.Dup(x, b)                                  =>
          in.giver(x) match
            case Some(i) =>
              walk(b, in, at.plus(x).copy(taken = at.taken.updated(i, at.taken.getOrElse(i, 0) + 1)))
            case None => count(x, b)
        case Expr.Drop(x, b) => count(x, b)

        /** The way out of an abort: the lane has no result, and the parent takes back what it gave. */
        case Expr.Let(flag, test @ Rhs.Call(Aborts.test, _, true), Expr.Let(x, Rhs.If(c, out, on), b)) if c == flag =>
          for
            _ <- right(test, in, at)
            left <- walk(out, in, at)
            _ <- Either.cond(left.taken == at.taken, (), uneven)
            end <- walk(on, in, at)
            rest <- bound(x, None, b, end)
          yield rest
        case Expr.Let(x, rhs, b) =>
          for
            after <- right(rhs, in, at)
            end <- joined(Core.branches(rhs), in, after)
            _ <- Either.cond(!end.gives || x.ctype.refs, (), uneven)
            rest <- bound(x, Some(rhs).filterNot(_ => after.gives), b, end)
          yield rest

    private val uneven = "keeps a value the lanes share on some of its paths only"

    /** What a lane holds after a branch, one of `all`: the same after each that returns. */
    private def joined(all: List[Expr], in: Scope, at: Held): Walked =
      val ends = all.map(b => walk(b, in, at.copy(gives = false, lends = false)).map(b -> _))
      ends.collectFirst { case Left(why) => why }.toLeft {
        ends.collect { case Right(b, h) if !Aborts.stops(b) => h }
      }.flatMap {
        case Nil       => Right(at)
        case h :: rest =>
          val same = rest.forall(o => o.refs == h.refs && o.taken == h.taken)
          val all = h :: rest
          Either.cond(same, h.copy(gives = all.exists(_.gives), lends = all.exists(_.lends)), uneven)
      }

    /** `in` after `x` is bound to `rhs`: it is made outside if it is a part of such a value, or holds or is one (`shares`). */
    private def binding(x: Atom.Var, rhs: Option[Rhs], shares: Boolean, in: Scope): Scope =
      val source = rhs.toList.flatMap {
        case Rhs.Move(a)            => List(a)
        case Accessors.Read(o, _)   => List(o)
        case FlatValues.Word(o, _)  => List(o)
        case Rhs.Call(g, as, false) => p.lends(g).toList.map(as)
        case _                      => Nil
      }.flatMap(in.outside)
      val as = rhs.collect { case Rhs.Move(a: Atom.Var) => in.givers.get(a.name) }.flatten
      if !x.ctype.refs || (source.isEmpty && !shares) then in
      else in.copy(shared = in.shared + x.name, givers = in.givers ++ as.map(x.name -> _))

    /** `at` after the values `as` are handed over: one made outside only if the lane was given a reference to it. */
    private def moved(as: List[Atom], in: Scope, at: Held): Walked =
      as.foldLeft[Walked](Right(at)) { (now, a) =>
        now.flatMap(h =>
          in.outside(a) match
            case Some(v) if h.has(v) => Right(h.minus(v).copy(gives = true))
            case _                   => in.held(a).toLeft(h)
        )
      }

    /** What a lane holds after `rhs` itself, not its branches, or why that may not run in one. */
    private def right(rhs: Rhs, in: Scope, before: Held): Walked =
      val at = before.copy(gives = false, lends = false)
      val built = Core.atoms(rhs).collectFirst { case _: Atom.DynTable => "builds a capability table" }
      built.toLeft(at).flatMap(_ =>
        rhs match
          case Rhs.Move(a: Atom.Var) if at.has(a) => moved(List(a), in, at)
          case _: Rhs.Static | _: Rhs.Panic | _: Rhs.Needs | _: Rhs.Move | Accessors.Read(_, _) | _: Rhs.Prim =>
            Right(at)
          case _: Rhs.If | _: Rhs.Switch               => Right(at)
          case Rhs.Call(FlatValues.joinLent, ws, true) =>
            Right(at.copy(lends = ws.exists(in.outside(_).isDefined)))
          case FlatValues.Joined(ws)              => moved(ws, in, at)
          case Rhs.Call(g, as, false)             => call(g, as, in, at)
          case Rhs.Catch(g, as)                   => call(g, as, in, at)
          case Rhs.Call(g, _, true) if !inLane(g) =>
            val by = RuntimeCalls.table.get(g).map(_.by).filter(_.nonEmpty)
            Left(s"calls ${by.getOrElse(s"the runtime's `$g`")}, which is not for lanes")
          case Rhs.Call(Accessors.build | Accessors.fit, as, true) => moved(as, in, at)
          case Rhs.Call(g, as, true)                               => in.held(RuntimeCalls.args(g, as)._2*).toLeft(at)
          case _: Rhs.CallClosure | _: Rhs.CallTable               => Left("calls a function that is not known here")
          case Rhs.Con(_, fs)                                      => moved(fs, in, at)
          case Rhs.Closure(_, cs, _)                               => moved(cs, in, at)
          case Rhs.Reuse(c, _, fs, _)                              => in.held(c).toLeft(at).flatMap(moved(fs, in, _))
          case other                                               => in.held(Core.atoms(other)*).toLeft(at)
      )

    private def call(g: String, as: List[Atom], in: Scope, at: Held): Walked =
      val shared = as.indices.filter(i => in.outside(as(i)).isDefined).toSet
      val owned = (shared -- p.lent(g)).toList.sorted
      for
        after <- moved(owned.map(as(_)), in, at)
        f <- byName.get(g).toRight(s"calls `$g`, which is not known here")
        known = f.params.zip(as).collect {
          case (w, Atom.Var(v, CType.Witness)) if in.witnesses.contains(v) => w.name -> in.witnesses(v)
          case (w, a: Atom.StaticWitness)                                  => w.name -> a
        }
        _ <- within(f, shared, owned.filter(i => in.outside(as(i)).exists(at.has)).toSet, known.toMap)
      yield after

  /** What makes a global one per thread: each lane has its own area for frames. */
  def threadLocal: String = "thread_local(localexec) "

  /** The runtime functions that [[call]] uses. */
  def declarations: String = "declare ptr @fx_lanes(ptr, i64, i64, ptr, ptr, ptr)\n" +
    "declare ptr @llvm.stacksave.p0()\ndeclare void @llvm.stackrestore.p0(ptr)"

  /** The IR of one call: what it needs beside the function it is in, and its own lines. */
  final case class Emitted(globals: String, lines: List[String])

  /** `x = f(args)`, the `n`th call, where lanes may run `f`: the runtime's `fx_lanes` gets the array, the first position
    * and the bound, and calls `f` for parts of them through a function that reads the other arguments from a record on
    * this stack, which is released after: the call may be in a loop.
    */
  def call(x: String, f: String, loop: Loop, args: List[String], n: String): Emitted =
    val name = s"@fx_lane.$n"
    val types = args.map(_.takeWhile(_ != ' '))
    val env = types.mkString("{ ", ", ", " }")
    val passed = types.zipWithIndex.map { (t, i) =>
      if i == loop.index then "i64 %from" else if i == loop.bound then "i64 %to" else s"$t %a$i"
    }
    val loads = types.indices.filterNot(Set(loop.index, loop.bound)).map(i =>
      s"  %p$i = getelementptr inbounds $env, ptr %env, i32 0, i32 $i\n  %a$i = load ${types(i)}, ptr %p$i\n"
    )
    val stores = args.zipWithIndex.flatMap { (a, i) =>
      List(s"  %env.$n.$i = getelementptr inbounds $env, ptr %env.$n, i32 0, i32 $i", s"  store $a, ptr %env.$n.$i")
    }
    val run =
      List(args(loop.array), args(loop.index), args(loop.bound), s"ptr $name", s"ptr %env.$n", s"ptr @fx_site.$n")
    Emitted(
      s"define internal ptr $name(ptr %env, i64 %from, i64 %to) {\n${loads.mkString}" +
        s"  %r = call ptr $f(${passed.mkString(", ")})\n  ret ptr %r\n}\n" +
        s"@fx_site.$n = internal global [2 x i64] zeroinitializer\n",
      List(s"  %sp.$n = call ptr @llvm.stacksave.p0()", s"  %env.$n = alloca $env") ++ stores ++
        List(s"  %$x = call ptr @fx_lanes(${run.mkString(", ")})", s"  call void @llvm.stackrestore.p0(ptr %sp.$n)")
    )
