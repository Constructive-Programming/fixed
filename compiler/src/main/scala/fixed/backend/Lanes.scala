package fixed.backend

/** Which loops may run in parallel lanes (`spec/quantities.md` Rule Q5.13, `docs/plans/parallel-lanes.md`), decided on the
  * reference-counted code the emitter gets: by then a callback is compiled into its loop, and every `dup` and `drop`
  * is there to see. The one shape so far is the loop that fills a new array ([[loop]]). It is taken where a lane
  *   - changes no count of a value made outside it (Rule MM17.1): it only reads what its loop borrows, through every
  *     function it passes it to;
  *   - has no effect but an abort (Rule Q5.13.a.1): it calls the runtime functions of [[inLane]] only, and nothing
  *     that may diverge;
  *   - calls only code that is known: no closure, no table entry.
  */
private[backend] object Lanes:

  /** The positions, in the parameters of a loop that fills an array, of the array, the next position and the bound. */
  final case class Loop(array: Int, index: Int, bound: Int)

  /** `f` as such a loop: `if i >= n: a else: …; put(a, i, v); f(a, i + 1, n, …)`, the other parameters passed on as they
    * are, and the array and the bound used for nothing else.
    */
  def loop(f: Fn): Option[Loop] =
    LoopHints.bounds(f).flatMap { (index, bound) =>
      f.body match
        case Expr.Let(_, _, Expr.Let(r, Rhs.If(_, end, step), Expr.Ret(out))) if out == r =>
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
    val puts = lets.count {
      case (_, Rhs.Call(p, `a` :: `i` :: _, true)) => p.startsWith("fx_array_put_")
      case _                                       => false
    }
    val uses = Core.operands(step).groupMapReduce(identity)(_ => 1)(_ + _)
    puts == 1 && uses.get(a).contains(2) && uses.get(n).contains(1) && again.sizeIs == 1 &&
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

  /** A call of a loop that fills an array: in `caller`, bound to `x`, of `loop`; and why it stays sequential, if so, or
    * where a witness given at run time is a reference's (`open`).
    */
  final case class Site(
      caller: String,
      x: String,
      loop: String,
      refused: Option[String],
      open: Option[String] = None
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
      "fx_array_own",
      "fx_array_len",
      "fx_array_u16le",
      "fx_array_f32le",
      "fx_array_get_u16le",
      "fx_array_get_f32le",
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
      "fx_abort",
      "fx_abort_arith",
      "fx_abort_decode",
      "fx_aborting",
      "fx_abort_catch",
      "fx_abort_payload",
      "fx_abort_caught_depth",
      "fx_abort_caught_end"
    ) ++ RuntimeCalls.pure ++ Arrays.suffixes.flatMap(s => List(s"fx_array_get_$s", s"fx_array_put_$s"))

  /** What lanes may do with a function: `refused`, why they may not run it; `open`, the counts they would change of
    * values whose type only a witness gives, by that witness: lanes may run it where each is an immediate's.
    */
  final case class Verdict(refused: Option[String], open: Map[Atom.Var, String])

  /** What `p` lets a lane do. */
  final class Check(p: Lending.Prepared):
    private val byName = p.counted.map(f => f.name -> f).toMap
    private val dispatched = p.counted.filter(f => Dispatch.calls(f.name)).flatMap(f => Core.callees(f.body))
      .map(Steps.origin).toSet
    private val seen = scala.collection.mutable.Set.empty[(String, Set[Int], List[Option[Atom]])]
    private val open = scala.collection.mutable.LinkedHashMap.empty[Atom.Var, String]

    /** The variables of a function that hold values made outside the lane, and what its witnesses are in the function the
      * lanes start in, if that is known.
      */
    final private case class Scope(shared: Set[String], witnesses: Map[String, Atom]):
      def outside(a: Atom): Option[Atom.Var] = Core.countedVar(a).filter(v => shared(v.name))
      def held(as: Atom*): Option[String] = as.flatMap(outside).flatMap(counts(_, witnesses)).headOption

    /** Why no lane may run `f` on what its caller has; `own`: the parameter with the array that lanes fill; `passed`: the
      * arguments, if the lanes start in the caller and not in `f` itself.
      */
    def why(f: Fn, own: Option[Int], passed: Option[List[Atom]] = None): Verdict =
      seen.clear()
      open.clear()
      val shared = f.params.indices.filter(i => !own.contains(i) && f.params(i).ctype.counted).toSet
      val from = passed.fold((f.params ++ bound(f.body)).map(w => w -> w))(f.params.zip(_))
      val witnesses = from.collect { case (w, a) if w.ctype == CType.Witness => w.name -> a }.toMap
      val taken = (shared -- p.lent(f.name)).toList.sorted.map(f.params(_))
      val refused =
        if own.isDefined && p.placed.takes(f.name) then Some("its result goes to the caller's frame")
        else taken.flatMap(counts(_, witnesses)).headOption.orElse(within(f, shared, witnesses))
      Verdict(refused, open.toMap)

    /** What `e` binds before its first branch. */
    private def bound(e: Expr): List[Atom.Var] =
      e match
        case Expr.Let(x, r, b) if Core.branches(r).isEmpty => x :: bound(b)
        case _                                             => Nil

    /** Why no lane may change the count of `x`: none if its witness is an immediate's, which has no count. */
    private def counts(x: Atom.Var, witnesses: Map[String, Atom]): Option[String] =
      val why = s"changes the count of ${FipCheck.value(p.a, x)}, which the lanes would share"
      Core.witnessOf(x).flatMap(w => witnesses.get(w.name)) match
        case Some(Atom.StaticWitness(n)) if n.startsWith("imm") => None
        case Some(w: Atom.Var)                                  =>
          open.getOrElseUpdate(w, why)
          None
        case _ => Some(why)

    /** Why `f`, whose parameters at `shared` are made outside the lane, may not run in one. */
    private def within(f: Fn, shared: Set[Int], witnesses: Map[String, Atom]): Option[String] =
      if !seen.add((f.name, shared, f.params.map(x => witnesses.get(x.name)))) then None
      else if p.a.diverging(f.instance.takeWhile(c => c != '#' && c != '@')) then
        Some(closure(f).fold(s"`${p.a.shown(f.instance)}` may diverge")(c => s"closure `$c` may diverge"))
      else
        walk(f.body, Scope(shared.map(f.params(_).name), witnesses)).map(why =>
          closure(f).filterNot(_ => why.contains("closure `")).fold(why)(c => s"$why, in closure `$c`")
        )

    /** What `f` prints as, if it is the code of a closure that a call which does not know it may call. */
    private def closure(f: Fn): Option[String] =
      val code = Steps.origin(f.instance)
      Option.when(dispatched(code))(code).flatMap(p.a.diagnosticNames.get)

    /** Why `e` may not run in a lane. */
    private def walk(e: Expr, in: Scope): Option[String] =
      val count = (x: Atom, b: Expr) => in.held(x).orElse(walk(b, in))
      e match
        case Expr.Ret(a)         => in.held(a)
        case Expr.Dup(x, b)      => count(x, b)
        case Expr.Drop(x, b)     => count(x, b)
        case Expr.Let(x, rhs, b) =>
          val part = rhs match
            case Rhs.Move(a)          => in.outside(a).isDefined
            case Accessors.Read(o, _) => in.outside(o).isDefined
            case _                    => false
          right(rhs, in)
            .orElse(Core.branches(rhs).flatMap(walk(_, in)).headOption)
            .orElse(walk(b, if part && x.ctype.counted then in.copy(shared = in.shared + x.name) else in))

    /** Why `rhs` itself, not its branches, may not run in a lane. */
    private def right(rhs: Rhs, in: Scope): Option[String] =
      val built = Core.atoms(rhs).collectFirst { case _: Atom.DynTable => "builds a capability table" }
      built.orElse(rhs match
        case _: Rhs.Static | _: Rhs.Panic | _: Rhs.Move | Accessors.Read(_, _) | _: Rhs.Prim => None
        case _: Rhs.If | _: Rhs.Switch                                                       => None
        case Rhs.Call(g, as, false)                                                          => call(g, as, in)
        case Rhs.Catch(g, as)                                                                => call(g, as, in)
        case Rhs.Call(g, _, true) if !inLane(g)                                              =>
          val by = RuntimeCalls.table.get(g).map(_.by).filter(_.nonEmpty)
          Some(s"calls ${by.getOrElse(s"the runtime's `$g`")}, which is not for lanes")
        case Rhs.Call(g, as, true)                 => in.held(RuntimeCalls.args(g, as)._2*)
        case _: Rhs.CallClosure | _: Rhs.CallTable => Some("calls a function that is not known here")
        case other                                 => in.held(Core.atoms(other)*))

    private def call(g: String, as: List[Atom], in: Scope): Option[String] =
      val shared = as.indices.filter(i => in.outside(as(i)).isDefined).toSet
      in.held((shared -- p.lent(g)).toList.sorted.map(as(_))*).orElse(
        byName.get(g).fold(Some(s"calls `$g`, which is not known here")) { f =>
          val known = f.params.zip(as).collect {
            case (w, Atom.Var(v, CType.Witness)) if in.witnesses.contains(v) => w.name -> in.witnesses(v)
            case (w, a: Atom.StaticWitness)                                  => w.name -> a
          }
          within(f, shared, known.toMap)
        }
      )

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
  def call(x: String, f: String, loop: Loop, args: List[String], n: Int): Emitted =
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
