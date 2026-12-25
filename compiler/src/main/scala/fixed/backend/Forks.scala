package fixed.backend

import scala.collection.mutable

import fixed.backend.Atom.Var
import fixed.backend.Expr.Let

/** Which functions may run the calls they make of themselves in parallel lanes (`spec/quantities.md` Rule Q5.13,
  * `docs/plans/parallel-lanes.md`), and the code that does so: a tree's `fold`, and a program's own recursions with two
  * calls or more that do not use each other's results. Decided on reference-counted code, as [[Lanes]] is, and by what it
  * asks of a lane.
  *
  * Such a function `f` stays as it is and gets a second version, `f#lanes`, that every other function calls. Where `f`
  * calls itself two times or more, `f#lanes` first offers all those calls, its sides, to the runtime's `fx_fork`; each side
  * is a call of `f#lanes`, so they fork again. If the runtime takes none, because the threads have work enough or the calls
  * are too short, `f#lanes` calls `f`: from there on the code is the sequential one. A side that another thread runs builds
  * a result for the caller's area in one of its own, which the runtime links in (Rule MM17.1).
  */
private[backend] object Forks:

  /** As many sides as the runtime's `MAX_SIDES`; a call after them is an ordinary one. */
  private val most = 8

  /** A call of the function by itself, bound to `x`, and the steps before it that it needs or that would fail first. */
  final private case class Side(steps: List[(Var, Rhs)], args: List[Atom], x: Var)

  /** The program with the second versions, `second` of each function that has one, those that cannot abort (`total`),
    * and the IR of the calls that second versions make of the runtime (`offers`).
    */
  final case class Built(
      placed: Frames,
      counted: List[Fn],
      total: Set[String],
      second: Map[String, String] = Map.empty,
      offers: Map[String, String] = Map.empty
  )

  /** A call in a function, bound to `x`, of `loop`, a function with sides; and why it stays sequential, if so. */
  def calls(p: Lending.Prepared): Map[String, List[Lanes.Site]] =
    val why = verdicts(p)
    (for
      f <- p.counted
      case (x, Rhs.Call(g, _, false)) <- Core.lets(f.body) if g != f.name
      refused <- why.get(g)
    yield Lanes.Site(f.name, x.name, g, refused.refused, refused.open.values.headOption)).groupBy(_.caller)

  /** The functions with sides, and what lanes may do with each. */
  private def verdicts(p: Lending.Prepared): Map[String, Lanes.Verdict] =
    val check = Lanes.Check(p)
    val no = (why: String) => Lanes.Verdict(Some(why), Map.empty)
    p.counted.filter(forks).map(f =>
      f.name ->
        (if hole(f) then no("its result goes into a cell of its caller")
         else if scattered(f, p.placed) then
           no("its calls of itself build in different places, or cells without a count word")
         else check.why(f, None))
    ).toMap

  /** The parameters that `f` borrows if it only reads them, whatever its callers do ([[Consume]]): all, if it has sides.
    * The copy a `fip fn` runs owns them as before: a value given up inside a `fip fn` is freed by who reads it.
    */
  def standing(f: Fn): Set[Int] =
    if Regions.origin(f.name) == f.name && !hole(f) && forks(f) then f.params.indices.toSet else Set.empty

  private def forks(f: Fn): Boolean =
    def in(e: Expr): Boolean =
      e match
        case Let(x, Rhs.Call(f.name, _, false), b) => sides(f, x, b).nonEmpty || in(b)
        case Let(_, r, b)                          => Core.branches(r).exists(in) || in(b)
        case Expr.Dup(_, b)                        => in(b)
        case Expr.Drop(_, b)                       => in(b)
        case Expr.Ret(_)                           => false
    in(f.body)

  /** Whether `f` puts its result into a cell its caller gives it. */
  private def hole(f: Fn): Boolean = (f.ret :: f.params.map(_.ctype)).contains(CType.Hole)

  /** Whether what `f` gets from its calls of itself is not all in one area with a count word, as `fx_fork` has it. */
  private def scattered(f: Fn, placed: Frames): Boolean =
    val calls = Core.lets(f.body).collect { case (x, Rhs.Call(f.name, _, false)) => x.name }
    calls.map(placed.area(f.name, _)).distinct.sizeIs > 1 || calls.exists(placed.bare.getOrElse(f.name, Set.empty))

  /** The calls `f` makes of itself in `rest`, what follows such a call bound to `first`, that surely run once it has
    * returned and need neither its result nor each other's. Nothing between them can fail but their own steps, which each
    * side runs first: so what fails first is the same in lanes.
    */
  private def sides(f: Fn, first: Var, rest: Expr): List[Side] =
    val types = f.params.map(_.ctype)
    val names = (as: List[Atom]) => as.flatMap(Core.vars).map(_.name).toSet
    val checks = (r: Rhs) =>
      r match
        case Rhs.Prim(op, _) => Aborts.checks(op)
        case _               => false
    def needed(steps: List[(Var, Rhs)], as: List[Atom]): List[(Var, Rhs)] =
      steps.foldLeft((List.empty[(Var, Rhs)], names(as))) { case ((kept, used), (x, r)) =>
        if used(x.name) || checks(r) then ((x, r) :: kept, used ++ names(Core.atoms(r))) else (kept, used)
      }._1

    /** `late`: the variables that hold a result of a side or a part of one; `steps`: the others so far, the last first. */
    def follow(e: Expr, late: Set[String], steps: List[(Var, Rhs)]): List[Side] =
      e match
        case Expr.Ret(_)     => Nil
        case Expr.Dup(_, b)  => follow(b, late, steps)
        case Expr.Drop(_, b) => follow(b, late, steps)
        case Let(flag, Rhs.Call(Aborts.test, _, true), Let(_, Rhs.If(c, _, on), _)) if c == flag =>
          follow(on, late, steps)
        case Let(x, r, b) =>
          val early = names(Core.atoms(r)).intersect(late).isEmpty
          r match
            case Rhs.Call(f.name, as, false) if early && as.map(_.tpe) == types && x.ctype == f.ret =>
              Side(needed(steps, as), as, x) :: follow(b, late + x.name, steps)
            case _: Rhs.Prim | _: Rhs.Move | Accessors.Read(_, _) if early => follow(b, late, (x, r) :: steps)
            case _: Rhs.Move | Accessors.Read(_, _) | _: Rhs.Con | _: Rhs.Hole | _: Rhs.Fill =>
              follow(b, late + x.name, steps)
            case _: Rhs.Prim if !checks(r) => follow(b, late + x.name, steps)
            case _                         => Nil
    if first.ctype == f.ret then follow(rest, Set(first.name), Nil).take(most - 1) else Nil

  /** `p` with a second version of each function whose sides lanes may run. `total`: the functions that cannot abort. */
  def apply(p: Lending.Prepared, total: Set[String]): Built =
    val may = verdicts(p).filter(_._2.refused.isEmpty)
    val second = may.map((f, _) => f -> s"$f#lanes")
    if second.isEmpty then Built(p.placed, p.counted, total)
    else
      val to = (g: String) => second.getOrElse(g, g)
      val split = p.counted.filter(f => second.contains(f.name)).map(f =>
        f -> Split(f, to, p, total(f.name), may(f.name).open.keySet)
      )
      val others =
        p.counted.map(f => if second.contains(f.name) then f else f.copy(body = Regions.retarget(f.body, to)))
      def copied[A](m: Map[String, A]) = m ++ second.flatMap((f, n) => m.get(f).map(n -> _))
      val made = split.flatMap((f, s) => s.fns.map(_.name -> f.name))
      val placed = p.placed.copy(
        fns = p.placed.fns ++ p.placed.fns.flatMap(f => second.get(f.name).map(n => f.copy(name = n))),
        areas = copied(p.placed.areas) ++ split.flatMap(_._2.built),
        frame = copied(p.placed.frame),
        bare = p.placed.bare ++ made.flatMap((n, f) => p.placed.bare.get(f).map(n -> _))
      )
      Built(
        placed,
        others ++ split.flatMap(_._2.fns),
        total ++ made.collect { case (n, f) if total(f) => n },
        second,
        split.flatMap(_._2.offers).toMap.updated(
          "fx_fork",
          "declare i64 @fx_fork(ptr, ptr, i64, i32, ptr, ptr)\n" +
            s"@fx_forked = external ${Lanes.threadLocal}global [$most x i64]\n"
        )
      )

  /** The second version of `f`, its functions first, and the IR of the calls they make of the runtime; `to` gives the
    * second version of any function, `f` included; lanes may run the calls where each witness of `open` is an immediate's.
    */
  final private class Split(f: Fn, to: String => String, p: Lending.Prepared, total: Boolean, open: Set[Var]):
    private val ret = EmitLLVM.llType(f.ret)

    /** The areas of the calls in what is [[made]]. */
    val built = mutable.ListBuffer.empty[(String, Map[String, Frames.Area])]
    private val made = mutable.ListBuffer.empty[Fn]
    val offers = mutable.LinkedHashMap.empty[String, String]

    val fns: List[Fn] =
      val body = go(Regions.retarget(f.body, g => if g == f.name then g else to(g)), Map.empty)
      f.copy(name = to(f.name), body = body) :: made.toList

    /** `as`: what each variable of a side that is already forked is bound to instead. */
    private def go(e: Expr, as: Map[String, Rhs]): Expr =
      e match
        case Let(x, _, b) if as.contains(x.name)          => Let(x, as(x.name), go(b, as))
        case Let(x, r @ Rhs.Call(f.name, args, false), b) =>
          sides(f, x, b) match
            case Nil  => Let(x, r, go(b, as))
            case more => fork(Side(Nil, args, x) :: more, b, as)
        case Let(x, r, b)    => Let(x, r.mapBranches(go(_, as)), go(b, as))
        case Expr.Dup(x, b)  => Expr.Dup(x, go(b, as))
        case Expr.Drop(x, b) => Expr.Drop(x, go(b, as))
        case Expr.Ret(_)     => e

    private def fork(all: List[Side], rest: Expr, as: Map[String, Rhs]): Expr =
      val at = s"${f.name}:${offers.size}"
      val got: Var = Var(s"fx.got.${offers.size}", CType.Int(64, true))
      val bodies = all.map(run)
      val vars = (bodies.flatMap(_.freeVars) ++ open).distinct.sortBy(_.name)
      val runs = bodies.zipWithIndex.map((b, i) => Fn(s"${f.name}#side${offers.size}.$i", vars, f.ret, b))
      made ++= runs
      val dest = p.placed.area(f.name, all.head.x.name).map { area =>
        built ++= runs.zip(all).map((r, s) => r.name -> Map(s.x.name -> Frames.Area.Dest))
        Var(if area == Frames.Area.Dest then "fx.dest" else "fx.own", CType.Position)
      }.toList
      offers(s"fx::sides:$at") = offer(at, vars, runs, dest.nonEmpty)
      val instead = all.zipWithIndex.map { (s, i) =>
        val side = s"fx::side:$at:$i"
        offers(side) = read(side, i, dest.nonEmpty)
        s.x.name -> Rhs.Call(side, got :: s.args ++ dest, runtime = true)
      }.toMap
      Let(
        got,
        Rhs.Call(s"fx::sides:$at", vars ++ dest, runtime = true),
        Let(all.head.x, instead(all.head.x.name), go(rest, as ++ instead))
      )

    /** The code of side `s`: a step that fails skips the call. */
    private def run(s: Side): Expr =
      val call: Expr = Let(s.x, Rhs.Call(to(f.name), s.args, runtime = false), Expr.Ret(s.x))
      s.steps.zipWithIndex.foldRight(call) { case (((x, r), n), b) =>
        r match
          case Rhs.Prim(op, _) if p.a.arithmetic.isDefined && Aborts.checks(op) => Let(x, r, Aborts.check(f.ret, b, n))
          case _                                                                => Let(x, r, b)
      }

    /** The IR of the call that offers the sides `runs` to the runtime, which gets what they use in a record on this stack
      * and runs side `i` through a function that stores its result: how many ran. What only a witness tells is read from
      * it here: whether the results are references, and whether a lane would change the count of one it shares. `dest`: the
      * results go to an area, the last argument.
      */
    private def offer(at: String, vars: List[Var], runs: List[Fn], dest: Boolean): String =
      val types = vars.map(v => EmitLLVM.llType(v.ctype))
      val env = types.mkString("{ ", ", ", " }")
      val params = types.zipWithIndex.map((t, i) => s"$t %a$i").mkString(", ")
      def fields(f: (String, Int) => String) = types.zipWithIndex.map { (t, i) =>
        s"  %p$i = getelementptr inbounds $env, ptr %env, i32 0, i32 $i\n${f(t, i)}\n"
      }.mkString
      val passed = params + (if dest then ", ptr %dest" else "")
      val cases = runs.zipWithIndex.map { (r, i) =>
        s"side$i:\n  %r$i = call $ret ${EmitLLVM.user(r.name)}($passed)\n  store $ret %r$i, ptr %to\n  ret void\n"
      }
      def kind(w: Var) = s"%k${vars.indexOf(w)}"
      val result = Core.witnessOf(Var("", f.ret))
      val tested = open.toList.sortBy(_.name)
      val kinds = (tested ++ result).distinct.map(w => s"  ${kind(w)} = load i64, ptr %a${vars.indexOf(w)}\n").mkString
      val tests = tested.zipWithIndex.map { (w, i) =>
        s"  %ref$i = icmp ne i64 ${kind(w)}, 0\n  br i1 %ref$i, label %alone, label %may$i\nmay$i:\n"
      }.mkString
      val abort = if total then 0 else 2
      val (flag, flags) = result.fold(("", s"${abort + (if f.ret.boxed then 1 else 0)}"))(w =>
        (s"  %counted = trunc i64 ${kind(w)} to i32\n  %flags = or i32 %counted, $abort\n", "%flags")
      )
      s"@\"fx::site:$at\" = internal global [6 x i64] zeroinitializer\n" +
        s"define internal void @\"fx::run:$at\"(ptr %env, i64 %i, ptr %out, ptr %dest) {\n" +
        fields((t, i) => s"  %a$i = load $t, ptr %p$i") + "  %to = getelementptr inbounds i64, ptr %out, i64 %i\n" +
        s"  switch i64 %i, label %side0 [ ${runs.indices.tail.map(i => s"i64 $i, label %side$i").mkString(" ")} ]\n" +
        s"${cases.mkString}}\ndefine internal i64 @\"fx::sides:$at\"($passed) alwaysinline {\n  %env = alloca $env\n" +
        kinds + tests + flag +
        fields((t, i) => s"  store $t %a$i, ptr %p$i") +
        s"  %got = call i64 @fx_fork(ptr @\"fx::run:$at\", ptr %env, i64 ${runs.size}, i32 $flags, " +
        s"ptr @\"fx::site:$at\", ptr ${if dest then "%dest" else "null"})\n  ret i64 %got\n${
            if tested.isEmpty then "" else "alone:\n  ret i64 0\n"
          }}\n"

    /** The IR of `side`, the result of side `i`: the runtime's if it ran it, else that of the call, made now. */
    private def read(side: String, i: Int, dest: Boolean): String =
      val own = f.params.zipWithIndex.map((p, j) => s"${EmitLLVM.llType(p.ctype)} %a$j")
      val params = own ++ Option.when(dest)("ptr %dest")
      val args = own ++ Option.when(p.placed.takes(f.name))(if dest then "ptr %dest" else "ptr null")
      s"define internal $ret @\"$side\"(${("i64 %got" :: params).mkString(", ")}) alwaysinline {\n" +
        s"  %ran = icmp ugt i64 %got, $i\n  br i1 %ran, label %read, label %call\nread:\n" +
        s"  %p = getelementptr inbounds [$most x i64], ptr @fx_forked, i64 0, i64 $i\n  %v = load $ret, ptr %p\n" +
        s"  ret $ret %v\ncall:\n  %r = call $ret ${EmitLLVM.user(f.name)}(${args.mkString(", ")})\n  ret $ret %r\n}\n"
