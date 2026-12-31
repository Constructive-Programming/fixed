package fixed.backend

/** What the emitted code tells LLVM about loops and calls, and LLVM does not see in time: none changes what a program
  * does.
  */
private[backend] object LoopHints:

  /** ponytail: a fixed count of steps, whatever a step costs; weigh the body if code size suffers. */
  private val most = 8

  /** What LLVM is told of a loop: to unroll it whole, to leave it as it is, or not to unroll it. That is for the later
    * rounds of [[FirstStep]]: copies of a chain of remainders wait for each other, so they are more code and slower.
    */
  enum Hint(val text: String):
    case Unrolled extends Hint("!{!\"llvm.loop.unroll.full\"}")
    case Scalar extends Hint("!{!\"llvm.loop.vectorize.enable\", i1 false}")
    case Rolled extends Hint("!{!\"llvm.loop.unroll.disable\"}")

  /** The loops of `fns` that have a hint, each with the number of its node. The last hint of a loop is the one it gets. */
  def apply(fns: List[Fn]): Map[String, (Hint, Int)] =
    val later = fns.map(_.name).filter(FirstStep.isLater)
    val hinted = later.map(_ -> Hint.Rolled) ++ searches(fns).map(_ -> Hint.Scalar) ++
      short(fns).map(_ -> Hint.Unrolled)
    hinted.toMap.toList.sortBy(_._1).zip(LazyList.from(Hint.values.length)).map { case ((f, h), n) =>
      f -> (h, n)
    }.toMap

  /** The loops of `hinted` whose rounds are not to be split over rows: all but the later rounds of a loop. */
  def whole(hinted: Iterable[(String, (Hint, Int))]): Iterable[String] =
    hinted.collect { case (f, (hint, _)) if hint != Hint.Rolled => f }

  /** The metadata nodes of `loops`, one each, last in the module. */
  def nodes(loops: Iterable[(Hint, Int)]): String =
    if loops.isEmpty then ""
    else
      Hint.values.map(h => s"!${h.ordinal} = ${h.text}\n").mkString +
        loops.toList.sortBy(_._2).map((h, n) => s"!$n = distinct !{!$n, !${h.ordinal}}\n").mkString

  /** The loops of a fused stream ([[CodataFusion]]) that look for its next element: they end in more than one way, and
    * one goes on to code that starts them again. One is entered for each element and finds the next after a few steps, so
    * LLVM's vectors would cost their preparation each time and gain nothing.
    */
  private def searches(fns: List[Fn]): List[String] =
    val byName = fns.map(f => f.name -> f).toMap
    fns.filter { f =>
      CodataFusion.copied(f.name) && {
        val (loops, others) = ends(f.body).partition(_.contains(f.name))
        loops.nonEmpty && others.sizeIs > 1 && others.flatten.exists(g => Core.reach(Set(g), byName)(f.name))
      }
    }.map(_.name)

  /** The ways `e` ends: the function it calls last, or none. */
  private def ends(e: Expr): List[Option[String]] = e match
    case Expr.Let(x, Rhs.Call(g, _, false), Expr.Ret(y)) if y == x              => List(Some(g))
    case Expr.Let(x, rhs, Expr.Ret(y)) if y == x && Core.branches(rhs).nonEmpty => Core.branches(rhs).flatMap(ends)
    case Expr.Let(_, _, b)                                                      => ends(b)
    case Expr.Dup(_, b)                                                         => ends(b)
    case Expr.Drop(_, b)                                                        => ends(b)
    case Expr.Ret(_)                                                            => List(None)

  /** Whether the jumps back of `f` meet in one block, as those of a loop in C do: a fused stream has one where it takes
    * an element and one where it passes it over. LLVM makes two loops of such a loop, one in the other, and vectors of
    * the inner one, which runs for an element or two.
    */
  private def meets(f: Fn): Boolean = CodataFusion.copied(f.name) && ends(f.body).count(_.contains(f.name)) > 1

  /** A jump back to the start of `f`, which has the hint `loop`. */
  def back(f: Option[Fn], loop: Option[(Hint, Int)]): String =
    if f.exists(meets) then "  br label %again" else start(loop)

  private def start(loop: Option[(Hint, Int)]): String =
    s"  br label %loop${loop.fold("")((_, n) => s", !llvm.loop !$n")}"

  /** What each of `jumps` gives the phi of parameter `i`. */
  def incoming(jumps: Iterable[(EmitLLVM.Label, List[String])], i: Int): String =
    jumps.map((l, as) => s"[ ${as(i)}, %${l.name} ]").mkString(", ")

  /** The block in which the `jumps` of `f` meet, if they do, and the one jump that it then makes. */
  def meeting(
      f: Fn,
      jumps: List[(EmitLLVM.Label, List[String])],
      loop: Option[(Hint, Int)]
  ): Option[(String, (EmitLLVM.Label, List[String]))] =
    Option.when(meets(f) && jumps.nonEmpty) {
      val next = f.params.map(p => s"%${p.name}.again")
      val phis = f.params.zipWithIndex.map { (p, i) =>
        s"  ${next(i)} = phi ${EmitLLVM.llType(p.ctype)} ${incoming(jumps, i)}\n"
      }
      s"again:\n${phis.mkString}${start(loop)}" -> (EmitLLVM.Label("again") -> next)
    }

  /** The folds over a small range known at compile time: loops that run while one parameter
    * is below another, every call from outside giving both as constants at most [[most]] apart.
    */
  def short(fns: List[Fn]): Set[String] =
    val counted = fns.flatMap(f => bounds(f).map(f.name -> _)).toMap
    val starts =
      for
        f <- fns
        (g, as) <- Core.lets(f.body).flatMap((_, r) => started(r))
        if g != f.name && counted.contains(g)
      yield g -> as
    val from = starts.groupMap(_._1)(_._2)
    fns.map(_.name).filter(g => from.get(g).exists(_.forall(steps(_, counted(g))))).toSet

  /** The function that `r` calls by its name, and the arguments. */
  def started(r: Rhs): Option[(String, List[Atom])] = r match
    case Rhs.Call(g, as, false) => Some(g -> as)
    case Rhs.Catch(g, as)       => Some(g -> as)
    case _                      => None

  private def steps(as: List[Atom], at: (Int, Int)): Boolean = (as(at._1), as(at._2)) match
    case (Atom.IntC(from, _), Atom.IntC(to, _)) => to - from <= most
    case _                                      => false

  /** The positions of the parameters `f` compares first, where it ends once the first reaches the second. */
  def bounds(f: Fn): Option[(Int, Int)] = f.body match
    case Needs.Past(
          _,
          Expr.Let(c, Rhs.Prim(PrimOp.Ge, List(i: Atom.Var, n: Atom.Var)), Expr.Let(_, Rhs.If(t, _, _), _))
        )
        if t == c =>
      Some((f.params.indexOf(i), f.params.indexOf(n))).filter((a, b) => a >= 0 && b >= 0)
    case _ => None

  /** Whether `f`'s first parameter is the new array only its loop holds (`Arrays.arrayTabulate`): `noalias`. */
  def fresh(f: Fn): Boolean = f.name.startsWith("Array of ") && Steps.origin(f.name).endsWith(Arrays.loop)

  /** The most `let`s that the copies of one function add. ponytail: a `let` counts one, whatever it costs. */
  private val growth = 48

  /** The functions put in place of their calls, with the mark each carries: in a program, those whose copies stay within
    * [[growth]], that nothing but a call names, and that never reach themselves. LLVM puts a function with one call in
    * place unasked. The parts of a loop cut into runs have marks of their own ([[Reductions.mark]]).
    */
  def inlined(fns: List[Fn]): Map[String, String] =
    val byName = fns.map(f => f.name -> f).toMap
    val lets = fns.flatMap(f => Core.lets(f.body).map(_._2))
    val sites = lets.collect { case Rhs.Call(g, _, false) => g }.groupMapReduce(identity)(_ => 1)(_ + _)
    val named = Core.indirectEntries(fns) ++ lets.collect { case Rhs.Catch(g, _) => g } + "main"
    fns.filter { f =>
      byName.contains("main") && sites.get(f.name).exists(n => n > 1 && (n - 1) * Core.lets(f.body).size <= growth) &&
      !named(f.name) &&
      !Core.reach(Core.callees(f.body), byName)(f.name)
    }.map(_.name -> " alwaysinline").toMap ++ fns.flatMap(f => Reductions.mark(f.name).map(f.name -> _))
