package fixed.backend

/** What the emitted code tells LLVM about loops and calls, and LLVM does not see in time: none changes what a program
  * does.
  */
private[backend] object LoopHints:

  /** ponytail: a fixed count of steps, whatever a step costs; weigh the body if code size suffers. */
  private val most = 8

  /** The metadata nodes of `loops`, one each, last in the module. */
  def nodes(loops: Map[String, Int]): String =
    loops.toList.sortBy(_._2).map((f, n) =>
      s"!$n = distinct !{!$n, !{!\"llvm.loop.unroll.${if FirstStep.isLater(f) then "disable" else "full"}\"}}\n"
    ).mkString

  /** What a jump back to the start of `loop` ends with. */
  def named(loop: Option[Int]): String = loop.fold("")(n => s", !llvm.loop !$n")

  /** The loops with a hint, each with its node's number: [[short]] ones, unrolled, and the later rounds of [[FirstStep]],
    * not: copies of a chain of remainders wait for each other, so they are more code and slower.
    */
  def hinted(fns: List[Fn]): Map[
    String,
    Int
  ] = (short(fns) ++ fns.map(_.name).filter(FirstStep.isLater)).distinct.zip(LazyList.from(1)).toMap

  /** The folds over a small range known at compile time: loops that run while one parameter is below another, every call
    * from outside giving both as constants at most [[most]] apart.
    */
  def short(fns: List[Fn]): List[String] =
    val counted = fns.flatMap(f => bounds(f).map(f.name -> _)).toMap
    val starts =
      for
        f <- fns
        (g, as) <- Core.lets(f.body).flatMap((_, r) => started(r))
        if g != f.name && counted.contains(g)
      yield g -> as
    val from = starts.groupMap(_._1)(_._2)
    fns.map(_.name).filter(g => from.get(g).exists(_.forall(steps(_, counted(g)))))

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
