package fixed.backend

/** The backend's use of M10's facts that is not reuse (`docs/plans/phase-3.4-qtt.md` §3.6):
  * demand-`0` parameters are erased from function and calls, and `read` parameters are borrowed
  * (`Rc` neither transfers nor drops them, Rule PR8.2) when some caller keeps the argument live
  * after the call, or borrows it itself. Where every call is the argument's last use, borrowing
  * saves nothing and moves the freeing into a second pass after the callee (measured: +18% on
  * `bintrees`), so the parameter stays owned and the callee frees as it reads. Both apply only to
  * functions called directly: a closure's code is called through `CallClosure`, whose convention
  * is fixed, and `main` is called by the runtime. Arguments are atoms, already evaluated by
  * earlier `Let`s, so erasing one never removes an effect (Rule Q6.1.3). A table entry is called
  * only through its table, so it is as indirect as a closure's code. A `fip fn` never borrows: a caller that
  * keeps the value duplicates it before the call (Rule MM18.3, one body). A loop (a function calling
  * itself in tail position) borrows a parameter only where it passes a borrowed value back to it
  * ([[inLoop]]): a traversal of a list its caller keeps then counts nothing per step.
  */
object Consume:

  /** The rewritten functions and each function's borrowed parameter indices (after erasure). */
  def apply(a: Analysed): (List[Fn], Map[String, Set[Int]]) =
    val indirect = Core.indirectEntries(a.fns) + "main"
    val needs = (f: Fn) => if indirect(f.name) then Nil else a.demands.params.getOrElse(f.instance, Nil)
    val erased =
      a.fns.map(f =>
        f.name -> needs(f).zipWithIndex.collect { case (n, i) if n.root == Demand.Zero && !witness(f, i) => i }.toSet
      ).toMap
    val reading = (f: Fn) => f.params.indices.filter(i => needs(f).lift(i).exists(readOnly)).toSet
    val reads = a.fns.map(f => f.name -> (if fip(a, f.name) && !lending(f.name) then Set.empty else reading(f))).toMap

    /** Borrowed (original) indices, grown to a fixpoint from none. */
    @annotation.tailrec
    def grow(lent: Map[String, Set[Int]]): Map[String, Set[Int]] =
      val kept = a.fns.flatMap { f =>
        val lentHere = lentVars(f, lent(f.name))
        liveAfter(f.body, lentHere.map(_.name), lentHere)
      }.toSet
      val next = a.fns.map(f =>
        f.name -> (
          if DiagnosticRuntime.isPrinter(f.name) then reads(f.name)
          else if lending(f.name) then reads(f.name)
          else inLoop(f, reads(f.name).filter(i => kept((f.name, i))))
        )
      ).toMap
      if next == lent then lent else grow(next)
    val lent = grow(a.fns.map(_.name -> Set.empty[Int]).toMap)
    val borrowed = a.fns.map { f =>
      val kept = f.params.indices.filterNot(erased(f.name))
      f.name -> kept.zipWithIndex.collect { case (i, j) if lent(f.name)(i) => j }.toSet
    }.toMap
    val drop =
      (f: String, as: List[Atom]) => as.zipWithIndex.filterNot((_, i) => erased.getOrElse(f, Set.empty)(i)).map(_._1)
    val fns = a.fns.map { f =>
      val params = drop(f.name, f.params).collect { case v: Atom.Var => v }
      f.copy(params = params, body = unread(calls(f.body, drop), f.params.toSet -- params))
    }
    (fns, borrowed)

  /** Whether `f` is the one body of a `fip fn`, top-level or nested, or a direct copy of a nested one's code: it
    * owns its parameters whatever its callers keep (Rule MM18.3), so that the code built is the code judged.
    */
  private[backend] def fip(a: Analysed, f: String): Boolean = a.fips.contains(f) || a.nested.contains(Steps.origin(f))

  /** Whether `f` is a `fip fn`'s borrowing copy ([[Lending]]): it borrows every parameter it only reads. */
  private[backend] def lending(f: String): Boolean = f.endsWith(Regions.lend)

  /** The counted parameters of `f` its demand only reads: those a borrowing copy borrows. */
  private[backend] def read(a: Analysed, f: Fn): Set[Int] =
    val needs = a.demands.params.getOrElse(f.instance, Nil)
    f.params.indices.filter(i => f.params(i).ctype.counted && needs.lift(i).exists(readOnly)).toSet

  /** The variables of `f` borrowed when its parameters at `lent` are ([[Rc.lentFields]]). */
  private def lentVars(f: Fn, lent: Set[Int]): Set[Atom.Var] =
    Rc.lentFields(f.body, lent.map(f.params(_)))

  /** The parameters among `lent` whose argument at each self call in tail position (a jump) is
    * borrowed too: an owned one would be dropped after the call, which would then not be a jump.
    */
  @annotation.tailrec
  private def inLoop(f: Fn, lent: Set[Int]): Set[Int] =
    val (vars, calls) = (lentVars(f, lent), tailCalls(f.body, f.name))
    val ok = lent.filter(i => calls.forall(as => Core.countedVar(as(i)).forall(vars)))
    if ok == lent then lent else inLoop(f, ok)

  /** The arguments of each call `f` makes of itself in tail position. */
  private def tailCalls(e: Expr, self: String): List[List[Atom]] =
    e match
      case Expr.Let(x, Rhs.Call(g, as, false), Expr.Ret(y)) if g == self && y == x => List(as)
      case Expr.Let(x, rhs, body)                                                  =>
        (if body == Expr.Ret(x) then Core.branches(rhs).flatMap(tailCalls(_, self)) else Nil) ++ tailCalls(body, self)
      case Expr.Dup(_, b)  => tailCalls(b, self)
      case Expr.Drop(_, b) => tailCalls(b, self)
      case Expr.Ret(_)     => Nil

  /** Read, with no exclusive part: a part of a borrowed value is borrowed too ([[Rc.lentFields]]). */
  private def readOnly(n: Need): Boolean = n.root == Demand.Read && !n.parts.valuesIterator.contains(Demand.Excl)

  /** A witness parameter is never erased: `Rc` adds `dup` and `drop` calls through it after demand inference. */
  private def witness(f: Fn, i: Int): Boolean = f.params(i).ctype == CType.Witness

  /** The (callee, parameter index) pairs whose argument stays live after some direct call, or is in
    * `after`, or is `lent` there: a borrowed parameter or a part of one, or, inside a branch, a variable
    * live after it or a field the branch reads from one, as `Rc` lends them (Rule PR5.4.a), such as a
    * guard's call on a field of the scrutinee its case reads again.
    */
  private def liveAfter(e: Expr, after: Set[String], lent: Set[Atom.Var]): List[(String, Int)] =
    e match
      case Expr.Let(x, rhs, body) =>
        val live = Core.freeVars(body).map(_.name) - x.name ++ after
        val held = (v: Atom.Var) => live(v.name) || lent(v)
        val here = rhs match
          case Rhs.Call(f, as, false) => kept(f, as, held)
          case Rhs.Catch(f, as)       => kept(f, as, held)
          case other                  =>
            val inner = Expr.Let(x, other, Expr.Ret(x))
            val used =
              Core.freeVars(Expr.Let(x, other, Expr.Ret(Atom.UnitC))).filter(v => v.ctype.counted && live(v.name)) --
                Rc.reused(inner)
            Core.branches(other).flatMap(liveAfter(_, live, lent ++ Rc.lentFields(inner, lent ++ used)))
        here ++ liveAfter(body, after, lent)
      case Expr.Dup(_, b)  => liveAfter(b, after, lent)
      case Expr.Drop(_, b) => liveAfter(b, after, lent)
      case Expr.Ret(_)     => Nil

  private def kept(f: String, as: List[Atom], held: Atom.Var => Boolean): List[(String, Int)] =
    as.zipWithIndex.flatMap((a, i) => Core.countedVar(a).filter(held).map(_ => (f, i)))

  /** `e` without the moves of the erased parameters `gone` that nothing reads once the calls dropped them (a
    * slot conversion `step = x` before a call of a known closure's helper whose parameter was erased too).
    */
  private def unread(e: Expr, gone: Set[Atom.Var]): Expr =
    if gone.isEmpty then e
    else
      e match
        case Expr.Let(x, Rhs.Move(v: Atom.Var), body) if gone(v) =>
          val rest = unread(body, gone + x)
          if Core.freeVars(rest).contains(x) then Expr.Let(x, Rhs.Move(v), rest) else rest
        case Expr.Let(x, rhs, body) => Expr.Let(x, rhs.mapBranches(unread(_, gone)), unread(body, gone))
        case Expr.Dup(x, b)         => Expr.Dup(x, unread(b, gone))
        case Expr.Drop(x, b)        => Expr.Drop(x, unread(b, gone))
        case r: Expr.Ret            => r

  private def calls(e: Expr, drop: (String, List[Atom]) => List[Atom]): Expr =
    Core.mapLets(e) {
      case (_, Rhs.Call(f, as, false)) => Rhs.Call(f, drop(f, as), runtime = false)
      case (_, Rhs.Catch(f, as))       => Rhs.Catch(f, drop(f, as))
      case (_, other)                  => other
    }
