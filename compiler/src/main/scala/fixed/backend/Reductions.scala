package fixed.backend

import fixed.backend.Atom.Var
import fixed.backend.Expr.{Let, Ret}

/** The counted loops whose steps only combine what they have so far with values of their own, by an associative operation
  * with an identity: a sum, a count, a `foldMap` (`spec/quantities.md` Rule Q5.13.a, site 3). Such a loop may be cut into
  * runs, each from the identity, whose results the operation combines (`formal/Fixed/Reduce.lean`, `call_same`).
  *
  * A loop `f` that lanes may run gets two functions. `f#runs` gives the result of a range from the identity: that of its
  * halves, which are calls of itself and so the sides of a fork ([[Forks]]), or, where no lane takes them, the loop's.
  * `f#cut` takes the place of `f` for its callers: a range too short to be worth a fork stays with the loop, and
  * another goes to `f#far`, which combines what the loop starts with and what `f#runs` gives.
  *
  * Where the operation may overflow, so may a run that the loop in order would not have come to. `f#runs` then gives the
  * highest value for a run that failed in any way, as a sum that overflows does, and `f#far` runs the whole loop in order
  * where it gets that: so the failure is the one the loop has ([[Forks.retried]]).
  */
object Reductions:

  private val (tests, lanes) = ("#cut", "#far")

  /** How LLVM is to place `f`, an `f#cut` or an `f#far`: a short loop inside another pays for the test alone, neither for
    * a call nor for code around it that it does not run.
    */
  def mark(f: String): Option[String] =
    if f.endsWith(tests) then Some(" alwaysinline") else Option.when(f.endsWith(lanes))(" noinline")

  /** What combines: a scalar operation with its identity, the functions of a satisfaction of `Monoid`, or a choice of one of
    * two ([[Choice]]), which needs no identity: each run starts with what the loop starts with. `partial`: it may overflow.
    */
  enum Op:
    case Scalar(op: PrimOp, unit: BigInt, partial: Boolean)
    case Law(combine: String, zero: String)
    case Pick(choice: Choice)

  /** How `f` counts: while parameter `index` is below `bound`, a parameter or the size, which `size` finds, of an array
    * that is one, it goes on with `step`; `test` is the name of the comparison and `out` of the result. `needs` puts what
    * its body starts with before other code.
    */
  final case class Count private[Reductions] (
      needs: Expr => Expr,
      index: Int,
      bound: Var,
      size: Option[Rhs],
      test: Var,
      out: Var,
      ends: PrimOp,
      done: Expr,
      step: Expr
  ):
    def sized(e: Expr): Expr = size.fold(e)(Let(bound, _, e))

    /** The loop's body with `end` for its bound and `next` for its step. */
    def body(end: Atom, i: Atom, next: Expr): Expr =
      val both = if ends == PrimOp.Ge then Rhs.If(test, done, next) else Rhs.If(test, next, done)
      needs(Let(test, Rhs.Prim(ends, List(i, end)), Let(out, both, Ret(out))))

  private object Count:
    def apply(f: Fn): Option[Count] =
      val Needs.Past(needs, body) = f.body
      val (size, rest) = body match
        case Let(n, r @ Rhs.Call("fx_array_len", List(a: Var), true), b) if f.params.contains(a) => (Some(n -> r), b)
        case b                                                                                   => (None, b)
      rest match
        case Let(c, Rhs.Prim(op @ (PrimOp.Ge | PrimOp.Lt), List(i: Var, n: Var)), Let(out, Rhs.If(t, yes, no), Ret(r)))
            if t == c && r == out && f.params.contains(i) && size.fold(f.params.contains(n))(_._1 == n) =>
          val (done, step) = if op == PrimOp.Ge then (yes, no) else (no, yes)
          Some(new Count(needs, f.params.indexOf(i), n, size.map(_._2), c, out, op, done, step))
        case _ => None

  /** A loop: how it counts, the first position of its accumulator and how many words that has, and whether a run needs
    * another end than the loop's own bound: the step reads that bound, it is an array's size, or a run only borrows its
    * value so far (`lent`), which is one of the values that the loop came by (`spec/memory_management.md` Rule PR8.5).
    */
  final case class Loop(f: Fn, count: Count, acc: Int, words: Int, op: Op, own: Boolean):
    val runs: String = f.name + halved
    val cut: String = f.name + tests
    val far: String = f.name + lanes

    /** What chooses between the results of two runs, for an [[Op.Pick]]. */
    val pick: String = s"${f.name}#pick"

    /** The loop a run is: `f`, or a copy that ends where another parameter says. */
    val part: String = if own then f.name + within else f.name
    def index: Int = count.index
    def counts: CType = f.params(index).ctype
    def partial: Boolean = op match
      case Op.Scalar(_, _, partial) => partial
      case _                        => false
    def lent: Boolean = lends(op, f)

  private def lends(op: Op, f: Fn): Boolean = op match
    case _: Op.Pick => f.ret.refs
    case _          => false

  /** The parameters that `f`, a loop that counts up to a bound, passes on unchanged but for the bound: it holds them until
    * it ends, so it borrows those it only reads whatever its callers do ([[Consume]]), and lanes share them.
    */
  def standing(f: Fn): Set[Int] =
    counted(f).fold(Set.empty)((c, changing) =>
      f.params.indices.toSet -- changing - c.index - f.params.indexOf(c.bound)
    )

  /** How `f` counts, if it is a loop that does, and the other parameters that change from round to round. */
  private def counted(f: Fn): Option[(Count, Set[Int])] =
    Count(f).flatMap { c =>
      val again = selves(f)
      val changing = f.params.indices.filter(k => again.exists(_(k) != f.params(k))).toSet
      val bounds = (c.bound :: c.size.toList.flatMap(Core.atoms)).map(f.params.indexOf).filter(_ >= 0)
      Option.when(changing(c.index) && !bounds.exists(changing))(c -> (changing - c.index))
    }

  private val (halved, within) = ("#runs", "#part")

  /** Whether each call of `f` by itself is one nearer to a bound that stays, or halves the way to it, as what is made here
    * of such a loop does: so that it ends does not depend on those calls, whatever its row says.
    */
  def ends(f: Fn): Boolean = List(halved, within).exists(f.name.endsWith) || counted(f).exists { (c, _) =>
    val nexts = upped(c.step, f.params(c.index))
    selves(f).forall(as => nexts(as(c.index)))
  }

  /** What `e` makes of `i` by adding one. Below a bound, the addition that wraps is the exact one. */
  private def upped(e: Expr, i: Var): Set[Atom] = Core.lets(e).collect {
    case (x, Rhs.Prim(PrimOp.Exact(PrimOp.Add) | PrimOp.Add, List(`i`, Atom.IntC(one, _)))) if one == 1 => x
  }.toSet

  /** Whether each path of `e`, the step, ends with the next round, and no other call of `f` is in it. */
  private def rounds(f: Fn, e: Expr, i: Int, changing: Set[Int]): Boolean =
    val nexts = upped(e, f.params(i))
    def next(as: List[Atom]) = as.indices.forall(k =>
      if k == i then nexts(as(k)) else changing(k) || as(k) == f.params(k)
    )
    def go(e: Expr): Boolean =
      e match
        case Let(x, Rhs.Call(f.name, as, false), Ret(y))              => x == y && next(as)
        case _ if fails(e)                                            => true
        case Let(x, r, Ret(y)) if x == y && Core.branches(r).nonEmpty => Core.branches(r).forall(go)
        case Let(_, r, b)    => !(r +: Core.branches(r).flatMap(Core.lets).map(_._2)).exists(again(f.name)) && go(b)
        case Expr.Drop(_, b) => go(b)
        case Expr.Dup(_, b)  => go(b)
        case Ret(_)          => false
    go(e)

  /** Whether `e` ends the program or the function here. */
  private def fails(e: Expr): Boolean = e match
    case Let(_, _: Rhs.Panic, _) => true
    case _                       => Aborts.stops(e)

  private def selves(f: Fn): List[List[Atom]] =
    Core.lets(f.body).collect { case (_, Rhs.Call(f.name, as, false)) => as }

  /** The value so far: the names of its words, in order, and of all of them together. `spent`: those of what it was before,
    * and what was computed of it to compare it ([[Choice]]), which nothing else may use; `open`: those of the latter that
    * may fail, or not end, and are not compared yet.
    */
  final private case class Value(
      parts: List[Set[String]],
      whole: Set[String],
      spent: Set[String] = Set.empty,
      open: Set[String] = Set.empty
  ):
    def names: Set[String] = whole ++ parts.flatten ++ spent
    def in(as: List[Atom]): Boolean = as.flatMap(Core.vars).exists(v => names(v.name))
    def is(a: Atom): Boolean = a match
      case Var(x, _) => whole(x) || (parts.sizeIs == 1 && parts.head(x))
      case _         => false
    def part(a: Atom, i: Int): Boolean = a match
      case Var(x, _) => parts.lift(i).exists(_(x))
      case _         => false
    def all(as: List[Atom]): Boolean = as.sizeIs == parts.size && as.zipWithIndex.forall(part)
    def also(x: Var, i: Int): Value = copy(parts = parts.updated(i, parts(i) + x.name))
    def together(x: Var): Value = copy(whole = whole + x.name)
    def measured(x: Var, r: Rhs): Value =
      copy(spent = spent + x.name, open = if Choice.quiet(r) then open else open + x.name)

  private object Value:
    def of(x: Var, words: Int): Value =
      if words == 1 then Value(List(Set(x.name)), Set(x.name)) else Value(List.fill(words)(Set.empty), Set(x.name))

  /** The loops of `fns` that only combine. `laws`: the code of the identity that goes with that of an associative
    * operation; a version of either is as good as itself.
    */
  final class Find(fns: List[Fn], laws: Map[String, String]):
    private val byName = fns.map(f => f.name -> f).toMap
    private def code(f: Fn): String = f.instance.takeWhile(c => c != '#' && c != '@')
    private lazy val zeros = fns.filter(_.params.isEmpty).map(f => code(f) -> f.name).toMap
    private def law(g: String): Option[String] = byName.get(g).flatMap(f => laws.get(code(f))).flatMap(zeros.get)

    /** Functions, each with its first parameter for the value so far, and its parameters that are the same in every round. */
    private type Followed = Map[(String, Int), Map[String, Atom]]

    /** Where a step is followed: the functions it is in, each with its parameters that are the same in every round, and the
      * one here, whose value so far starts at parameter `acc`.
      */
    final private case class In(
        within: Followed,
        same: Map[String, Atom],
        f: Fn,
        acc: Int
    ):

      /** What each name stands for: the first that is given the same, which for the same operands computes the same. */
      private lazy val named: (Map[String, Atom], Map[String, Rhs]) =
        val (names, defs, _) = Core.lets(f.body).foldLeft(
          (Map.empty[String, Atom], Map.empty[String, Rhs], Map.empty[Rhs, Atom])
        ) { case ((names, defs, first), (x, r)) =>
          val now = r.mapAtoms(to(names, _))
          now match
            case Rhs.Move(a) => (names + (x.name -> a), defs, first)
            case _           =>
              first.get(now).filter(_ => Choice.computes(now)) match
                case Some(a) => (names + (x.name -> a), defs, first)
                case None    => (names, defs + (x.name -> now), first + (now -> x))
        }
        (names, defs)
      private def to(names: Map[String, Atom], a: Atom): Atom = a match
        case Var(x, _) => names.getOrElse(x, a)
        case _         => a
      def root(a: Atom): Atom = to(named._1, a)
      def defs: Map[String, Rhs] = named._2
      def fixed(a: Atom): Option[Atom] = root(a) match
        case Var(x, _) => same.get(x)
        case constant  => Some(constant)

    def loops: List[Loop] = fns.flatMap(loop)

    private def loop(f: Fn): Option[Loop] =
      for
        (c, changing) <- counted(f)
        if known(f.ret)
        words = f.ret.words.size
        acc <- changing.minOption
        if changing == (acc until acc + words).toSet && f.params.slice(acc, acc + words).map(_.ctype) == f.ret.words
        if rounds(f, c.step, c.index, changing)
        same = f.params.zipWithIndex.collect { case (p, k) if k != c.index && !changing(k) => p.name -> p }.toMap
        if walk(c.done, start(f, acc, words), In(Map.empty, same, f, acc)).contains(Nil)
        ops <- linear(f.name, acc, words, Map.empty, same)
        op <- one(ops)
      yield
        val again = if c.size.isEmpty then selves(f).size else 0
        val own = c.size.isDefined || Core.operands(c.step).count(_ == c.bound) > again
        Loop(f, c, acc, words, op, own || lends(op, f))

    /** Whether code knows how many words a `t` has. */
    private def known(t: CType): Boolean = t match
      case _: CType.Slot => false
      case _             => true

    /** One operation for all of `ops`: a sum that is known not to overflow is one with a sum that is checked. */
    private def one(ops: List[Op]): Option[Op] =
      ops.distinctBy {
        case Op.Scalar(PrimOp.Checked(op, _, _, _), _, _) => PrimOp.Exact(op)
        case Op.Scalar(op, _, _)                          => op
        case Op.Law(_, zero)                              => zero
        case pick: Op.Pick                                => pick
      } match
        case List(_) => ops.find { case Op.Scalar(_, _, partial) => partial; case _ => false }.orElse(ops.headOption)
        case _       => None

    private def start(f: Fn, acc: Int, words: Int): Value =
      val names = f.params.slice(acc, acc + words).map(p => Set(p.name))
      Value(names, if words == 1 then names.head else Set.empty)

    /** The operations by which `g` makes its result of its parameters from `acc` on; none if it does anything else with
      * them. `within`: the functions that this is being asked of; `same`: what those parameters of `g` are that are the
      * same in every round. A call of itself with others is asked again for those that agree.
      */
    private def linear(
        g: String,
        acc: Int,
        words: Int,
        within: Followed,
        same: Map[String, Atom]
    ): Option[List[Op]] =
      val before = within.get((g, acc))
      val now = before.fold(same)(_.filter((x, a) => same.get(x).contains(a)))
      if before.contains(now) then Some(Nil)
      else
        byName.get(g).filter(f => f.ret.words == f.params.slice(acc, acc + words).map(_.ctype)).flatMap(f =>
          walk(f.body, start(f, acc, words), In(within + ((g, acc) -> now), now, f, acc))
        )

    /** The operations between `at`, the value so far, and the result of `e`, each path using it once and for nothing else. */
    private def walk(e: Expr, at: Value, in: In): Option[List[Op]] =
      def past(x: Var, b: Expr) = if at.names(x.name) then None else walk(b, at, in)
      e match
        case _ if fails(e)                => Some(Nil)
        case Ret(a)                       => Option.when(at.is(a) && at.open.isEmpty)(Nil)
        case Expr.Dup(x, b)               => past(x, b)
        case Expr.Drop(x, b)              => past(x, b)
        case Let(x, r, b) if !uses(r, at) => walk(b, at, in)
        case Let(x, r, b)                 =>
          def on(ops: List[Op]) = walk(b, Value.of(x, at.parts.size).copy(spent = at.names), in).map(ops ++ _)
          val then_ = (ops: List[Op]) => if at.open.isEmpty then on(ops) else None
          val combined = r match
            case Rhs.Move(a) if at.is(a) =>
              walk(b, if at.parts.sizeIs == 1 then at.also(x, 0) else at.together(x), in)
            case Rhs.Move(a) =>
              at.parts.indices.find(at.part(a, _)).flatMap(i => walk(b, at.also(x, i), in))
            case FlatValues.Word(a, i) if at.is(a)   => walk(b, at.also(x, i), in)
            case FlatValues.Joined(ws) if at.all(ws) => walk(b, at.together(x), in)
            case Rhs.Prim(op, List(l, r)) if at.is(l) && !at.in(List(r)) || at.is(r) && !at.in(List(l)) =>
              scalar(op, x.ctype).flatMap(o => then_(List(o)))
            case Rhs.Call(g, as, false) =>
              val k = as.indexWhere(at.part(_, 0))
              val (mine, others) = as.zipWithIndex.partition((_, i) => i >= k && i < k + at.parts.size)
              if k < 0 || !at.all(mine.map(_._1)) || at.in(others.map(_._1)) then None
              else
                law(g).filter(_ => k == 0).map(z => List(Op.Law(g, z)))
                  .orElse(linear(g, k, at.parts.size, in.within, passed(g, as, in))).flatMap(then_)
            case Rhs.If(t, yes, no) if at.in(List(t)) =>
              choice(t, yes, no, at, in).flatMap(on)
            case _: Rhs.If | _: Rhs.Switch if !at.in(Core.atoms(r)) =>
              val all = Core.branches(r).map(walk(_, at, in))
              if all.forall(_.isDefined) then then_(all.flatten.flatten) else None
            case _ => None
          if combined.isEmpty && (Choice.computes(r) || Choice.tests(r)) && branches(b) then
            walk(b, at.measured(x, r), in)
          else combined

    /** The parameters of `g` that are the same in every round where it is called with `as`. */
    private def passed(g: String, as: List[Atom], in: In): Map[String, Atom] =
      byName.get(g).fold(Map.empty)(_.params.zip(as).flatMap((p, a) => in.fixed(a).map(p.name -> _)).toMap)

    /** Whether an `if` follows in `e`. */
    private def branches(e: Expr): Boolean = e match
      case Let(_, _: Rhs.If, _) => true
      case Let(_, _, b)         => branches(b)
      case _                    => false

    /** That an `if` chooses between `at` and a value that does not depend on it, with the operations of the next round where
      * its branches go on with that. The branches do no more than name the values: what one did besides would depend on
      * where a run starts.
      */
    private def choice(t: Atom, yes: Expr, no: Expr, at: Value, in: In): Option[List[Op]] =
      val n = at.parts.size

      /** The call of itself that `e` ends with. */
      def next(e: Expr) = Core.lets(e).lastOption.collect {
        case (x, Rhs.Call(in.f.name, as, false)) if Core.result(e) == x => x -> as
      }

      /** The value that `e` goes on with: its words, or the name of all of them. */
      def value(e: Expr): Either[Atom, List[Atom]] =
        val all = next(e).map((_, as) => as.slice(in.acc, in.acc + n)).orElse(
          in.root(Core.result(e)) match
            case Var(x, _) => in.defs.get(x).collect { case FlatValues.Joined(ws) => ws }
            case _         => None
        ).orElse(Option.when(n == 1)(List(Core.result(e))))
        all.map(_.map(in.root)).toRight(in.root(Core.result(e)))
      def keeps(e: Expr) = value(e).fold(at.is, at.all)
      def old(a: Atom) = Some(at.parts.indices.indexWhere(at.part(in.root(a), _))).filter(_ >= 0)
      def of(e: Expr)(a: Atom): Option[Int] =
        val it = in.root(a)
        value(e) match
          case Right(ws) => Some(ws.indexOf(it)).filter(_ >= 0)
          case Left(all) => Some(it).collect { case Var(x, _) => in.defs.get(x) }.flatten.collect {
              case FlatValues.Word(`all`, i) => i
            }
      val free = (a: Atom) => !at.in(List(a))
      def plain(e: Expr, known: Set[String]) =
        val last = next(e).map(_._1)
        Core.lets(e).forall((x, r) =>
          last.contains(x) || Choice.quiet(r) || Core.vars(in.root(x)).exists(v => v != x && known(v.name))
        )
      for
        (kept, other, taken) <-
          if keeps(no) then Some((no, yes, true)) else Option.when(keeps(yes))((yes, no, false))
        if value(other).fold(List(_), identity).forall(free) &&
          !Core.lets(other).exists((x, r) => !next(other).exists(_._1 == x) && uses(r, at))
        found <- Choice.Of(in.defs, in.fixed)(in.root(t), taken, old, of(other), free)
        if at.open.subsetOf(found.old) && plain(kept, Set.empty) && plain(other, found.other)
        after = List(kept, other).flatMap(next).map((_, as) =>
          linear(in.f.name, in.acc, n, in.within, passed(in.f.name, as, in))
        )
        if after.forall(_.isDefined)
      yield Op.Pick(found.choice) :: after.flatten.flatten

    private def uses(r: Rhs, at: Value): Boolean =
      at.in(Core.atoms(r)) || Core.branches(r).exists(_.freeVars.exists(v => at.names(v.name)))

    /** The operation `op` on values of type `t` that may be cut: associative also where it overflows (`assoc_unsigned`). */
    private def scalar(op: PrimOp, t: CType): Option[Op] =
      (op, t) match
        case (PrimOp.Add | PrimOp.BitOr | PrimOp.BitXor, _: CType.Int) => Some(Op.Scalar(op, 0, partial = false))
        case (PrimOp.Mul, _: CType.Int)                                => Some(Op.Scalar(op, 1, partial = false))
        case (PrimOp.BitAnd, CType.Int(bits, signed))                  =>
          Some(Op.Scalar(op, if signed then BigInt(-1) else highest(bits), partial = false))
        case (PrimOp.Exact(PrimOp.Add), CType.Int(_, false))               => Some(Op.Scalar(op, 0, partial = false))
        case (PrimOp.Checked(PrimOp.Add, _, true, _), CType.Int(_, false)) => Some(Op.Scalar(op, 0, partial = true))
        case _                                                             => None

  private def highest(bits: Int): BigInt = (BigInt(1) << bits) - 1

  /** A count of `let`s that take less than a fork is worth, whatever they are.
    *
    * ponytail: a `let` counts one and a loop inside as if without end; weigh them if a short outer loop gets slower.
    */
  private val worth = 100000

  /** The fewest rounds of `f` that may be worth a fork. */
  private def least(f: Fn, byName: Map[String, Fn]): Int =
    val own = byName +
      (f.name -> f.copy(body = Core.mapLets(f.body) {
        case (_, Rhs.Call(f.name, _, false)) => Rhs.Move(Atom.UnitC)
        case (_, r)                          => r
      }))
    def cost(g: String, within: Set[String]): Option[Int] =
      if within(g) then None
      else
        own.get(g).flatMap(h =>
          Core.lets(h.body).foldLeft(Option(1)) {
            case (sum, (_, Rhs.Call(h, _, false))) => sum.flatMap(n => cost(h, within + g).map(_ + n))
            case (sum, _)                          => sum.map(_ + 1)
          }.filter(_ < worth)
        )
    cost(f.name, Set.empty).fold(2)(n => (worth / n).max(2))

  /** The program with its loops cut: `total`, the functions that cannot abort; `leaves`: `f#runs` as the loop alone, for
    * where no lane takes its halves; `partial`: those whose failure `f#far` answers.
    */
  final case class Built(p: Lending.Prepared, total: Set[String], leaves: Map[String, Fn], partial: Set[String])

  def apply(p: Lending.Prepared, total: Set[String]): Built =
    val good = judged(p, total).collect { case (l, n, None) => l -> n }
    if good.isEmpty then Built(p, total, Map.empty, Set.empty) else built(p, total, good)

  /** [[judged]] by the name of the loop. */
  private def named(p: Lending.Prepared): Map[String, (Loop, Int, Option[String])] =
    judged(p, Aborts.total(p.placed.fns, p.a.arithmetic.isDefined, p.a.pkg.nonEmpty)).map(j => j._1.f.name -> j).toMap

  /** The loops of `p` that some call may run long enough, each with its fewest rounds, and why lanes may not run it. */
  private def judged(p: Lending.Prepared, total: Set[String]): List[(Loop, Int, Option[String])] =
    val fns = p.placed.fns
    val byName = fns.map(f => f.name -> f).toMap
    val short = LoopHints.short(fns)
    val found =
      Find(fns, p.a.laws).loops.filter(l => !short.contains(l.f.name) && !FirstStep.isLater(l.f.name) && fits(p, l))
    val sized = found.map(l => l -> least(l.f, byName)).filter((l, n) => called(p, l, n))
    if sized.isEmpty then Nil
    else
      val all = built(p, total, sized).p
      val check = Lanes.Check(all)
      val runs = all.counted.map(f => f.name -> f).toMap
      sized.map((l, n) =>
        (l, n, Option.when(ahead(l))(early).orElse(check.why(runs(l.runs), None).refused))
      )

  private val early = "a round holds a check that is proved safe only once the round before it has got that far"

  /** Whether what a round of `l` does is proved safe by code of the round before it that may stop: a run would start
    * without that code ([[Needs]]). A branch that does not come to the next round ends the loop (`rounds`).
    */
  private def ahead(l: Loop): Boolean =
    val round = Core.lets(l.count.step)
    val needs = Needs.Of(l.f)
    val next = again(l.f.name)
    def beside(x: Var) = round.map((_, r) => Core.branches(r).map(Core.lets)).exists(sides =>
      sides.exists(_.exists(_._1 == x)) && sides.exists(!_.exists((_, r) => next(r)))
    )
    round.exists((x, r) => next(r) && needs.next(x, l.count.step, beside(x)))

  private def again(f: String)(r: Rhs): Boolean = r match
    case Rhs.Call(`f`, _, false) | Rhs.Catch(`f`, _) => true
    case _                                           => false

  /** The calls of loops that carry a value from round to round, or that go through a stream, by caller, and why each stays
    * in order, if it does.
    */
  def calls(p: Lending.Prepared): Map[String, List[Lanes.Site]] =
    val verdicts = named(p)
    val cycles = Cycles(p.placed.fns)
    val loops = p.placed.fns.filter(f => counted(f).fold(cycles.stream(f))(_._2.nonEmpty)).map(f => f.name -> f).toMap
    (for
      f <- p.placed.fns
      (x, g, as) <- Regions.calls(f.body) if g != f.name && loops.contains(g) && !cycles.joined(g, f.name)
    yield
      val refused = verdicts.get(g).fold(Some(kept(loops(g)))) { (l, n, why) =>
        why.orElse(Option.when(few(as, l, n))("it has too few rounds"))
      }
      Lanes.Site(f.name, x, g, refused)
    ).groupBy(_.caller)

  /** Why the `fold` that lane `lane` is ([[Forks.folds]]) cannot run in parallel: the first reason of the loops that go on
    * with the value so far, or of all that it runs where none does. One that only counts, such as what a `drop` passes
    * over, or that is known to be short may stay in order. A function with calls of itself that are sides, such as the
    * `fold` of a tree, is judged by `sides`.
    */
  def refused(p: Lending.Prepared, lane: String, sides: Map[String, Lanes.Verdict]): Option[String] =
    val cycles = Cycles(p.placed.fns)
    import cycles.{byName, loop}
    def reached(next: Fn => List[String]) =
      Core.closure(Set(lane), g => if loop(g) then Nil else byName.get(g).toList.flatMap(next)).toList.sorted
    val all = reached(f => Regions.direct(f.body))
    val verdicts = named(p)
    List(reached(CodataLoops.follow), all).map(_.filter(loop)).find(_.nonEmpty) match
      case None =>
        Option.when(all.flatMap(byName.get).flatMap(f => Core.lets(f.body)).exists {
          case (_, _: (Rhs.CallTable | Rhs.CallClosure)) => true
          case _                                         => false
        })("what it calls is not known here")
      case Some(loops) =>
        loops.flatMap(byName.get).filter(cycles.long).flatMap(f =>
          sides.get(f.name).fold(verdicts.get(f.name).fold(Some(kept(f)))(_._3))(_.refused)
        ).headOption

  /** Which of `fns` come back to themselves. */
  final private class Cycles(fns: List[Fn]):
    val byName = fns.map(f => f.name -> f).toMap
    private val short = LoopHints.short(fns)
    private def next(g: String) = byName.get(g).toList.flatMap(f => Regions.direct(f.body))
    def loop(g: String): Boolean = joined(g, g)

    /** Whether `f` and `g` are of one loop, where `f` calls `g`. */
    def joined(g: String, f: String): Boolean = Core.closure(next(g).toSet, next)(f)

    /** Whether `f`, a loop, does more than count, and is not known to be short. */
    def long(f: Fn): Boolean = !short(f.name) && !counts(f)

    /** Whether `f` is a loop that fusion made of a stream. */
    def stream(f: Fn): Boolean = CodataFusion.copied(f.name) && loop(f.name) && long(f)

  /** Why loop `f`, which is none that [[Find]] gives, stays in order. */
  private def kept(f: Fn): String = counted(f).fold(unplaced)((c, changing) =>
    if rounds(f, c.step, c.index, changing) then other else stopped
  )

  private val unplaced =
    "its elements have no positions that are known before they are read, so there is nothing to cut"
  private val stopped = "one of its elements may end it, and no lane can be told to stop yet"

  /** Whether all that changes from round to round of `f` are numbers that go up or down by a constant. */
  private def counts(f: Fn): Boolean =
    val defs = Core.lets(f.body).toMap[Atom, Rhs]
    val again = selves(f)
    again.nonEmpty && f.params.indices.forall(i =>
      again.forall(as =>
        as(i) == f.params(i) || defs.get(as(i)).exists {
          case Rhs.Prim(PrimOp.Add | PrimOp.Sub | PrimOp.Exact(_), List(a, _: Atom.IntC)) => a == f.params(i)
          case _                                                                          => false
        }
      )
    )

  private val other =
    "it does more with the value so far than combine it with another by an operation known to be associative, or take the " +
      "first of the highest, or is short"

  /** Whether `l` counts far enough, takes its accumulator over and returns in registers or on the heap. */
  private def fits(p: Lending.Prepared, l: Loop): Boolean =
    val takes = l.op match
      case Op.Law(f, z) => p.placed.takes(f) || p.placed.takes(z)
      case _            => false
    val far = l.counts match
      case CType.Int(bits, _) => bits >= 32
      case _                  => false
    far && !takes && !p.placed.takes(l.f.name) && p.lends(l.f.name).isEmpty &&
    (l.acc until l.acc + l.words).forall(!p.lent(l.f.name)(_))

  /** The calls of `l` in `f` that may be long, by the variables they give. */
  private def long(p: Lending.Prepared, f: Fn, l: Loop, least: Int): List[String] =
    if f.name == l.f.name || p.a.fips.contains(p.version(f.name)) then Nil
    else
      Core.lets(f.body).collect {
        case (x, r) if LoopHints.started(r).exists((g, as) => g == l.f.name && !few(as, l, least)) =>
          x.name
      }

  private def few(as: List[Atom], l: Loop, least: Int): Boolean =
    (as(l.index), as.lift(l.f.params.indexOf(l.count.bound))) match
      case (Atom.IntC(from, _), Some(Atom.IntC(to, _))) => to - from < least
      case _                                            => false

  private def called(p: Lending.Prepared, l: Loop, least: Int): Boolean =
    p.placed.fns.exists(long(p, _, l, least).nonEmpty)

  private def built(p: Lending.Prepared, total: Set[String], loops: List[(Loop, Int)]): Built =
    def toCut(uncounted: Map[String, Fn])(f: Fn): Fn =
      val at = loops.flatMap((l, n) => long(p, uncounted(f.name), l, n).map(_ -> l.cut)).toMap
      if at.isEmpty then f else f.copy(body = Regions.retargetAt(f.body, (x, g) => at.getOrElse(x, g)))
    val byName = p.placed.fns.map(f => f.name -> f).toMap
    val plain = p.placed.fns.map(toCut(byName))
    val now = plain.map(f => f.name -> f).toMap
    val here = loops.map((l, n) => l.copy(f = now(l.f.name)) -> n)
    val kept = here.map(_._1).filter(_.lent).flatMap(l => choosing(p, l.f, now)).distinctBy(_.name)
    val made = here.map(Make(_, _, kept.map(_.name).toSet))
    val safe = total ++ made.filter(m => m.needs.forall(total)).flatMap(m => List(m.l.runs, m.l.cut, m.l.far, m.l.part))
    val lent = made.flatMap(_.lent(p.lent)).toMap ++ kept.map(f => f.name -> references(f))
    val extra = made.flatMap(_.fns) ++ kept
    val borrowed = (f: String) => lent.getOrElse(f, p.lent(f))
    val runs = made.filter(_.l.lent).flatMap(m => List(m.l.runs, m.l.part, m.l.pick)).toSet ++ kept.map(_.name)
    val lends = (p.lends ++ Results(extra, borrowed, !runs(_), p.lends)).withDefaultValue(Set.empty)
    val counted = (fs: List[Fn]) =>
      Aborts.tested(fs, p.a.arithmetic.isDefined, safe).map(Rc(_, borrowed, lends = lends))
    Built(
      p.copy(
        built = p.built.copy(borrowed = p.built.borrowed ++ lent),
        placed = p.placed.copy(fns = plain ++ extra),
        counted = p.counted.map(toCut(byName)) ++ counted(extra),
        lends = lends
      ),
      safe,
      counted(made.map(_.leaf)).map(f => f.name -> f).toMap,
      made.collect { case m if m.l.partial => m.l.runs }.toSet
    )

  /** The functions through which the step of `f` hands on a value that its runs borrow, each as one that borrows all that it
    * is given ([[chooses]]); one that lends its result does already.
    */
  private def choosing(p: Lending.Prepared, f: Fn, byName: Map[String, Fn]): List[Fn] =
    val hand = (g: String) =>
      byName.get(g).filter(h => h.ret.words == f.ret.words && g != f.name && p.lends(g).isEmpty && !p.placed.takes(g))
    val reached =
      Core.fix(List(f))(fs => (fs ++ fs.flatMap(h => Regions.direct(h.body)).flatMap(hand)).distinctBy(_.name))
    reached.filter(_.name != f.name).map(h => h.copy(name = chooses(h.name), body = lending(h.body, hand(_).isDefined)))

  private def chooses(f: String): String = s"$f#chooses"

  /** `e` with calls of [[choosing]] ones for those that `hand` on. */
  private def lending(e: Expr, hand: String => Boolean): Expr = Core.mapLets(e) {
    case (_, Rhs.Call(g, as, false)) if hand(g) => Rhs.Call(chooses(g), as, runtime = false)
    case (_, r)                                 => r
  }

  private def references(f: Fn): Set[Int] = f.params.indices.filter(f.params(_).ctype.counted).toSet

  /** The functions of loop `l`, cut only where it has `least` rounds. */
  final private class Make(val l: Loop, least: Int, chosen: Set[String]):
    private val ids = Iterator.from(1)
    private val f = l.f
    private val (i, n) = (f.params(l.index), l.count.bound)
    private val acc = f.params.slice(l.acc, l.acc + l.words)
    private val to: Var = if l.own then Var("run.to", n.ctype) else n
    private val choice = Some(l.op).collect { case Op.Pick(c) => c }
    private val others = f.params.patch(l.acc, Nil, l.words)

    /** The parameters of a run: with what the loop starts with, where that takes the place of an identity. */
    private val rest = (if choice.isEmpty then others else f.params) ++ Option.when(l.own)(to)

    /** The functions that these call. */
    val needs: List[String] = f.name ::
      (l.op match
        case Op.Law(g, z) => List(g, z)
        case Op.Pick(c)   => c.calls
        case _: Op.Scalar => Nil)

    private def fresh(t: CType): Var = Var(s"run.${ids.next()}", t)
    private def number(k: BigInt, t: CType) = Atom.IntC(k, t)
    private def let(t: CType, r: Rhs)(k: Var => Expr): Expr =
      val x = fresh(t)
      Let(x, r, k(x))
    private def result(r: Rhs): Expr = let(f.ret, r)(Ret(_))

    /** `k` of the words of `x`, a value so far. */
    private def words(x: Atom)(k: List[Atom] => Expr): Expr =
      if l.words == 1 then k(List(x))
      else
        val ws = acc.map(w => fresh(w.ctype))
        ws.zipWithIndex.foldRight(k(ws)) { case ((w, j), e) => Let(w, FlatValues.Word(x, j), e) }

    private def unit(k: List[Atom] => Expr): Expr = l.op match
      case Op.Scalar(_, unit, _) => k(List(number(unit, f.ret)))
      case Op.Law(_, zero)       => let(f.ret, Rhs.Call(zero, Nil, runtime = false))(words(_)(k))
      case _: Op.Pick            => k(acc)

    /** Both combined; what overflows is the highest value. */
    private def combined(a: List[Atom], b: List[Atom]): Rhs = l.op match
      case Op.Scalar(PrimOp.Checked(op, _, _, _), _, _) => Rhs.Prim(PrimOp.Saturating(op, ""), a ++ b)
      case Op.Scalar(op, _, _)                          => Rhs.Prim(op, a ++ b)
      case Op.Law(g, _)                                 => Rhs.Call(g, a ++ b, runtime = false)
      case _: Op.Pick                                   => Rhs.Call(l.pick, a ++ b ++ others, runtime = false)

    private val pick: Option[Fn] = choice.map { c =>
      val (a, b) = (acc.map(w => fresh(w.ctype)), acc.map(w => fresh(w.ctype)))
      def one(ws: List[Atom]) = if l.words == 1 then Ret(ws.head) else result(FlatValues.Joined(ws))
      Fn(l.pick, a ++ b ++ others, f.ret, c.taken(a, b, fresh)(t => result(Rhs.If(t, one(b), one(a)))))
    }

    private def runs(from: Atom, end: Atom): Rhs =
      Rhs.Call(l.runs, rest.map(p => if p == i then from else if p == to then end else p), runtime = false)

    private val alone: Expr = unit(ws =>
      result(Rhs.Call(l.part, f.params.patch(l.acc, ws, l.words) ++ Option.when(l.own)(to), runtime = false))
    )

    val leaf: Fn = Fn(l.runs, rest, f.ret, alone)

    private val halves: Fn =
      val cut = (rounds: Atom) =>
        let(i.ctype, Rhs.Prim(PrimOp.LShr, List(rounds, number(1, i.ctype))))(h =>
          let(i.ctype, Rhs.Prim(PrimOp.Add, List(i, h)))(mid =>
            let(f.ret, runs(i, mid))(a =>
              let(f.ret, runs(mid, to))(b => words(a)(as => words(b)(bs => result(combined(as, bs)))))
            )
          )
        )
      val body = let(i.ctype, Rhs.Prim(PrimOp.Sub, List(to, i)))(rounds => either(few(rounds), alone, cut(rounds)))
      Fn(l.runs, rest, f.ret, body)

    private def few(rounds: Atom) = Rhs.Prim(PrimOp.Lt, List(rounds, number(least, i.ctype)))
    private def either(test: Rhs, yes: Expr, no: Expr): Expr = let(CType.Bool, test)(c => result(Rhs.If(c, yes, no)))

    private def all(of: String): Expr = result(Rhs.Call(of, f.params, runtime = false))

    private val far: Fn =
      val body =
        if l.partial then
          let(CType.Unit, Rhs.Call(Forks.retried, Nil, runtime = true))(_ =>
            let(f.ret, runs(i, n))(r =>
              let(f.ret, combined(acc, List(r)))(sum =>
                either(Rhs.Prim(PrimOp.Eq, List(sum, top)), all(f.name), Ret(sum))
              )
            )
          )
        else if choice.isDefined then result(runs(i, n))
        else let(f.ret, runs(i, n))(r => words(r)(ws => result(combined(acc, ws))))
      Fn(l.far, f.params, f.ret, l.count.sized(body))

    private val first: Fn =
      val body = let(i.ctype, Rhs.Prim(PrimOp.Saturating(PrimOp.Sub, ""), List(n, i)))(rounds =>
        either(few(rounds), all(f.name), all(l.far))
      )
      Fn(l.cut, f.params, f.ret, l.count.sized(body))

    private def top: Atom = f.ret match
      case t @ CType.Int(bits, _) => number(highest(bits), t)
      case t                      => Core.zero(t)

    /** `f` up to `to`, where that is another parameter. It tests its own bound too, which says to LLVM what the step
      * relies on: that a position is in an array.
      */
    private val part: Option[Fn] = Option.when(l.own) {
      val again = Core.mapLets(l.count.step) {
        case (_, Rhs.Call(f.name, as, false)) => Rhs.Call(l.part, as :+ to, runtime = false)
        case (_, r)                           => r
      }
      val next = lending(again, g => l.lent && chosen(chooses(g)))
      val body = let(CType.Bool, Rhs.Prim(PrimOp.Lt, List(to, n)))(c =>
        let(n.ctype, Rhs.If(c, Ret(to), Ret(n)))(end => l.count.body(end, i, next))
      )
      Fn(l.part, f.params :+ to, f.ret, l.count.sized(body))
    }

    val fns: List[Fn] = halves :: first :: far :: part.toList ++ pick

    /** The parameters of [[fns]] that are borrowed: those that the loop, which `lent` says it of, borrows. */
    def lent(lent: String => Set[Int]): List[(String, Set[Int])] =
      val its = lent(f.name)
      val run = its ++ (if l.lent then acc.indices.filter(acc(_).ctype.counted).map(_ + l.acc) else Nil)
      val named =
        (f.params.indices.map(k => f.params(k) -> run(k)) ++
          pick.map(_.params.take(2 * l.words).map(p => p -> p.ctype.counted)).getOrElse(Nil)).toMap
      def of(ps: List[Var]) = ps.indices.filter(k => named.getOrElse(ps(k), false)).toSet
      List(l.runs -> of(rest), l.cut -> its, l.far -> its, l.part -> (if l.lent then run else its)) ++
        pick.map(g => l.pick -> of(g.params))
