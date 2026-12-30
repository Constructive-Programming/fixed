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

  /** What combines: a scalar operation with its identity, or the functions of a satisfaction of `Monoid`. `partial`: it may
    * overflow. */
  enum Op:
    case Scalar(op: PrimOp, unit: BigInt, partial: Boolean)
    case Law(combine: String, zero: String)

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
    * another end than the loop's own bound: the step reads that bound, or it is an array's size.
    */
  final case class Loop(f: Fn, count: Count, acc: Int, words: Int, op: Op, own: Boolean):
    val runs: String = s"${f.name}#runs"
    val cut: String = f.name + tests
    val far: String = f.name + lanes

    /** The loop a run is: `f`, or a copy that ends where another parameter says. */
    val part: String = if own then s"${f.name}#part" else f.name
    def index: Int = count.index
    def counts: CType = f.params(index).ctype
    def partial: Boolean = op match
      case Op.Scalar(_, _, partial) => partial
      case _: Op.Law                => false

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

  private def selves(f: Fn): List[List[Atom]] =
    Core.lets(f.body).collect { case (_, Rhs.Call(f.name, as, false)) => as }

  /** The value so far: the names of its words, in order, and of all of them together. `spent`: those of what it was before,
    * which nothing may use again.
    */
  final private case class Value(parts: List[Set[String]], whole: Set[String], spent: Set[String] = Set.empty):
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

    def loops: List[Loop] = fns.flatMap(loop)

    private def loop(f: Fn): Option[Loop] =
      for
        (c, changing) <- counted(f)
        words = f.ret.words.size
        acc <- changing.minOption
        if changing == (acc until acc + words).toSet && f.params.slice(acc, acc + words).map(_.ctype) == f.ret.words
        if rounds(f, c.step, c.index, changing)
        if walk(c.done, start(f, acc, words), Set.empty).contains(Nil)
        ops <- linear(f.name, acc, words, Set.empty)
        op <- one(ops)
      yield
        val again = if c.size.isEmpty then selves(f).size else 0
        Loop(f, c, acc, words, op, c.size.isDefined || Core.operands(c.step).count(_ == c.bound) > again)

    /** One operation for all of `ops`: a sum that is known not to overflow is one with a sum that is checked. */
    private def one(ops: List[Op]): Option[Op] =
      ops.distinctBy {
        case Op.Scalar(PrimOp.Checked(op, _, _, _), _, _) => PrimOp.Exact(op)
        case Op.Scalar(op, _, _)                          => op
        case Op.Law(_, zero)                              => zero
      } match
        case List(_) => ops.find { case Op.Scalar(_, _, partial) => partial; case _ => false }.orElse(ops.headOption)
        case _       => None

    /** Whether each path of `e`, the step, ends with the next round, and no other call of `f` is in it. */
    private def rounds(f: Fn, e: Expr, i: Int, changing: Set[Int]): Boolean =
      val nexts = Core.lets(e).collect {
        case (x, Rhs.Prim(PrimOp.Exact(PrimOp.Add), List(a, Atom.IntC(one, _)))) if a == f.params(i) && one == 1 => x
      }.toSet[Atom]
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

    private def start(f: Fn, acc: Int, words: Int): Value =
      val names = f.params.slice(acc, acc + words).map(p => Set(p.name))
      Value(names, if words == 1 then names.head else Set.empty)

    /** The operations by which `g` makes its result of its parameters from `acc` on; none if it does anything else with
      * them. `within`: the functions that this is being asked of.
      */
    private def linear(g: String, acc: Int, words: Int, within: Set[(String, Int)]): Option[List[Op]] =
      if within((g, acc)) then Some(Nil)
      else
        byName.get(g).filter(f => f.ret.words == f.params.slice(acc, acc + words).map(_.ctype)).flatMap(f =>
          walk(f.body, start(f, acc, words), within + (g -> acc))
        )

    /** The operations between `at`, the value so far, and the result of `e`, each path using it once and for nothing else. */
    private def walk(e: Expr, at: Value, within: Set[(String, Int)]): Option[List[Op]] =
      def past(x: Var, b: Expr) = if at.names(x.name) then None else walk(b, at, within)
      e match
        case _ if fails(e)                => Some(Nil)
        case Ret(a)                       => Option.when(at.is(a))(Nil)
        case Expr.Dup(x, b)               => past(x, b)
        case Expr.Drop(x, b)              => past(x, b)
        case Let(x, r, b) if !uses(r, at) => walk(b, at, within)
        case Let(x, r, b)                 =>
          val then_ = (ops: List[Op]) =>
            walk(b, Value.of(x, at.parts.size).copy(spent = at.names), within).map(ops ++ _)
          r match
            case Rhs.Move(a) if at.is(a) =>
              walk(b, if at.parts.sizeIs == 1 then at.also(x, 0) else at.together(x), within)
            case Rhs.Move(a) =>
              at.parts.indices.find(at.part(a, _)).flatMap(i => walk(b, at.also(x, i), within))
            case FlatValues.Word(a, i) if at.is(a)   => walk(b, at.also(x, i), within)
            case FlatValues.Joined(ws) if at.all(ws) => walk(b, at.together(x), within)
            case Rhs.Prim(op, List(l, r)) if at.is(l) && !at.in(List(r)) || at.is(r) && !at.in(List(l)) =>
              scalar(op, x.ctype).flatMap(o => then_(List(o)))
            case Rhs.Call(g, as, false) =>
              val k = as.indexWhere(at.part(_, 0))
              val (mine, others) = as.zipWithIndex.partition((_, i) => i >= k && i < k + at.parts.size)
              if k < 0 || !at.all(mine.map(_._1)) || at.in(others.map(_._1)) then None
              else
                law(g).filter(_ => k == 0).map(z => List(Op.Law(g, z)))
                  .orElse(linear(g, k, at.parts.size, within)).flatMap(then_)
            case _: Rhs.If | _: Rhs.Switch if !at.in(Core.atoms(r)) =>
              val all = Core.branches(r).map(walk(_, at, within))
              if all.forall(_.isDefined) then then_(all.flatten.flatten) else None
            case _ => None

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

  /** The loops of `p` that some call may run long enough, each with its fewest rounds, and why lanes may not run it. */
  private def judged(p: Lending.Prepared, total: Set[String]): List[(Loop, Int, Option[String])] =
    val fns = p.placed.fns
    val byName = fns.map(f => f.name -> f).toMap
    val short = LoopHints.short(fns)
    val found = Find(fns, p.a.laws).loops.filter(l => !short.contains(l.f.name) && fits(p, l))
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

  /** The calls of loops that carry a value from round to round, by caller, and why each stays in order, if it does. */
  def calls(p: Lending.Prepared): Map[String, List[Lanes.Site]] =
    val verdicts = judged(p, Aborts.total(p.placed.fns, p.a.arithmetic.isDefined)).map(j => j._1.f.name -> j).toMap
    val names = p.placed.fns.filter(counted(_).exists(_._2.nonEmpty)).map(_.name).toSet
    (for
      f <- p.placed.fns
      (x, g, as) <- Regions.calls(f.body) if g != f.name && names(g)
    yield
      val refused = verdicts.get(g).fold(Some(other)) { (l, n, why) =>
        why.orElse(Option.when(few(as, l, n))("it has too few rounds"))
      }
      Lanes.Site(f.name, x, g, refused)
    ).groupBy(_.caller)

  private val other =
    "it does more with the value so far than combine it with another by an operation known to be associative, or is short"

  /** Whether `l` counts far enough, takes its accumulator over, knows its type and returns in registers or on the heap. */
  private def fits(p: Lending.Prepared, l: Loop): Boolean =
    val takes = l.op match
      case Op.Law(f, z) => p.placed.takes(f) || p.placed.takes(z)
      case _: Op.Scalar => false
    val far = l.counts match
      case CType.Int(bits, _) => bits >= 32
      case _                  => false
    val known = l.f.ret match
      case _: CType.Slot => false
      case _             => true
    far && known && !takes && !p.placed.takes(l.f.name) && p.lends(l.f.name).isEmpty &&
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
    val made = loops.map((l, n) => Make(l.copy(f = now(l.f.name)), n))
    val safe = total ++ made.filter(m => m.needs.forall(total)).flatMap(m => List(m.l.runs, m.l.cut, m.l.far, m.l.part))
    val lent = made.flatMap(_.lent(p.lent)).toMap
    val counted = (fs: List[Fn]) =>
      Aborts.tested(fs, p.a.arithmetic.isDefined, safe).map(Rc(_, f => lent.getOrElse(f, p.lent(f)), lends = p.lends))
    val extra = made.flatMap(_.fns)
    Built(
      p.copy(
        built = p.built.copy(borrowed = p.built.borrowed ++ lent),
        placed = p.placed.copy(fns = plain ++ extra),
        counted = p.counted.map(toCut(byName)) ++ counted(extra)
      ),
      safe,
      counted(made.map(_.leaf)).map(f => f.name -> f).toMap,
      made.collect { case m if m.l.partial => m.l.runs }.toSet
    )

  /** The functions of loop `l`, cut only where it has `least` rounds. */
  final private class Make(val l: Loop, least: Int):
    private val ids = Iterator.from(1)
    private val f = l.f
    private val (i, n) = (f.params(l.index), l.count.bound)
    private val acc = f.params.slice(l.acc, l.acc + l.words)
    private val to: Var = if l.own then Var("run.to", n.ctype) else n
    private val rest = f.params.patch(l.acc, Nil, l.words) ++ Option.when(l.own)(to)

    /** The functions that these call. */
    val needs: List[String] = f.name ::
      (l.op match
        case Op.Law(g, z) => List(g, z)
        case _            => Nil)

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

    /** Both combined; what overflows is the highest value. */
    private def combined(a: List[Atom], b: List[Atom]): Rhs = l.op match
      case Op.Scalar(PrimOp.Checked(op, _, _, _), _, _) => Rhs.Prim(PrimOp.Saturating(op, ""), a ++ b)
      case Op.Scalar(op, _, _)                          => Rhs.Prim(op, a ++ b)
      case Op.Law(g, _)                                 => Rhs.Call(g, a ++ b, runtime = false)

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
      val next = Core.mapLets(l.count.step) {
        case (_, Rhs.Call(f.name, as, false)) => Rhs.Call(l.part, as :+ to, runtime = false)
        case (_, r)                           => r
      }
      val body = let(CType.Bool, Rhs.Prim(PrimOp.Lt, List(to, n)))(c =>
        let(n.ctype, Rhs.If(c, Ret(to), Ret(n)))(end => l.count.body(end, i, next))
      )
      Fn(l.part, f.params :+ to, f.ret, l.count.sized(body))
    }

    val fns: List[Fn] = halves :: first :: far :: part.toList

    /** The parameters of [[fns]] that are borrowed: those that the loop, which `lent` says it of, borrows. */
    def lent(lent: String => Set[Int]): List[(String, Set[Int])] =
      val its = lent(f.name)
      List(
        l.runs -> f.params.indices.filterNot(k => k >= l.acc && k < l.acc + l.words).zipWithIndex.collect {
          case (k, j) if its(k) => j
        }.toSet,
        l.cut -> its,
        l.far -> its,
        l.part -> its
      )
