package fixed.backend

import fixed.backend.Expr.{Let, Ret}

/** The first step of a loop as a function of its own (`spec/compilation_model.md` Rule CM5.5). A loop's first round has
  * the values its caller gives, any of their types; each later one has those that a round made, which may be far fewer:
  * `(acc * 31 + 7) % 1000003` is below 1000003. Where such a range shows that a checked operation cannot leave its type,
  * the rounds after the first do without the check. The first keeps every check, in its order and at its place, and a loop
  * of no rounds gives what it was given.
  *
  * The ranges are those after one round from any values, so they hold after every later one
  * (`formal/Fixed/FirstStep.lean`, `peel_equiv`). No prover is asked.
  *
  * ponytail: one call of itself, last, and only numbers; ranges learn nothing from a comparison.
  */
private[backend] object FirstStep:

  private val mark = "@later"

  /** The name of the rounds of loop `f` after the first; what follows an `@` is no part of a program's name. */
  def later(f: String): String = f + mark

  /** The loop whose later rounds `f` is. */
  def loop(f: String): String = f.stripSuffix(mark)

  def isLater(f: String): Boolean = f.contains(mark)

  /** The least and the greatest value. */
  private type Range = (BigInt, BigInt)

  def apply(fns: List[Fn], keep: String => Boolean): List[Fn] =
    fns.flatMap(f => if keep(f.name) || !loops(f) then List(f) else split(f))

  /** Whether `f` is small, works on numbers alone and calls itself once, as the last thing it does. A [[Needs]] in it is
    * of code in the same round, and is copied with that. The loops of the benchmarks that gain have at most 13 `let`s.
    */
  private def loops(f: Fn): Boolean =
    def last(e: Expr): Boolean = e match
      case Let(x, Rhs.Call(f.name, _, false), Ret(y)) => x == y
      case Let(x, r, Ret(y)) if x == y                => Core.branches(r).exists(last)
      case Let(_, _, b)                               => last(b)
      case _                                          => false
    Core.lets(f.body).sizeIs <= YieldRests.maxLets && !(f.ret :: f.params.map(_.ctype)).exists(_.refs) &&
    last(f.body) &&
    Core.lets(f.body).count {
      case (_, Rhs.Call(f.name, _, _) | Rhs.Catch(f.name, _)) => true; case _ => false
    } == 1

  private def split(f: Fn): List[Fn] =
    val from = Walk(f.name).go(f.body, Map.empty).next.getOrElse(Nil)
    val known = f.params.map(_.name).zip(from).collect { case (x, Some(r)) => x -> r }.toMap
    val rest = Walk(f.name).go(f.body, known).code
    if rest == f.body then List(f)
    else
      def on(e: Expr) = Core.mapLets(e) {
        case (_, Rhs.Call(f.name, as, false)) => Rhs.Call(later(f.name), as, runtime = false)
        case (_, r)                           => r
      }
      List(f.copy(body = on(f.body)), Fn(later(f.name), f.params, f.ret, on(rest)))

  /** Code without the checks that the ranges show to pass; the range of its value, none where that is no integer or the
    * code does not return; and those of what it hands to the next round, if it calls that.
    */
  final private case class Seen[A](code: A, value: Option[Range], next: Option[List[Option[Range]]] = None)

  /** The code of loop `loop` where variables have the ranges `in`. */
  final private class Walk(loop: String):
    def go(e: Expr, in: Map[String, Range]): Seen[Expr] = e match
      case Let(x, r, b) =>
        val here = rhs(x, r, in)
        val rest = go(b, here.value.fold(in - x.name)(v => in.updated(x.name, v)))
        Seen(Let(x, here.code, rest.code), rest.value, here.next.orElse(rest.next))
      case Ret(a) => Seen(e, range(a, in))
      case other  => Seen(other, None)

    private def rhs(x: Atom.Var, r: Rhs, in: Map[String, Range]): Seen[Rhs] = r match
      case Rhs.Move(a)                 => Seen(r, range(a, in))
      case Rhs.Call(`loop`, as, false) => Seen(r, None, Some(as.map(range(_, in))))
      case Rhs.Prim(op, as)            =>
        val value = compute(op, as.map(range(_, in))).filter((lo, hi) =>
          full(x.ctype).exists((least, most) => least <= lo && hi <= most)
        )
        op match
          case PrimOp.Checked(o, _, true, false) if value.isDefined && Arith.exact(o) =>
            Seen(Rhs.Prim(PrimOp.Exact(o), as), value)
          case _ => Seen(r, value)
      case Rhs.If(c, yes, no) =>
        val (a, b) = (go(yes, in), go(no, in))
        val ends = List(a, b).filterNot(s => Core.result(s.code) == Atom.UnitC).map(_.value)
        val value = Option.when(ends.nonEmpty && ends.forall(_.isDefined))(join(ends.flatten))
        Seen(Rhs.If(c, a.code, b.code), value, a.next.orElse(b.next))
      case Rhs.Switch(s, cases) =>
        val all = cases.map((tag, c) => tag -> go(c, in))
        Seen(Rhs.Switch(s, all.map((tag, c) => tag -> c.code)), None, all.flatMap(_._2.next).headOption)
      case _ => Seen(r, None)

  private def join(rs: List[Range]): Range = (rs.map(_._1).min, rs.map(_._2).max)

  /** The values of integer type `t`. */
  private def full(t: CType): Option[Range] = t match
    case CType.Int(bits, true)  => Some((-(BigInt(1) << (bits - 1)), (BigInt(1) << (bits - 1)) - 1))
    case CType.Int(bits, false) => Some((BigInt(0), (BigInt(1) << bits) - 1))
    case _                      => None

  private def range(a: Atom, in: Map[String, Range]): Option[Range] = a match
    case Atom.IntC(v, _) => Some((v, v))
    case Atom.Var(x, t)  => in.get(x).orElse(full(t))
    case _               => None

  /** The range of `op`'s result as whole numbers, whatever the type of that. A remainder has the sign of what is
    * divided.
    */
  private def compute(op: PrimOp, as: List[Option[Range]]): Option[Range] = op match
    case PrimOp.Checked(o, _, _, _)                    => compute(o, as)
    case PrimOp.Exact(o)                               => compute(o, as)
    case PrimOp.Widen | PrimOp.Convert                 => as.headOption.flatten
    case _ if as.sizeIs == 2 && as.forall(_.isDefined) =>
      val List((a, b), (c, d)) = as.flatten: @unchecked
      op match
        case PrimOp.Add => Some((a + c, b + d))
        case PrimOp.Sub => Some((a - d, b - c))
        case PrimOp.Mul =>
          val ends = List(a * c, a * d, b * c, b * d)
          Some((ends.min, ends.max))
        case PrimOp.Div if c == d && c > 0 => Some((a / c, b / c))
        case PrimOp.Rem if c == d && c > 0 =>
          Some((if a >= 0 then BigInt(0) else a.max(1 - c), if b <= 0 then BigInt(0) else b.min(c - 1)))
        case _ => None
    case _ => None
