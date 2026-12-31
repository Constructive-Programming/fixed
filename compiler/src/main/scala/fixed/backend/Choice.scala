package fixed.backend

import fixed.backend.Atom.Var
import fixed.backend.Expr.Let

/** How a step chooses between the value it has so far and another one: it takes the other where the key of that is above,
  * or below, its own (`formal/Fixed/Reduce.lean`, `call_pick`). `strings`: the runtime function that compares the keys,
  * if they are no numbers.
  */
final private[backend] case class Choice(above: Boolean, strings: Option[String], key: Choice.Key):

  /** `k` of whether to take `b` for `a`, each the words of a value. */
  def taken(a: List[Atom], b: List[Atom], fresh: CType => Var)(k: Atom => Expr): Expr =
    def let(t: CType, r: Rhs)(k: Atom => Expr): Expr =
      val x = fresh(t)
      Let(x, r, k(x))
    def made(key: Choice.Key, of: List[Atom])(k: Atom => Expr): Expr =
      key match
        case Choice.Key.Word(i)          => k(of(i))
        case Choice.Key.Same(a)          => k(a)
        case Choice.Key.Of(t, rhs, args) =>
          def all(rest: List[Choice.Key], done: List[Atom]): Expr =
            rest match
              case Nil       => let(t, Choice.filled(rhs, done.reverse))(k)
              case a :: more => made(a, of)(v => all(more, v :: done))
          all(args, Nil)
    val op = if above then PrimOp.Gt else PrimOp.Lt
    made(key, a)(x =>
      made(key, b)(y =>
        strings match
          case None    => let(CType.Bool, Rhs.Prim(op, List(y, x)))(k)
          case Some(g) => let(Choice.sign, Rhs.Call(g, List(y, x), runtime = true))(c =>
              let(CType.Bool, Rhs.Prim(op, List(c, Core.zero(Choice.sign))))(k)
            )
      )
    )

  /** The functions of the program that the key calls. */
  def calls: List[String] = Choice.calls(key)

private[backend] object Choice:

  /** What a step computes of the words of a value to compare it: one of them, what is the same for each value, or `rhs`
    * with `args` for its operands, which it has not.
    */
  enum Key:
    case Word(i: Int)
    case Same(a: Atom)
    case Of(t: CType, rhs: Rhs, args: List[Key])

  private val sign = CType.Int(32, signed = true)
  private val byText = "fx_str_cmp"

  private def operands(rhs: Rhs): List[Atom] =
    val found = List.newBuilder[Atom]
    val _ = rhs.mapAtoms { a => found += a; a }
    found.result()

  private def filled(rhs: Rhs, as: List[Atom]): Rhs =
    val next = as.iterator
    rhs.mapAtoms(_ => next.next())

  private def calls(key: Key): List[String] =
    key match
      case Key.Of(_, rhs, args) =>
        Some(rhs).collect { case Rhs.Call(g, _, false) => g }.toList ++ args.flatMap(calls)
      case _ => Nil

  /** Whether `rhs` may be a part of a key: it gives the same for the same operands, and has no other effect than an abort. */
  def computes(rhs: Rhs): Boolean =
    rhs match
      case _: Rhs.If | _: Rhs.Switch => false
      case Rhs.Call(_, _, false)     => true
      case _                         => Between.repeats(rhs)

  /** Whether `rhs` is a test made of others, as `&&` and `||` are. */
  def tests(rhs: Rhs): Boolean =
    rhs match
      case Rhs.If(_, a, b) => (Core.lets(a) ++ Core.lets(b)).forall((_, r) => computes(r) || tests(r))
      case _               => false

  /** Whether `rhs` computes and can neither abort nor go on without end. */
  def quiet(rhs: Rhs): Boolean =
    rhs match
      case Rhs.Call(_, _, false) => false
      case _: Rhs.If             => tests(rhs) && Core.branches(rhs).flatMap(Core.lets).forall((_, r) => quiet(r))
      case _                     => computes(rhs) && !Between.checks(rhs)

  /** What a test says of two values: how it chooses, what it computes for it of the value so far, and what of the other. */
  final case class Found(choice: Choice, old: Set[String], other: Set[String]):
    def and(x: String): Found = copy(old = old + x)

  /** The `let`s `defs` of a function, by name, under the names of those that compute the same. */
  final class Of(defs: Map[String, Rhs], same: Atom => Option[Atom]):

    /** The choice that `test` makes. `old` and `other` give the word of either value that an atom is, `same` what is the same
      * for all values, `free` whether an atom has nothing of the value so far; `taken`: the other is taken where the test
      * holds. Where it holds only if something else does too, that decides whether there is a choice at all.
      */
    def apply(test: Atom, taken: Boolean, old: Word, other: Word, free: Atom => Boolean): Option[Found] =
      def sides(x: Atom, y: Atom, op: PrimOp, strings: Option[String]) =
        def both(x: Atom, y: Atom) = key(x, other).filter(key(y, old).contains)
        for
          (k, n, o, op) <- both(x, y).map((_, x, y, op)).orElse(both(y, x).map((_, y, x, turned(op))))
          above <- (if taken then op else negated(op)) match
            case PrimOp.Gt => Some(true)
            case PrimOp.Lt => Some(false)
            case _         => None
        yield Found(Choice(above, strings, k), uses(o, old), uses(n, _ => None))
      val found = define(test).flatMap {
        case Rhs.Prim(op, List(x, zero)) if turned.isDefinedAt(op) && zero == Core.zero(sign) && text(x).isDefined =>
          text(x).flatMap((a, b) => sides(a, b, op, Some(byText)))
        case Rhs.Prim(op, List(x, y)) if turned.isDefinedAt(op) && number(x)              => sides(x, y, op, None)
        case Rhs.If(c, a, b) if Core.result(if taken then b else a) == Atom.BoolC(!taken) =>
          val inner = if taken then a else b
          val more = Core.result(inner)
          if free(c) then apply(more, taken, old, other, free)
          else if free(more) && Core.lets(inner).forall((_, r) => quiet(r)) then apply(c, taken, old, other, free)
          else None
        case _ => None
      }
      test match
        case Var(x, _) => found.map(_.and(x))
        case _         => None

    private def number(a: Atom): Boolean = a.tpe match
      case _: CType.Int => true
      case _            => false

    private def define(a: Atom): Option[Rhs] = a match
      case Var(x, _) => defs.get(x)
      case _         => None

    private def text(a: Atom): Option[(Atom, Atom)] = define(a).collect { case Rhs.Call(`byText`, List(x, y), true) =>
      (x, y)
    }

    private def key(a: Atom, word: Word): Option[Key] =
      word(a).map(Key.Word(_)).orElse(same(a).map(Key.Same(_))).orElse(
        define(a).filter(computes).flatMap { rhs =>
          val args = operands(rhs).map(key(_, word))
          Option.when(args.forall(_.isDefined))(Key.Of(a.tpe, rhs.mapAtoms(_ => Atom.UnitC), args.flatten))
        }
      )

    /** The variables that the key of `a` is computed by. */
    private def uses(a: Atom, word: Word): Set[String] = a match
      case Var(x, _) if word(a).isEmpty && same(a).isEmpty =>
        defs.get(x).fold(Set.empty)(r => operands(r).flatMap(uses(_, word)).toSet) + x
      case _ => Set.empty

  type Word = Atom => Option[Int]

  private val turned: PartialFunction[PrimOp, PrimOp] =
    case PrimOp.Gt => PrimOp.Lt
    case PrimOp.Lt => PrimOp.Gt
    case PrimOp.Ge => PrimOp.Le
    case PrimOp.Le => PrimOp.Ge

  private def negated(op: PrimOp): PrimOp = op match
    case PrimOp.Gt => PrimOp.Le
    case PrimOp.Lt => PrimOp.Ge
    case PrimOp.Ge => PrimOp.Lt
    case _         => PrimOp.Gt
