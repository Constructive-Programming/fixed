package fixed.typer

import fixed.ast.*
import fixed.core.*
import fixed.prover.*

/** The numbers of a type that rounds, as its `Precision` in the prelude states them (`spec/stdlib.md` Rule S4.9.p):
  * `digits * radix^e`, with `digits` from `-whole` to `whole` and `e` from `-places` up. `nearest` is the number that a
  * literal gives, if it is finite.
  */
final private case class Numbers(radix: BigInt, whole: BigInt, places: Int, nearest: BigDecimal => Option[BigDecimal]):
  /** The least `k` whose `radix^k` is a multiple of `n`, which is not above `log2(n)`, after `radix^k / n`. */
  def over(n: BigInt): Option[(BigInt, Int)] =
    Iterator.iterate(BigInt(1))(_ * radix).zipWithIndex.take(n.bitLength).find((p, _) => p % n == 0)
      .map((p, k) => (p / n, k))

  /** The number of digits before the point of `whole`, at most. */
  def length: Int = Iterator.iterate(BigInt(1))(_ * radix).indexWhere(_ >= whole)

  /** Whether each of these numbers is one of `to`. */
  def among(to: Numbers): Boolean = radix == to.radix && whole <= to.whole && places <= to.places

private object Numbers:
  /** Those of `t`; none for a type without `Precision`. */
  def of(s: TyperState, t: Type): Option[Numbers] =
    def constant(name: String) =
      for
        cap <- s.symbols.prelude.get("Precision")
        m <- s.members.definedBy(cap, SymKind.StaticMethod, name).headOption
        body <- s.bodies.of(s, t, m.member.id)
        case Returned(_, Nil, Term.Const(v)) <- s.known.tables.get(body).orElse(s.tables.get(body)).flatMap(_.returned)
      yield v
    def float(to: BigDecimal => Double)(v: BigDecimal) =
      Some(to(v)).filter(_.isFinite).map(d => BigDecimal(new java.math.BigDecimal(d)))
    for
      radix <- constant("radix") if radix > 1
      whole <- constant("whole")
      places <- constant("places") if places.isValidInt
    yield Numbers(
      radix,
      whole,
      places.toInt,
      s.unifier.resolve(t) match
        case Type.PrimType("f32") => float(_.toFloat.toDouble)
        case Type.PrimType("f64") => float(_.toDouble)
        case _                    => Some(_)
    )

/** The value `digits * radix^power` of an expression, where each of `where` holds: that no operation in it rounded. */
final private case class Exact(digits: Term, power: Int, where: List[Formula])

/** Proofs that arithmetic on a type that rounds gives the exact result, which remove its `Rounding` (`spec/effects.md`
  * Rule E3.6.k). An operation gives the exact result where the type has it. So an expression of literals and of integers
  * that became values of the type is read as an integer, its digits, times a power of the type's radix, and the goal is
  * that the digits of each result in it are few enough. A float that the prover does not read keeps its digits where it
  * is multiplied or divided by a power of the radix: the goal is that it is neither too great nor too small.
  */
final private class Exactness(s: TyperState, g: RangeGoal)(using ctx: Context):
  import Exactness.*

  private val reads = Iterator.from(1)

  private def read(t: Tree, scope: Scope, of: Numbers): Option[Exact] =
    Option.when(reads.next() <= most)(s.types.expanded(t).getOrElse(t)).flatMap {
      case Trees.IntLit(v, _)      => of.nearest(BigDecimal(v)).flatMap(value(_, of))
      case Trees.FloatLit(v, _)    => of.nearest(v).flatMap(value(_, of))
      case Trees.Ascribed(a, _, _) => read(a, scope, of)
      case Trees.Ident(n, _)       => scope.get(n).flatMap(s.lets.get).flatMap((init, at) => read(init, at, of))
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, _) =>
        read(a, scope, of).map(x => x.copy(digits = times(x.digits, -1)))
      case Trees.BinOp(op, a, b, _) =>
        read(a, scope, of).flatMap(x => read(b, scope, of).flatMap(result(op, x, _, of)))
      case c: Trees.MemberCall => (member(c, scope), c, c.args.toList.flatten) match
          case (Some("toF64" | "toF32"), m: Trees.MethodCall, _) =>
            Numbers.of(s, typeOf(m.receiver)) match
              case Some(from) if from.radix == of.radix => read(m.receiver, scope, from).flatMap(fitting(_, of))
              case _                                    => integer(m.receiver, scope, of)
          case (Some("fromI64" | "fromU64"), _, List(n)) => integer(n, scope, of)
          case (Some("fromDecimal"), _, List(n, e))      =>
            for
              x <- integer(n, scope, of)
              case Term.Const(k) <- g.term(e, scope).map(folded)
              tens <- Option.when(k.abs <= of.places)(BigDecimal(1, -k.toInt)).flatMap(value(_, of))
              y <- result(Trees.BinOperator.Mul, x, tens, of)
            yield y
          case _ => Ranges.operator(s, c).flatMap(read(_, scope, of))
      case _ => None
    }

  private def typeOf(t: Tree): Type = s.typeOf(t).getOrElse(Type.NeverType)

  /** The integer `n` as one of the numbers `of`. */
  private def integer(n: Tree, scope: Scope, of: Numbers): Option[Exact] =
    g.term(n, scope).flatMap(v => fitting(Exact(folded(v), 0, Nil), of))

  /** `v`, if it is one of the numbers `of`; its digits are no multiple of the radix. */
  private def value(v: BigDecimal, of: Numbers): Option[Exact] =
    Option.when(v.scale.abs <= of.places)(v.bigDecimal).flatMap { d =>
      val (up, down) = (BigInt(d.unscaledValue) * BigInt(10).pow(-d.scale max 0), BigInt(10).pow(d.scale max 0))
      val common = up.gcd(down)
      of.over(down / common).flatMap { (by, k) =>
        val (digits, more) = Iterator.iterate((up / common * by, 0))((n, i) => (n / of.radix, i + 1))
          .dropWhile((n, _) => n != 0 && n % of.radix == 0).next()
        fitting(Exact(Term.Const(digits), more - k, Nil), of)
      }
    }

  /** `x`, if it is one of the numbers `of`, by the types of its variables, else under the condition that it is. */
  private def fitting(x: Exact, of: Numbers): Option[Exact] =
    Option.when(x.power.abs <= of.places)(times(x.digits, of.radix.pow(x.power max 0))).flatMap {
      case d if greatest(d).exists(_ <= of.whole) => Some(x)
      case _: Term.Const                          => None
      case d                                      => Some(x.copy(where = within(d, of.whole) :: x.where))
    }

  /** A number that `t` is not above and its opposite not below, by the types of its variables. */
  private def greatest(t: Term): Option[BigInt] =
    def both = Obligation.operands(t).flatMap((a, b) => greatest(a).zip(greatest(b)))
    t match
      case Term.Const(k)            => Some(k.abs)
      case Term.Var(n)              => g.vars.get(n).map(v => v.hi max -v.lo)
      case _: (Term.Add | Term.Sub) => both.map(_ + _)
      case _: Term.Mul              => both.map(_ * _)
      case _                        => None

  /** The exact result of `op` on two of the numbers `of`, where it is one of them. */
  private def result(op: Trees.BinOperator, x: Exact, y: Exact, of: Numbers): Option[Exact] =
    import Trees.BinOperator.*
    def made(digits: Term, power: Int) = fitting(Exact(folded(digits), power, x.where ++ y.where), of)
    val last = x.power min y.power
    def at(e: Exact) = times(e.digits, of.radix.pow(e.power - last))
    (op, y.digits) match
      case (Add, _)                       => made(Term.Add(at(x), at(y)), last)
      case (Sub, _)                       => made(Term.Sub(at(x), at(y)), last)
      case (Mul, _)                       => made(Term.Mul(x.digits, y.digits), x.power + y.power)
      case (Div, Term.Const(n)) if n != 0 =>
        of.over(n.abs).flatMap((by, k) => made(times(x.digits, by * n.signum), x.power - y.power - k))
      case _ => None

  /** Whether `t`, with an operand that the prover does not read, is exact: a product or a quotient of a float with a
    * power of the radix, or a conversion to a type that has all the numbers of its own.
    */
  private def keeps(t: Tree, of: Numbers): Boolean = t match
    case Trees.BinOp(Trees.BinOperator.Mul, a, b, _) =>
      power(b, of).map(a -> _).orElse(power(a, of).map(b -> _)).exists(shifted(_, _, of))
    case Trees.BinOp(Trees.BinOperator.Div, a, b, _) => power(b, of).exists(k => shifted(a, -k, of))
    case m: Trees.MethodCall if member(m, ctx.local).exists(Set("toF64", "toF32")) =>
      Numbers.of(s, typeOf(m.receiver)).exists(_.among(of))
    case c: Trees.MemberCall => Ranges.operator(s, c).exists(keeps(_, of))
    case _                   => false

  /** The `k` of a constant `radix^k` or `-radix^k`. */
  private def power(t: Tree, of: Numbers): Option[Int] = read(t, ctx.local, of).collect {
    case Exact(Term.Const(n), k, _) if n.abs == 1 => k
  }

  /** Whether the float `x` times `radix^by` is exact, by what the conditions known here say of `x`. One that is at least
    * 1, or at most -1, has at most [[Numbers.length]] places.
    */
  private def shifted(x: Tree, by: Int, of: Numbers): Boolean = by == 0 || {
    lazy val n = g.floats.truncated(x, ctx.local, VarType.I64)
    val most = of.whole / of.radix.pow(by max 0)
    val goal =
      if by > 0 then Option.when(most > 0 && g.floats.truncates(x, VarType.I64))(within(n, most - 1))
      else
        Option.when(of.length - by <= of.places && Obligation.spoken(n, g.hyps.toList))(
          Formula.Or(Formula.Cmp(CmpOp.Ge, n, Term.Const(1)), Formula.Cmp(CmpOp.Le, n, Term.Const(-1)))
        )
    goal.exists { f =>
      g.assumeFacts()
      g.proves(f, rounding)
    }
  }

  /** The member of the prelude that `c` calls; on a primitive type, by its name, a call has no resolution. */
  private def member(c: Trees.MemberCall, scope: Scope): Option[String] = c match
    case Trees.MethodCall(Trees.Ident(p, _), m, _, _)
        if Satisfaction.primitives(p) && !scope.contains(p) && !ctx.global.contains(p) => Some(m)
    case _ => s.memberOf(c).collect { case (cap, m) if s.symbols.prelude.contains(cap) => m }

object Exactness:
  private type Scope = Map[String, SymbolId]

  private val rounding = "Rounding"

  /** ponytail: the most expressions read for one goal, since a `let` is read wherever it is named; raise it where a
    * program needs it.
    */
  private val most = 64

  /** `s` without the `Rounding` of `t`, an operation or the call of a member of the prelude on type `on`, where the
    * prover shows that its result is exact; else with what its callers are to show, where integers decide it.
    */
  def shown(s: TyperState, t: Tree, on: Option[Type])(using ctx: Context): TyperState =
    val performed = s.symbols.prelude.get(rounding)
      .filter(r => !ctx.erased && s.row.exists((e, at) => at == t.span && e.sym == r))
    def result = on.orElse(t match
      case c: Trees.StaticCall => s.staticSelf(c)
      case m: Trees.MethodCall => s.memberOf(m).flatMap {
          case (_, "toF64" | "toF32") => Some(Type.PrimType(m.method.stripPrefix("to").toLowerCase))
          case _                      => s.typeOf(m.receiver)
        }
      case _ => None)
    performed.flatMap(r => result.flatMap(Numbers.of(s, _)).map(r -> _)).fold(s) { (r, of) =>
      val g = RangeGoal(s, ctx, t.span)
      val goals = Exactness(s, g)
      def done = Ranges.dropped(s, t.span, List(rounding))
      goals.read(t, ctx.local, of).map(_.where.distinct).fold(if goals.keeps(t, of) then done else s) { conditions =>
        g.assumeFacts()
        conditions.flatMap(g.left(_, rounding)) match
          case Nil  => done
          case left => EffectTables.enter(s, t.span, r, left)
      }
    }

  /** `t`, as its value where it has no variable. */
  private def folded(t: Term): Term = Obligation.evalTerm(t, Map.empty).fold(t)(Term.Const(_))

  private def times(t: Term, n: BigInt): Term = if n == 1 then t else folded(Term.Mul(t, Term.Const(n)))

  /** `v` is from `-most` to `most`. */
  private def within(v: Term, most: BigInt): Formula =
    Formula.And(Formula.Cmp(CmpOp.Ge, v, Term.Const(-most)), Formula.Cmp(CmpOp.Le, v, Term.Const(most)))
