package fixed.props

import fixed.ast.{IntLiteral, Tree, Trees}
import fixed.props.PropBody.{Env, outside}
import fixed.prover.{Formula, Prover, Sort, Term, VarType}

/** A data value in a prop body that an `if`, a `match`, a constructor or a member of the program gives
  * (`spec/properties.md` Rule P4.2.b): the values it may be, each with the test under which it is that one, in order.
  * The last holds where no test before it does.
  */
private[props] object PropValues:
  type Cases = List[(Formula, Term)]

  /** ponytail: the most cases of a comparison; each `if` in a body doubles them. A formula with shared parts has none. */
  private val most = 256

  private val always = Formula.Lit(true)

  /** The values of `e`, whose type is a data type. */
  def cases(e: Tree, env: Env): Either[String, Cases] =
    val fold = PropBody.Folded(env)
    PropBody.comparing(Trees.bare(e), env).map(_.map(compared)).getOrElse(Trees.bare(e) match
      case fold(x, cs) =>
        PropBody.folded(x, cs, env, (c, x: Cases, y: Cases) => under(c, x) ++ y)(cases(_, env))
      case Trees.Block(ss, _) => PropBody.scoped(ss, env).flatMap(cases(_, _))
      case i: Trees.IfExpr    =>
        for
          c <- PropBody.cond(i.cond, env)
          x <- cases(i.thenBranch, env)
          y <- cases(i.elseBranch, env)
        yield under(c, x) ++ y
      case m: Trees.MatchExpr  => PropMatch.values(m, env).map(cs => cs.init.flatMap(under) ++ cs.last._2)
      case c: Trees.MemberCall => ran(c, env, called(c, env))
      case a: Trees.Apply      => ran(a, env, Left(returned(a, env)))
      case IntLiteral(_)       => Left("a literal of a data type is outside the fragment")
      case other               => PropBody.raw(other, env).map(single)).map(possible).filterOrElse(
      _.sizeIs <= most,
      "a value of too many cases"
    )

  /** The value of a `compare`, by the test of each variant of the prelude's `Order`. */
  private def compared(is: String => Formula): Cases =
    List(is("Less"), is("Equal"), always).zip(List("Less", "Equal", "Greater")).map((c, v) =>
      c -> Term.Ctor("Order", v, Nil)
    )

  /** `e` as one term: a value of several cases is none, but for an integer read of it ([[over]]). */
  def one(e: Tree, env: Env): Either[String, Term] = cases(e, env).flatMap {
    case List((_, t)) => Right(t)
    case _            => Left(outside(e))
  }

  /** `f` of each value of `e`, as one integer. */
  def over(e: Tree, env: Env)(f: Term => Term): Either[String, Term] =
    if env.sortOfTree(e).exists(data) then
      cases(e, env).map(cs => chosen(cs.map((c, t) => c -> f(t)))(Term.Ite(_, _, _)))
    else PropBody.raw(e, env).map(f)

  /** Whether `f` holds of `a` and `b`. */
  def related(a: Tree, b: Tree, env: Env)(f: (Term, Term) => Formula): Either[String, Formula] =
    if !env.sortOfTree(a).exists(data) then
      for x <- PropBody.raw(a, env); y <- PropBody.raw(b, env) yield f(x, y)
    else
      for
        xs <- cases(a, env)
        ys <- cases(b, env)
        _ <- Either.cond(xs.size * ys.size <= most, (), "a comparison of too many cases")
      yield chosen(xs.map((c, x) => c -> chosen(ys.map((d, y) => d -> f(x, y)))(Formula.choice)))(Formula.choice)

  def data(s: Sort): Boolean = s match
    case _: Sort.Data => true
    case _            => false

  def single(t: Term): Cases = List(always -> t)

  private def under(c: Formula, cs: Cases): Cases = cs.map((d, t) => conjoined(c, d) -> t)

  /** `cs` without those whose test never holds, or that come after one whose test always does. */
  private def possible(cs: Cases): Cases =
    val (before, rest) = cs.map((c, t) => settled(c) -> t).filterNot(_._1 == Formula.Lit(false)).span(_._1 != always)
    before ++ rest.take(1)

  /** `f` without the tests that a constructor decides. */
  private def settled(f: Formula): Formula = f match
    case Formula.And(l, r) => conjoined(settled(l), settled(r))
    case other             => other

  def chosen[A](cs: List[(Formula, A)])(f: (Formula, A, A) => A): A =
    cs.init.foldRight(cs.last._2) { case ((c, x), y) => f(c, x, y) }

  private def returned(e: Tree, env: Env): String =
    val name = env.sortOfTree(e).fold("a data type")(_.spelling)
    s"a call that returns a value of $name is outside the fragment"

  /** A constructor or a field; another call has no value here. */
  private def called(e: Trees.MemberCall, env: Env): Either[String, Cases] = e match
    case c: Trees.StaticCall if env.unit.resolutionOf(c).isEmpty && env.unit.qualified(c).isEmpty =>
      arguments(c.args.getOrElse(Nil), env).flatMap(xs =>
        Prover.all(xs.map((g, ts) => PropMatch.construct(c, ts, env).map(g -> _)))
      )
    case m: Trees.MethodCall => PropMatch.field(m, env).getOrElse(Left(returned(e, env))).map(single)
    case _                   => Left(returned(e, env))

  /** The values of `args` together. */
  def arguments(args: List[Tree], env: Env): Either[String, List[(Formula, List[Term])]] =
    together(args.map(value(_, env)))

  /** Each choice of one value from each of `values`, with the test under which it is the one. */
  def together(values: List[Either[String, Cases]]): Either[String, List[(Formula, List[Term])]] =
    values.foldRight[Either[String, List[(Formula, List[Term])]]](Right(List(always -> Nil))) { (value, acc) =>
      for
        rest <- acc
        xs <- value
        _ <- Either.cond(xs.sizeIs <= most / rest.size, (), "arguments of too many cases")
      yield xs.flatMap((c, x) => rest.map((d, ts) => conjoined(c, d) -> (x :: ts)))
    }

  private def conjoined(c: Formula, d: Formula): Formula =
    if c == always || d == Formula.Lit(false) then d
    else if d == always || c == Formula.Lit(false) then c
    else Formula.And(c, d)

  /** `e` as an argument: an integer or a `bool` as its value, a data value as its cases. */
  def value(e: Tree, env: Env): Either[String, Cases] = env.sortOfTree(e) match
    case Some(VarType.Bool) =>
      PropBody.cond(e, env).map(c => single(number(c)))
    case Some(t: VarType) => PropBody.num(e, t, env).map(single)
    case _                => read(e, env)

  /** The `bool` that is `c`, as a term. */
  def number(c: Formula): Term = c match
    case Formula.BoolVar(n) => Term.Var(n)
    case _                  => Term.Ite(c, Term.Const(1), Term.Const(0))

  /** [[value]] as one term. */
  def term(e: Tree, env: Env): Either[String, Term] = value(e, env).map(chosen(_)(Term.Ite(_, _, _)))

  /** A data value by its cases, anything else as a term. */
  def read(e: Tree, env: Env): Either[String, Cases] =
    if env.sortOfTree(e).exists(data) || PropBody.comparing(e, env).isDefined then cases(e, env)
    else PropBody.raw(e, env).map(single)

  /** The values of the call `e` by the body it runs, or the term that stands for it; `other` where no body
    * is known.
    */
  private def ran(e: Tree, env: Env, other: => Either[String, Cases]): Either[String, Cases] =
    PropCalls.term(e, env).getOrElse(
      PropCalls.inlined(e, env, other)(cases)((c, x, y) => under(c, x) ++ y)
    )
