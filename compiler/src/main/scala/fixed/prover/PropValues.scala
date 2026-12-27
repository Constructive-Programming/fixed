package fixed.prover

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, Type}
import fixed.prover.PropBody.{Env, outside}
import fixed.typer.{MemberTables, Members, Merges, Resolution, TyperState}

/** A data value in a prop body that an `if`, a `match`, a constructor or a member of the program gives
  * (`spec/properties.md` Rule P4.2.b): the values it may be, each with the test under which it is that one, in order.
  * The last holds where no test before it does.
  */
private[prover] object PropValues:
  type Cases = List[(Formula, Term)]

  /** ponytail: the most cases of a comparison; each `if` in a body doubles them. A formula with shared parts has none. */
  private val most = 256

  private val always = Formula.Lit(true)

  /** The values of `e`, whose type is a data type. */
  def cases(e: Tree, env: Env): Either[String, Cases] = (Trees.bare(e) match
    case Trees.Block(List(only), _) => cases(only, env)
    case i: Trees.IfExpr            =>
      for
        c <- PropBody.cond(i.cond, env)
        x <- cases(i.thenBranch, env)
        y <- cases(i.elseBranch, env)
      yield under(c, x) ++ y
    case m: Trees.MatchExpr  => PropMatch.values(m, env).map(cs => cs.init.flatMap(under) ++ cs.last._2)
    case c: Trees.MemberCall => read(c, env).getOrElse(called(c, env))
    case a: Trees.Apply      => Left(returned(a, env))
    case Props.IntLiteral(_) => Left("a literal of a data type is outside the fragment")
    case other               => PropBody.raw(other, env).map(single)
  ).map(possible).filterOrElse(_.sizeIs <= most, "a value of too many cases")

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
      yield chosen(xs.map((c, x) => c -> chosen(ys.map((d, y) => d -> f(x, y)))(Props.choice)))(Props.choice)

  def data(s: Sort): Boolean = s match
    case _: Sort.Data => true
    case _            => false

  private def single(t: Term): Cases = List(always -> t)

  private def under(c: Formula, cs: Cases): Cases = cs.map((d, t) => conjoined(c, d) -> t)

  /** `cs` without those whose test never holds, or that come after one whose test always does. */
  private def possible(cs: Cases): Cases =
    val (before, rest) = cs.map((c, t) => settled(c) -> t).filterNot(_._1 == Formula.Lit(false)).span(_._1 != always)
    before ++ rest.take(1)

  /** `f` without the tests that a constructor decides. */
  private def settled(f: Formula): Formula = f match
    case Formula.And(l, r) => conjoined(settled(l), settled(r))
    case other             => other

  private def chosen[A](cs: List[(Formula, A)])(f: (Formula, A, A) => A): A =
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
  private def arguments(args: List[Tree], env: Env): Either[String, List[(Formula, List[Term])]] =
    args.foldRight[Either[String, List[(Formula, List[Term])]]](Right(List(always -> Nil))) { (arg, acc) =>
      for
        rest <- acc
        xs <- value(arg, env)
      yield xs.flatMap((c, x) => rest.map((d, ts) => conjoined(c, d) -> (x :: ts)))
    }

  private def conjoined(c: Formula, d: Formula): Formula =
    if c == always || d == Formula.Lit(false) then d
    else if d == always || c == Formula.Lit(false) then c
    else Formula.And(c, d)

  /** `e` as an argument: an integer or a `bool` as its value, a data value as its cases. */
  private def value(e: Tree, env: Env): Either[String, Cases] = env.sortOfTree(e) match
    case Some(VarType.Bool) =>
      PropBody.cond(e, env).map(c => single(Term.Ite(c, Term.Const(1), Term.Const(0))))
    case Some(t: VarType)   => PropBody.num(e, t, env).map(single)
    case Some(_: Sort.Data) => cases(e, env)
    case _                  => PropBody.raw(e, env).map(single)

  /** The values of the call `e` by the body that a satisfaction of the unit writes for its member on that very type: what
    * a call evaluates to, since a prop calls only members without effects (`E103`). None where no one body is known; a
    * body that reaches itself is outside the fragment.
    */
  private def read(e: Trees.MemberCall, env: Env): Option[Either[String, Cases]] =
    val call = e match
      case c: Trees.StaticCall => env.unit.qualified(c).getOrElse(c)
      case m                   => m
    val (receiver, on) = call match
      case m: Trees.MethodCall => List(m.receiver) -> env.unit.typeOf(m.receiver).map(env.ambient.resolve)
      case c: Trees.StaticCall if c.qualifier == "Self" => Nil -> env.ambient.to
      case c: Trees.StaticCall                          =>
        Nil -> env.unit.symbols.dataNamed(c.qualifier).map(Members.declaredSelf(env.unit.symbols, _))
    for
      s <- env.unit.typing
      case Resolution.CapMember(_, m) <- env.unit.resolutionOf(call)
      member = env.unit.identity(m)
      self <- on
      f <- body(s, env, self, member)
      code <- f.body
    yield
      val passed = receiver ++ call.args.getOrElse(Nil)
      val names = receiver.map(_ => "self") ++ f.params.map(_.name)
      val params = names.zip(passed.map(env.unit.typeOf(_).map(env.ambient.resolve)))
      for
        _ <- Either.cond(!env.reading(self -> member), (), s"`${f.name}` calls itself")
        _ <- Either.cond(passed.size == names.size, (), outside(call))
        xs <- arguments(passed, env)
        inner = Env(env.unit, Ambient(None, Some(self)), reading = env.reading + (self -> member))
        read <- Prover.all(xs.map { (g, ts) =>
          params.zip(ts).foldLeft[Either[String, Env]](Right(inner)) { case (acc, ((n, t), x)) =>
            acc.flatMap(in => t.toRight(outside(call)).flatMap(PropMatch.bind(n, _, x, in)))
          }.flatMap(cases(code, _)).map(g -> _)
        })
      yield read.init.flatMap(under) ++ read.last._2

  /** The body for `member` where it is the only one that the satisfactions of `self` in the unit give it, written or by
    * default. A member is found by identity: a capability may rename it (`spec/type_system.md` Rule 6.2.f) and have
    * another one of its first name.
    */
  private def body(s: TyperState, env: Env, self: Type, member: SymbolId): Option[Trees.FnLike] =
    val symbols = env.unit.symbols
    val bodies =
      for
        case d: Trees.SatisfiesDecl <- env.unit.items
        if symbols.dataNamed(d.typeName).map(Members.declaredSelf(symbols, _)).contains(self)
        cap <- Merges.capOf(s, d).toList
        (m, default) <- MemberTables.givenBodies(symbols, s.members)(cap, d) if m.id == member
      yield d.mappings.collectFirst {
        case f: Trees.FnLike
            if default.isEmpty && f.body.isDefined && s.members.definedBy(cap, m.kind, f.name)
              .exists(e => s.members.identity(e.member.id) == member) => f
      }
    if bodies.sizeIs == 1 then bodies.head else None
