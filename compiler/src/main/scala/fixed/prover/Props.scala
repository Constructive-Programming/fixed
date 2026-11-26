package fixed.prover

import fixed.CompilationUnit
import fixed.ast.{Tree, Trees}
import fixed.core.Phase
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** The status of a prop (`spec/properties.md` Rule P7.7): `Proved`; `Assumed`, written with `assume` and not proved;
  * `Open`, undecided; or `Failed`, refuted without `assume` (`E102`). Open and failed are not statuses in the spec's
  * sense, but the verdict line counts them (Rule P7.7.b).
  */
enum PropStatus:
  case Proved, Assumed, Open, Failed

  /** The word the verdict line and `props.lock` use. */
  def word: String = toString.toLowerCase

object PropStatus:
  /** The status a prover result gives a prop, written with `assume` or not. */
  def of(result: Result, assumed: Boolean): PropStatus = result match
    case _: Result.Proved  => Proved
    case _ if assumed      => Assumed
    case _: Result.Refuted => Failed
    case _: Result.Open    => Open

/** What the static prover made of one prop: its qualified name, where it is declared, the result, the key of its line
  * in `props.lock`, whether the result was read from there instead of proved, whether it is written with `assume`, and
  * its status. A prop outside the
  * fragment is `Open` with the reason and no step; a `Refuted` one is `E102`, or `W109` when it is assumed.
  */
final case class PropVerdict(
    name: String,
    span: Span,
    result: Result,
    key: String,
    recorded: Boolean,
    assumed: Boolean,
    status: PropStatus
)

/** The static prover's place in the package compile (`spec/properties.md` Rule P7.1, step 1): right after the typer,
  * every prop of the unit whose body lies in the fragment goes to the prover, unless `props.lock` records a result for
  * its key, the prover's version and the budget (Rule P7.1.b).
  *
  * The fragment: a body that is a chain of `forall`s over binders of type `i8`…`i64`, `u8`…`u64`, `bool` or an opaque
  * type such as `Self`, each with an optional `suchThat` (read as an antecedent, Rule P5.4.b), around an expression
  * built from those binders, integer and `bool` literals, `+`, `-`, `*` (one side constant), `/` and `%` (truncated
  * toward zero), unary `-` on a signed type, `if`/`else`, `let` in a block, comparisons, `&&`, `||`, `!`, `implies`,
  * and uninterpreted calls on binders (`hash(a)`, `s.size`). An opaque binder is in the fragment only where the body
  * uses it, and a comparison with one is an uninterpreted predicate, since `Self`'s `==` and `<` are its own. A prop
  * body never runs (Rule P4.2): its integers are mathematical and no operation leaves a range; a `/` or `%` is
  * defined where its divisor is not zero, and the prop is false where it divides by zero. `&&`, `||`, `implies` and
  * `if` evaluate their right operand or branch only when it decides (Rules P6.2, P6.2.a); a `let` is evaluated where
  * it stands. The typer types the body (`fixed.typer.PropTyper`); this phase still checks the shapes it relies on:
  * the operands of an operation or comparison have one type, a literal fits it, and a comparison of literals alone is
  * outside the fragment. Anything else (`match`, a field of another type) leaves the prop open.
  */
object Props extends Phase:
  def run(unit: CompilationUnit): CompilationUnit =
    val lock = PropsLock.recorded(unit)
    val checked = unit.tree.toList.flatMap(t => declared(items(t))).map { (n, p) =>
      val ob = obligation(p.body)
      val key = ob.fold(_ => "-", o => PropsLock.key(o._1))
      val known = lock.get(n).collect { case (`key`, r) => r }
      val result = ob.fold(Result.Open(_, 0), (o, _) => known.getOrElse(unit.prover(o, unit.proverSteps)))
      val status = PropStatus.of(result, p.assumed)
      (PropVerdict(n, p.span, result, key, ob.isRight && known.isDefined, p.assumed, status), ob)
    }
    unit.copy(props = checked.map(_._1)).report(checked.flatMap(diagnostics(unit.requireProved)))

  /** `body` as an obligation, paired with its definedness goals alone (each division evaluated has a divisor that is not zero);
    * `Left` with the reason outside the fragment.
    */
  def obligation(body: Tree): Either[String, (Obligation, Formula)] =
    prop(body, Env(Nil, Map.empty, Map.empty)).map((vars, full, ranges) => (Obligation(vars, Nil, full), ranges))

  private def items(t: Tree): List[Tree] = t match
    case Trees.CompilationUnit(items, _) => items
    case _                               => Nil

  /** The props declared in a prop's home among `items`, with names qualified by their owner (`spec/properties.md`
    * Rule P4.3.a): a `cap` body, a `data` body, a `satisfies` block, and the statements of a top-level refinement-cap
    * body (`fn -> cap`). The typer reports every other prop as `E100`.
    */
  def declared(items: List[Tree]): List[(String, Trees.PropDecl)] =
    def props(owner: String, members: List[Tree]) = members.collect { case p: Trees.PropDecl =>
      s"$owner.${p.name}" -> p
    }
    items.flatMap {
      case d: Trees.DataDecl      => props(d.name, d.props)
      case c: Trees.CapDecl       => props(c.name, c.body)
      case s: Trees.SatisfiesDecl => props(s"${s.typeName}.${capName(s.capRef)}", s.mappings)
      case f @ Trees.FnDecl(_, _, _, Some(_: Trees.CapType), _, _, _) => props(f.name, ofFn(f))
      case _                                                          => Nil
    }

  /** The props `f`'s body declares: a cap-generating function's (`spec/properties.md` Rule P3.4). */
  def ofFn(f: Trees.FnDecl): List[Trees.PropDecl] =
    declaredIn(f.body.toList.flatMap { case Trees.Block(ss, _) => ss; case b => List(b) })

  /** The prop declarations among `items`. */
  def declaredIn(items: List[Tree]): List[Trees.PropDecl] = items.collect { case p: Trees.PropDecl => p }

  private def capName(t: Tree): String = t match
    case r: Trees.NamedRef => r.name
    case _                 => "?"

  /** A prop's diagnostics (Rules P7.1, P7.6): its counterexample, `W108` for an `assume` the prover made unnecessary,
    * and `E106` under `--require-proved` for a prop that is assumed or open.
    */
  private def diagnostics(requireProved: Boolean)(
      v: PropVerdict,
      ob: Either[String, (Obligation, Formula)]
  ): List[Diagnostic] =
    val unnecessary = Option.when(v.assumed && v.status == PropStatus.Proved) {
      Diagnostic(Severity.Warning, DiagCode.W108, v.span, s"prop ${v.name} is proved; `assume` is unnecessary")
    }
    val unproved = Option.when(requireProved && (v.status == PropStatus.Assumed || v.status == PropStatus.Open)) {
      Diagnostic(Severity.Error, DiagCode.E106, v.span, s"prop ${v.name} is not proved (status: ${v.status.word})")
    }
    counterexample(v, ob).toList ++ unnecessary ++ unproved

  /** A refuted prop's counterexample (Rule P8.4), and whether it divides by zero: `E102`, or `W109` when the prop is
    * assumed, which stays `assumed` (Rule P7.1, step 4).
    */
  private def counterexample(v: PropVerdict, ob: Either[String, (Obligation, Formula)]): Option[Diagnostic] =
    (v.result, ob) match
      case (Result.Refuted(values, _), Right((o, ranges))) =>
        val shown = o.vars.map((n, t) => s"$n = ${if t == VarType.Bool then values(n) == 1 else values(n)}")
        val why = if Obligation.eval(ranges, values) then "" else " (a division by zero)"
        val inputs = s"${shown.mkString(", ")}$why"
        Some(
          if v.status == PropStatus.Assumed then
            Diagnostic(Severity.Warning, DiagCode.W109, v.span, s"assumed prop ${v.name} has a counterexample: $inputs")
          else Diagnostic(Severity.Error, DiagCode.E102, v.span, s"prop failed: ${v.name}; counterexample: $inputs")
        )
      case _ => None

  /** The binders in scope, the obligation's goal, and its definedness goals alone. */
  private type Prop = (List[(String, Sort)], Formula, Formula)

  /** A `bool` expression: its value, and the condition that every operation it evaluates is defined. */
  final private case class Cond(value: Formula, wd: Formula)

  /** An integer expression: its value, and the condition that every operation it evaluates is defined. */
  final private case class Num(value: Term, wd: Formula)

  /** A local integer binding of a `let`. */
  final private case class Local(t: VarType, num: Num)

  /** The binders and the `let` bindings in scope. */
  final private case class Env(binders: List[(String, Sort)], conds: Map[String, Cond], nums: Map[String, Local])

  private val ok = Formula.Lit(true)

  private def prop(e: Tree, env: Env): Either[String, Prop] = e match
    case Trees.Block(stmts, _)                        => block(stmts, env)
    case Trees.ForallExpr(binders, suchThat, body, _) =>
      for
        bound <- Prover.all(binders.map(binder))
        inner = binding(env, bound)
        result <- prop(body, inner)
        guarded <- suchThat.fold(Right(result))(c => cond(c, inner).map(antecedent(_, result)))
        _ <- usedOpaque(bound, guarded)
      yield guarded
    case _ => cond(e, env).map(c => (env.binders, Formula.And(c.wd, c.value), c.wd))

  /** `env` with `bound` in scope: a binder hides a `let` of its name. */
  private def binding(env: Env, bound: List[(String, Sort)]): Env =
    val names = bound.map(_._1).toSet
    env.copy(binders = env.binders ++ bound, conds = env.conds -- names, nums = env.nums -- names)

  /** `forall (…) suchThat c -> body` as `c implies body` (Rule P5.4.b): the body, and its definedness goals, only under `c`. */
  private def antecedent(c: Cond, p: Prop): Prop =
    val (vars, full, ranges) = p
    (vars, Formula.And(c.wd, Formula.Implies(c.value, full)), Formula.And(c.wd, Formula.Implies(c.value, ranges)))

  /** A block of `let` statements around a final expression. A `let` is evaluated where it stands, so its definedness goals
    * are unconditional; a `let` inside an `if` branch is guarded by that branch.
    */
  private def block(stmts: List[Tree], env: Env): Either[String, Prop] =
    stmts match
      case Nil                                                        => Left("an empty block")
      case (Trees.LetExpr(Trees.BinderPat(name, _), init, _)) :: rest =>
        let(name, init, env).flatMap { case (env2, wd) =>
          block(rest, env2).map { case (vars, value, inner) => (vars, Formula.And(wd, value), Formula.And(wd, inner)) }
        }
      case last :: Nil => prop(last, env)
      case stmt :: _   => Left(outside(stmt))

  /** The local binding of `let name = init`, with the definedness goals of `init`. */
  private def let(name: String, init: Tree, env: Env): Either[String, (Env, Formula)] =
    if isBool(init, env) then
      cond(init, env).map(c => (env.copy(conds = env.conds.updated(name, c)), c.wd))
    else
      intType(init, env).flatMap {
        case Some(t) => num(init, t, env).map(n => (env.copy(nums = env.nums.updated(name, Local(t, n))), n.wd))
        case None    => Left(outside(init))
      }

  /** An opaque binder is in the fragment only where the body uses it: an unused `Self` leaves the prop open. */
  private def usedOpaque(bound: List[(String, Sort)], result: Prop): Either[String, Unit] =
    val (_, value, wd) = result
    val names = Obligation.names(value) ++ Obligation.names(wd)
    bound.collectFirst { case (n, Sort.Opaque(_)) if !names.contains(n) => n } match
      case Some(n) => Left(s"binder $n of a type outside the fragment")
      case None    => Right(())

  private def binder(p: Trees.FnParam): Either[String, (String, Sort)] = p match
    case Trees.FnParam(n, Trees.PrimitiveType(t, _), None, _) =>
      VarType.named(t).map(v => (n, v: Sort)).toRight(s"binder $n: $t")
    case Trees.FnParam(n, Trees.SelfType(_, _), None, _) => Right((n, Sort.Opaque("Self")))
    case Trees.FnParam(n, _, _, _)                       => Left(s"binder $n of a type outside the fragment")

  private def outside(e: Tree): String = e match
    case Trees.Ident(n, _) => s"`$n` is outside the fragment"
    case _                 => s"${e.getClass.getSimpleName} is outside the fragment"

  /** The comparison operators of Fixed and the prover's. */
  val comparison: Map[Trees.BinOperator, CmpOp] =
    import Trees.BinOperator as B
    Map(B.Eq -> CmpOp.Eq, B.Neq -> CmpOp.Neq, B.Lt -> CmpOp.Lt, B.Le -> CmpOp.Le, B.Gt -> CmpOp.Gt, B.Ge -> CmpOp.Ge)

  private def isBool(e: Tree, env: Env): Boolean = e match
    case _: Trees.BoolLit | _: Trees.Implies => true
    case Trees.Ident(n, _)                   => env.conds.contains(n) || sortOf(n, env).contains(VarType.Bool)
    case Trees.UnaryOp(op, _, _)             => op == Trees.UnaryOperator.Not
    case Trees.BinOp(op, _, _, _)            =>
      op == Trees.BinOperator.And || op == Trees.BinOperator.Or || comparison.contains(op)
    case Trees.IfExpr(_, a, b, _) => isBool(a, env) && isBool(b, env)
    case _                        => false

  /** The sort of the binder `n`, unless a `let` shadows it. */
  private def sortOf(n: String, env: Env): Option[Sort] =
    if env.nums.contains(n) || env.conds.contains(n) then None
    else env.binders.collectFirst { case (`n`, s) => s }

  private def isOpaque(e: Tree, env: Env): Boolean = e match
    case Trees.Ident(n, _) =>
      sortOf(n, env).exists {
        case Sort.Opaque(_) => true
        case _: VarType     => false
      }
    case _ => false

  /** An uninterpreted call: a plain application or a member call. */
  private object Call:
    def unapply(e: Tree): Option[Tree] = e match
      case _: Trees.Apply | _: Trees.MethodCall => Some(e)
      case _                                    => None

  /** Whether `e` mentions an uninterpreted call or an opaque binder, so it can only be compared as an integer term. */
  private def isUninterpreted(e: Tree, env: Env): Boolean = e match
    case Call(_)                  => true
    case _: Trees.Ident           => isOpaque(e, env)
    case Trees.BinOp(_, a, b, _)  => isUninterpreted(a, env) || isUninterpreted(b, env)
    case Trees.UnaryOp(_, a, _)   => isUninterpreted(a, env)
    case Trees.IfExpr(c, a, b, _) => isUninterpreted(c, env) || isUninterpreted(a, env) || isUninterpreted(b, env)
    case _                        => false

  /** The integer type of `e` where a binder fixes it, `None` for literals alone and uninterpreted terms. */
  private def intType(e: Tree, env: Env): Either[String, Option[VarType]] = e match
    case Trees.Ident(n, _) if env.nums.contains(n) => Right(Some(env.nums(n).t))
    case Trees.Ident(n, _)                         =>
      sortOf(n, env) match
        case Some(VarType.Bool)   => Left(outside(e))
        case Some(t: VarType)     => Right(Some(t))
        case Some(Sort.Opaque(_)) => Right(None)
        case None                 => Left(outside(e))
    case Trees.BinOp(_, a, b, _)  => pairType(a, b, env)
    case Trees.UnaryOp(_, a, _)   => intType(a, env)
    case Trees.IfExpr(_, a, b, _) => pairType(a, b, env)
    case _                        => Right(None)

  private def pairType(a: Tree, b: Tree, env: Env): Either[String, Option[VarType]] =
    unify(intType(a, env), intType(b, env))

  private def unify(
      a: Either[String, Option[VarType]],
      b: Either[String, Option[VarType]]
  ): Either[String, Option[VarType]] =
    for
      x <- a
      y <- b
      t <- (x, y) match
        case (Some(s), Some(t)) if s != t => Left(s"operands of types ${s.spelling} and ${t.spelling}")
        case _                            => Right(x.orElse(y))
    yield t

  private def cond(e: Tree, env: Env): Either[String, Cond] =
    import Trees.BinOperator as B
    def join(a: Tree, b: Tree)(value: (Formula, Formula) => Formula)(wd: (Cond, Cond) => Formula) =
      for x <- cond(a, env); y <- cond(b, env) yield Cond(value(x.value, y.value), wd(x, y))
    def eager(x: Cond, y: Cond) = Formula.And(x.wd, y.wd)
    def lazily(when: Formula => Formula)(x: Cond, y: Cond) = Formula.And(x.wd, Formula.Implies(when(x.value), y.wd))

    e match
      case Trees.BoolLit(b, _) => Right(Cond(Formula.Lit(b), ok))
      case Trees.Ident(n, _)   =>
        env.conds.get(n) match
          case Some(c) => Right(Cond(c.value, ok))
          case None    => Either.cond(sortOf(n, env).contains(VarType.Bool), Cond(Formula.BoolVar(n), ok), outside(e))
      case Trees.UnaryOp(Trees.UnaryOperator.Not, a, _) => cond(a, env).map(c => Cond(Formula.Not(c.value), c.wd))
      case Trees.BinOp(B.And, a, b, _)                  => join(a, b)(Formula.And(_, _))(lazily(identity))
      case Trees.BinOp(B.Or, a, b, _)                   => join(a, b)(Formula.Or(_, _))(lazily(Formula.Not(_)))
      case Trees.Implies(a, b, _)                       => join(a, b)(Formula.Implies(_, _))(lazily(identity))
      case Trees.BinOp(op @ (B.Eq | B.Neq), a, b, _) if isBool(a, env) || isBool(b, env) =>
        join(a, b)((p, q) => if op == B.Eq then Formula.Iff(p, q) else Formula.Not(Formula.Iff(p, q)))(eager)
      case Trees.BinOp(op, a, b, _) if comparison.contains(op) => compare(op, a, b, env)
      case Trees.IfExpr(c, a, b, _)                            =>
        branches(c, a, b, env)(cond(_, env)).map { case (cc, x, y) =>
          Cond(
            Formula.Or(Formula.And(cc.value, x.value), Formula.And(Formula.Not(cc.value), y.value)),
            guardedBranches(cc, x.wd, y.wd)
          )
        }
      case Call(app) =>
        uninterpreted(app, env).map(v => Cond(Formula.Cmp(CmpOp.Eq, v, Term.Const(1)), ok))
      case _ => Left(outside(e))

  /** A comparison: typed over the binders, or over uninterpreted integer terms where a binder fixes no type. */
  private def compare(op: Trees.BinOperator, a: Tree, b: Tree, env: Env): Either[String, Cond] =
    def cmp(x: Term, y: Term) = Cond(Formula.Cmp(comparison(op), x, y), ok)
    def rawPair = for x <- raw(a, env); y <- raw(b, env) yield cmp(x, y)
    def opaquePair =
      for x <- raw(a, env); y <- raw(b, env)
      yield Cond(Formula.Cmp(CmpOp.Eq, Term.App(s"Self.${comparison(op)}", List(x, y)), Term.Const(1)), ok)
    unify(intType(a, env), intType(b, env)).flatMap { t =>
      if isOpaque(a, env) || isOpaque(b, env) then opaquePair
      else
        t match
          case Some(typ) =>
            for x <- num(a, typ, env); y <- num(b, typ, env)
            yield Cond(Formula.Cmp(comparison(op), x.value, y.value), Formula.And(x.wd, y.wd))
          case None =>
            if isUninterpreted(a, env) || isUninterpreted(b, env) then rawPair
            else Left("a comparison of literals alone")
    }

  /** The condition and both branches of an `if`, typed by `branch`. */
  private def branches[A](
      c: Tree,
      a: Tree,
      b: Tree,
      env: Env
  )(branch: Tree => Either[String, A]): Either[String, (Cond, A, A)] =
    for
      cc <- cond(c, env)
      x <- branch(a)
      y <- branch(b)
    yield (cc, x, y)

  /** The definedness goals of an `if`: each branch's only when that branch is taken (Rule P6.2.a). */
  private def guardedBranches(c: Cond, thenWd: Formula, elseWd: Formula): Formula =
    Formula.And(c.wd, Formula.And(Formula.Implies(c.value, thenWd), Formula.Implies(Formula.Not(c.value), elseWd)))

  /** An integer literal, negated or not: its value. */
  object IntLiteral:
    def unapply(e: Tree): Option[BigInt] = e match
      case Trees.IntLit(v, _)                                            => Some(v)
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, Trees.IntLit(v, _), _) => Some(-v)
      case _                                                             => None

  /** A literal as a constant, or a name as what `named` makes of it; `None` for any other tree. */
  def leaf(e: Tree)(named: String => Either[String, Term]): Option[Either[String, Term]] = e match
    case IntLiteral(v)     => Some(Right(Term.Const(v)))
    case Trees.Ident(n, _) => Some(named(n))
    case _                 => None

  /** An uninterpreted integer term: a binder, a literal or a call. */
  private def raw(e: Tree, env: Env): Either[String, Term] =
    def named(n: String) = env.nums.get(n) match
      case Some(local) => Right(local.num.value)
      case None        =>
        if env.conds.contains(n) then Left(outside(e))
        else Either.cond(sortOf(n, env).isDefined, Term.Var(n), outside(e))
    leaf(e)(named).getOrElse(e match
      case Call(app) => uninterpreted(app, env)
      case _         => Left(outside(e)))

  /** `f(args)` or `x.method(args)` as an application of an uninterpreted function. */
  private def uninterpreted(e: Tree, env: Env): Either[String, Term] = e match
    case Trees.Apply(Trees.Ident(fn, _), args, _) =>
      for xs <- Prover.all(args.map(raw(_, env))) yield Term.App(fn, xs)
    case Trees.MethodCall(receiver, method, args, _) =>
      for
        target <- raw(receiver, env)
        operands <- Prover.all(args.getOrElse(Nil).map(raw(_, env)))
      yield Term.App(s".$method", target :: operands)
    case _ => Left(outside(e))

  private def num(e: Tree, t: VarType, env: Env): Either[String, Num] =
    import Trees.BinOperator as B
    def op(a: Tree, b: Tree)(f: (Term, Term) => Term)(defined: Term => Formula = _ => ok) =
      operands(a, b, t, env).map { case (x, y) =>
        val v = f(x.value, y.value)
        Num(Obligation.constant(v).fold(v)(Term.Const(_)), Formula.And(Formula.And(x.wd, y.wd), defined(y.value)))
      }
    e match
      case IntLiteral(v)                             => literal(v, t)
      case Trees.Ident(n, _) if env.nums.contains(n) =>
        val local = env.nums(n)
        Either.cond(local.t == t, local.num, s"`$n` has type ${local.t.spelling}, not ${t.spelling}")
      case Trees.Ident(n, _)           => Either.cond(sortOf(n, env).contains(t), Num(Term.Var(n), ok), outside(e))
      case Trees.BinOp(B.Add, a, b, _) => op(a, b)(Term.Add(_, _))()
      case Trees.BinOp(B.Sub, a, b, _) => op(a, b)(Term.Sub(_, _))()
      case Trees.BinOp(B.Mul, a, b, _) => op(a, b)(Term.Mul(_, _))()
      case Trees.BinOp(B.Div, a, b, _) => op(a, b)(Term.Div(_, _))(nonzero)
      case Trees.BinOp(B.Mod, a, b, _) => op(a, b)(Term.Mod(_, _))(nonzero)
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, _) if t.lo < 0 => op(Trees.IntLit(0, e.span), a)(Term.Sub(_, _))()
      case Trees.IfExpr(c, a, b, _)                                 =>
        cond(c, env).flatMap { cc =>
          for
            x <- num(a, t, env)
            y <- num(b, t, env)
          yield Num(Term.Ite(cc.value, x.value, y.value), guardedBranches(cc, x.wd, y.wd))
        }
      case Call(app) =>
        for v <- uninterpreted(app, env) yield Num(v, ok)
      case _ => Left(outside(e))

  /** Both operands of a binary operation at type `t`. */
  private def operands(a: Tree, b: Tree, t: VarType, env: Env): Either[String, (Num, Num)] =
    for
      x <- num(a, t, env)
      y <- num(b, t, env)
    yield (x, y)

  /** `/` and `%`, truncated toward zero, are defined where the divisor `y` is not zero. */
  private def nonzero(y: Term): Formula = Formula.Cmp(CmpOp.Neq, y, Term.Const(0))

  private def literal(v: BigInt, t: VarType): Either[String, Num] =
    Either.cond(t.contains(v), Num(Term.Const(v), ok), s"literal $v does not fit ${t.spelling}")
