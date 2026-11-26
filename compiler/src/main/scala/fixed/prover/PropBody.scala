package fixed.prover

import fixed.CompilationUnit
import fixed.ast.{Tree, Trees}
import fixed.core.SymKind
import fixed.core.Type.{ArrowType, PrimType}
import fixed.prover.Props.{IntLiteral, comparison, leaf}
import fixed.typer.Resolution

/** A prop body as a formula (`spec/properties.md` Rules P4.2, P6.2): the fragment of the static prover, split from
  * [[Props]].
  *
  * The fragment: a body that is a chain of `forall`s over binders of type `i8`…`i64`, `u8`…`u64`, `bool`, a `data` type
  * or an opaque type (`Self`, `Part`, a type parameter), each with an optional `suchThat` (read as an antecedent, Rule
  * P5.4.b), around an expression built from those binders, integer and `bool` literals, `+`, `-`, `*` (one side
  * constant), `/` and `%` (truncated toward zero), unary `-` on a signed type, `if`/`else`, `let` in a block,
  * comparisons, `&&`, `||`, `!`, `implies`, uninterpreted calls on binders (`hash(a)`, `s.size`; integer terms, in
  * arithmetic too, with the range a top-level `fn` or capability member declares, none otherwise: [[declaredRange]]), data constructors and fields, and a `match` ([[PropMatch]]). A binder's sort is the type
  * the typer recorded for it. An opaque or data binder is in the fragment only where the body uses it, and a comparison
  * with an opaque or data value is an uninterpreted predicate, since that type's `==` and `<` are its own *(author's
  * choice for data values)*. A prop body never runs (Rule P4.2): its integers are mathematical and no operation leaves a
  * range; a `/` or `%` is defined where its divisor is not zero, and the prop is false where it divides by zero (left
  * open, not refuted, where a call is in the obligation). `&&`, `||`, `implies` and `if` evaluate their right
  * operand or branch only when it decides (Rules P6.2, P6.2.a); a `let` is evaluated where it stands. The typer types
  * the body (`fixed.typer.PropTyper`); this object still checks the shapes it relies on: the operands of an operation or
  * comparison have one type, a literal fits it, and a comparison of literals alone is outside the fragment.
  */
private[prover] object PropBody:

  /** A prop body's binders, its value with its definedness goals, and its definedness goals alone. */
  final case class Prop(vars: List[(String, Sort)], value: Formula, ranges: Formula)

  /** A `bool` expression: its value, and the condition that every operation it evaluates is defined. */
  final private[prover] case class Cond(value: Formula, wd: Formula)

  /** An integer expression: its value, and the condition that every operation it evaluates is defined. */
  final private[prover] case class Num(value: Term, wd: Formula)

  /** A local integer binding of a `let`. */
  final private[prover] case class Local(t: VarType, num: Num)

  /** The binders, the `let` bindings and the `match` binders of a data or opaque value in scope, with the unit whose
    * types are read and what `Self` stands for.
    */
  final private[prover] case class Env(
      binders: List[(String, Sort)],
      conds: Map[String, Cond],
      nums: Map[String, Local],
      values: Map[String, (Sort, Term)],
      unit: CompilationUnit,
      ambient: Ambient
  ):
    /** `this` with `names` bound by `f`, hiding any other binding of those names. */
    def hiding(names: Set[String])(f: Env => Env): Env =
      f(copy(conds = conds -- names, nums = nums -- names, values = values -- names))

    /** The sort the typer recorded for `e`, with `Self` resolved. */
    def sortOfTree(e: Tree): Option[Sort] =
      unit.typeOf(e).map(ambient.resolve).flatMap(PropData.sortOf(unit, _).toOption)

  private[prover] val ok = Formula.Lit(true)

  /** `body` read in `unit`, with `Self` as `ambient` says; `Left` with the reason outside the fragment. */
  def lowered(unit: CompilationUnit, body: Tree, ambient: Ambient): Either[String, Prop] =
    prop(body, Env(Nil, Map.empty, Map.empty, Map.empty, unit, ambient))

  private def prop(e: Tree, env: Env): Either[String, Prop] = e match
    case Trees.Block(stmts, _)                        => block(stmts, env)
    case Trees.ForallExpr(binders, suchThat, body, _) =>
      for
        bound <- Prover.all(binders.map(binder(_, env)))
        inner = binding(env, bound)
        result <- prop(body, inner)
        guarded <- suchThat.fold(Right(result))(c => cond(c, inner).map(antecedent(_, result)))
        _ <- usedOpaque(bound, guarded)
      yield guarded
    case _ => cond(e, env).map(c => Prop(env.binders, Formula.And(c.wd, c.value), c.wd))

  /** `env` with `bound` in scope: a binder hides a `let` of its name. */
  private def binding(env: Env, bound: List[(String, Sort)]): Env =
    env.hiding(bound.map(_._1).toSet)(_.copy(binders = env.binders ++ bound))

  /** `forall (…) suchThat c -> body` as `c implies body` (Rule P5.4.b): the body, and its definedness goals, only under `c`. */
  private def antecedent(c: Cond, p: Prop): Prop =
    Prop(
      p.vars,
      Formula.And(c.wd, Formula.Implies(c.value, p.value)),
      Formula.And(c.wd, Formula.Implies(c.value, p.ranges))
    )

  /** A block of `let` statements around a final expression. A `let` is evaluated where it stands, so its definedness goals
    * are unconditional; a `let` inside an `if` branch is guarded by that branch.
    */
  private def block(stmts: List[Tree], env: Env): Either[String, Prop] =
    stmts match
      case Nil                                                        => Left("an empty block")
      case (Trees.LetExpr(Trees.BinderPat(name, _), init, _)) :: rest =>
        let(name, init, env).flatMap { case (env2, wd) =>
          block(rest, env2).map(p => Prop(p.vars, Formula.And(wd, p.value), Formula.And(wd, p.ranges)))
        }
      case last :: Nil => prop(last, env)
      case stmt :: _   => Left(outside(stmt))

  /** The local binding of `let name = init`, with the definedness goals of `init`. */
  private def let(name: String, init: Tree, env: Env): Either[String, (Env, Formula)] =
    if isBool(init, env) then
      cond(init, env).map(c => (env.hiding(Set(name))(e => e.copy(conds = e.conds.updated(name, c))), c.wd))
    else
      intType(init, env).flatMap {
        case Some(t) =>
          num(init, t, env).map(n =>
            (env.hiding(Set(name))(e => e.copy(nums = e.nums.updated(name, Local(t, n)))), n.wd)
          )
        case None => Left(outside(init))
      }

  /** An opaque binder is in the fragment only where the body uses it: an unused `Self` leaves the prop open. */
  private def usedOpaque(bound: List[(String, Sort)], result: Prop): Either[String, Unit] =
    val names = Obligation.names(result.value) ++ Obligation.names(result.ranges)
    bound.collectFirst { case (n, Sort.Opaque(_)) if !names.contains(n) => n } match
      case Some(n) => Left(s"binder $n of a type outside the fragment")
      case None    => Right(())

  /** A binder's sort, from the type the typer recorded for it, `Self` resolved. */
  private def binder(p: Trees.FnParam, env: Env): Either[String, (String, Sort)] =
    env.sortOfTree(
      p
    ).filter(_ => p.default.isEmpty).map(p.name -> _).toRight(s"binder ${p.name} of a type outside the fragment")

  private[prover] def outside(e: Tree): String = e match
    case Trees.Ident(n, _) => s"`$n` is outside the fragment"
    case _                 => s"${e.getClass.getSimpleName} is outside the fragment"

  private def isBool(e: Tree, env: Env): Boolean = e match
    case _: Trees.BoolLit | _: Trees.Implies => true
    case Trees.Ident(n, _)                   => env.conds.contains(n) || sortOf(n, env).contains(VarType.Bool)
    case Trees.UnaryOp(op, _, _)             => op == Trees.UnaryOperator.Not
    case Trees.BinOp(op, _, _, _)            =>
      op == Trees.BinOperator.And || op == Trees.BinOperator.Or || comparison.contains(op)
    case Trees.IfExpr(_, a, b, _) => isBool(a, env) && isBool(b, env)
    case m: Trees.MatchExpr       => env.sortOfTree(m).contains(VarType.Bool)
    case _                        => false

  /** The sort of the binder or `match` binder `n`, unless a `let` shadows it. */
  private def sortOf(n: String, env: Env): Option[Sort] =
    if env.nums.contains(n) || env.conds.contains(n) then None
    else env.values.get(n).map(_._1).orElse(env.binders.findLast(_._1 == n).map(_._2))

  /** The sort of `e` when it is a data or opaque value: compared only through an uninterpreted predicate. */
  private def abstractSort(e: Tree, env: Env): Option[Sort] =
    val sort = e match
      case Trees.Ident(n, _) => sortOf(n, env)
      case _                 => env.sortOfTree(e)
    sort.filter {
      case _: VarType => false
      case _          => true
    }

  /** An uninterpreted call: a plain application or a member call. */
  private object Call:
    def unapply(e: Tree): Option[Tree] = e match
      case _: Trees.Apply | _: Trees.MethodCall => Some(e)
      case _                                    => None

  /** The integer type of `e` where a binder, a `match` or a call fixes it, `None` for literals alone and other
    * uninterpreted terms. A `match`'s or a call's type is the one the typer recorded; a call's range is set apart
    * ([[declaredRange]], Rule P4.2).
    */
  private def intType(e: Tree, env: Env): Either[String, Option[VarType]] = e match
    case Trees.Ident(n, _) if env.nums.contains(n) => Right(Some(env.nums(n).t))
    case Trees.Ident(n, _)                         =>
      sortOf(n, env) match
        case Some(VarType.Bool) => Left(outside(e))
        case Some(t: VarType)   => Right(Some(t))
        case Some(_)            => Right(None)
        case None               => Left(outside(e))
    case Trees.BinOp(_, a, b, _)      => pairType(a, b, env)
    case Trees.UnaryOp(_, a, _)       => intType(a, env)
    case Trees.IfExpr(_, a, b, _)     => pairType(a, b, env)
    case _: Trees.MatchExpr | Call(_) => Right(env.sortOfTree(e).collect { case t: VarType if t != VarType.Bool => t })
    case _                            => Right(None)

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

  private[prover] def cond(e: Tree, env: Env): Either[String, Cond] =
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
      case m: Trees.MatchExpr                                  => PropMatch.cond(m, env)
      case Trees.Block(List(only), _)                          => cond(only, env)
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

  /** A comparison: typed where a binder, a `match` or a call fixes an integer type, else over uninterpreted terms where
    * one side is a call with no integer type (a `bool` result, or a type with no sort).
    */
  private def compare(op: Trees.BinOperator, a: Tree, b: Tree, env: Env): Either[String, Cond] =
    unify(intType(a, env), intType(b, env)).flatMap { t =>
      abstractSort(a, env).orElse(abstractSort(b, env)) match
        case Some(sort) => predicate(s"${sort.spelling}.${comparison(op)}", a, b, env)
        case None       =>
          t match
            case Some(typ) =>
              for x <- num(a, typ, env); y <- num(b, typ, env)
              yield Cond(Formula.Cmp(comparison(op), x.value, y.value), Formula.And(x.wd, y.wd))
            case None =>
              if Call.unapply(a).isDefined || Call.unapply(b).isDefined then
                rawPair(a, b, env)(Formula.Cmp(comparison(op), _, _))
              else Left("a comparison of literals alone")
    }

  /** `a` and `b` compared by the uninterpreted predicate `name`. */
  private def predicate(name: String, a: Tree, b: Tree, env: Env): Either[String, Cond] =
    rawPair(a, b, env)((x, y) => Formula.Cmp(CmpOp.Eq, Term.App(name, List(x, y)), Term.Const(1)))

  /** `a` and `b` as uninterpreted terms, related by `f`. */
  private def rawPair(a: Tree, b: Tree, env: Env)(f: (Term, Term) => Formula): Either[String, Cond] =
    for x <- raw(a, env); y <- raw(b, env) yield Cond(f(x, y), ok)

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
  private[prover] def guardedBranches(c: Cond, thenWd: Formula, elseWd: Formula): Formula =
    Formula.And(c.wd, Formula.And(Formula.Implies(c.value, thenWd), Formula.Implies(Formula.Not(c.value), elseWd)))

  /** An uninterpreted term: a binder, a `match` binder, a literal, a call, a data constructor or a field. */
  private[prover] def raw(e: Tree, env: Env): Either[String, Term] =
    def named(n: String) = (env.nums.get(n), env.values.get(n)) match
      case (Some(local), _) => Right(local.num.value)
      case (_, Some(v))     => Right(v._2)
      case _                =>
        if env.conds.contains(n) then Left(outside(e))
        else Either.cond(sortOf(n, env).isDefined, Term.Var(n), outside(e))
    leaf(e)(named).getOrElse(e match
      case call: Trees.StaticCall => PropMatch.construct(call, env)
      case Call(app)              => uninterpreted(app, env)
      case _                      => Left(outside(e)))

  /** A call: a field read of a data value as the ADT's selector, wherever it stands (a comparison, arithmetic, a
    * condition), and any other call as an uninterpreted application.
    */
  private def uninterpreted(e: Tree, env: Env): Either[String, Term] = e match
    case call: Trees.MethodCall => PropMatch.field(call, env).getOrElse(application(call, env))
    case _                      => application(e, env)

  /** `f(args)` or `x.method(args)` as an application of an uninterpreted function; a member is named after its
    * receiver's sort, so that the members of two types never share a function. A call whose result is a data value is
    * outside the fragment: an uninterpreted function has an integer result, not one of the data type's values.
    */
  private def application(e: Tree, env: Env): Either[String, Term] =
    env.sortOfTree(e) match
      case Some(Sort.Data(d)) => Left(s"a call that returns a value of $d is outside the fragment")
      case _                  =>
        e match
          case Trees.Apply(Trees.Ident(fn, _), args, _) =>
            for xs <- Prover.all(args.map(raw(_, env))) yield Term.App(fn, xs, declaredRange(e, env))
          case Trees.MethodCall(receiver, method, args, _) =>
            for
              target <- raw(receiver, env)
              sort <- receiverSort(receiver, env)
              operands <- Prover.all(args.getOrElse(Nil).map(raw(_, env)))
            yield Term.App(s"$sort.$method", target :: operands, declaredRange(e, env))
          case _ => Left(outside(e))

  /** The range of the integer type a call's callee declares it returns (owner's decision of 2026-11-26): a top-level
    * `fn`, or a capability's member; none for a type parameter, an opaque or data type, `bool`, or another callee.
    * A refined result type has its base type's range only. The declared type must be the type the typer gave the call,
    * so that a name the call does not reach (a parameter or a member that hides the top-level `fn`) lends no range.
    */
  private def declaredRange(e: Tree, env: Env): Option[VarType] =
    val callee = e match
      case Trees.Apply(Trees.Ident(fn, _), _, _) =>
        env.unit.symbols.scopeFor(prelude = false).get(fn).filter(env.unit.symbols(_).kind == SymKind.Fn)
      case m: Trees.MethodCall => env.unit.resolutionOf(m).collect { case Resolution.CapMember(_, member) => member }
      case _                   => None
    callee.map(env.unit.symbols(_).info).collect { case ArrowType(_, PrimType(name), _) => name }
      .flatMap(VarType.integer).filter(t => env.sortOfTree(e).contains(t))

  /** The spelling of a member call's receiver's sort, or of its type. */
  private def receiverSort(receiver: Tree, env: Env): Either[String, String] =
    val bound = receiver match
      case Trees.Ident(n, _) => sortOf(n, env)
      case _                 => None
    bound.orElse(env.sortOfTree(receiver)).map(_.spelling).toRight(outside(receiver))

  private[prover] def num(e: Tree, t: VarType, env: Env): Either[String, Num] =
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
      case m: Trees.MatchExpr         => PropMatch.num(m, t, env)
      case Trees.Block(List(only), _) => num(only, t, env)
      case Call(app)                  => uninterpreted(app, env).map(Num(_, ok))
      case _                          => Left(outside(e))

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
