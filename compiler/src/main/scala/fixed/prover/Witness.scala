package fixed.prover

/** The confirmation of a counterexample that holds data values (`spec/properties.md` Rule P7.2.a): a search over a few
  * values of each variable, each case evaluated as the program would run it. A constructor, a field read and a variant
  * test are read on the value; a call of a function is read only through its definition among the hypotheses
  * ([[definitions]]: `forall (x…) -> f(x…) == body`, true by construction: the body of a member with an empty row); any
  * other call has no value, so the case confirms nothing. A case whose hypotheses that are not premises hold and whose
  * goal is false is a counterexample of the program, whatever the premises say: they speak of what it computes.
  *
  * The values tried are fixed by the obligation alone (its ranges, its shapes and its constants), in a fixed order, one
  * step each, so the result is the same on every run (Rule P7.1.a). The search proves nothing: it finds a
  * counterexample or none.
  */
private[prover] object Witness:

  /** A value: an integer (a `bool` as 0 or 1), or a data value built by a variant from its fields' values. */
  enum Value:
    case Num(v: BigInt, flag: Boolean = false)
    case Data(variant: String, fields: List[Value])

    /** The value as Fixed writes it: `Rev(1)`, `Nil`. */
    def shown: String = this match
      case Num(v, flag)          => if flag then (v == 1).toString else v.toString
      case Data(variant, Nil)    => variant
      case Data(variant, fields) => fields.map(_.shown).mkString(s"$variant(", ", ", ")")

    /** The value with its integers not marked as `bool`: one value whatever it is shown as. */
    def plain: Value = this match
      case Num(v, _)             => Num(v)
      case Data(variant, fields) => Data(variant, fields.map(_.plain))

  /** The most cases tried. */
  private val maxCases = 4096

  /** The most nested calls of definitions in one evaluation: a deeper one has no value. */
  private val fuel = 64

  /** A definition: its binders and its body, a term or a condition. */
  final private case class Definition(binders: List[String], body: Either[Term, Formula])

  /** The search on `ob` within `budget` steps: `Refuted` with the integer values and the data values shown, at the
    * first case that confirms; else `Open` with a step per case tried. `None` where the cases would exceed
    * the budget or [[maxCases]], or where the obligation binds an opaque value.
    */
  def search(ob: Obligation, budget: Long): Option[Result] =
    val defs = definitions(ob.hypotheses, ob.defined)
    val conditions = ob.hypotheses.filter {
      case _: Formula.All => false
      case _              => true
    }
    domains(ob).flatMap { doms =>
      val total = doms.foldLeft(BigInt(1))(_ * _._2.size)
      Option.when(total <= budget.min(maxCases)) {
        cases(doms).zipWithIndex.collectFirst {
          case (env, i) if counter(ob, conditions, Eval(defs, ob), env) =>
            val nums = env.collect { case (n, Value.Num(v, _)) => n -> v }
            val data = env.collect { case (n, d: Value.Data) => n -> d.shown }
            Result.Refuted(nums, i + 1, data)
        }.getOrElse(Result.Open("no counterexample among the values tried", total.toLong))
      }
    }

  /** Whether `env` is a counterexample: every condition true and the goal false. */
  private def counter(ob: Obligation, conditions: List[Formula], eval: Eval, env: Map[String, Value]): Boolean =
    conditions.forall(eval.formula(_, env, fuel).contains(true)) && eval.formula(ob.goal, env, fuel).contains(false)

  /** The definitions among `hypotheses` of the functions `defined`, by function and arity; one defined twice has
    * none.
    */
  private def definitions(hypotheses: List[Formula], defined: Set[String]): Map[(String, Int), Definition] =
    hypotheses.flatMap(definition).filter(d => defined(d._1._1)).groupBy(_._1).collect {
      case (k, List((_, d))) => k -> d
    }

  /** The function `f` defines, where it has the shape of a definition. */
  def defined(f: Formula): Option[String] = definition(f).map(_._1._1)

  /** `forall (x…) -> f(x…) == body`, or `(f(x…) == 1) == condition`, as `f`'s definition. */
  private def definition(f: Formula): Option[((String, Int), Definition)] = f match
    case Formula.All(binders, body) =>
      val names = binders.map(_._1)
      def own(args: List[Term]) = args == names.map(Term.Var(_)) && names.distinct == names
      body match
        case Formula.Iff(Formula.Cmp(CmpOp.Eq, Term.App(g, args, _), Term.Const(one)), rhs) if one == 1 && own(args) =>
          Some((g, args.size) -> Definition(names, Right(rhs)))
        case Formula.Cmp(CmpOp.Eq, Term.App(g, args, _), rhs) if own(args) =>
          Some((g, args.size) -> Definition(names, Left(rhs)))
        case _ => None
    case _ => None

  /** The values tried for each variable, in its order; `None` for an opaque one. */
  private def domains(ob: Obligation): Option[List[(String, List[Value])]] =
    val cap = math.pow(maxCases.toDouble, 1.0 / ob.vars.size.max(1)).toInt.max(2)
    val pool = Pool(ob.data, (ob.goal :: ob.hypotheses).flatMap(constantsOf).distinct, cap)
    Prover.all(ob.vars.map((n, s) => pool.values(s, 2).map(n -> _).toRight(n))).toOption

  /** The values tried, from the shapes `data` and the obligation's `constants`, at most `cap` of a data type, so that
    * the cases of all the variables stay within [[maxCases]].
    */
  final private case class Pool(data: List[DataSort], constants: List[BigInt], cap: Int):

    /** A few values of `sort`: the ends of an integer range and the constants beside them, each variant of a data type
      * with its fields' values, `depth` levels deep.
      */
    def values(sort: Sort, depth: Int): Option[List[Value]] = sort match
      case t: VarType =>
        val near = constants.flatMap(k => List(k - 1, k, k + 1))
        val ends = List(t.lo, t.lo + 1, t.lo + 2, t.hi)
        Some((ends ++ near).filter(t.contains).distinct.sorted.map(Value.Num(_, t == VarType.Bool)))
      case Sort.Data(name) =>
        data.find(_.name == name).map { shape =>
          shape.variants.to(LazyList).flatMap { v =>
            if v.fields.nonEmpty && depth == 0 then LazyList.empty
            else combinations(v.fields.map((_, s) => values(s, depth - 1).getOrElse(Nil))).map(Value.Data(v.name, _))
          }.take(cap).toList
        }
      case _: Sort.Opaque => None

  /** Every combination of one value from each list, the first varying slowest, built as it is read. */
  private def combinations(lists: List[List[Value]]): LazyList[List[Value]] =
    lists.foldRight(LazyList(List.empty[Value]))((xs, acc) => xs.to(LazyList).flatMap(x => acc.map(x :: _)))

  /** Every assignment of the domains' values, the first variable varying slowest. */
  private def cases(doms: List[(String, List[Value])]): Iterator[Map[String, Value]] =
    doms.foldLeft(Iterator(Map.empty[String, Value])) { case (acc, (n, vs)) =>
      acc.flatMap(m => vs.map(m.updated(n, _)))
    }

  /** The integer constants `f` names. */
  private def constantsOf(f: Formula): List[BigInt] = Prover.formulaTerms(f).collect { case Term.Const(v) => v }

  /** The evaluation of terms and formulas over values, with the definitions `defs` and the shapes `data`. */
  final private case class Eval(defs: Map[(String, Int), Definition], ob: Obligation):

    def term(t: Term, env: Map[String, Value], fuel: Int): Option[Value] = t match
      case Term.Var(n)            => env.get(n)
      case Term.Const(v)          => Some(Value.Num(v))
      case Term.Ite(c, a, b)      => formula(c, env, fuel).flatMap(v => term(if v then a else b, env, fuel))
      case Term.Ctor(_, v, args)  => terms(args, env, fuel).map(Value.Data(v, _))
      case Term.Field(d, v, f, a) => term(a, env, fuel).flatMap(field(d, v, f, _))
      case Term.App(fn, args, _)  => applied(fn, args, env, fuel)
      case other                  =>
        for
          (l, r) <- Obligation.operands(other)
          case Value.Num(x, _) <- term(l, env, fuel)
          case Value.Num(y, _) <- term(r, env, fuel)
          v <- arithmetic(other, x, y)
        yield Value.Num(v)

    private def terms(args: List[Term], env: Map[String, Value], fuel: Int): Option[List[Value]] =
      Prover.all(args.map(a => term(a, env, fuel).toRight(""))).toOption

    /** The field `f` of `value`, when `value` was built by the variant `v` of `d`. */
    private def field(d: String, v: String, f: String, value: Value): Option[Value] = value match
      case Value.Data(`v`, fields) =>
        ob.variant(d, v).flatMap(s => fields.lift(s.fields.indexWhere(_._1 == f)))
      case _ => None

    /** A call, through its definition. */
    private def applied(fn: String, args: List[Term], env: Map[String, Value], fuel: Int): Option[Value] =
      for
        d <- defs.get((fn, args.size)) if fuel > 0
        vs <- terms(args, env, fuel)
        inner = d.binders.zip(vs).toMap
        v <- d.body.fold(term(_, inner, fuel - 1), formula(_, inner, fuel - 1).map(b => Value.Num(if b then 1 else 0)))
      yield v

    private def arithmetic(t: Term, x: BigInt, y: BigInt): Option[BigInt] = t match
      case _: Term.Add           => Some(x + y)
      case _: Term.Sub           => Some(x - y)
      case _: Term.Mul           => Some(x * y)
      case _: Term.Div if y != 0 => Some(x / y)
      case _: Term.Mod if y != 0 => Some(x % y)
      case _                     => None

    def formula(f: Formula, env: Map[String, Value], fuel: Int): Option[Boolean] = f match
      case Formula.Cmp(op, l, r) => term(l, env, fuel).zip(term(r, env, fuel)).flatMap(compared(op, _, _))
      case Formula.BoolVar(n)    => env.get(n).collect { case Value.Num(v, _) => v == 1 }
      case Formula.Lit(b)        => Some(b)
      case Formula.Not(g)        => formula(g, env, fuel).map(!_)
      case Formula.And(l, r)     => formula(l, env, fuel).flatMap(a => if a then formula(r, env, fuel) else Some(false))
      case Formula.Or(l, r)      => formula(l, env, fuel).flatMap(a => if a then Some(true) else formula(r, env, fuel))
      case Formula.Implies(l, r) => formula(Formula.Or(Formula.Not(l), r), env, fuel)
      case Formula.Iff(l, r)     => formula(l, env, fuel).zip(formula(r, env, fuel)).map(_ == _)
      case Formula.Test(_, v, a) => term(a, env, fuel).collect { case Value.Data(w, _) => w == v }
      case _: Formula.All        => None

    /** `a op b`: integers by their order, data values by identity (`==` and `!=` only). */
    private def compared(op: CmpOp, a: Value, b: Value): Option[Boolean] = (a, b) match
      case (Value.Num(x, _), Value.Num(y, _)) => Some(op.holds(x.compare(y)))
      case _ if op == CmpOp.Eq                => Some(a.plain == b.plain)
      case _ if op == CmpOp.Neq               => Some(a.plain != b.plain)
      case _                                  => None
