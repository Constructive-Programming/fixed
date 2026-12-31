package fixed.props

import fixed.ast.{IntLiteral, Tree, Trees}
import fixed.core.Type.{ArrowType, PrimType}
import fixed.core.{SymKind, SymbolId, SymbolicTerm, Type, TypeF, render}
import fixed.prover.Formula.choice
import fixed.prover.{CmpOp, DataSort, Formula, IntSort, Obligation, Prover, Sort, Term, VarType}
import fixed.typer.Conditions.{comparison, leaf}
import fixed.typer.{Conditions, Program, Resolution}

/** A prop body as a formula (`spec/properties.md` Rules P4.2, P6.2): the fragment of the static prover, split from
  * [[Props]].
  *
  * The fragment: a body that is a chain of `forall`s over binders of type `i8`…`i64`, `u8`…`u64`, `bool`, a `data` type
  * or an opaque type (`Self`, `Part`, a type parameter; an integer without limits where its bound reaches `Integral`), each with an optional `suchThat` (read as an antecedent, Rule
  * P5.4.b), around an expression built from those binders, integer and `bool` literals, `+`, `-`, `*` (one side
  * constant), `/` and `%` (truncated toward zero), unary `-` on a signed type, `if`/`else`, `let` in a block,
  * comparisons, `&&`, `||`, `!`, `implies`, uninterpreted calls on binders (`hash(a)`, `s.size`; integer terms, in
  * arithmetic too, with the range a top-level `fn` or capability member declares, none otherwise: [[declaredRange]]), data constructors and fields, and a `match` ([[PropMatch]]). A binder's sort is the type
  * the typer recorded for it. An opaque or data binder is in the fragment only where the body uses it, and a comparison
  * with an opaque or data value is an uninterpreted predicate, since that type's `==` and `<` are its own *(author's
  * choice for data values)*. A prop body never runs (Rule P4.2), and the typer shows each of its operations in its type's
  * range and each divisor non-zero where it is evaluated (`E103` otherwise), so the operations read as integer
  * arithmetic here agree with the machine's. The typer types the body (`fixed.typer.PropTyper`); this object still checks the shapes it relies on: the operands of an operation or
  * comparison have one type, a literal fits it, and a comparison of literals alone is outside the fragment.
  */
private[props] object PropBody:

  /** A prop body's binders and its value. */
  final case class Prop(vars: List[(String, Sort)], value: Formula)

  /** A local integer binding of a `let`. */
  final private[props] case class Local(t: IntSort, num: Term)

  /** The binders, the `let` bindings and the `match` binders of a data or opaque value in scope, with the unit whose
    * types are read and what `Self` stands for. `reading`: the members whose bodies are being read ([[PropValues]]).
    * `prelude`: whether the names are those of the prelude's code. `chosen`: the functions that those that a
    * `forall` binds are taken to be. `found`: what the calls with functions stand for.
    */
  final private[props] case class Env(
      unit: Program,
      ambient: Ambient,
      binders: List[(String, Sort)] = Nil,
      conds: Map[String, Formula] = Map.empty,
      nums: Map[String, Local] = Map.empty,
      values: Map[String, (Sort, Term)] = Map.empty,
      functions: Map[String, Passed] = Map.empty,
      bodies: Boolean = false,
      reading: Set[(Type, SymbolId)] = Set.empty,
      prelude: Boolean = false,
      chosen: Map[String, Passed] = Map.empty,
      found: PropFunctions.Found = PropFunctions.Found()
  ):
    /** `this` with nothing in scope. */
    def bare: Env = Env(unit, ambient, prelude = prelude, found = found)

    /** `this` with the functions `fs` in scope. */
    def passing(fs: List[(String, Passed)]): Env =
      hiding(fs.map(_._1).toSet)(e => e.copy(functions = e.functions ++ fs))

    /** The type the typer recorded for `e`, with `Self` and the type parameters resolved. */
    def typed(e: Tree): Option[Type] = unit.typeOf(e).map(ambient.resolve)

    /** The value of `n`, that is no function, with its sort. */
    def held(n: String): Either[String, (Sort, Term)] =
      nums.get(
        n
      ).map(l => l.t -> l.num).orElse(conds.get(n).map(c => VarType.Bool -> PropValues.number(c))).orElse(values.get(n))
        .orElse(binders.findLast(_._1 == n).map((_, s) => s -> Term.Var(n))).toRight(s"`$n` is outside the fragment")

    /** `this` with `names` bound by `f`, hiding any other binding of those names. */
    def hiding(names: Set[String])(f: Env => Env): Env =
      f(copy(
        conds = conds -- names,
        nums = nums -- names,
        values = values -- names,
        functions = functions -- names
      ))

    /** Whether a name of this scope hides the top level's `n`. */
    def binds(n: String): Boolean =
      conds.contains(n) || nums.contains(n) || values.contains(n) || functions.contains(n) || binders.exists(_._1 == n)

    /** The sort the typer recorded for `e`, with `Self` resolved. */
    def sortOfTree(e: Tree): Option[Sort] =
      typed(e).flatMap(PropData.sortOf(unit, _).toOption)

  /** `body` read in `unit`, with `Self` as `ambient` says; `Left` with the reason outside the fragment. In the prop of
    * an equivalence (`bodies`), a qualified call names the body its qualifier labels ([[bodyName]]).
    */
  def lowered(
      unit: Program,
      body: Tree,
      ambient: Ambient,
      bodies: Boolean = false,
      free: List[(String, Sort)] = Nil,
      found: PropFunctions.Found = PropFunctions.Found(),
      chosen: Map[String, Passed] = Map.empty
  ): Either[String, Prop] =
    val nums = ofValues(unit, ambient.params)
    prop(body, Env(unit, ambient, free, nums = nums, bodies = bodies, chosen = chosen, found = found))

  /** The integers that the arguments `of` of a data type give the values of its `of` clause, by name. */
  private def ofValues(unit: Program, of: Map[SymbolId, Type]): Map[String, Local] =
    for
      case (p, Type.ValueArg(SymbolicTerm.LitInt(k))) <- of
      case Type.PrimType(n) <- List(unit.symbols(p).info.substituted(of))
      t <- VarType.named(n)
    yield unit.symbols(p).name -> Local(t, Term.Const(k))

  /** The function of the body that `C.m(…)` names in the prop of an equivalence (`spec/type_system.md` Rule 6.2.h):
    * apart from the member's own function, since a type may give one member two bodies (Rule 6.2.c), and the prop
    * compares them.
    */
  private def bodyName(call: Trees.StaticCall): String = s"${call.qualifier}.${call.method}#body"

  /** The definitions of the bodies the two sides of the equivalence `body` (`forall (r: T, …) -> C.m(r, …) ==
    * D.n(r, …)`) name, as premises: `forall (self: T, …) -> C.m#body(self, …) == <the body>`, where `bodyOf` finds the
    * body of a side's call and the body is in the fragment; with the shapes of their data types. A body is what a call
    * of it evaluates to, its row being empty (Rule 6.2.h), so the premise is true. A call inside the body is the
    * member it calls, never a body: at run time it reaches the body the compiler picks.
    */
  def definitions(unit: Program, body: Tree, ambient: Ambient)(
      bodyOf: Trees.StaticCall => Option[Trees.InstanceMethod]
  ): List[(Formula, List[DataSort])] =
    body match
      case Trees.ForallExpr(binders, None, Trees.BinOp(_, l: Trees.StaticCall, r: Trees.StaticCall, _), _) =>
        val env = binders.foldLeft(Env(unit, ambient, bodies = true)) { (e, b) =>
          binder(b, e).fold(_ => e, bound => binding(e, List(bound)))
        }
        List(l, r).flatMap(call => bodyOf(call).flatMap(f => definition(call, f, env).toOption))
      case _ => Nil

  /** `forall (self: T, p…) -> call(self, p…) == f's body`: the call's function at the method's parameters. */
  private def definition(call: Trees.StaticCall, f: Trees.InstanceMethod, env: Env)
      : Either[String, (Formula, List[DataSort])] =
    val names = "self" :: f.params.map(_.name)
    for
      code <- f.body.toRight("no body")
      sorts = env.binders.map(_._2)
      _ <- Either.cond(sorts.size == names.size, (), "a binder outside the fragment")
      inner = env.hiding(names.toSet)(_.copy(binders = names.zip(sorts), bodies = false))
      applied <- raw(call, env)
      lhs <- applied match
        case Term.App(fn, _, range) => Right(Term.App(fn, names.map(Term.Var(_)), range))
        case other                  => Left(s"$other is not a call")
      value <- (lhs, env.sortOfTree(call)) match
        case (Term.App(_, _, Some(t: VarType)), _) => num(code, t, inner).map(Formula.Cmp(CmpOp.Eq, lhs, _))
        case (_, Some(VarType.Bool)) => cond(code, inner).map(Formula.Iff(Formula.Cmp(CmpOp.Eq, lhs, Term.Const(1)), _))
        case _                       => Left("a result outside the fragment")
      shapes <- PropData.shapes(env.unit, code, env.ambient)
    yield (Formula.All(names.zip(sorts), value), shapes.values.toList)

  /** `a == b` on values of an opaque or data sort: the sort's uninterpreted predicate `==` on `args`. */
  def equal(sort: Sort, args: List[Term]): Formula = holds(operator(sort, CmpOp.Eq), args)

  /** The uninterpreted predicate of the comparison `op` on values of `sort` (`T.Eq`, `T.Lt`, `T.Le`). */
  def operator(sort: Sort, op: CmpOp): String = s"${sort.spelling}.$op"

  /** The predicate that `compare` on `sort` gives the variant `v` (`Less` or `Equal`; `Greater` is neither). */
  def ordering(sort: Sort, v: String): String = s"${sort.spelling}.compare.$v"

  /** `args` related by the predicate `name`. */
  private def holds(name: String, args: List[Term]): Formula =
    Formula.Cmp(CmpOp.Eq, Term.App(name, args), Term.Const(1))

  /** That a call which returns a `bool`, and is one of `cs`, gives true. */
  private def holds(cs: PropValues.Cases): Formula =
    PropValues.chosen(cs.map((c, t) => c -> Formula.Cmp(CmpOp.Eq, t, Term.Const(1))))(choice)

  /** The definition of `eq`, `lt` or `le` (`op` is `==`, `<` or `<=`) of a type of sort `sort` (`spec/properties.md`
    * Rule P7.2, `spec/stdlib.md` §4.8): `forall (self: T, other: T) -> (self op other) == <the body>`, the body of its
    * written member `f`; where `f` is its `compare`, `<` is its being `Less` and `<=` its being `Less` or `Equal`
    * ([[compareDefinition]]). That body is what the operator runs, and its row is empty, so it is true.
    */
  def bodyDefinition(unit: Program, b: MemberBody, sort: Sort, op: CmpOp): Either[String, Formula] =
    if b.member != "compare" then operatorDefinition(unit, b, sort, operator(sort, op))(cond)
    else
      val is = (v: String) => holds(ordering(sort, v), selfAndOther)
      val value = if op == CmpOp.Lt then is("Less") else Formula.Or(is("Less"), is("Equal"))
      compareDefinition(unit, b, sort, "Less").map(_ => related(sort, holds(operator(sort, op), selfAndOther), value))

  private val selfAndOther = List(Term.Var("self"), Term.Var("other"))

  /** `forall (self: T, other: T) -> is == value`. */
  private def related(sort: Sort, is: Formula, value: Formula): Formula =
    Formula.All(List("self" -> sort, "other" -> sort), Formula.Iff(is, value))

  /** The derived `le` of a type of sort `sort` that writes `lt` and no `le` (`spec/stdlib.md` §4.8): `forall (self: T,
    * other: T) -> (self <= other) == (self == other || self < other)`, what the code runs.
    */
  def derivedLe(sort: Sort): Formula =
    val is = (op: CmpOp) => holds(operator(sort, op), selfAndOther)
    related(sort, is(CmpOp.Le), Formula.Or(is(CmpOp.Eq), is(CmpOp.Lt)))

  /** The definition of `compare`'s giving the variant `v` (`Less` or `Equal`) on a type of sort `sort` by its written
    * `compare` `f`: `forall (self: T, other: T) -> T.compare.v(self, other) == <the body gives v>`.
    */
  def compareDefinition(unit: Program, b: MemberBody, sort: Sort, v: String): Either[String, Formula] =
    operatorDefinition(unit, b, sort, ordering(sort, v))((code, env) => ordered(code, v, env))

  /** `forall (self: T, other: T) -> name(self, other) == value`, where `value` reads `f`'s body with both of sort
    * `sort`, and `Self` as `b`'s ambient says (a capability's default body, typed with `Self` its bound).
    */
  private def operatorDefinition(unit: Program, b: MemberBody, sort: Sort, name: String)(
      value: (Tree, Env) => Either[String, Formula]
  ): Either[String, Formula] =
    val f = b.f
    val names = "self" :: f.params.map(_.name)
    val env = Env(unit, b.ambient, names.map(_ -> sort))
    for
      code <- f.body.toRight("no body")
      _ <- Either.cond(names.size == 2, (), s"an ${f.name} of other parameters")
      v <- value(code, env)
    yield Formula.All(names.map(_ -> sort), Formula.Iff(holds(name, names.map(Term.Var(_))), v))

  /** That `e`, an `Order` of the prelude, is the variant `v`. */
  private def ordered(e: Tree, v: String, env: Env): Either[String, Formula] =
    PropValues.cases(e, env).map(PropMatch.isVariant("Order", _, v))

  /** `x.fold(() -> a, () -> b, () -> c)` by the prelude's `Ordering.fold`: `x`, an `Order`, and the cases' bodies. */
  final private[props] class Folded(env: Env):
    def unapply(e: Tree): Option[(Tree, List[Tree])] = e match
      case m @ Trees.MethodCall(x, "fold", Some(cases @ List(_, _, _)), _) if ownedBy(m, "Ordering", env) =>
        val bodies = cases.collect { case l: Trees.LambdaExpr if l.params.isEmpty => l.body }
        Option.when(bodies.sizeIs == 3 && (compared(x, env).isDefined || isOrder(x, env)))(x -> bodies)
      case _ => None

  /** Whether the call `m` resolves to a member of the prelude's capability `cap`. */
  private def ownedBy(m: Trees.MethodCall, cap: String, env: Env): Boolean =
    val owner = env.unit.symbols.prelude.get(cap)
    env.unit.resolutionOf(m).exists {
      case Resolution.CapMember(_, member) => owner.contains(env.unit.symbols(env.unit.identity(member)).owner)
      case _                               => false
    }

  /** `a.compare(b)` of two integers: the relation each variant of `Order` stands for. */
  private def intOrdering(a: Tree, b: Tree, env: Env): Either[String, String => Formula] =
    intType(a, env).flatMap {
      case Some(t) => for x <- num(a, t, env); y <- num(b, t, env) yield (v: String) => Formula.Cmp(sign(v), x, y)
      case None    => Left(outside(a))
    }

  /** `a.compare(b)` by the prelude's `Ord.compare`. */
  private def compared(e: Tree, env: Env): Option[(Tree, Tree)] = e match
    case m @ Trees.MethodCall(a, "compare", Some(List(b)), _) if preludeCompare(m, env) => Some(a -> b)
    case _                                                                              => None

  /** When `a.compare(b)` is `Less` and `Equal`: of integers by their order, of any other sort by the uninterpreted
    * predicates [[ordering]] (`spec/stdlib.md` §4.8, the law `consistent`). None where `e` is no such call.
    */
  private[props] def comparing(e: Tree, env: Env): Option[Either[String, String => Formula]] =
    compared(e, env).map((a, b) =>
      abstractSort(a, env) match
        case Some(sort) =>
          for x <- raw(a, env); y <- raw(b, env) yield (v: String) => holds(ordering(sort, v), List(x, y))
        case None => intOrdering(a, b, env)
    )

  /** `x` folded into `cases` (`Less`, `Equal`, `Greater`), each read by `read`. */
  private[props] def folded[A](x: Tree, cases: List[Tree], env: Env, join: (Formula, A, A) => A)(
      read: Tree => Either[String, A]
  ): Either[String, A] =
    for
      is <- comparing(x, env).getOrElse(PropValues.cases(x, env).map(cs => PropMatch.isVariant("Order", cs, _)))
      bodies <- Prover.all(cases.map(read))
    yield join(is("Less"), bodies(0), join(is("Equal"), bodies(1), bodies(2)))

  /** The relation of two integers that the prelude's `compare` gives each variant of `Order` for. */
  private val sign = Map("Less" -> CmpOp.Lt, "Equal" -> CmpOp.Eq, "Greater" -> CmpOp.Gt)

  /** Whether the typer recorded `e` as a float (`spec/stdlib.md` Rule S4.9.f). */
  private def isFloat(e: Tree, env: Env): Boolean =
    env.typed(e).exists(fixed.typer.Unifier.isFloat)

  /** Whether `e` is a value of the prelude's `Order`. */
  private def isOrder(e: Tree, env: Env): Boolean = env.typed(e).exists {
    case Type.TypeRef(id, _) => env.unit.symbols.prelude.get("Order").contains(id)
    case _                   => false
  }

  /** Whether `m` calls the prelude's `Ord.compare`. */
  private def preludeCompare(m: Trees.MethodCall, env: Env): Boolean = ownedBy(m, "Ord", env)

  private def prop(e: Tree, env: Env): Either[String, Prop] = e match
    case Trees.Block(stmts, _)                        => scoped(stmts, env).flatMap(prop(_, _))
    case Trees.ForallExpr(binders, suchThat, body, _) =>
      for
        (functions, values) = binders.partition(b => env.typed(b).exists(PropCalls.arrow))
        bound <- Prover.all(values.map(binder(_, env)))
        unknown <- Prover.all(functions.map(unknown(_, env)))
        inner = binding(env, bound).passing(unknown)
        result <- prop(body, inner)
        guarded <- suchThat.fold(Right(result))(c => cond(c, inner).map(antecedent(_, result)))
        _ <- usedOpaque(bound, guarded)
      yield guarded
    case _ => cond(e, env).map(Prop(env.binders, _))

  /** `env` with `bound` in scope: a binder hides a `let` of its name. */
  private def binding(env: Env, bound: List[(String, Sort)]): Env =
    env.hiding(bound.map(_._1).toSet)(_.copy(binders = env.binders ++ bound))

  /** `forall (…) suchThat c -> body` as `c implies body` (Rule P5.4.b). */
  private def antecedent(c: Formula, p: Prop): Prop = Prop(p.vars, Formula.Implies(c, p.value))

  /** The argument of a prelude sink `name` (`inspect` or `trace`) applied to one argument, unless
    * the program shadowed the prelude name. The static prover reads `inspect(e)` as `e` and
    * `trace(…)` as `()` (OQ-DG3, Rule DG3.3). */
  private def sinkArg(e: Tree, env: Env, name: String): Option[Tree] =
    e match
      case Trees.Apply(Trees.Ident(n, _), List(arg), _) if n == name =>
        env.unit.symbols.scope.get(n).flatMap { id =>
          Option.when(
            env.unit.symbols.prelude.get(n).contains(id) &&
              env.unit.symbols(id).owner == SymbolId.Prelude
          )(arg)
        }
      case _ => None

  private def inspectArg(e: Tree, env: Env): Option[Tree] = sinkArg(e, env, "inspect")
  private def traceCall(e: Tree, env: Env): Boolean = sinkArg(e, env, "trace").isDefined

  /** The final expression of a block of `let` statements, and its scope. */
  @annotation.tailrec
  def scoped(stmts: List[Tree], env: Env): Either[String, (Tree, Env)] =
    stmts match
      case Nil                                                        => Left("an empty block")
      case (Trees.LetExpr(Trees.BinderPat(name, _), init, _)) :: rest =>
        let(name, init, env) match
          case Right(inner) => scoped(rest, inner)
          case Left(why)    => Left(why)
      case last :: Nil                                                             => Right(last -> env)
      case stmt :: rest if traceCall(stmt, env) || inspectArg(stmt, env).isDefined => scoped(rest, env)
      case stmt :: _                                                               => Left(outside(stmt))

  /** The local binding of `let name = init`. */
  private def let(name: String, init: Tree, env: Env): Either[String, Env] =
    if env.typed(init).exists(PropCalls.arrow) then
      PropCalls.function(init, env).toRight(outside(init)).map(f => env.passing(List(name -> f)))
    else if isBool(init, env) then
      cond(init, env).map(c => env.hiding(Set(name))(e => e.copy(conds = e.conds.updated(name, c))))
    else
      intType(init, env).flatMap {
        case Some(t) =>
          num(init, t, env).map(n => env.hiding(Set(name))(e => e.copy(nums = e.nums.updated(name, Local(t, n)))))
        case None =>
          for
            t <- env.unit.typeOf(init).map(env.ambient.resolve).toRight(outside(init))
            v <- raw(init, env)
            inner <- PropMatch.bind(name, t, v, env)
          yield inner
      }

  /** An opaque binder is in the fragment only where the body uses it: an unused `Self` leaves the prop open. */
  private def usedOpaque(bound: List[(String, Sort)], result: Prop): Either[String, Unit] =
    val names = Obligation.names(result.value)
    bound.collectFirst { case (n, Sort.Opaque(_)) if !names.contains(n) => n } match
      case Some(n) => Left(s"binder $n of a type outside the fragment")
      case None    => Right(())

  /** A binder's sort, from the type the typer recorded for it, `Self` resolved. */
  private def binder(p: Trees.FnParam, env: Env): Either[String, (String, Sort)] =
    env.sortOfTree(
      p
    ).filter(_ => p.default.isEmpty).map(p.name -> _).toRight(s"binder ${p.name} of a type outside the fragment")

  /** The function that a binder of a function type stands for: the chosen one, or any one, whose name no program has. */
  private def unknown(p: Trees.FnParam, env: Env): Either[String, (String, Passed)] =
    env.chosen.get(p.name).map(f => Right(p.name -> f)).getOrElse(
      env.typed(p).toRight(outside(p)).flatMap(PropFunctions.spelled(env.unit, _))
        .map(t => p.name -> Passed.Unknown(s"${p.name}: $t"))
    )

  private[props] def outside(e: Tree): String = e match
    case Trees.Ident(n, _) => s"`$n` is outside the fragment"
    case _                 => s"${e.getClass.getSimpleName} is outside the fragment"

  private def isBool(e: Tree, env: Env): Boolean =
    inspectArg(e, env).fold(isBoolBare(e, env))(isBool(_, env))

  private def isBoolBare(e: Tree, env: Env): Boolean = Trees.bare(e) match
    case _: Trees.BoolLit | _: Trees.Implies => true
    case Trees.Ident(n, _)                   => env.conds.contains(n) || sortOf(n, env).contains(VarType.Bool)
    case Trees.UnaryOp(op, _, _)             => op == Trees.UnaryOperator.Not
    case Trees.BinOp(op, _, _, _)            =>
      op == Trees.BinOperator.And || op == Trees.BinOperator.Or || comparison.contains(op)
    case Trees.IfExpr(_, a, b, _) => isBool(a, env) && isBool(b, env)
    case m: Trees.MatchExpr       => env.sortOfTree(m).contains(VarType.Bool)
    case Call(c)                  => env.sortOfTree(c).contains(VarType.Bool)
    case _                        => false

  /** The sort of the binder or `match` binder `n`, unless a `let` shadows it. */
  private def sortOf(n: String, env: Env): Option[Sort] =
    if env.nums.contains(n) || env.conds.contains(n) then None
    else env.values.get(n).map(_._1).orElse(env.binders.findLast(_._1 == n).map(_._2))

  /** The sort of `e` when it is a data or opaque value: compared only through an uninterpreted predicate. */
  private def abstractSort(e: Tree, env: Env): Option[Sort] =
    inspectArg(e, env).fold(abstractSortBare(e, env))(abstractSort(_, env))

  private def abstractSortBare(e: Tree, env: Env): Option[Sort] =
    val sort = Trees.bare(e) match
      case Trees.Ident(n, _) => sortOf(n, env)
      case _                 => env.sortOfTree(e)
    sort.filter {
      case _: IntSort => false
      case _          => true
    }

  /** The function a plain call names, through an ascription: `f` in `f(x)` and in `(f is A -> B)(x)`. */
  private object Callee:
    def unapply(f: Tree): Option[String] = Trees.bare(f) match
      case Trees.Ident(fn, _) => Some(fn)
      case _                  => None

  /** A call: a plain, member or static call ([[uninterpreted]]). */
  private object Call:
    def unapply(e: Tree): Option[Tree] = e match
      case _: Trees.Apply | _: Trees.MethodCall | _: Trees.StaticCall => Some(e)
      case _                                                          => None

  /** The integer type of `e` where a binder, a `match` or a call fixes it, `None` for literals alone and other
    * uninterpreted terms. A `match`'s or a call's type is the one the typer recorded; a call's range is set apart
    * ([[declaredRange]], Rule P4.2).
    */
  private def intType(e: Tree, env: Env): Either[String, Option[IntSort]] =
    inspectArg(e, env).fold(intTypeBare(e, env))(intType(_, env))

  private def intTypeBare(e: Tree, env: Env): Either[String, Option[IntSort]] = Trees.bare(e) match
    case Trees.Ident(n, _) if env.nums.contains(n) => Right(Some(env.nums(n).t))
    case Trees.Ident(n, _)                         =>
      sortOf(n, env) match
        case Some(VarType.Bool) => Left(outside(e))
        case Some(t: IntSort)   => Right(Some(t))
        case Some(_)            => Right(None)
        case None               => Left(outside(e))
    case Trees.BinOp(_, a, b, _)      => pairType(a, b, env)
    case Trees.UnaryOp(_, a, _)       => intType(a, env)
    case Trees.IfExpr(_, a, b, _)     => pairType(a, b, env)
    case _: Trees.MatchExpr | Call(_) => Right(env.sortOfTree(e).collect { case t: IntSort if t != VarType.Bool => t })
    case _                            => Right(None)

  private def pairType(a: Tree, b: Tree, env: Env): Either[String, Option[IntSort]] =
    unify(intType(a, env), intType(b, env))

  private def unify(
      a: Either[String, Option[IntSort]],
      b: Either[String, Option[IntSort]]
  ): Either[String, Option[IntSort]] =
    for
      x <- a
      y <- b
      t <- (x, y) match
        case (Some(s), Some(t)) if s != t => Left(s"operands of types ${s.spelling} and ${t.spelling}")
        case _                            => Right(x.orElse(y))
    yield t

  private[props] def cond(e: Tree, env: Env): Either[String, Formula] =
    inspectArg(e, env).fold(condBare(e, env))(cond(_, env))

  private def condBare(e: Tree, env: Env): Either[String, Formula] =
    import Trees.BinOperator as B
    def join(a: Tree, b: Tree)(value: (Formula, Formula) => Formula) =
      for x <- cond(a, env); y <- cond(b, env) yield value(x, y)

    val fold = Folded(env)
    Trees.bare(e) match
      case Trees.BoolLit(b, _) => Right(Formula.Lit(b))
      case Trees.Ident(n, _)   =>
        env.conds.get(n) match
          case Some(c) => Right(c)
          case None    => Either.cond(sortOf(n, env).contains(VarType.Bool), Formula.BoolVar(n), outside(e))
      case Trees.UnaryOp(Trees.UnaryOperator.Not, a, _) => cond(a, env).map(Formula.Not(_))
      case Conditions.Connective(a, b, f)               => join(a, b)(f)
      case Trees.BinOp(op @ (B.Eq | B.Neq), a, b, _) if isBool(a, env) || isBool(b, env) =>
        join(a, b)((p, q) => if op == B.Eq then Formula.Iff(p, q) else Formula.Not(Formula.Iff(p, q)))
      case Trees.BinOp(op, a, b, _) if comparison.contains(op) && List(a, b).exists(isFloat(_, env)) =>
        Left("a comparison of floats: the compiler's or the program's members, which the prover does not model")
      case Trees.BinOp(op, a, b, _) if comparison.contains(op) => compare(op, a, b, env)
      case Call(app) if PropCalls.takesFunction(app, env)      =>
        PropCalls.term(app, env).map(_.map(holds(_))).getOrElse(PropCalls.inlined(app, env)(cond)(choice))
      case m: Trees.MatchExpr => PropMatch.cond(m, env)()
      case fold(x, cases)     => folded(x, cases, env, choice)(cond(_, env))
      case Trees.Block(ss, _) => scoped(ss, env).flatMap(cond(_, _))
      case i: Trees.IfExpr    =>
        ifElse(i, env)(cond(_, env))(choice)
      case Call(app) => uninterpreted(app, env).map(v => Formula.Cmp(CmpOp.Eq, v, Term.Const(1)))
      case _         => Left(outside(e))

  /** A comparison: typed where a binder, a `match` or a call fixes an integer type, else over uninterpreted terms where
    * one side is a call with no integer type (a `bool` result, or a type with no sort).
    */
  private def compare(op: Trees.BinOperator, a: Tree, b: Tree, env: Env): Either[String, Formula] =
    unify(intType(a, env), intType(b, env)).flatMap { t =>
      abstractSort(a, env).orElse(abstractSort(b, env)) match
        case Some(sort) =>
          val (o, x, y) = canonical(comparison(op), a, b)
          val by = (l: Term, r: Term) =>
            env.unit.typeOf(a).filter(_ => o == CmpOp.Eq).fold(holds(operator(sort, o), List(l, r)))(t =>
              PropMatch.equal(env.unit, env.ambient.resolve(t), sort, l, r)
            )
          PropValues.related(x, y, env)(by).map(f =>
            if comparison(op) == CmpOp.Neq then Formula.Not(f) else f
          )
        case None =>
          t match
            case Some(typ) =>
              for x <- num(a, typ, env); y <- num(b, typ, env) yield Formula.Cmp(comparison(op), x, y)
            case None =>
              if Call.unapply(a).isDefined || Call.unapply(b).isDefined then
                PropValues.related(a, b, env)(Formula.Cmp(comparison(op), _, _))
              else Left("a comparison of literals alone")
    }

  /** `a op b` of an opaque or data sort as the language defines it (`spec/stdlib.md` §4.7, §4.8), by `==`, `<` and `<=`:
    * `!=` is not `==` (the caller negates), `>` and `>=` are `<` and `<=` with the operands swapped, so that a law of
    * `<=` speaks of `>=` too.
    */
  private def canonical(op: CmpOp, a: Tree, b: Tree): (CmpOp, Tree, Tree) = op match
    case CmpOp.Neq => (CmpOp.Eq, a, b)
    case CmpOp.Gt  => (CmpOp.Lt, b, a)
    case CmpOp.Ge  => (CmpOp.Le, b, a)
    case _         => (op, a, b)

  /** An `if`: its condition and both branches, typed by `branch`, joined by `f`. */
  private def ifElse[A](i: Trees.IfExpr, env: Env)(branch: Tree => Either[String, A])(f: (Formula, A, A) => A)
      : Either[String, A] =
    for
      c <- cond(i.cond, env)
      x <- branch(i.thenBranch)
      y <- branch(i.elseBranch)
    yield f(c, x, y)

  /** An uninterpreted term: a binder, a `match` binder, a literal, a call, a data constructor or a field. A value whose
    * bound reaches `Integral` is none: two that are equal as integers need not give a call one result (Rule P4.2.a).
    */
  private[props] def raw(e: Tree, env: Env): Either[String, Term] =
    env.sortOfTree(e) match
      case Some(_: Sort.Unbounded) =>
        Left("a value of a bound that reaches Integral in a call: its `==` is not identity")
      case _ => inspectArg(e, env).fold(rawBare(e, env))(raw(_, env))

  private def rawBare(e: Tree, env: Env): Either[String, Term] =
    def named(n: String) = (env.nums.get(n), env.values.get(n)) match
      case (Some(local), _) => Right(local.num)
      case (_, Some(v))     => Right(v._2)
      case _                =>
        if env.conds.contains(n) then Left(outside(e))
        else Either.cond(sortOf(n, env).isDefined, Term.Var(n), outside(e))
    val b = Trees.bare(e)
    leaf(b)(named).getOrElse(b match
      case Call(app) => uninterpreted(app, env)
      case _         => Left(outside(e)))

  /** A call: a field read of a data value as the ADT's selector, wherever it stands (a comparison, arithmetic, a
    * condition), and any other call as an uninterpreted application.
    */
  private def uninterpreted(e: Tree, env: Env): Either[String, Term] = e match
    case call: Trees.StaticCall if env.bodies =>
      env.unit.qualified(call).fold(Left(outside(call)))(application(_, env, Some(bodyName(call))))
    case call: Trees.StaticCall => env.unit.qualified(call).fold(PropValues.one(call, env))(uninterpreted(_, env))
    case call: Trees.MethodCall =>
      val written = env.unit.typing.flatMap(_.types.expanded(call))
      written.map(raw(_, env)).orElse(PropMatch.field(call, env)).getOrElse(application(call, env))
    case _ => application(e, env)

  /** The call `e`, which takes or calls a function, as a term: a call that stays one, or its body by `read`. */
  private def taking(e: Tree, env: Env)(read: (Tree, Env) => Either[String, Term]): Either[String, Term] =
    PropCalls.term(e, env).map(_.map(PropValues.chosen(_)(either))).getOrElse(PropCalls.inlined(e, env)(read)(either))

  /** `f(args)` or `x.method(args)` as an application of an uninterpreted function; a member is named after its
    * receiver's sort, so that the members of two types never share a function. A call whose result is a data value is
    * read by its body ([[PropValues]]): an uninterpreted function has an integer result, not one of the data type's values.
    */
  private def application(e: Tree, env: Env, named: Option[String] = None): Either[String, Term] =
    env.sortOfTree(e) match
      case Some(_: Sort.Data)                   => PropValues.one(e, env)
      case _ if PropCalls.takesFunction(e, env) =>
        taking(e, env)(raw)
      case _ =>
        val args = e match
          case Trees.Apply(_, as, _)         => as
          case Trees.MethodCall(r, _, as, _) => r :: as.getOrElse(Nil)
          case _                             => Nil
        for xs <- PropValues.together(args.map(operand(_, env))); (fn, range) <- function(e, env, named)
        yield PropValues.chosen(xs.map((c, ts) => c -> Term.App(fn, ts, range)))(either)

  /** An argument: an operation or an `if` of an integer type or of `bool` by its value, a data value by its cases,
    * anything else as [[raw]] reads it.
    */
  private def operand(e: Tree, env: Env): Either[String, PropValues.Cases] = (Trees.bare(e), env.sortOfTree(e)) match
    case (_: (Trees.BinOp | Trees.UnaryOp | Trees.IfExpr), Some(t: VarType)) =>
      (if t == VarType.Bool then cond(e, env).map(PropValues.number) else num(e, t, env))
        .map(PropValues.single)
    case _ => PropValues.read(e, env)

  /** The uninterpreted function of the call `e`, and the range of its result. */
  def function(e: Tree, env: Env, named: Option[String] = None): Either[String, (String, Option[VarType])] = (e match
    case Trees.Apply(Callee(fn), args, _) if !env.prelude => Right(fn + atTypes(e, args, env))
    case c: Trees.StaticCall => env.unit.qualified(c).toRight(outside(c)).flatMap(function(_, env)).map(_._1)
    case Trees.MethodCall(receiver, method, args, _) =>
      receiverSort(receiver, env).map(sort =>
        s"$sort.${named.getOrElse(memberName(e, method, env))}${atTypes(e, args.getOrElse(Nil), env)}"
      )
    case _ => Left(outside(e))
  ).map(_ -> declaredRange(e, env))

  /** The function a member call applies: the member the typer resolved, by its identity, as `Cap.member`, so that
    * two members of one name are two functions and a member reached through a restatement is one; where the receiver
    * reaches the capability at two instantiations, with the one the call uses (`spec/type_system.md` Rules 6.2.a,
    * 6.2.d). The written name for any other member.
    */
  private def memberName(e: Tree, written: String, env: Env): String =
    val unit = env.unit
    unit.resolutionOf(e).collect { case Resolution.CapMember(_, member) =>
      val id = unit.symbols(unit.identity(member))
      val at = unit.typing.flatMap(t => t.types.instanceOf(e).map(_.map(a => unit.symbols.render(t.unifier.zonk(a)))))
      s"${unit.symbols(id.owner).name}.${id.name}" + at.fold("")(_.mkString("[", ", ", "]"))
    }.getOrElse(written)

  /** The range of the integer type a call's callee declares it returns (owner's decision of 2026-11-26): a top-level
    * `fn`, or a capability's member, `Self` and a parameter of the capability read as the type it is called at; none for a type parameter of the callee, an opaque or data type, `bool`, or another callee.
    * A refined result type has its base type's range only. The declared type must be the type the typer gave the call,
    * so that a name the call does not reach (a parameter or a member that hides the top-level `fn`) lends no range.
    */
  private def declaredRange(e: Tree, env: Env): Option[VarType] =
    val found = env.sortOfTree(e).collect { case t: VarType if t != VarType.Bool => t }
    def ofCapability(p: SymbolId) = env.unit.resolutionOf(e).exists {
      case Resolution.CapMember(_, m) => env.unit.symbols.typeParamsOf(env.unit.symbols(m).owner).contains(p)
      case _                          => false
    }
    declared(e, env).flatMap {
      case ArrowType(_, PrimType(name), _)   => VarType.integer(name).filter(found.contains)
      case ArrowType(_, _: Type.SelfType, _) => found

      /** `Sized of (A, u64)`: the result `Size` of `size` is the type that the call gives it. */
      case ArrowType(_, Type.TypeRef(p, Nil), _) if ofCapability(p) => found
      case _                                                        => None
    }

  /** The declared type of a call's callee: a top-level `fn` of the program, or a capability's member. */
  private def declared(e: Tree, env: Env): Option[Type] =
    val callee = e match
      case Trees.Apply(Callee(fn), _, _) =>
        env.unit.symbols.scopeFor(prelude = false).get(fn).filter(env.unit.symbols(_).kind == SymKind.Fn)
      case m: Trees.MethodCall => env.unit.resolutionOf(m).collect { case Resolution.CapMember(_, member) => member }
      case _                   => None
    callee.map(env.unit.symbols(_).info)

  /** The types of the arguments and of the result of the call `e` where its callee does not fix them: one generic
    * function is another function at other types, `w(a)` at `a: u8` and `w(b)` at `b: u16`.
    */
  private def atTypes(e: Tree, args: List[Tree], env: Env): String =
    def fixed(t: Type): Boolean = !t.unresolved && !t.any {
      case TypeF.TypeRefF(id, _) if env.unit.symbols(id).kind == SymKind.TypeParam => true
    }
    def at(t: Tree) = env.sortOfTree(t).map(_.spelling)
      .orElse(env.unit.typeOf(t).map(u => env.unit.symbols.render(env.ambient.resolve(u)))).getOrElse("_")
    if declared(e, env).forall(fixed) then "" else (args :+ e).map(at).mkString("[", ", ", "]")

  /** The spelling of a member call's receiver's sort, or of its type. */
  private def receiverSort(receiver: Tree, env: Env): Either[String, String] =
    val bound = receiver match
      case Trees.Ident(n, _) => sortOf(n, env)
      case _                 => None
    bound.orElse(env.sortOfTree(receiver)).map(_.spelling).toRight(outside(receiver))

  private[props] def num(e: Tree, t: IntSort, env: Env): Either[String, Term] =
    inspectArg(e, env).fold(numBare(e, t, env))(num(_, t, env))

  private val either: (Formula, Term, Term) => Term = Term.Ite(_, _, _)

  private def numBare(e: Tree, t: IntSort, env: Env): Either[String, Term] =
    import Trees.BinOperator as B
    def op(a: Tree, b: Tree)(f: (Term, Term) => Term) =
      for
        x <- num(a, t, env); y <- num(b, t, env)
        _ <- Either.cond(lawful(e, t, env), (), "arithmetic of a law, read at a type with limits")
      yield
        val v = f(x, y)
        Obligation.constant(v).fold(v)(Term.Const(_))
    val fold = Folded(env)
    Trees.bare(e) match
      case IntLiteral(v)                             => literal(v, t)
      case fold(x, cases)                            => folded(x, cases, env, either)(num(_, t, env))
      case Trees.Ident(n, _) if env.nums.contains(n) =>
        val local = env.nums(n)
        Either.cond(local.t == t, local.num, s"`$n` has type ${local.t.spelling}, not ${t.spelling}")
      case Trees.Ident(n, _)           => Either.cond(sortOf(n, env).contains(t), Term.Var(n), outside(e))
      case Trees.BinOp(B.Add, a, b, _) => op(a, b)(Term.Add(_, _))
      case Trees.BinOp(B.Sub, a, b, _) => op(a, b)(Term.Sub(_, _))
      case Trees.BinOp(B.Mul, a, b, _) => op(a, b)(Term.Mul(_, _))
      case Trees.BinOp(B.Div, a, b, _) => op(a, b)(Term.Div(_, _))
      case Trees.BinOp(B.Mod, a, b, _) => op(a, b)(Term.Mod(_, _))
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, _) if signed(t) => op(Trees.IntLit(0, e.span), a)(Term.Sub(_, _))
      case Call(c) if PropCalls.takesFunction(c, env)                =>
        taking(c, env)(num(_, t, _))
      case Call(app)          => called(app, env)
      case i: Trees.IfExpr    => ifElse(i, env)(num(_, t, env))(either)
      case m: Trees.MatchExpr => PropMatch.num(m, t, env)
      case Trees.Block(ss, _) => scoped(ss, env).flatMap(num(_, t, _))
      case _                  => Left(outside(e))

  /** The call `e` as an integer: an integer converted to another type (`spec/stdlib.md` Rule S4.9.l) keeps its value. */
  private def called(e: Tree, env: Env): Either[String, Term] = e match
    case m: Trees.MethodCall if ownedBy(m, "ToInteger", env) =>
      intType(m.receiver, env).flatMap {
        case Some(from: VarType) => num(m.receiver, from, env)
        case _                   => uninterpreted(m, env)
      }
    case _ => uninterpreted(e, env)

  /** Whether the operation `e`, read at `t`, was typed at a type with `t`'s limits: one typed at a bound that reaches
    * `Integral` may have no value there (Rule P4.2.a).
    */
  private def lawful(e: Tree, t: IntSort, env: Env): Boolean = t match
    case _: Sort.Unbounded => true
    case _ => !env.unit.typeOf(e).exists(ty => env.unit.typing.exists(fixed.typer.Members.isIntegral(_, ty)))

  private def signed(t: IntSort): Boolean = t match
    case v: VarType => v.lo < 0
    case _          => false

  private def literal(v: BigInt, t: IntSort): Either[String, Term] =
    Either.cond(
      t.contains(v),
      Term.Const(v),
      t match
        case _: Sort.Unbounded => s"literal $v of ${t.spelling}: the laws of Integral speak of 0 and 1 only"
        case _                 => s"literal $v does not fit ${t.spelling}"
    )
