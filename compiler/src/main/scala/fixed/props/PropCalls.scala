package fixed.props

import fixed.ast.*
import fixed.core.{SymKind, SymbolId, Type}
import fixed.props.PropBody.{Env, outside}
import fixed.prover.{CmpOp, Formula, Laws, Prover, Sort, Term, VarType}
import fixed.typer.{Imports, MemberTables, Members, Merges, Program, Ranges, Resolution, TyperPhase}

/** The bodies that the calls in a prop run (`spec/properties.md` Rule P4.2.b): of a function of the file, and of the one
  * member that a satisfaction in the file or in the prelude writes, or that the compiler derives. A call that takes a
  * function, or gives a data value, is read in place ([[inlined]]), but where its body reaches itself ([[term]]); any
  * other stays a call, and its body is a definition the prover may use ([[definitions]]).
  */
private[props] object PropCalls:

  /** What the call of `args` runs: `body` in `env` with `params` bound. `total`: it has a value for all arguments of
    * its parameters' types: it performs nothing and refines no parameter.
    */
  final private case class Code(
      name: String,
      key: Option[(Type, SymbolId)],
      params: List[(String, Type)],
      args: List[Tree],
      body: Tree,
      env: Env,
      total: Boolean
  ):
    /** The parameters that are functions, and the others, with their arguments. */
    lazy val (functions, values) = params.zip(args).partition(p => arrow(p._1._2))

  /** ponytail: the most definitions of one prop; a function that calls itself at a larger type each time has no end. */
  private val most = 32

  def arrow(t: Type): Boolean = t match
    case _: Type.ArrowType => true
    case _                 => false

  /** Whether the call `e` takes a function or calls one that was passed, so that its body is read. */
  def takesFunction(e: Tree, env: Env): Boolean =
    unknown(e, env).nonEmpty || local(e, env).nonEmpty || code(e, env).exists(_.functions.nonEmpty)

  /** The name of the function that a `forall` binds and that the call `e` calls, with the arguments. */
  private def unknown(e: Tree, env: Env): Option[(String, List[Tree])] = e match
    case Trees.Apply(f, args, _) => function(f, env).collect { case Passed.Unknown(name) => name -> args }
    case _                       => None

  /** The call `e` as a term, for each value that its arguments may be: a call of a function that a `forall` binds, and
    * one of a body that reaches itself and takes a function or returns a data value. None for another call.
    */
  def term(e: Tree, env: Env): Option[Either[String, PropValues.Cases]] =
    lazy val data = env.sortOfTree(e).exists(PropValues.data)
    unknown(e, env).map((name, args) => called(e, name, args, Nil, env))
      .orElse(code(e, env).filter(c =>
        c.total && (c.functions.nonEmpty || data) && c.key.exists(k => reached(c)(k))
      ).map(c =>
        if c.functions.isEmpty then PropBody.function(e, env).flatMap((name, _) => called(e, name, c.args, Nil, env))
        else specialised(e, c, env)
      ))

  /** The call `e` of the function `name` with `args` and the values `more`. */
  private def called(e: Tree, name: String, args: List[Tree], more: List[Term], env: Env)
      : Either[String, PropValues.Cases] =
    for
      sort <- env.sortOfTree(e).toRight(outside(e))
      xs <- PropValues.arguments(args, env)
    yield xs.map((g, ts) => g -> Term.App(name, ts ++ more, range(sort)))

  /** The sort of a call's result that the prover reads. */
  private def range(sort: Sort): Option[Sort] = Some(sort).filter {
    case VarType.Bool             => false
    case _: (VarType | Sort.Data) => true
    case _                        => false
  }

  /** The call `e` of the body `c`, which takes functions and reaches itself, as one of a function that takes none: its
    * name holds what the passed functions compute, and it gets what they read of their scope ([[PropFunctions]]).
    */
  private def specialised(e: Tree, c: Code, env: Env): Either[String, PropValues.Cases] =
    for
      _ <-
        Either.cond(c.functions.forall((_, a) => env.typed(a).exists(PropFunctions.pure(env.unit, _))), (), outside(e))
      passed <- passedTo(c, e, env)
      closed <- PropFunctions.closed(passed)
      shapes <- Prover.all(closed.map(f => PropFunctions.shape(f.function)))
      result <- env.sortOfTree(e).toRight(outside(e))
      sorts <- Prover.all(c.values.map((p, _) => PropData.sortOf(env.unit, p._2)))
      holds = closed.flatMap(_.holds)
      name = s"${c.name}(${sorts.map(_.spelling).mkString(", ")}) -> ${result.spelling} of ${shapes.mkString("; ")}"
      found <- called(e, name, c.values.map(_._2), holds.map(_._3), env)
    yield
      c.functions.map(_._1._2).zip(closed).zip(shapes).foreach { case ((t, f), shape) =>
        PropFunctions.spelled(env.unit, t).foreach(env.found.pass(_, shape, f.function))
      }
      val inner = c.env.copy(reading = Set.empty).passing(c.functions.map(_._1._1).zip(closed.map(_.function)))
      val trees = (c.body -> c.env.bare) :: closed.flatMap(f => PropFunctions.trees(f.function))
      env.found.add(
        name,
        trees,
        () =>
          defined(name, c.values.map(_._1._1).zip(sorts), holds.map((n, s, _) => n -> s), result, c.body, inner, trees)
      )
      found

  /** The definition `forall (x…, y…) -> name(x…, y…) == body` of a function with a result of the sort `result`, whose
    * `body` names the first of its parameters by `named`; `trees`: everything that it reads, for the shapes of the data.
    */
  private def defined(
      name: String,
      named: List[(String, Sort)],
      more: List[(String, Sort)],
      result: Sort,
      body: Tree,
      env: Env,
      trees: List[(Tree, Env)]
  ): Option[Premises.Premise] =
    val own = named.zipWithIndex.map { case ((_, s), i) => s"x$i" -> s }
    val inner = named.zip(own).foldLeft(env) { case (e, ((n, s), (x, _))) => PropMatch.hold(n, s, Term.Var(x), e) }
    val binders = own ++ more
    val call = Term.App(name, binders.map(b => Term.Var(b._1)), range(result))
    val found =
      for
        value <- if result == VarType.Bool then holds(call, body, inner)
        else PropValues.term(body, inner).map(Formula.Cmp(CmpOp.Eq, call, _))
        done <- defining(env.unit, name, trees.map((t, at) => t -> at.ambient), binders, value)
      yield done
    found.toOption

  /** The bodies that the calls in the body `c` run, and those in these. */
  private def reached(c: Code): Set[(Type, SymbolId)] =
    @annotation.tailrec
    def from(todo: List[Code], seen: Set[(Type, SymbolId)]): Set[(Type, SymbolId)] = todo match
      case d :: rest =>
        val env = d.env.bare
        val runs = Trees.subtrees(d.body).flatMap(code(_, env)).filterNot(_.key.exists(seen)).distinctBy(_.key)
        from(rest ++ runs, seen ++ runs.flatMap(_.key))
      case Nil => seen
    from(List(c), Set.empty)

  /** The value of the call `e` that `read` gives its body, the cases of its arguments joined by `join`; `other` where
    * no one body is known. A body that reaches itself is outside the fragment here.
    */
  def inlined[A](e: Tree, env: Env, other: => Either[String, A] = Left("a call of an unknown function"))(
      read: (Tree, Env) => Either[String, A]
  )(join: (Formula, A, A) => A): Either[String, A] =
    local(e, env).orElse(code(e, env)).fold(other) { c =>
      for
        _ <- Either.cond(!c.key.exists(env.reading), (), s"`${c.name}` calls itself")
        passed <- passedTo(c, e, env)
        xs <- PropValues.arguments(c.values.map(_._2), env)
        inner = c.env.passing(c.functions.map(_._1._1).zip(passed))
        read <- Prover.all(xs.map { (g, ts) =>
          c.values.map(_._1).zip(ts).foldLeft[Either[String, Env]](Right(inner)) { case (acc, ((n, t), x)) =>
            acc.flatMap(PropMatch.bind(n, t, x, _))
          }.flatMap(read(c.body, _)).map(g -> _)
        })
      yield PropValues.chosen(read)(join)
    }

  /** The functions that the call `e` gives the body `c`. */
  private def passedTo(c: Code, e: Tree, env: Env): Either[String, List[Passed]] =
    Either.cond(c.params.sizeCompare(c.args) == 0, (), outside(e))
      .flatMap(_ => Prover.all(c.functions.map((_, a) => function(a, env).toRight(outside(a)))))

  /** The function that `e` is or names, with its scope: a lambda, a function of the file, or the result of a call. */
  def function(e: Tree, env: Env): Option[Passed] = Trees.bare(e) match
    case l: Trees.LambdaExpr                                   => Some(Passed.Written(l, env))
    case Trees.Ident(n, _) if env.functions.contains(n)        => env.functions.get(n)
    case other: (Trees.Ident | Trees.Apply | Trees.MethodCall) => env.typed(e).collect {
        case Type.ArrowType(from, to, _) if !env.prelude || !ident(other) =>
          Passed.Written(PropFunctions.expanded(other, from, to, env), env)
      }
    case _ => None

  private def ident(e: Tree): Boolean = e match
    case _: Trees.Ident => true
    case _              => false

  /** The call `e` of a function that was passed. */
  private def local(e: Tree, env: Env): Option[Code] =
    applying(e, env, local) {
      case (n: (Trees.Ident | Trees.LambdaExpr), args) if !ident(n) || env.functions.contains(named(n)) =>
        function(n, env).collect { case Passed.Written(l, scope) =>
          val types = l.params.map(p => scope.typed(p).map(p.name -> _))
          Option.when(types.forall(_.nonEmpty))(
            Code(named(n), None, types.flatten, args, l.body, scope, total = false)
          )
        }.flatten
    }

  /** The body that the application `e` runs: `first` of the function and its arguments, or what the call that gives the
    * function runs, by `body`.
    */
  private def applying(e: Tree, env: Env, body: (Tree, Env) => Option[Code])(
      first: PartialFunction[(Tree, List[Tree]), Option[Code]]
  ): Option[Code] = e match
    case Trees.Apply(f, args, _) =>
      first.applyOrElse(Trees.bare(f) -> args, (g, _) => body(g, env).flatMap(returned(e, _, args, env)))
    case _ => None

  private def named(e: Tree): String = e match
    case Trees.Ident(n, _) => n
    case _                 => "a lambda"

  /** The call `e`, which gives `args` to the function that the body `c` returns, as a call of `c` with these too. */
  private def returned(e: Tree, c: Code, args: List[Tree], env: Env): Option[Code] =
    for
      types <- typesOf(args, env)
      result <- env.typed(e)
    yield
      val ps = types.map(env.found.fresh() -> _)
      val passing = ps.map((n, t) => PropFunctions.typed(env.unit, Trees.Ident(n, e.span), t))
      c.copy(
        params = c.params ++ ps,
        args = c.args ++ args,
        body = PropFunctions.applied(env.unit, c.body, passing, result)
      )

  private def code(e: Tree, env: Env): Option[Code] = e match
    case a: Trees.Apply => applying(a, env, code) { case (n: Trees.Ident, args) => ofFunction(n, args, env) }
    case c: Trees.StaticCall if env.unit.qualified(c).nonEmpty => env.unit.qualified(c).flatMap(ofMember(_, env))
    case m: Trees.MethodCall                                   => ofMember(m, env).orElse(ofDerived(m, env))
    case m: Trees.MemberCall                                   => ofMember(m, env)
    case _                                                     => None

  /** The body of the derived member that `m` calls. */
  private def ofDerived(m: Trees.MethodCall, env: Env): Option[Code] =
    val args = m.args.getOrElse(Nil)
    for
      on <- env.typed(m.receiver)
      types <- typesOf(args, env)
      result <- env.typed(m)
      d <- PropFunctions.derived(m, on, types, result, env)
      id <- env.unit.resolutionOf(m).collect {
        case Resolution.DerivedFold(data, _) => data
        case Resolution.CapMember(_, member) => env.unit.identity(member)
      }
      if bodies(env, on, id).isEmpty
    yield Code(
      d.name,
      Some(on -> id),
      d.params,
      m.receiver :: args,
      d.body,
      Env(env.unit, Ambient(None, None), found = env.found),
      total = true
    )

  /** The function of the file that `f` names, at the types of `args`. */
  private def ofFunction(f: Tree, args: List[Tree], env: Env): Option[Code] =
    val symbols = env.unit.symbols
    for
      s <- env.unit.typing
      case Trees.Ident(name, _) <- Some(Trees.bare(f)) if !env.binds(name) && !env.prelude
      id <- symbols.scopeFor(prelude = false).get(name) if symbols(id).kind == SymKind.Fn
      case fn: Trees.FnDecl <- env.unit.items.find { case d: Trees.FnDecl => d.name == name; case _ => false }
      code <- fn.body if !fn.isConstant
      params = Ranges.valueParams(s, id)
      types <- typesOf(args, env)
    yield
      val declared = params.map(symbols(_).info)
      val at = allBound(env, declared, types)
      Code(
        name,
        Some(Type.UnitType -> id),
        params.map(symbols(_).name).zip(declared.map(_.substituted(at))),
        args,
        code,
        Env(env.unit, Ambient(None, None, at), reading = env.reading + (Type.UnitType -> id), found = env.found),
        fn.withClause.isEmpty && params.forall(symbols.refinementsOf(_).isEmpty)
      )

  private def typesOf(args: List[Tree], env: Env): Option[List[Type]] =
    val found = args.map(env.typed)
    Option.when(found.forall(_.nonEmpty))(found.flatten)

  /** What each type parameter in `declared` is where a value of it has the type `t`. */
  private def bound(env: Env, declared: Type, t: Type): Map[SymbolId, Type] = (declared, t) match
    case (Type.TypeRef(p, Nil), _) if env.unit.symbols(p).kind == SymKind.TypeParam => Map(p -> t)
    case (Type.TypeRef(a, xs), Type.TypeRef(b, ys)) if a == b => xs.zip(ys).flatMap(bound(env, _, _)).toMap
    case _                                                    => Map.empty

  private def allBound(env: Env, declared: List[Type], ts: List[Type]): Map[SymbolId, Type] =
    declared.zip(ts).flatMap(bound(env, _, _)).toMap

  /** The body that a satisfaction writes for the member that `call` calls on its receiver's type. */
  private def ofMember(call: Trees.MemberCall, env: Env): Option[Code] =
    val (receiver, on) = call match
      case m: Trees.MethodCall                          => List(m.receiver) -> env.typed(m.receiver)
      case c: Trees.StaticCall if c.qualifier == "Self" => Nil -> env.ambient.to
      case c: Trees.StaticCall                          =>
        Nil -> env.unit.symbols.dataNamed(c.qualifier).map(Members.declaredSelf(env.unit.symbols, _))
    for
      case Resolution.CapMember(_, m) <- env.unit.resolutionOf(call)
      member = env.unit.identity(m)
      self <- on
      case List(Some(w)) <- Some(bodies(env, self, member))
      code <- w.f.body
      args = receiver ++ call.args.getOrElse(Nil)
      types <- typesOf(args, env)
    yield
      val declared = Members.paramTypes(env.unit.symbols(member).info)
      val at = w.at ++ allBound(env, declared, types.drop(receiver.size))
      Code(
        w.f.name,
        Some(self -> member),
        (receiver.map(_ => "self") ++ w.f.params.map(_.name)).zip(types),
        args,
        code,
        Env(
          env.unit,
          Ambient(None, Some(self), at),
          reading = env.reading + (self -> member),
          prelude = w.prelude,
          found = env.found
        ),
        PropFunctions.pure(env.unit, env.unit.symbols(member).info) &&
          env.unit.typing.exists(Ranges.valueParams(_, member).forall(env.unit.symbols.refinementsOf(_).isEmpty))
      )

  /** A body that a satisfaction writes, what the type parameters of the satisfying type are in it, and whether it is the
    * prelude's.
    */
  final private case class Written(f: Trees.FnLike, at: Map[SymbolId, Type], prelude: Boolean)

  /** The bodies for `member` that the satisfactions of `self`, those of the unit and of the prelude, give it: written, or
    * by default or in another package (`None`). A member is found by identity: a capability may rename it (`spec/type_system.md` Rule 6.2.f)
    * and have another one of its first name.
    */
  private def bodies(env: Env, self: Type, member: SymbolId): List[Option[Written]] =
    val symbols = env.unit.symbols
    val imported =
      for
        s <- env.unit.typing.toList
        case Type.TypeRef(id, _) <- List(self)
        d <- Imports.satisfactions(symbols, env.unit.externalModules) if d.self == Type.TypeRef(id, Nil)
        (m, _) <- d.members(s.members) if s.members.identity(m.id) == member
      yield None
    imported ++
      (for
        s <- env.unit.typing.toList
        (items, scope) <- List(env.unit.items -> symbols.scope, TyperPhase.preludeSatisfactions -> symbols.prelude)
        own = s.copy(symbols = symbols.copy(scope = scope))
        case d: Trees.SatisfiesDecl <- items
        declared <- own.symbols.dataNamed(d.typeName).map(Members.declaredSelf(symbols, _)).toList
        at = bound(env, declared, self) if declared.substituted(at) == self
        cap <- Merges.capOf(own, d).toList
        (m, default) <- MemberTables.givenBodies(symbols, s.members)(cap, d) if m.id == member
      yield d.mappings.collectFirst {
        case f: Trees.FnLike
            if default.isEmpty && f.body.isDefined && s.members.definedBy(cap, m.kind, f.name)
              .exists(e => s.members.identity(e.member.id) == member) =>
          Written(f, at, scope eq symbols.prelude)
      })

  /** A definition for each function that `tree` and the bodies it runs call and that has a value for all arguments:
    * `forall (x…) -> f(x…) == <the body>`, true of one that calls itself too, since each such call ends. A type with an
    * invariant has none: a constructor in a prop may be given what the type refuses.
    */
  def definitions(
      unit: Program,
      tree: Tree,
      ambient: Ambient,
      found: PropFunctions.Found = PropFunctions.Found()
  ): List[Premises.Premise] =
    @annotation.tailrec
    def from(
        todo: List[(Tree, Env)],
        seen: Set[(Option[(Type, SymbolId)], Map[SymbolId, Type])],
        had: List[Premises.Premise],
        made: Int,
        walked: Int
    ): List[Premises.Premise] = todo match
      case (t, env) :: rest if seen.sizeIs < most =>
        val runs = Trees.subtrees(t).flatMap(e => code(e, env).map(e -> _))
          .distinctBy((_, c) => c.key -> c.env.ambient.params)
          .filterNot((_, c) => seen(c.key -> c.env.ambient.params))
        from(
          rest ++ runs.map((_, c) => c.body -> c.env.bare),
          seen ++ runs.map((_, c) => c.key -> c.env.ambient.params),
          had ++ runs.flatMap((e, c) => definition(e, c, env)),
          made,
          walked
        )
      case _ =>
        found.definition(made).filter(_ => made < most) match
          case Some(d) =>
            val more = found.trees(walked)
            from(more, seen, had ++ d(), made + 1, walked + more.size)
          case None => had
    from(List(tree -> Env(unit, ambient, found = found)), Set.empty, Nil, 0, 0).distinctBy(_.name)

  private def definition(e: Tree, c: Code, env: Env): Option[Premises.Premise] =
    val read =
      for
        _ <- Either.cond(c.total && c.functions.isEmpty && c.params.sizeCompare(c.args) == 0, (), outside(e))
        (name, range) <- PropBody.function(e, env)
        binders <- Prover.all(c.params.map((n, t) => PropData.sortOf(env.unit, t).map(n -> _)))
        inner = c.env.copy(binders = binders, reading = Set.empty)
        xs = binders.map(b => Term.Var(b._1))
        call = Term.App(name, xs, range)
        value <- (range, env.sortOfTree(e)) match
          case (Some(t), _)            => PropBody.num(c.body, t, inner).map(Formula.Cmp(CmpOp.Eq, call, _))
          case (_, Some(VarType.Bool)) =>
            holds(call, c.body, inner)
          case (_, Some(sort: Sort.Data)) if c.key.exists(k => reached(c)(k)) =>
            PropValues.cases(c.body, inner).map(cs =>
              Formula.Cmp(CmpOp.Eq, Term.App(name, xs, Some(sort)), PropValues.chosen(cs)(Term.Ite(_, _, _)))
            )
          case _ => Left(outside(e))
        done <- defining(env.unit, name, List(c.body -> c.env.ambient), binders, value)
      yield done
    read.toOption

  /** `call`, of a function with a `bool` result, holds where `body` does. */
  private def holds(call: Term, body: Tree, env: Env): Either[String, Formula] =
    PropBody.cond(body, env).map(Formula.Iff(Formula.Cmp(CmpOp.Eq, call, Term.Const(1)), _))

  /** `forall binders -> value`, read from `trees`, as the definition of `name`. */
  private def defining(
      unit: Program,
      name: String,
      trees: List[(Tree, Ambient)],
      binders: List[(String, Sort)],
      value: Formula
  ): Either[String, Premises.Premise] =
    Premises.stated(unit, s"$name#body", trees, Formula.All(binders, value))
      .filterOrElse(!_.data.exists(_.guarded), "a data type with an invariant")
      .map(p =>
        p.copy(
          law = true,
          defines = Some(name),
          matched = Option.when(binders.nonEmpty)(Laws.over(p.name, binders, value))
        )
      )
