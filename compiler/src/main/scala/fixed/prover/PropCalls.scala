package fixed.prover

import fixed.CompilationUnit
import fixed.ast.*
import fixed.core.{SymKind, SymbolId, Type}
import fixed.prover.PropBody.{Env, outside}
import fixed.typer.{MemberTables, Members, Merges, Ranges, Resolution, TyperState}

/** The bodies that the calls in a prop run (`spec/properties.md` Rule P4.2.b): of a function of the file, and of the one
  * member that a satisfaction in the file writes. A call that takes a function, or gives a data value, is read in place
  * ([[inlined]]); any other stays a call, and its body is a definition the prover may use ([[definitions]]).
  */
private[prover] object PropCalls:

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

  private def arrow(t: Type): Boolean = t match
    case _: Type.ArrowType => true
    case _                 => false

  /** Whether the call `e` takes a function or calls one that was passed, so that no term stands for it. */
  def takesFunction(e: Tree, env: Env): Boolean = local(e, env).nonEmpty || code(e, env).exists(_.functions.nonEmpty)

  /** The call `e` of a body that reaches itself and returns a value of the data type `sort`, for each value that its
    * arguments may be; none for another call.
    */
  def recursive(e: Tree, env: Env, sort: Sort): Option[Either[String, PropValues.Cases]] =
    code(e, env).filter(c => c.total && c.functions.isEmpty && c.key.exists(k => reached(c)(k))).map { c =>
      for
        (name, _) <- PropBody.function(e, env)
        xs <- PropValues.arguments(c.args, env)
      yield xs.map((g, ts) => g -> Term.App(name, ts, Some(sort)))
    }

  /** The bodies that the calls in the body `c` run, and those in these. */
  private def reached(c: Code): Set[(Type, SymbolId)] =
    @annotation.tailrec
    def from(todo: List[Code], seen: Set[(Type, SymbolId)]): Set[(Type, SymbolId)] = todo match
      case d :: rest =>
        val env = Env(d.env.unit, d.env.ambient)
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
        _ <- Either.cond(c.params.sizeCompare(c.args) == 0, (), outside(e))
        passed <- Prover.all(c.functions.map((p, a) => function(a, env).toRight(outside(a)).map(p._1 -> _)))
        xs <- PropValues.arguments(c.values.map(_._2), env)
        inner = c.env.hiding(passed.map(_._1).toSet)(e => e.copy(functions = e.functions ++ passed))
        read <- Prover.all(xs.map { (g, ts) =>
          c.values.map(_._1).zip(ts).foldLeft[Either[String, Env]](Right(inner)) { case (acc, ((n, t), x)) =>
            acc.flatMap(PropMatch.bind(n, t, x, _))
          }.flatMap(read(c.body, _)).map(g -> _)
        })
      yield PropValues.chosen(read)(join)
    }

  /** The lambda that `e` is, or names, with its scope. */
  private def function(e: Tree, env: Env): Option[(Trees.LambdaExpr, Env)] = Trees.bare(e) match
    case l: Trees.LambdaExpr => Some(l -> env)
    case Trees.Ident(n, _)   => env.functions.get(n)
    case _                   => None

  /** The call `e` of a function that was passed. */
  private def local(e: Tree, env: Env): Option[Code] = e match
    case Trees.Apply(f @ Trees.Ident(n, _), args, _) =>
      function(f, env).flatMap { (l, scope) =>
        val types = l.params.map(p => env.unit.typeOf(p).map(scope.ambient.resolve).map(p.name -> _))
        Option.when(types.forall(_.nonEmpty))(
          Code(n, None, types.flatten, args, l.body, scope, total = false)
        )
      }
    case _ => None

  private def code(e: Tree, env: Env): Option[Code] = e match
    case Trees.Apply(f, args, _)                               => ofFunction(f, args, env)
    case c: Trees.StaticCall if env.unit.qualified(c).nonEmpty => env.unit.qualified(c).flatMap(ofMember(_, env))
    case m: Trees.MemberCall                                   => ofMember(m, env)
    case _                                                     => None

  /** The function of the file that `f` names, at the types of `args`. */
  private def ofFunction(f: Tree, args: List[Tree], env: Env): Option[Code] =
    val symbols = env.unit.symbols
    for
      s <- env.unit.typing
      case Trees.Ident(name, _) <- Some(Trees.bare(f)) if !env.binds(name)
      id <- symbols.scopeFor(prelude = false).get(name) if symbols(id).kind == SymKind.Fn
      case fn: Trees.FnDecl <- env.unit.items.find { case d: Trees.FnDecl => d.name == name; case _ => false }
      code <- fn.body if !fn.isConstant
      params = Ranges.valueParams(s, id)
      types <- typesOf(args, env)
    yield
      val declared = params.map(symbols(_).info)
      val at = declared.zip(types).foldLeft(Map.empty[SymbolId, Type]) { case (had, (d, t)) => had ++ bound(env, d, t) }
      Code(
        name,
        Some(Type.UnitType -> id),
        params.map(symbols(_).name).zip(declared.map(_.substituted(at))),
        args,
        code,
        Env(env.unit, Ambient(None, None, at), reading = env.reading + (Type.UnitType -> id)),
        fn.withClause.isEmpty && params.forall(symbols.refinementsOf(_).isEmpty)
      )

  private def typesOf(args: List[Tree], env: Env): Option[List[Type]] =
    val found = args.map(env.unit.typeOf(_).map(env.ambient.resolve))
    Option.when(found.forall(_.nonEmpty))(found.flatten)

  /** What each type parameter in `declared` is where a value of it has the type `t`. */
  private def bound(env: Env, declared: Type, t: Type): Map[SymbolId, Type] = (declared, t) match
    case (Type.TypeRef(p, Nil), _) if env.unit.symbols(p).kind == SymKind.TypeParam => Map(p -> t)
    case (Type.TypeRef(a, xs), Type.TypeRef(b, ys)) if a == b => xs.zip(ys).flatMap(bound(env, _, _)).toMap
    case _                                                    => Map.empty

  /** The body that a satisfaction of the unit writes for the member that `call` calls, on exactly its receiver's type. */
  private def ofMember(call: Trees.MemberCall, env: Env): Option[Code] =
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
      f <- written(s, env, self, member)
      code <- f.body
      args = receiver ++ call.args.getOrElse(Nil)
      types <- typesOf(args, env)
    yield Code(
      f.name,
      Some(self -> member),
      (receiver.map(_ => "self") ++ f.params.map(_.name)).zip(types),
      args,
      code,
      Env(env.unit, Ambient(None, Some(self)), reading = env.reading + (self -> member)),
      env.unit.symbols(member).info match
        case Type.ArrowType(_, _, row) => row.effects.isEmpty &&
          Ranges.valueParams(s, member).forall(env.unit.symbols.refinementsOf(_).isEmpty)
        case _ => false
    )

  /** The body for `member` where it is the only one that the satisfactions of `self` in the unit give it, written or by
    * default. A member is found by identity: a capability may rename it (`spec/type_system.md` Rule 6.2.f) and have
    * another one of its first name.
    */
  private def written(s: TyperState, env: Env, self: Type, member: SymbolId): Option[Trees.FnLike] =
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

  /** A definition for each function that `tree` and the bodies it runs call and that has a value for all arguments:
    * `forall (x…) -> f(x…) == <the body>`, true of one that calls itself too, since each such call ends. A type with an
    * invariant has none: a constructor in a prop may be given what the type refuses.
    */
  def definitions(unit: CompilationUnit, tree: Tree, ambient: Ambient): List[Premises.Premise] =
    @annotation.tailrec
    def from(
        todo: List[(Tree, Ambient)],
        seen: Set[(Option[(Type, SymbolId)], Map[SymbolId, Type])],
        had: List[Premises.Premise]
    )
        : List[Premises.Premise] = todo match
      case (t, at) :: rest if seen.sizeIs < most =>
        val env = Env(unit, at)
        val runs = Trees.subtrees(t).flatMap(e => code(e, env).map(e -> _))
          .distinctBy((_, c) => c.key -> c.env.ambient.params)
          .filterNot((_, c) => seen(c.key -> c.env.ambient.params))
        from(
          rest ++ runs.map((_, c) => c.body -> c.env.ambient),
          seen ++ runs.map((_, c) => c.key -> c.env.ambient.params),
          had ++ runs.flatMap((e, c) => definition(e, c, env))
        )
      case _ => had
    from(List(tree -> ambient), Set.empty, Nil).distinctBy(_.name)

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
            PropBody.cond(c.body, inner).map(Formula.Iff(Formula.Cmp(CmpOp.Eq, call, Term.Const(1)), _))
          case (_, Some(sort: Sort.Data)) if c.key.exists(k => reached(c)(k)) =>
            PropValues.cases(c.body, inner).map(cs =>
              Formula.Cmp(CmpOp.Eq, Term.App(name, xs, Some(sort)), PropValues.chosen(cs)(Term.Ite(_, _, _)))
            )
          case _ => Left(outside(e))
        premise <- Premises.stated(env.unit, s"$name#body", c.body, c.env.ambient, Formula.All(binders, value))
        _ <- Either.cond(!premise.data.exists(_.guarded), (), "a data type with an invariant")
      yield
        val law = Laws.over(premise.name, binders, value)
        premise.copy(law = true, defines = Some(name), matched = Option.when(binders.nonEmpty)(law))
    read.toOption
