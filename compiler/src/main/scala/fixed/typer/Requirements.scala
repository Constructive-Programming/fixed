package fixed.typer

import fixed.ast.*
import fixed.ast.Trees.*
import fixed.core.SymKind
import fixed.diagnostics.{DiagCode, Diagnostic, Severity}
import fixed.source.Span

/** A requirement that an effect stands for where a call does not prove it (`spec/effects.md` Rule E3.6.e.16): `fn dot(a:
  * Line, b: is Line + sameSizeAs(a) else OutOfBounds)`. The program is typed as if there were no `else`. Each call that
  * leaves such a requirement open then calls another function, `dot$tested$b`, that tests it and calls `dot`:
  *
  * {{{
  * fn dot$tested$b(a: Line, b: is Line) -> f64 with OutOfBounds =
  *     if b.size() == a.size(): dot(a, b) else: OutOfBounds.outOfBounds()
  * }}}
  *
  * The prover shows the requirement of the call of `dot` in it as it does of any other, so the test is the requirement.
  * The choice is made before the bodies are typed again, so that every later phase sees an ordinary call.
  *
  * `fns`: the functions with an `else`, as written; `items`: what the tests may name.
  */
final private[typer] class Requirements(fns: Map[String, FnDecl], items: List[Tree]):
  import Requirements.*

  /** The calls of `tree`, typed to `s`, of which a requirement with an `else` is not proved, each with why. */
  def open(tree: Tree, s: TyperState): Calls =
    val unproved = s.diags.filter(_.code == DiagCode.E107).map(d => d.span -> d.message).toMap
    if fns.isEmpty || unproved.isEmpty then Map.empty
    else
      declarations(tree).filterNot(isVersion).flatMap(subtrees).collect {
        case t @ Apply(Ident(f, _), args, at) if fns.contains(f) && names(s, t, f) =>
          at -> fns(f).params.zip(args).collect {
            case (p, a) if elseOf(p).nonEmpty && unproved.contains(a.span) => p.name -> unproved(a.span)
          }
      }.filter(_._2.nonEmpty).toMap

  private def names(s: TyperState, t: Tree, f: String): Boolean =
    s.contextOf(t).flatMap(_.lookup(f)).forall(s.symbols(_).kind == SymKind.Fn)

  /** `tree` where each of `calls` calls the version that tests, with those versions. */
  def tested(tree: Tree, calls: Calls): Tree =
    val called = declarations(tree).flatMap(subtrees).collect {
      case Apply(Ident(f, _), _, at) if calls.contains(at) && fns.contains(f) => f -> calls(at).map(_._1)
    }.distinct
    def in(t: Tree): Tree = mapChildren(t)(in) match
      case Apply(Ident(f, on), args, at) if calls.contains(at) && fns.contains(f) =>
        Apply(Ident(versionOf(f, calls(at).map(_._1)), on), args, at)
      case other => other
    if called.isEmpty then tree
    else
      in(tree) match
        case CompilationUnit(ds, at) =>
          CompilationUnit(ds ++ called.flatMap((f, ps) => version(fns(f), ps).toOption), at)
        case other => other

  /** What is wrong with each `else`. */
  def wrong: List[Diagnostic] = fns.values.toList.sortBy(_.span.start).flatMap { f =>
    version(f, f.params.filter(elseOf(_).nonEmpty).map(_.name)).left.toOption
  }

  /** The diagnostics `ds` of a program typed with `calls`: an effect that a call performs since its requirement is not
    * proved says so, an error in a version is one of the test, and a warning there repeats one about the function.
    */
  def told(ds: List[Diagnostic], calls: Calls): List[Diagnostic] =
    val generated = fns.values.flatMap(_.params).flatMap(elseOf).map(_.span).toSet
    def ofVersion(d: Diagnostic) = generated(d.span) || d.message.contains(suffix)
    ds.filter(d => d.isError || !ofVersion(d)).map { d =>
      if ofVersion(d) then refused(d.span, d.message.replaceAll(s"\\$suffix\\S*", ""))
      else
        calls.get(d.span).filter(_ => d.code == DiagCode.E080).fold(d)(open =>
          d.copy(suggestion = Some(open.map(_._2).mkString("; ")))
        )
    }

  /** `f` with a test of what it requires of its parameters `open`; its caller proves the others. */
  private def version(f: FnDecl, open: List[String]): Either[Diagnostic, FnDecl] =
    val required = f.params.filter(p => open.contains(p.name)).flatMap(p => elseOf(p).map(p -> _))
    for tests <- all(required.map((p, e) => test(p, e, f.params.map(_.name).toSet)))
    yield
      val at = required.head._2.span
      val call: Tree = Apply(Ident(f.name, at), f.params.map(p => Ident(p.name, at)), at)
      val body = tests.foldRight(call) { case ((cond, abort), rest) => IfExpr(cond, rest, abort, at) }
      val row = f.withClause.toList.flatMap {
        case WithClause(EffectRow(es, _), _) => es
        case WithClause(e, _)                => List(e)
        case _                               => Nil
      }
      val effects = required.map(_._2.effect).filterNot(e => row.exists(named(_) == named(e))).distinctBy(named)
      val params = f.params.map { p =>
        val ty = if open.contains(p.name) then unrefined(p.typeAnn) else without(p.typeAnn)
        p.copy(binding = p.binding.copy(typeAnn = ty))
      }
      val sig = f.sig.copy(
        name = versionOf(f.name, open),
        params = params,
        withClause = Some(WithClause(EffectRow(row ++ effects, at), at)),
        body = Some(body)
      )
      FnDecl(sig, at)

  /** The condition that parameter `p` of a function with the parameters `taken` meets its requirements, and the call that
    * aborts where it does not.
    */
  private def test(p: FnParam, e: OrElse, taken: Set[String]): Either[Diagnostic, (Tree, Tree)] =
    val calls = capsOf(e.refined).collect { case r: RefinementCall => r }
    for
      _ <- Either.cond(calls.nonEmpty, (), refused(e.span, s"${p.name} has no requirement of its own value"))
      op <- aborts(e.effect).toRight(refused(
        e.effect.span,
        s"${named(e.effect)} is no effect with one operation, without parameters, that aborts"
      ))
      conds <- all(calls.map(condition(p.name, _, taken)))
    yield conds.reduce(BinOp(BinOperator.And, _, _, e.span)) ->
      StaticCall(named(e.effect), Selection(op, Some(Nil)), e.span)

  private def declared: List[Tree] = items ++ Stdlib.prelude

  /** The one operation of effect `e`, if it takes nothing and does not return. */
  private def aborts(e: Tree): Option[String] =
    declared.collectFirst { case d: EffectDecl if d.name == named(e) => d.members }.collect {
      case List(op: FnLike) if op.params.isEmpty && op.returnType.collect { case n: NeverType => n }.nonEmpty => op.name
    }

  /** The props of the generator that `r` calls and of those that it is made from, of the value `self`, as code. One that
    * is made from itself (`within`) has none.
    */
  private def condition(
      self: String,
      r: RefinementCall,
      taken: Set[String],
      within: Set[String] = Set.empty
  ): Either[Diagnostic, Tree] =
    val stated = declared.collectFirst {
      case g: FnDecl if g.name == r.name && Written.generates(g) && !within(r.name) =>
        (
          g,
          PropDecls.ofFn(g),
          g.body.flatMap(Written.generatorSum).toList.flatten.collect { case c: RefinementCall => c }
        )
    }.filter((_, props, from) => props.nonEmpty || from.nonEmpty)
    stated.toRight(refused(r.span, s"no props of ${r.name} are known here")).flatMap { (g, props, from) =>
      val env = g.params.map(_.name).zip(r.args).toMap + ("Self" -> Ident(self, r.span))
      def in(t: Tree) = code(t, env, taken, r.span)
      val own = props.map(p => in(p.body))
      val calls =
        from.map(c => Option(c.args.map(in)).filter(_.forall(_.isDefined)).map(as => c.copy(args = as.flatten)))
      for
        _ <- Either.cond(
          (own ++ calls).forall(_.isDefined),
          (),
          refused(r.span, s"a prop of ${r.name} is no test: it is not made of comparisons, arithmetic and calls alone")
        )
        more <- all(calls.flatten.map(c => condition(self, c.copy(span = r.span), taken, within + r.name)))
      yield (own.flatten ++ more).reduce(BinOp(BinOperator.And, _, _, r.span))
    }

  /** The prop body `t` as code at `at` of the values `env` names; none where it binds a name of its own, or uses a
    * top-level name that a parameter hides (`taken`).
    */
  private def code(t: Tree, env: Map[String, Tree], taken: Set[String], at: Span): Option[Tree] =
    def in(u: Tree) = code(u, env, taken, at)
    def each(us: List[Tree]) = Option(us.map(in)).filter(_.forall(_.isDefined)).map(_.flatten)
    def args(as: Option[List[Tree]]) = as.fold(Option(Option.empty[List[Tree]]))(each(_).map(Some(_)))
    t match
      case Block(List(e), _)     => in(e)
      case Ident(n, _)           => env.get(n).map(literal(_, at)).orElse(Option.when(!taken(n))(Ident(n, at)))
      case _: (IntLit | BoolLit) => Some(literal(t, at))
      case BinOp(op, a, b, _)    => in(a).zip(in(b)).map(BinOp(op, _, _, at))
      case UnaryOp(op, a, _)     => in(a).map(UnaryOp(op, _, at))
      case Implies(a, b, _)      => in(a).zip(in(b)).map((x, y) =>
          BinOp(BinOperator.Or, UnaryOp(UnaryOperator.Not, x, at), y, at)
        )
      case IfExpr(c, a, b, _)           => each(List(c, a, b)).collect { case List(x, y, z) => IfExpr(x, y, z, at) }
      case MethodCall(a, m, as, _)      => in(a).zip(args(as)).map((x, xs) => MethodCall(x, Selection(m, xs), at))
      case StaticCall("Self", m, as, _) =>
        args(as).map(xs => MethodCall(literal(env("Self"), at), Selection(m, xs), at))
      case StaticCall(q, m, as, _) => args(as).map(xs => StaticCall(q, Selection(m, xs), at))
      case Apply(Ident(f, _), as, _) if !env.contains(f) && !taken(f) => each(as).map(Apply(Ident(f, at), _, at))
      case _                                                          => None

private[typer] object Requirements:
  /** Calls by place, each with the parameters whose requirements are not proved, and why. */
  type Calls = Map[Span, List[(String, String)]]

  private val suffix = "$tested"

  private def versionOf(f: String, open: List[String]): String = (s"$f$suffix" :: open).mkString("$")

  /** `tree` without `else`, what had one, and an `E115` for each that is not on a parameter of a top-level `fn`. */
  def read(tree: Tree): (Tree, Requirements, List[Diagnostic]) =
    val items = declarations(tree)
    val fns = items.collect { case f: FnDecl if f.params.exists(elseOf(_).nonEmpty) => f }
    val allowed = fns.flatMap(_.params).flatMap(elseOf).map(_.span).toSet
    val written = items.flatMap(everyElse)
    if written.isEmpty then (tree, Requirements(Map.empty, Nil), Nil)
    else
      val requirements = Requirements(fns.map(f => f.name -> f).toMap, items.map(without))
      val misplaced = written.filterNot(e => allowed(e.span)).map(e =>
        refused(e.span, "`else` is on a parameter of a top-level fn only")
      )
      (without(tree), requirements, misplaced ++ requirements.wrong)

  private def declarations(tree: Tree): List[Tree] = tree match
    case CompilationUnit(ds, _) => ds
    case _                      => Nil

  private def isVersion(t: Tree): Boolean = t match
    case f: FnDecl => f.name.contains(suffix)
    case _         => false

  private def elseOf(p: FnParam): Option[OrElse] = Option(p.typeAnn).collect { case e: OrElse => e }

  /** Every `else` in `t`, each at a parameter ([[Trees.children]] passes over types in a declaration). */
  private def everyElse(t: Tree): List[OrElse] = subtrees(t).collect { case p: FnParam => elseOf(p) }.flatten

  private def without(t: Tree): Tree = t match
    case e: OrElse => e.refined
    case _         => mapChildren(t)(without)

  private def capsOf(t: Tree): List[Tree] = t match
    case IsBound(caps, _)       => caps
    case NamedAlias(_, caps, _) => caps
    case _                      => Nil

  /** The type of a parameter whose requirement is tested: `t` without the `else` and the refinements before it. */
  private def unrefined(t: Tree): Tree = t match
    case e: OrElse =>
      val rest = capsOf(e.refined).filter { case _: RefinementCall => false; case _ => true }
      (e.refined, rest) match
        case (IsBound(_, _), List(p: PrimitiveType)) => p
        case (IsBound(_, at), _)                     => IsBound(rest, at)
        case (NamedAlias(n, _, at), Nil)             => TypeRef(n, None, at)
        case (NamedAlias(n, _, at), _)               => NamedAlias(n, rest, at)
        case (other, _)                              => other
    case _ => t

  private def named(e: Tree): String = e match
    case r: NamedRef => r.name
    case _           => "?"

  private def literal(t: Tree, at: Span): Tree = t match
    case Ident(n, _)   => Ident(n, at)
    case IntLit(v, _)  => IntLit(v, at)
    case BoolLit(v, _) => BoolLit(v, at)
    case other         => mapChildren(other)(literal(_, at))

  private def all[A](xs: List[Either[Diagnostic, A]]): Either[Diagnostic, List[A]] =
    xs.collectFirst { case Left(d) => Left(d) }.getOrElse(Right(xs.flatMap(_.toOption)))

  private def refused(at: Span, why: String): Diagnostic =
    val hint = "write the requirement without `else`, and test it with an `if` at the call"
    Diagnostic(Severity.Error, DiagCode.E115, at, s"this requirement cannot be tested at a call: $why", Some(hint))
