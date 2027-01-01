package fixed.typer

import fixed.ast.*
import fixed.ast.Trees.*
import fixed.core.{EffectBound, EffectRow, SymKind, SymbolId, SymbolTable, Type, TypeF}
import fixed.source.Span

/** The two forms of a derived `unfold` (`spec/type_system.md` Rule 7.4.b), chosen before the bodies are typed, so that
  * every later phase sees code of a kind it knows.
  *
  * '''Layered''', `T.$unfold(seed, step)`: each `build(e)` of the step is a child of the constructor that a branch
  * returns, or all that the branch returns. The step returns one layer of `T`, whose children are the seeds, and a loop
  * builds them. A branch that returns `build(e)` returns the layer `T.$skip(e)`, and one that returns a value without
  * `build` in it `T.$done(value)`.
  *
  * '''Plain''', a call of the prelude's `$unfolded`: any other step. It is the rule as it is written,
  * `step(seed, build)` with a `build` that calls `$unfolded` again.
  */
private[fixed] object Unfolding:

  /** What a layer is beside a variant: the next seed in its place, or the finished value. */
  val skip = "$skip"
  val done = "$done"

  /** The prelude's function for a plain `unfold`, for one whose termination is not established, and for `unfoldN`. */
  private val plainly = "$unfolded"
  private val forever = "$unfoldedForever"
  private val limited = "$unfoldedN"
  private val delayed = "$unfoldedCodata"

  /** The member that a layered call is of, whether its step may return `$skip`, and whether `$done`. */
  final case class Layered(bounded: Boolean, skips: Boolean, stops: Boolean):
    def method: String =
      s"$$unfold${if bounded then "N" else ""}${if skips then "Skip" else ""}${if stops then "Done" else ""}"

    /** The place of the step among the arguments. */
    def step: Int = if bounded then 2 else 1

  private val layers = (for b <- List(false, true); s <- List(false, true); d <- List(false, true)
  yield Layered(b, s, d)).map(l => l.method -> l).toMap

  def layered(method: String): Option[Layered] = layers.get(method)

  /** Whether `name` is a prelude function of a plain form, whose result has the type at which it is used. */
  def plain(name: String): Boolean = name == plainly || name == forever || name == limited || name == delayed

  /** Whether the compiled function `name` is one of them, whichever version. */
  def plainCall(name: String): Boolean = name.contains(plainly)

  /** Whether it is a version of the one for codata. */
  def codataCall(name: String): Boolean = name == delayed || name.startsWith(s"$delayed[")

  /** The calls, by place, that typing showed to need another form: `ordered` ones a plain form, since the layered one
    * runs the children after the other fields, and `endless` ones a row with `Diverge`. `rows`: the row of a step that
    * handles an effect, which is the row of `build` too: a clause around `build(…)` needs its arguments. `eager`: the
    * calls of `para` that are calls of `$para` ([[Paras]]).
    */
  final case class Choices(
      ordered: Set[Span] = Set.empty,
      endless: Set[Span] = Set.empty,
      rows: Map[Span, EffectRow] = Map.empty,
      eager: Map[Span, Paras.Results] = Map.empty
  )

  def apply(tree: Tree, symbols: SymbolTable, choices: Choices = Choices()): Tree =
    val laid = if Trees.subtrees(tree).exists(unfolds) then Forms(symbols, choices).in(tree, None) else tree
    Paras(laid, choices.eager)

  private def unfolds(t: Tree): Boolean =
    t match
      case StaticCall(_, "unfold" | "unfoldN", _, _) => true
      case _                                         => false

  /** `choices` with what the state `typed` of `tree`, whose forms they chose, shows; whether an `unfold` ends, only of
    * code without an error.
    */
  def revised(choices: Choices, tree: Tree, typed: TyperState): Choices =
    val termination = UnfoldTermination(typed, tree)
    def endless(at: Span, ends: => Boolean) = Option.when(typed.errors == 0 && !ends)(at)
    Trees.subtrees(tree).foldLeft(choices.copy(eager = choices.eager ++ Paras.eager(tree, typed))) {
      case (c, StaticCall(_, m, Some(args), at)) if layered(m).isDefined && reorders(typed, args) =>
        c.copy(ordered = c.ordered + at)
      case (c, t @ StaticCall(_, m, Some(args), at)) if layered(m).exists(!_.bounded) && !choices.endless(at) =>
        val data = typed.typeOf(t).collect { case Type.TypeRef(d, _) => d }
        c.copy(endless = c.endless ++ endless(at, data.forall(termination.layered(_, args.last))))
      case (c, Apply(Ident(name, _), args, at)) if plain(name) =>
        val row = Option.when(!c.rows.contains(at))(handled(typed, args.last)).flatten
        c.copy(
          endless = c.endless ++ endless(at, name != plainly || termination.plain(args.last)),
          rows = c.rows ++ row.map(at -> _)
        )
      case (c, _) => c
    }

  /** The effects of `step` whose arguments are known, if it handles one. */
  private def handled(s: TyperState, step: Tree): Option[EffectRow] =
    val handles = Trees.subtrees(step).exists {
      case _: HandleExpr => true
      case _             => false
    }
    s.typeOf(step).filter(_ => handles).map(_.function).collect { case Type.ArrowType(_, _, fx) =>
      EffectRow(Effects.expand(s, fx.effects).map(e => EffectBound(e.sym, e.args.map(s.unifier.zonk))).filterNot(e =>
        s.symbols(e.sym).kind != SymKind.Effect || e.args.exists(_.any { case TypeF.TypeVarF(_) => true })
      ))
    }.filter(_.effects.nonEmpty)

  /** Whether a function of type `f` has an effect besides the arithmetic ones and `Diverge`. A row that no type decided
    * has no more than it shows.
    */
  private[typer] def loud(s: TyperState, f: Type): Boolean =
    val quiet = ("Diverge" :: EffectTables.arithmetic).flatMap(s.symbols.prelude.get).toSet
    f.function match
      case Type.ArrowType(_, _, fx) =>
        Effects.expand(s, fx.effects).exists(e =>
          !quiet(e.sym) && !s.symbols.silent(e.sym) && !e.args.exists { case Type.TypeVar(_) => true; case _ => false }
        )
      case _ => false

  /** Whether a step among `args` has an effect besides the arithmetic ones, and a constructor it returns a
    * field with a call after a child: the layered form would run that call before the child is built.
    */
  private def reorders(s: TyperState, args: List[Tree]): Boolean =
    def runs(t: Tree) = Trees.subtrees(t).exists {
      case _: (Apply | Pipe | MethodCall | HandleExpr) => true
      case StaticCall(_, _, Some(_ :: _), _)           => true
      case _                                           => false
    }
    def late(c: Tree): Boolean = (c, s.typeOf(c)) match
      case (StaticCall(_, v, Some(as), _), Some(Type.Layer(d, _, _))) if v != skip && v != done =>
        val self = Members.declaredSelf(s.symbols, d)
        val fields = s.symbols.variantsOf(d).find(_.name == v).toList.flatMap(w => s.symbols.fieldsOf(w.id).map(_.info))
        val from = fields.indexWhere(_.contains(self))
        from >= 0 && (as.drop(from + 1).exists(runs) || fields(from) != self && runs(as(from)))
      case _ => false
    args.exists {
      case f: LambdaExpr => s.typeOf(f).exists(loud(s, _)) && Ranges.tails(f.body).exists(late)
      case i: IfExpr     => reorders(s, List(i.thenBranch, i.elseBranch))
      case _             => false
    }

  private val lambdas: Tree => List[LambdaExpr] = Ranges.tails(_).collect { case l: LambdaExpr => l }

  /** What is wrong with the arguments of `t`, an `unfold` or `unfoldN` of a data type, before any type of them is known:
    * where, what and how it is written.
    */
  def refused(t: StaticCall): Option[(Span, String, String)] =
    val args = t.args.filter(_ => unfolds(t))
    (args.flatMap(_.lastOption).flatMap(lambdas(_).find(_.params.sizeIs != 2)), args) match
      case (Some(l), _) => Some((
          l.span,
          s"the step of `${t.qualifier}.${t.method}` takes two parameters, the seed and `build`",
          "write `(s, build) -> …`, with `build(s2)` where the part made from the next seed `s2` stands"
        ))
      case (None, Some(List(_, _, f: LambdaExpr, end))) if lambdas(end).isEmpty =>
        Some((
          f.span,
          s"`${t.qualifier}.unfoldN` takes `end` before the step",
          "write `unfoldN(limit, seed, end, step)`"
        ))
      case _ => None

  private val build = "$build"

  private def mentions(t: Tree): Boolean =
    Trees.subtrees(t).exists {
      case Ident(`build`, _) => true
      case _                 => false
    }

  /** A call of `build`, by its seed. */
  private object Next:
    def unapply(t: Tree): Option[Tree] =
      t match
        case Apply(Ident(`build`, _), List(e), _) if !mentions(e) => Some(e)
        case Pipe(e, Ident(`build`, _), _) if !mentions(e)        => Some(e)
        case _                                                    => None

  /** Why a step has no layered form, and where in it. */
  private type Reason = (String, Span)
  private type Laid = Either[Reason, Tree]

  private def all[A](ts: List[A])(f: A => Laid): Either[Reason, List[Tree]] =
    ts.foldRight(Right(Nil): Either[Reason, List[Tree]])((t, rest) => f(t).flatMap(x => rest.map(x :: _)))

  /** `t` where it does not mention `build`. */
  private def apart(t: Tree): Laid = if mentions(t) then Left(use(t)) else Right(t)

  /** How `t` uses `build` where no child stands. */
  private def use(t: Tree): Reason =
    def passed(to: String, args: List[Tree]) =
      args.collectFirst { case Ident(`build`, at) => (s"`build` is passed to `$to`", at) }
    Trees.subtrees(t).collectFirst(Function.unlift {
      case Apply(Ident(f, _), args, _)     => passed(f, args)
      case MethodCall(_, m, Some(args), _) => passed(m, args)
      case StaticCall(q, m, Some(args), _) => passed(s"$q.$m", args)
      case _                               => None
    }).getOrElse(("the step uses what `build` returns", t.span))

  final private class Forms(symbols: SymbolTable, choices: Choices):

    /** `t` with the form of each `unfold` in it, the inner ones first; `self`: the type of the satisfaction around it. */
    def in(t: Tree, self: Option[String]): Tree =
      val within = t match
        case s: SatisfiesDecl => Some(s.typeName)
        case _                => self
      Trees.mapChildren(t)(in(_, within)) match
        case c @ StaticCall(_, "unfold", Some(List(seed, step)), at) =>
          formed(c, step, within, bounded = false)(f => List(seed, f))(
            Apply(Ident(if choices.endless(at) then forever else plainly, at), List(seed, step), at)
          )
        case c @ StaticCall(_, "unfoldN", Some(List(limit, seed, end, step)), at) =>
          formed(c, step, within, bounded = true)(f => List(limit, seed, f, end))(
            Apply(Ident(limited, at), List(limit, seed, end, step), at)
          )
        case other => other

    /** Call `c` with the layers of `step` as `args` places them, or `plain`; `c` itself where the typer is to report it:
      * of no data type, or [[refused]].
      */
    private def formed(c: StaticCall, step: Tree, self: Option[String], bounded: Boolean)(args: Tree => List[Tree])(
        plain: Tree
    ): Tree =
      val name = if c.qualifier == "Self" then self.getOrElse("Self") else c.qualifier
      val data = symbols.scope.get(name).filter(d =>
        symbols(d).kind == SymKind.Data && !symbols.variantsOf(d).exists(_.name == c.method)
      )
      data.filter(_ => refused(c).isEmpty).fold(c) { d =>
        if Codata.is(symbols, d) then
          Codata.delayed(symbols, d, c, self).fold(
            _ => c,
            f =>
              Ascribed(
                Apply(Ident(delayed, c.span), List(c.args.toList.flatten.head, f), c.span),
                Built(c.qualifier, "", c.span),
                c.span
              )
          )
        else layers(c, d, name, step, bounded)(args)(plain)
      }

    private def layers(
        c: StaticCall,
        d: SymbolId,
        name: String,
        step: Tree,
        bounded: Boolean
    )(args: Tree => List[Tree])(
        plain: Tree
    ): Tree =
      val steps =
        if choices.ordered(c.span) then Left(("an effect of the step would run before a child is built", step.span))
        else Steps(d, Set(name, c.qualifier), c.qualifier).in(step)
      steps match
        case Right(f) =>
          val ends = lambdas(f).flatMap(l => Ranges.tails(l.body)).collect { case s: StaticCall => s.method }.toSet
          val how = Layered(bounded, ends(skip), ends(done))
          StaticCall(c.qualifier, Selection(how.method, Some(args(f))), c.span)
        case Left((why, at)) => Ascribed(plain, Built(c.qualifier, why, at), c.span)

    /** The layers of a step of data type `data`, which `names` name and `owner` names in the constructors made here. */
    final private class Steps(data: SymbolId, names: Set[String], owner: String):
      private val self = Members.declaredSelf(symbols, data)

      def in(step: Tree): Laid =
        step match
          case LambdaExpr(List(seed, next), body, at) if next.typeAnn.isEmpty && next.default.isEmpty =>
            result(NameUses.renamed(body, next.name, build)).map(LambdaExpr(List(seed), _, at))
          case IfExpr(c, a, b, at) => branches(c, a, b, at)(in)
          case l: LambdaExpr       => Left(("the parameter `build` has a type annotation", l.span))
          case other               => Left(("the step is not a lambda at the call", other.span))

      private def branches(c: Tree, a: Tree, b: Tree, at: Span)(f: Tree => Laid): Laid =
        for
          cond <- apart(c)
          yes <- f(a)
          no <- f(b)
        yield IfExpr(cond, yes, no, at)

      private def last(stmts: List[Tree], at: Span)(f: Tree => Laid): Laid =
        for
          before <- all(stmts.init)(apart)
          end <- f(stmts.last)
        yield Block(before :+ end, at)

      /** What a branch of the step returns, as a layer. */
      private def result(t: Tree): Laid =
        t match
          case IfExpr(c, a, b, at)                => branches(c, a, b, at)(result)
          case Block(stmts, at) if stmts.nonEmpty => last(stmts, at)(result)
          case MatchExpr(scrutinee, cases, at)    =>
            for
              on <- apart(scrutinee)
              _ <- all(cases.flatMap(_.guard))(apart)
              bodies <- all(cases.map(_.body))(result)
            yield MatchExpr(on, cases.zip(bodies).map((c, b) => c.copy(body = b)), at)
          case Next(seed)                                                      => Right(layer(skip, seed, t.span))
          case ListExpr(Nil, at) if symbols.prelude.get("List").contains(data) =>
            Right(StaticCall(owner, Selection("Nil", None), at))
          case c @ StaticCall(q, v, _, _) if names(q) && variant(data, v).isDefined =>
            constructed(c, variant(data, v))(child).left.flatMap(why => finished(c).left.map(_ => why))
          case other => finished(other)

      /** `t` as a finished value; a result that is none, of type `!`, stays as it is. */
      private def finished(t: Tree): Laid = apart(t).map {
        case u: Unreachable                                => u
        case op @ StaticCall(e, m, _, _) if abortive(e, m) => op
        case value                                         => layer(done, value, t.span)
      }

      private def abortive(effect: String, op: String): Boolean =
        symbols.scope.get(effect).exists(Members.abortive(symbols, _, op))

      private def layer(name: String, of: Tree, at: Span): Tree =
        StaticCall(owner, Selection(name, Some(List(of))), at)

      private def variant(of: SymbolId, name: String): Option[List[Type]] =
        symbols.variantsOf(of).find(_.name == name).map(v => symbols.fieldsOf(v.id).map(_.info).toList)

      /** Constructor call `c`, `f` on each argument with the type of its field among `types`. */
      private def constructed(c: StaticCall, types: Option[List[Type]])(f: (Type, Tree) => Laid): Laid =
        val (fields, args) = (types.toList.flatten, c.args.toList.flatten)
        val laid = if fields.sizeCompare(args) != 0 then all(args)(apart) else all(fields.zip(args))((t, a) => f(t, a))
        laid.map(as => StaticCall(c.qualifier, Selection(c.method, c.args.map(_ => as)), c.span))

      /** Argument `a` for a field of type `t`: the seed or the seeds of the children in it. */
      private def child(t: Type, a: Tree): Laid =
        if t == self then
          a match
            case Next(seed)                         => Right(seed)
            case IfExpr(c, x, y, at)                => branches(c, x, y, at)(child(t, _))
            case Block(stmts, at) if stmts.nonEmpty => last(stmts, at)(child(t, _))
            case _ if mentions(a)                   => Left(use(a))
            case _ => Left(("a child is finished beside one that `build` gives", a.span))
        else
          Members.through(symbols, t).filter((_, args) => args.last.contains(self)) match
            case Some((f, args)) => inside(f, args.last, a)
            case None            => apart(a)

      /** Argument `a` for a field that holds children in the last argument `elem` of data type `f`. */
      private def inside(f: SymbolId, elem: Type, a: Tree): Laid =
        a match
          case ListExpr(es, at) if symbols.prelude.get("List").contains(f) =>
            all(es)(child(elem, _)).map(ListExpr(_, at))
          case IfExpr(c, x, y, at)                => branches(c, x, y, at)(inside(f, elem, _))
          case Block(stmts, at) if stmts.nonEmpty => last(stmts, at)(inside(f, elem, _))
          case MethodCall(e, "map", Some(List(Ident(`build`, _))), _) if elem == self => apart(e)
          case MethodCall(e, "map", Some(List(LambdaExpr(List(p), body, lt))), at)    =>
            for
              on <- apart(e)
              made <- child(elem, body)
            yield made match
              case Ident(p.name, _) => on
              case _                => MethodCall(on, Selection("map", Some(List(LambdaExpr(List(p), made, lt)))), at)
          case c @ StaticCall(q, v, _, _) if symbols.scope.get(q).contains(f) && variant(f, v).isDefined =>
            val hole = symbols.typeParamsOf(f).lastOption.map(Type.TypeRef(_, Nil))
            constructed(c, variant(f, v)) { (ft, x) =>
              if hole.contains(ft) then child(elem, x)
              else if ft == Members.declaredSelf(symbols, f) then inside(f, elem, x)
              else if hole.exists(ft.contains) then Left(use(x))
              else apart(x)
            }
          case _ if mentions(a) => Left(use(a))
          case _                => Left(("the children in a field are finished or made elsewhere", a.span))
