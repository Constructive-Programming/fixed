package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.util.Span

/** The uses of constants, the top-level `let`s, before the names are indexed (`spec/type_system.md` Rule 5.13). A
  * constant is a function without parameters, so a use of its name is a call of it. One whose type is a primitive and
  * whose value is a literal is that literal at each use, so that a proof and a refinement's argument see the number.
  */
private[fixed] object ConstantUses:

  /** `tree` with each use of a constant replaced, its own and those it takes from `modules` with `use`. */
  def apply(tree: Tree, modules: Map[String, List[Tree]]): Tree =
    tree match
      case Trees.CompilationUnit(items, span) =>
        val own = constants(items)
        val declared = items.flatMap(declaredName).toSet
        val imported = items.collect { case Trees.UseDecl(path, selectors, None, _) =>
          val (module, names) = if selectors.nonEmpty then (path, selectors) else (path.init, path.takeRight(1))
          constants(modules.getOrElse(module.mkString("."), Nil)).filter(d => names.contains(d.name))
        }.flatten.filterNot(d => declared(d.name))
        if own.isEmpty && imported.isEmpty then tree
        else
          val uses = Uses((imported ++ own).map(d => d.name -> d).toMap)
          Trees.CompilationUnit(items.map(uses.in(_, Set.empty)), span)
      case other => other

  /** The number or the truth value that constant `d` of a unit [[apply]] gave is, as the source of its literal. */
  def written(d: Trees.FnDecl): Option[String] =
    def source(t: Tree): Option[String] =
      t match
        case Whole(n)               => Some(n.toString)
        case Trees.FloatLit(v, _)   => Some(if v.scale > 0 then v.bigDecimal.toPlainString else s"${v.toBigInt}.0")
        case Trees.UnaryOp(_, a, _) => source(a).map("-" + _)
        case Trees.BoolLit(b, _)    => Some(b.toString)
        case _                      => None
    Uses(Map(d.name -> d)).literals.get(d.name).flatMap(source)

  private def constants(items: List[Tree]): List[Trees.FnDecl] =
    items.collect { case d: Trees.FnDecl if d.isConstant => d }

  private def declaredName(t: Tree): Option[String] =
    t match
      case f: Trees.FnLike => Some(f.name)
      case b: Trees.Binder => Some(b.name)
      case _               => None

  final private class Uses(constants: Map[String, Trees.FnDecl]):

    /** The literal each constant is, if it is one. */
    val literals: Map[String, Tree] =
      constants.flatMap((name, d) => literal(d, Set(name)).map(name -> _))

    private def literal(d: Trees.FnDecl, seen: Set[String]): Option[Tree] =
      d.returnType.collect { case Trees.PrimitiveType(t, _) => t }.flatMap { t =>
        d.body.flatMap(value(_, seen)).filter(ConstantUses.holds(t, _))
      }

    /** The literal that `e` is: one written, negated, or the result of arithmetic on integer ones. A float's
      * arithmetic is left to the program, which rounds it.
      */
    private def value(e: Tree, seen: Set[String]): Option[Tree] =
      e match
        case Trees.Block(List(only), _)                                                  => value(only, seen)
        case Trees.Ascribed(a, _, _)                                                     => value(a, seen)
        case _: Trees.IntLit | _: Trees.FloatLit | _: Trees.StringLit | _: Trees.BoolLit => Some(e)
        case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, at)                               =>
          value(a, seen).collect {
            case Whole(n)               => Whole(-n, at)
            case Trees.FloatLit(d, _)   => Trees.UnaryOp(Trees.UnaryOperator.Neg, Trees.FloatLit(d, at), at)
            case Trees.UnaryOp(_, d, _) => d
          }
        case Trees.Ident(n, _)         => constants.get(n).filterNot(_ => seen(n)).flatMap(literal(_, seen + n))
        case Trees.BinOp(op, a, b, at) =>
          (value(a, seen), value(b, seen)) match
            case (Some(Whole(x)), Some(Whole(y))) =>
              op match
                case Trees.BinOperator.Add           => Some(Whole(x + y, at))
                case Trees.BinOperator.Sub           => Some(Whole(x - y, at))
                case Trees.BinOperator.Mul           => Some(Whole(x * y, at))
                case Trees.BinOperator.Div if y != 0 => Some(Whole(x / y, at))
                case Trees.BinOperator.Mod if y != 0 => Some(Whole(x % y, at))
                case _                               => None
            case _ => None
        case _ => None

    /** What a use of constant `name` at `at` is; each use is a tree of its own, as the typer's tables are by tree. */
    private def use(name: String, at: Span): Tree =
      literals.get(name).flatMap(l =>
        constants(name).returnType.map(t => Trees.Ascribed(copied(l, at), copied(t, at), at))
      )
        .getOrElse(Trees.Apply(Trees.Ident(name, at), Nil, at))

    private def copied(t: Tree, at: Span): Tree =
      t match
        case Trees.IntLit(v, _)        => Trees.IntLit(v, at)
        case Trees.FloatLit(v, _)      => Trees.FloatLit(v, at)
        case Trees.StringLit(v, _)     => Trees.StringLit(v, at)
        case Trees.BoolLit(v, _)       => Trees.BoolLit(v, at)
        case Trees.PrimitiveType(n, _) => Trees.PrimitiveType(n, at)
        case Trees.UnaryOp(op, a, _)   => Trees.UnaryOp(op, copied(a, at), at)
        case other                     => other

    /** `t` where the names `hidden` are bound to something else than the constants. */
    def in(t: Tree, hidden: Set[String]): Tree =
      def under(names: Iterable[String]) = Trees.mapChildren(t)(in(_, hidden ++ names))
      t match
        case Trees.Ident(n, at) if constants.contains(n) && !hidden(n)                       => use(n, at)
        case Trees.Pipe(x, f @ Trees.Ident(n, _), at) if constants.contains(n) && !hidden(n) =>
          Trees.Apply(in(f, hidden), List(in(x, hidden)), at)
        case Trees.RefinementCall(name, args, at) =>
          Trees.RefinementCall(
            name,
            args.map(in(_, hidden)).map {
              case Trees.Ascribed(l, _, _) => l
              case arg                     => arg
            },
            at
          )
        case Trees.Block(stmts, at)   => Trees.Block(sequence(stmts, hidden), at)
        case Trees.DoExpr(stmts, at)  => Trees.DoExpr(sequence(stmts, hidden), at)
        case f: Trees.FnLike          => under(f.params.map(_.name))
        case l: Trees.LambdaExpr      => under(l.params.map(_.name))
        case f: Trees.ForallExpr      => under(f.binders.map(_.name))
        case a: Trees.TypeAlias       => under(a.valueParams.map(_.name))
        case c: Trees.MatchCase       => under(Patterns.binders(c.pattern))
        case o: Trees.OperationClause => under(o.params.flatMap(Patterns.binders))
        case r: Trees.ReturnClause    => under(Patterns.binders(r.param))
        case c: Trees.CapDecl         => under((c.valueParams ++ c.ofParams ++ c.body).flatMap(declaredName))
        case d: Trees.DataDecl        => under((d.ofParams ++ d.variants.flatMap(_.fields)).flatMap(declaredName))
        case e: Trees.EffectDecl      => under(e.members.flatMap(declaredName))
        case s: Trees.SatisfiesDecl   => under(s.mappings.flatMap(declaredName))
        case _                        => under(Nil)

    /** Statements in order: each name one binds is hidden in those after it, a nested function's in its body too. */
    private def sequence(stmts: List[Tree], hidden: Set[String]): List[Tree] =
      stmts.foldLeft((List.empty[Tree], hidden)) { case ((done, hidden), s) =>
        val (within, after) = s match
          case f: Trees.FnDecl        => (hidden + f.name, hidden + f.name)
          case Trees.LetExpr(p, _, _) => (hidden, hidden ++ Patterns.binders(p))
          case Trees.DoBind(p, _, _)  => (hidden, hidden ++ Patterns.binders(p))
          case _                      => (hidden, hidden)
        (in(s, within) :: done, after)
      }._1.reverse

  /** An integer literal, negated or not, by its value. */
  private object Whole:
    def apply(n: BigInt, at: Span): Tree =
      if n < 0 then Trees.UnaryOp(Trees.UnaryOperator.Neg, Trees.IntLit(-n, at), at) else Trees.IntLit(n, at)
    def unapply(t: Tree): Option[BigInt] =
      t match
        case Trees.IntLit(n, _)                                            => Some(n)
        case Trees.UnaryOp(Trees.UnaryOperator.Neg, Trees.IntLit(n, _), _) => Some(-n)
        case _                                                             => None

  /** Whether the primitive type `name` has the literal `l`; one it does not have is reported at the constant alone. */
  private def holds(name: String, l: Tree): Boolean =
    val bits = name.drop(1).toIntOption
    l match
      case Whole(n) =>
        name.headOption match
          case Some('u') => n >= 0 && bits.exists(n.bitLength <= _)
          case Some('i') => bits.exists(n.bitLength < _)
          case first     => first.contains('f') && bits.isDefined
      case _: Trees.StringLit => name == "String"
      case _: Trees.BoolLit   => name == "bool"
      case _                  => name.startsWith("f") && bits.isDefined
