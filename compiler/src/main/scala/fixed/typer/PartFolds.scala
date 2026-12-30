package fixed.typer

import cats.Traverse
import fixed.ast.Tree
import fixed.ast.Trees.*
import fixed.source.Span

/** `fold` and `foldRight` of the prelude's `Folding`, and `parMap` and `parFoldMap` of its `Parallel`, for each data type
  * of a unit that asks for the capability and does not write them (`spec/type_system.md` Rules 7.4.l and 7.4.m). Each is
  * the `match` a program could have written, or a call of the derived `fold` ([[Parts.member]]), made before the names
  * are indexed.
  */
private[fixed] object PartFolds:

  /** `tree` with these members; `external` has the interfaces of the packages it uses. */
  def apply(tree: Tree, external: Iterable[Tree]): Tree =
    tree match
      case CompilationUnit(items, span) if !items.exists { case c: CapDecl => c.name == folding; case _ => false } =>
        CompilationUnit(expanded(items, external.toList ++ Stdlib.prelude), span)
      case other => other

  private[typer] val folding = "Folding"
  private[typer] val parallel = "Parallel"

  private def expanded(items: List[Tree], others: List[Tree]): List[Tree] =
    val data = items.collect { case d: DataDecl => d.name -> d }.toMap
    val caps = (others ++ items).collect { case c: CapDecl => c.name -> c }.toMap

    def asks(cap: String, ref: Tree, seen: Set[String] = Set.empty): Boolean =
      ref match
        case IsBound(refs, _)       => refs.exists(asks(cap, _, seen))
        case CapRef(`cap`, None, _) => true
        case CapRef(name, _, _)     =>
          !seen(name) && caps.get(name).exists(_.extendsList.exists(asks(cap, _, seen + name)))
        case _ => false

    val written = items.collect { case s: SatisfiesDecl =>
      s.mappings.collect { case m: FnLike => s.typeName -> m.name }
    }.flatten.toSet
    def shared(from: List[Tree]) =
      from.collect { case s: SatisfiesDecl if asks(parallel, s.capRef) => s.typeName }.toSet
    val lanes = shared(others).filterNot(data.contains) ++ shared(items)

    def made(s: SatisfiesDecl, d: DataDecl, cap: String): List[Tree] =
      val at = s.capRef.span
      if cap == folding then
        Direction.values.toList.filterNot(o => written(d.name -> o.member)).flatMap(Parts(d, _, at).member)
      else PartLanes(d, lanes, at).members(member => written(d.name -> member))

    Traverse[List].mapAccumulate(Set.empty[(String, String)], items) {
      case (done, s: SatisfiesDecl) if data.contains(s.typeName) =>
        val now = List(folding, parallel).filter(cap => !done(s.typeName -> cap) && asks(cap, s.capRef))
        (done ++ now.map(s.typeName -> _), s.copy(mappings = s.mappings ++ now.flatMap(made(s, data(s.typeName), _))))
      case (done, other) => (done, other)
    }._2

  /** What the parts of a value of type `d` are: values of its last parameter. */
  private[typer] trait Shape(d: DataDecl, at: Span):
    protected val part: Option[String] = d.ofParams.lastOption.flatMap(FieldFolds.parameter)

    protected def isPart(t: Tree): Boolean =
      t match
        case TypeRef(n, None, _) => part.contains(n)
        case _                   => false

    protected def mentions(t: Tree): Boolean = subtrees(t).exists(isPart)

    /** Whether `t` has the type itself in it. */
    protected def recurs(t: Tree): Boolean = subtrees(t).exists { case TypeRef(d.name, _, _) => true; case _ => false }

    protected def arguments(of: Tree): List[Tree] =
      of match
        case TupleArrowLhs(ts, _) => ts
        case single               => List(single)

    protected def step: Tree = Ident("f", at)

    protected def lambda(params: List[String], body: Tree, of: Option[String] = None): Tree =
      LambdaExpr(params.map(LambdaParam(_, of.map(TypeRef(_, None, at)), None, at)), body, at)

    /** Member `name` by a `match` on `self`; its whole body stands `at` the place that asks for it. */
    protected def matching(name: String, params: List[(String, Tree)], branches: List[Tree]): Tree =
      val cases = d.variants.zip(branches).map((v, b) => MatchCase(FieldFolds.pattern(d, v, "a", at), None, b, at))
      method(name, params, MatchExpr(Ident("self", at), cases, at))

    protected def method(name: String, params: List[(String, Tree)], body: Tree): Tree =
      InstanceMethod(
        FnSig(name, Nil, params.map((n, t) => FnParam(Binding(n, t, None), at)), None, None, Some(body)),
        at
      )

  /** From the first part to the last, with the result so far first; or from the last, with the part first. */
  private enum Direction(val member: String):
    case Left extends Direction("fold")
    case Right extends Direction("foldRight")

    def ordered[A](result: A, part: A): List[A] = if this == Left then List(result, part) else List(part, result)

  final private class Parts(d: DataDecl, to: Direction, at: Span) extends Shape(d, at):

    /** Whether the type is a list in shape (Rule 7.4.b.3), so that its derived `fold` is a loop from the last cell. */
    private val linear: Boolean =
      d.variants.exists(_.fields.isEmpty) && d.variants.exists(_.fields.lastOption.exists(f => rest(f.typeAnn))) &&
        d.variants.forall(v =>
          (v.fields.dropRight(1) ++ v.fields.lastOption.filterNot(f => rest(f.typeAnn))).forall(apart)
        )

    /** The member, unless a field has parts where no `Folding` finds them. From the last part of a list on, it is the
      * derived `fold` with a function for each variant, whose last argument is the result for the rest of the list.
      */
    def member: Option[Tree] =
      val looped = linear && to == Direction.Right
      val branches = d.variants.map { v =>
        val fields = v.fields.zipWithIndex.map((f, i) => (Ident(s"$$a$i", at), f.typeAnn))
        val ordered = if to == Direction.Left then fields else fields.reverse
        val (init, left) = ordered match
          case (x, t) :: more if looped && rest(t) => (x, more)
          case _                                   => (Ident("init", at), ordered)
        left.foldLeft(Option[Tree](init)) { case (acc, (x, t)) => acc.flatMap(over(x, t, _, 0)) }.map(v -> _)
      }
      Option.when(part.isDefined && branches.forall(_.isDefined)) {
        def result = TypeRef("R", None, at)
        val step = TupleArrowLhs(to.ordered(result, TypeRef("Part", None, at)), at)
        val params = List("init" -> result, "f" -> ArrowType(step, result, None, at))
        if looped then
          val functions = branches.flatten.map((v, b) => lambda(v.fields.indices.map(i => s"$$a$i").toList, b))
          val self = Ident("self", at)
          method(to.member, params, MethodCall(self, Selection(Direction.Left.member, Some(functions)), at))
        else matching(to.member, params, branches.flatten.map(_._2))
      }

    /** `acc` with the parts in `x`, a value of type `t`, inside `depth` lambdas. */
    private def over(x: Tree, t: Tree, acc: Tree, depth: Int): Option[Tree] =
      t match
        case _ if !mentions(t)       => Some(acc)
        case _ if isPart(t)          => Some(Apply(step, to.ordered(acc, x), at))
        case TypeRef(_, Some(of), _) =>
          val args = arguments(of)
          val each = args.last match
            case inner if isPart(inner) => Some(step)
            case inner                  =>
              val (result, y) = (s"$$r$depth", s"$$p$depth")
              over(Ident(y, at), inner, Ident(result, at), depth + 1)
                .map(lambda(to.ordered(result, y), _))
          each.filterNot(_ => args.init.exists(mentions))
            .map(f => StaticCall(folding, Selection(to.member, Some(List(x, acc, f))), at))
        case _ => None

    /** Whether `t` is the type itself, at its own parameters. */
    private def rest(t: Tree): Boolean =
      t match
        case TypeRef(d.name, Some(of), _) => arguments(of).map(FieldFolds.parameter) ==
            d.ofParams.map(FieldFolds.parameter)
        case _ => false

    private def apart(f: FieldDecl): Boolean = !recurs(f.typeAnn)
