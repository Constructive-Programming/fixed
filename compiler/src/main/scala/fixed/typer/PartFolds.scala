package fixed.typer

import fixed.ast.Tree
import fixed.ast.Trees.*
import fixed.util.{Span, mapAccum}

/** `fold` and `foldRight` of the prelude's `Folding`, for each data type of a unit that asks for the capability and
  * does not write them (`spec/type_system.md` Rule 7.4.l). Each is the `match` a program could have written, made
  * before the names are indexed.
  */
private[fixed] object PartFolds:

  def apply(tree: Tree): Tree =
    tree match
      case CompilationUnit(items, span) if !items.exists { case c: CapDecl => c.name == folding; case _ => false } =>
        CompilationUnit(expanded(items), span)
      case other => other

  private val folding = "Folding"

  private def expanded(items: List[Tree]): List[Tree] =
    val data = items.collect { case d: DataDecl => d.name -> d }.toMap
    val caps = items.collect { case c: CapDecl => c.name -> c }.toMap

    def asks(ref: Tree, seen: Set[String]): Boolean =
      ref match
        case IsBound(refs, _)           => refs.exists(asks(_, seen))
        case CapRef(`folding`, None, _) => true
        case CapRef(name, _, _)         =>
          !seen(name) && caps.get(name).exists(_.extendsList.exists(asks(_, seen + name)))
        case _ => false

    val written = items.collect { case s: SatisfiesDecl =>
      s.mappings.collect { case m: FnLike => s.typeName -> m.name }
    }.flatten.toSet
    mapAccum(Set.empty[String], items) {
      case (done, s: SatisfiesDecl) if data.contains(s.typeName) && !done(s.typeName) && asks(s.capRef, Set.empty) =>
        val made = Direction.values.toList.filterNot(o => written(s.typeName -> o.member))
          .flatMap(Parts(data(s.typeName), _, s.capRef.span).member)
        (done + s.typeName, s.copy(mappings = s.mappings ++ made))
      case (done, other) => (done, other)
    }._2

  /** From the first part to the last, with the result so far first; or from the last, with the part first. */
  private enum Direction(val member: String):
    case Left extends Direction("fold")
    case Right extends Direction("foldRight")

    def ordered[A](result: A, part: A): List[A] = if this == Left then List(result, part) else List(part, result)

  final private class Parts(d: DataDecl, to: Direction, at: Span):
    private val part = d.ofParams.lastOption.flatMap(FieldFolds.parameter)

    /** The member, unless a field has parts where no `Folding` finds them. */
    def member: Option[Tree] =
      val cases = d.variants.map { v =>
        val fields = v.fields.zipWithIndex.map((f, i) => (Ident(s"$$a$i", at), f.typeAnn))
        val ordered = if to == Direction.Left then fields else fields.reverse
        ordered.foldLeft(Option[Tree](Ident("init", at))) { case (acc, (x, t)) => acc.flatMap(over(x, t, _, 0)) }
          .map(MatchCase(FieldFolds.pattern(d, v, "a", at), None, _, at))
      }
      Option.when(part.isDefined && cases.forall(_.isDefined)) {
        def result = TypeRef("R", None, at)
        val step = TupleArrowLhs(to.ordered(result, TypeRef("Part", None, at)), at)
        val params = List("init" -> result, "f" -> ArrowType(step, result, None, at))
        val body = MatchExpr(Ident("self", at), cases.flatten, at)
        InstanceMethod(
          FnSig(to.member, Nil, params.map((n, t) => FnParam(Binding(n, t, None), at)), None, None, Some(body)),
          at
        )
      }

    /** `acc` with the parts in `x`, a value of type `t`, inside `depth` lambdas. */
    private def over(x: Tree, t: Tree, acc: Tree, depth: Int): Option[Tree] =
      t match
        case _ if !mentions(t)                       => Some(acc)
        case TypeRef(n, None, _) if part.contains(n) => Some(Apply(step, to.ordered(acc, x), at))
        case TypeRef(_, Some(of), _)                 =>
          val args = of match
            case TupleArrowLhs(ts, _) => ts
            case single               => List(single)
          val each = args.last match
            case TypeRef(n, None, _) if part.contains(n) => Some(step)
            case inner                                   =>
              val (result, y) = (s"$$r$depth", s"$$p$depth")
              over(Ident(y, at), inner, Ident(result, at), depth + 1)
                .map(LambdaExpr(to.ordered(result, y).map(LambdaParam(_, None, None, at)), _, at))
          each.filterNot(_ => args.init.exists(mentions))
            .map(f => StaticCall(folding, Selection(to.member, Some(List(x, acc, f))), at))
        case _ => None

    private def step: Tree = Ident("f", at)

    private def mentions(t: Tree): Boolean =
      subtrees(t).exists { case TypeRef(n, _, _) => part.contains(n); case _ => false }
