package fixed.typer

import fixed.ast.Trees.*
import fixed.ast.{Tree, Trees}
import fixed.source.Span

/** The derivations a unit writes (`spec/type_system.md` Rule 7.4.k): `self.foldFields(…)` and
  * `self.foldFieldsWith(other, …)`, before the names are indexed. In a satisfaction of a data type of the unit each is
  * the `match` it means, and a default body that has one is a body of each type that asks for the capability without
  * writing the member. So every later phase sees the code that a program could have written.
  */
private[fixed] object FieldFolds:

  def apply(tree: Tree): Tree =
    tree match
      case CompilationUnit(items, span) if items.exists(folds) => CompilationUnit(Declared(items).expanded, span)
      case other                                               => other

  /** The functions of a derivation of the prelude: the step for one field, what follows the last, and `variant`, which
    * gives the member for one value of its variant or for two values of different variants.
    */
  final case class Lifted(step: String, end: String, variant: String)

  /** The prelude's capability `d` without the bodies that take fields apart, each as functions of its own by the name
    * of its member. The compiler derives such a member where it is used and not where a type asks (`spec/stdlib.md`
    * Rule S4.7.e), so the backend writes these functions out for each type (`backend/Derivations.scala`).
    */
  def lifted(d: CapDecl, items: List[Tree]): (CapDecl, List[FnDecl], Map[String, Lifted]) =
    val found = d.body.collect { case f: FnLike =>
      f.body.flatMap(lifted(d.name, f, _, items)).map(f.name -> _)
    }.flatten
    val names = found.map(_._1).toSet
    val left = d.body.map { case f: FnLike if names(f.name) => withBody(f, None); case other => other }
    (d.copy(body = left), found.flatMap(_._2._1), found.map((n, l) => n -> l._2).toMap)

  private def lifted(cap: String, f: FnLike, body: Tree, items: List[Tree]): Option[(List[FnDecl], Lifted)] =
    body match
      case Block(List(only), _)                           => lifted(cap, f, only, items)
      case FieldFold(MethodCall(_, name, Some(args), at)) =>
        args.takeRight(3) match
          case List(Ident(step, _), end: LambdaExpr, variant: LambdaExpr) =>
            val result = items.collectFirst { case s: FnDecl if s.name == step => s.returnType }.flatten
            val position = PrimitiveType("u64", at)
            def function(part: String, l: LambdaExpr, types: List[Tree], result: Option[Tree]) =
              val params = l.params.zip(types).zipWithIndex.map { case ((p, t), i) =>
                FnParam(Binding(if p.name == "_" then s"$$$i" else p.name, t, None), p.span)
              }
              FnDecl(FnSig(s"$$$cap.${f.name}.$part", Nil, params, result, None, Some(l.body)), l.span)
            val last = function("end", end, Nil, result)
            val whole =
              if name == two then function("variant", variant, List(position, position), result)
              else
                val fields = ArrowType(TupleArrowLhs(Nil, at), result.getOrElse(UnitType(at)), None, at)
                function("variant", variant, List(TypeRef("String", None, at), position, fields), f.returnType)
            Some((List(last, whole), Lifted(step, last.name, whole.name)))
          case _ => None
      case _ => None

  private val one = "foldFields"
  private val two = "foldFieldsWith"

  private def folds(t: Tree): Boolean =
    Trees.subtrees(t).exists {
      case FieldFold(_) => true
      case _            => false
    }

  /** A call of one of the two members on `self`, with its arguments. */
  private object FieldFold:
    def unapply(t: Tree): Option[MethodCall] =
      t match
        case m @ MethodCall(Ident("self", _), `one` | `two`, Some(_), _) => Some(m)
        case _                                                           => None

  /** A default body with a fold of the fields: of member `fn` of a capability, at the arguments `args`. */
  final private case class Derivation(fn: FnLike, args: Map[String, Tree])

  final private class Declared(items: List[Tree]):
    private val data = items.collect { case d: DataDecl => d.name -> d }.toMap
    private val caps = items.collect { case c: CapDecl => c.name -> c }.toMap

    /** The names of the members each type writes, in any of its satisfactions. */
    private val written: Map[String, Set[String]] =
      items.collect { case s: SatisfiesDecl => s.typeName -> bodies(s.mappings).map(_.name).toSet }
        .groupMapReduce(_._1)(_._2)(_ ++ _)

    def expanded: List[Tree] =
      items.foldLeft((List.empty[Tree], Set.empty[(String, String)])) { case ((done, had), item) =>
        item match
          case s: SatisfiesDecl if data.contains(s.typeName) =>
            val d = data(s.typeName)
            val asked = derivations(s.capRef, Set.empty).filterNot(x =>
              written(d.name)(x.fn.name) || had(d.name -> x.fn.name)
            ).distinctBy(_.fn.name)
            val made = asked.map(x => copied(withBody(x.fn, x.fn.body.map(in(_, d, Some(s.capRef.span)))), x.args))
            (
              s.copy(mappings = s.mappings.map(in(_, d)) ++ made) :: done,
              had ++ asked.map(d.name -> _.fn.name)
            )
          case c: CapDecl =>
            val abstracted = c.body.map {
              case f: FnLike if folds(f) => withBody(f, None)
              case other                 => other
            }
            (c.copy(body = abstracted) :: done, had)
          case other => (other :: done, had)
      }._1.reverse

    private def bodies(items: List[Tree]): List[FnLike] = items.collect { case f: FnLike if f.body.isDefined => f }

    /** The derivations that capability `ref` and those it extends give, each at the arguments of `ref`. */
    private def derivations(ref: Tree, seen: Set[String]): List[Derivation] =
      ref match
        case IsBound(refs, _)        => refs.flatMap(derivations(_, seen))
        case AdaptedCap(inner, _, _) => derivations(inner, seen)
        case CapRef(name, of, _)     =>
          caps.get(name).filterNot(_ => seen(name)).toList.flatMap { c =>
            val args = of.toList.flatMap {
              case TupleArrowLhs(ts, _) if c.ofParams.sizeIs > 1 => ts
              case single                                        => List(single)
            }
            val at = c.ofParams.flatMap(parameter).zip(args).toMap
            bodies(c.body).filter(folds).map(Derivation(_, at)) ++
              c.extendsList.flatMap(e => derivations(copied(e, at), seen + name))
          }
        case _ => Nil

  /** The name of the type parameter that `t` declares. */
  private[typer] def parameter(t: Tree): Option[String] =
    t match
      case TypeRef(name, _, _)    => Some(name)
      case NamedAlias(name, _, _) => Some(name)
      case _                      => None

  private def withBody(f: FnLike, body: Option[Tree]): FnLike =
    f match
      case m: InstanceMethod => m.copy(sig = m.sig.copy(body = body))
      case m: StaticMethod   => m.copy(sig = m.sig.copy(body = body))
      case m: FnDecl         => m.copy(sig = m.sig.copy(body = body))

  /** `t` in a satisfaction of `d`, each fold of the fields as its `match`. What is wrong with a field is reported
    * `where` the type asks for a derivation, or at the fold in a body that the type writes.
    */
  private def in(t: Tree, d: DataDecl, where: Option[Span] = None): Tree =
    Trees.mapChildren(t)(in(_, d, where)) match
      case FieldFold(MethodCall(self, `one`, Some(List(field, end, variant)), written)) =>
        val at = where.getOrElse(written)
        MatchExpr(self, d.variants.map(v => single(d, v, field, end, variant, at)), at)
      case FieldFold(MethodCall(self, `two`, Some(List(other, field, end, differ)), written)) =>
        val at = where.getOrElse(written)
        MatchExpr(self, d.variants.zipWithIndex.map((v, i) => double(d, v, i, other, field, end, differ, at)), at)
      case same => same

  private def single(d: DataDecl, v: DataVariant, field: Tree, end: Tree, variant: Tree, at: Span): MatchCase =
    val steps = v.fields.zipWithIndex.map((f, i) => List(position(i, at), StringLit(f.name, at), Ident(s"$$a$i", at)))
    val of = List(StringLit(v.name, at), position(v.fields.size, at), later(chained(steps, field, end, at), at))
    MatchCase(pattern(d, v, "a", at), None, applied(variant, of, at), at)

  private def double(
      d: DataDecl,
      v: DataVariant,
      i: Int,
      other: Tree,
      field: Tree,
      end: Tree,
      differ: Tree,
      at: Span
  ): MatchCase =
    val steps = v.fields.indices.toList.map(j => List(Ident(s"$$a$j", at), Ident(s"$$b$j", at)))
    val cases = d.variants.zipWithIndex.map { (w, j) =>
      if i == j then MatchCase(pattern(d, w, "b", at), None, chained(steps, field, end, at), at)
      else
        val none = w.fields.map(_ => WildcardPat(at))
        val of = List(position(i, at), position(j, at))
        MatchCase(variantPattern(d, w, none, at), None, applied(differ, of, at), at)
    }
    MatchCase(pattern(d, v, "a", at), None, MatchExpr(copied(other, Map.empty), cases, at), at)

  /** `field(step, () -> field(…, () -> end()))`. */
  private def chained(steps: List[List[Tree]], field: Tree, end: Tree, at: Span): Tree =
    steps.foldRight(applied(end, Nil, at))((args, rest) => applied(field, args :+ later(rest, at), at))

  /** `f(args)`; of a lambda without annotations, its body with the arguments in the place of the parameters, so that
    * the typer and the prover see the code itself. The arguments are names, numbers and at the end the code of the
    * fields left, `rest`: where the body does not call that exactly once, or binds a name, which `rest` could mean
    * otherwise, each parameter is a `let` around the body, `rest` first.
    */
  private def applied(f: Tree, args: List[Tree], at: Span): Tree =
    copied(f, Map.empty) match
      case LambdaExpr(ps, body, _)
          if ps.sizeIs == args.size && ps.forall(p => p.typeAnn.isEmpty && p.default.isEmpty) =>
        val of = ps.map(_.name).zip(args).toMap
        val inside = Trees.subtrees(body)
        val calls = ps.lastOption.map(p => inside.count { case Ident(p.name, _) => true; case _ => false })
        if calls.forall(_ == 1) && !inside.exists(binds) then called(Parameters(of).in(body, Set.empty))
        else
          val lets = ps.zip(args).reverse.map((p, a) =>
            LetExpr(if p.name == "_" then WildcardPat(p.span) else BinderPat(p.name, p.span), a, p.span)
          )
          Block(lets :+ body, at)
      case other => Apply(other, args, at)

  private def binds(t: Tree): Boolean =
    t match
      case _: (BinderPat | LambdaExpr | FnLike | ForallExpr) => true
      case _                                                 => false

  final private class Parameters(of: Map[String, Tree]) extends NameUses:
    protected def replacement(name: String, at: Span): Option[Tree] = of.get(name).map(copied(_, Map.empty))

  /** `t` with the body of each lambda without parameters where it is called. */
  private def called(t: Tree): Tree =
    Trees.mapChildren(t)(called) match
      case Apply(LambdaExpr(Nil, body, _), Nil, _) => body
      case other                                   => other

  private def later(t: Tree, at: Span): Tree = LambdaExpr(Nil, t, at)

  private def position(i: Int, at: Span): Tree = Ascribed(IntLit(i, at), PrimitiveType("u64", at), at)

  /** Variant `v` with its fields bound to names no source can write. */
  private[typer] def pattern(d: DataDecl, v: DataVariant, prefix: String, at: Span): Tree =
    variantPattern(d, v, v.fields.indices.toList.map(i => BinderPat(s"$$$prefix$i", at)), at)

  private def variantPattern(d: DataDecl, v: DataVariant, fields: List[Tree], at: Span): Tree =
    DataVariantPat(Some(d.name), v.name, Option.when(fields.nonEmpty)(fields), at)

  /** `t` with the type parameters `types` replaced, as a tree of its own: the typer's tables are by tree. */
  private def copied(t: Tree, types: Map[String, Tree]): Tree =
    t match
      case TypeRef(n, None, _) if types.contains(n) => types(n)
      case Ident(n, at)                             => Ident(n, at)
      case IntLit(v, at)                            => IntLit(v, at)
      case FloatLit(v, at)                          => FloatLit(v, at)
      case StringLit(v, at)                         => StringLit(v, at)
      case CharLit(v, at)                           => CharLit(v, at)
      case BoolLit(v, at)                           => BoolLit(v, at)
      case UnitLit(at)                              => UnitLit(at)
      case other                                    => Trees.mapChildren(other)(copied(_, types))
