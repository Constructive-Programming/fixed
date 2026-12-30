package fixed.typer

import fixed.ast.Tree
import fixed.ast.Trees.*
import fixed.source.Span

private[typer] object PartLanes:

  /** Most fields with parts that a variant may have, each a lane. */
  private val most = 8

  /** What a type whose members are `missing` needs, where the compiler would make one of them from the right shape. */
  def hint(missing: List[String]): Option[String] =
    Option.when(missing.exists(Set("parMap", "parFoldMap")))(
      s"the compiler makes them where a variant has two to $most fields that hold elements, of the type itself if it is " +
        "recursive, or one whose type satisfies `Parallel`; not beside a `map` or `fold` of the type's own: write them"
    )

/** `parMap` and `parFoldMap` of the prelude's `Parallel` for data type `d`, which asks for them `at` a place and has a
  * shape that lanes can share out (`spec/type_system.md` Rule 7.4.m): in each variant, a lane for each field that holds
  * parts. `lanes`: the types that satisfy `Parallel`, whose fields share out their own parts.
  */
final private[typer] class PartLanes(d: DataDecl, lanes: Set[String], at: Span) extends PartFolds.Shape(d, at):

  /** Those of the two members that the type does not write, but none whose result has to be that of a member that it does
    * write (`spec/stdlib.md` Rule S4.18).
    */
  def members(written: String => Boolean): List[Tree] =
    val map = Option.unless(written("map") || written("parMap"))(member("parMap", "Functor", "map", mapped, rebuilt))
    val fold = Option.unless(List("fold", "foldMap", "parFoldMap").exists(written))(
      member("parFoldMap", "Folding", "foldMap", monoid, combined)
    )
    if divides then List(map, fold).flatten.flatten else Nil

  /** Whether some variant has work for two lanes. A type that holds itself in one field of a variant alone is a list in
    * shape: a lane would take one part and leave all the others to the next.
    */
  private def divides: Boolean =
    val recursive = d.variants.exists(_.fields.exists(f => recurs(f.typeAnn)))
    val fields = d.variants.map(_.fields.map(_.typeAnn).filter(mentions))
    fields.forall(_.sizeIs <= PartLanes.most) && fields.exists(ts =>
      ts.count(!recursive || recurs(_)) > 1 || ts.exists {
        case TypeRef(n, _, _) => n != d.name && lanes(n)
        case _                => false
      }
    )

  private def mapped: Tree = TypeRef("B", None, at)
  private def monoid: Tree = NamedAlias("M", List(CapRef("Monoid", None, at)), at)

  /** Member `many`, whose `f` returns `to`: `result` of each variant's fields, those with parts by `many` or, where their
    * type does not satisfy `Parallel`, by `one` of `cap`. None if a field has parts where neither finds them.
    */
  private def member(
      many: String,
      cap: String,
      one: String,
      to: => Tree,
      result: (DataVariant, List[(Tree, Boolean)]) => Tree
  ): Option[Tree] =
    def in(x: Tree, t: Tree, depth: Int): Option[Tree] =
      t match
        case _ if isPart(t)          => Some(Apply(step, List(x), at))
        case TypeRef(n, Some(of), _) =>
          val args = arguments(of)
          val y = s"$$p$depth"
          val each =
            if isPart(args.last) then Some(step) else in(Ident(y, at), args.last, depth + 1).map(lambda(List(y), _))
          each.filterNot(_ => args.init.exists(mentions)).map { f =>
            val (from, name) = if lanes(n) then (PartFolds.parallel, many) else (cap, one)
            StaticCall(from, Selection(name, Some(List(x, f))), at)
          }
        case _ => None
    val branches = d.variants.map { v =>
      val fields = v.fields.zipWithIndex.map { (f, i) =>
        val x = Ident(s"$$a$i", at)
        if mentions(f.typeAnn) then in(x, f.typeAnn, 0).map(_ -> true) else Some(x -> false)
      }
      Option.when(fields.forall(_.isDefined))(result(v, fields.flatten))
    }
    Option.when(branches.forall(_.isDefined))(
      matching(many, List("f" -> ArrowType(TypeRef("Part", None, at), to, None, at)), branches.flatten)
    )

  /** Variant `v` with `fields`, each with whether it takes a lane. */
  private def rebuilt(v: DataVariant, fields: List[(Tree, Boolean)]): Tree =
    StaticCall(d.name, Selection(v.name, Option.when(fields.nonEmpty)(split(v, fields))), at)

  /** The fields of `v` with parts, combined in order. */
  private def combined(v: DataVariant, fields: List[(Tree, Boolean)]): Tree =
    fields.filter(_._2) match
      case Nil             => StaticCall("M", Selection("zero", None), at)
      case List((only, _)) => only
      case several         =>
        val names = several.indices.map(i => s"$$m$i").toList
        val all = names.map(Ident(_, at)).reduceLeft[Tree]((a, b) =>
          MethodCall(a, Selection("combine", Some(List(b))), at)
        )
        Apply(lambda(names, all, Some("M")), split(v, several), at)

  /** `fields` as the arguments of a `par`, if two or more take a lane. The `par` is known by the place of `v`, since a
    * member may have one for each variant.
    */
  private def split(v: DataVariant, fields: List[(Tree, Boolean)]): List[Tree] =
    val several = fields.count(_._2) > 1
    fields.map((x, lane) => if several && lane then Ascribed(x, Lane(v.span, at), at) else x)
