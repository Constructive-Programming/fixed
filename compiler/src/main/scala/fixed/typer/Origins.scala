package fixed.typer

import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.core.{SymKind, SymbolId, Type}

import Origins.{Found, Place, Scope, Source, Step}

/** Where the values of the code `trees` stand in one another, as its patterns, `let`s, constructors and field reads say
  * (Rule 7.4.h, point 1): `t` under `Cons(a, Cons(b, t))` is a part of the value matched.
  */
final private[typer] class Origins(s: TyperState, trees: List[Tree]):

  /** The value a name that a pattern binds is taken from, and where in it; and the nested functions. */
  private lazy val bound: (Map[SymbolId, (Source, List[Step])], Map[SymbolId, Trees.FnLike]) =
    val (from, fns) = (mutable.Map.empty[SymbolId, (Source, List[Step])], mutable.Map.empty[SymbolId, Trees.FnLike])
    def bind(p: Tree, of: Source, at: Scope, steps: List[Step]): Unit = p match
      case Trees.BinderPat(n, _) => at.get(n).foreach(from(_) = (of, steps))
      case Trees.TuplePat(ps, _) => ps.zipWithIndex.foreach((q, i) => bind(q, of, at, steps :+ Step(None, i, ps.size)))
      case Trees.DataVariantPat(_, v, Some(ps), _) =>
        for
          variant <- s.typeOf(p).flatMap(Ranges.dataType(s, _)).flatMap(s.symbols.variantsOf(_).find(_.name == v))
          (q, i) <- ps.zipWithIndex
        do bind(q, of, at, steps :+ Step(Some(variant.id), i, ps.size))
      case _ => ()
    def scope(t: Tree): Scope = s.contextOf(t).fold(Map.empty)(_.local)
    trees.iterator.flatMap(Trees.subtrees).foreach {
      case Trees.MatchExpr(of, cases, _) =>
        val source = Source(of)
        cases.foreach(c => bind(c.pattern, source, scope(c.body), Nil))
      case Trees.Block(stmts, _) => stmts.zip(stmts.drop(1)).foreach {
          case (Trees.LetExpr(p, of, _), next) => bind(p, Source(of), scope(next), Nil)
          case (f: Trees.FnDecl, next)         => scope(next).get(f.name).foreach(fns(_) = f)
          case _                               => ()
        }
      case _ => ()
    }
    (from.toMap, fns.toMap)

  def function(id: SymbolId): Option[Trees.FnLike] = bound._2.get(id)

  /** `t` in `scope` as a part of what a name is bound to, or of a value that has none. */
  def of(t: Tree, scope: Scope): Option[Place] = t match
    case Trees.Ident(n, _)       => scope.get(n).map(named)
    case Trees.Ascribed(a, _, _) => of(a, scope)
    case m: Trees.MethodCall     =>
      s.types.resolution(m).collect { case Resolution.Field(v, i) => Step(Some(v), i, s.symbols.fieldsOf(v).size) }
        .flatMap(step => of(m.receiver, scope).map(_ / step))
    case _ => None

  def named(id: SymbolId): Place =
    s.lets.get(id).fold(bound._1.get(id).fold(Place(Left(id))) { (from, steps) =>
      val root = s.contextOf(from.code).flatMap(at => of(from.code, at.local)).getOrElse(Place(Right(from)))
      root.copy(steps = root.steps ++ steps)
    })((init, at) => of(init, at).getOrElse(Place(Left(id))))

  /** The values in `scope` whose constructor is known, each with a field of it: a name in scope is bound to a part of it. */
  def known(scope: Scope): Map[Place, Step] =
    scope.values.map(named).flatMap(p => p.steps.indices.map(i => p.copy(steps = p.steps.take(i)) -> p.steps(i))).toMap

  /** Whether `p` is a part of every value that a type of one variant gives, or one that a pattern found, in `scope`. */
  def present(p: Place, scope: Scope): Boolean =
    val at = known(scope)
    p.steps.indices.forall { i =>
      val of = p.steps(i).variant
      of.forall(v => s.symbols.variantsOf(s.symbols(v).owner).size == 1) ||
      at.get(p.copy(steps = p.steps.take(i))).exists(_.variant == of)
    }

  /** What `t` in `scope` holds at `steps`: the code that gives it, a place, or nothing where `t` is of another variant. */
  @annotation.tailrec
  def at(t: Tree, scope: Scope, steps: List[Step]): Option[Found] = (steps, t) match
    case (Nil, _)                       => Some(Found.Code(t, scope))
    case (_, Trees.Ascribed(a, _, _))   => at(a, scope, steps)
    case (step :: rest, Built(v, args)) =>
      if v == step.variant then
        args.lift(step.field) match
          case Some(a) => at(a, scope, rest)
          case None    => None
      else Some(Found.Other)
    case _ =>
      val made = t match
        case Trees.Ident(n, _) => scope.get(n).flatMap(s.lets.get)
        case _                 => None
      made match
        case Some((init, in)) => at(init, in, steps)
        case None             => of(t, scope).map(p => Found.At(p.copy(steps = p.steps ++ steps)))

  /** A value that code builds: its variant, none for a tuple, and its fields. */
  object Built:
    def unapply(t: Tree): Option[(Option[SymbolId], List[Tree])] = t match
      case Trees.TupleExpr(es, _) => Some(None -> es)
      case c: Trees.StaticCall    =>
        val data =
          s.typeOf(c).map(s.unifier.resolve).collect { case Type.TypeRef(d, _) => d; case Type.Layer(d, _, _) => d }
        data.flatMap(s.symbols.variantsOf(_).find(_.name == c.method)).map(v => Some(v.id) -> c.args.toList.flatten)
      case _ => None

  /** The type at `step` of a value of type `t`. */
  def typed(t: Type, step: Step): Type = (s.unifier.resolve(t), step.variant) match
    case (Type.TypeRef(d, args), Some(v)) =>
      s.symbols.fieldsOf(v).drop(step.field).nextOption().fold(Type.NeverType)(
        _.info.substituted(s.symbols.argumentsOf(d, args))
      )
    case (Type.TupleType(es), None) => es.lift(step.field).getOrElse(Type.NeverType)
    case _                          => Type.NeverType

  /** The parts of a value of type `t` that each value of it has, itself first: the elements of a tuple and the fields of
    * a data type of one variant, a type in itself once.
    */
  def components(t: Type, seen: Set[SymbolId] = Set.empty): List[(List[Step], Type)] =
    def inside(steps: List[Step], within: Set[SymbolId]) =
      steps.flatMap(step => components(typed(t, step), within).map((more, of) => (step :: more, of)))
    val parts = s.unifier.resolve(t) match
      case Type.TupleType(es) => inside(es.indices.toList.map(Step(None, _, es.size)), seen)
      case Type.TypeRef(d, _) if s.symbols(d).kind == SymKind.Data && !seen(d) =>
        s.symbols.variantsOf(d).toList match
          case List(v) =>
            val fields = s.symbols.fieldsOf(v.id).size
            inside((0 until fields).toList.map(Step(Some(v.id), _, fields)), seen + d)
          case _ => Nil
      case _ => Nil
    (Nil, t) :: parts

  /** `step` as a goal names it ([[Guards.paths]]). */
  def spelled(step: Step): String = step.variant.fold(s".${step.field}") { v =>
    val within = if s.symbols.variantsOf(s.symbols(v).owner).size == 1 then "" else s"/${s.symbols(v).name}"
    s"$within.${s.symbols.fieldsOf(v).drop(step.field).nextOption().fold("")(_.name)}"
  }

private[typer] object Origins:
  type Scope = Map[String, SymbolId]

  /** Field `field` of the `fields` of a value of `variant`, or of a tuple. */
  final case class Step(variant: Option[SymbolId], field: Int, fields: Int)

  /** Code whose value a pattern takes apart: each is like no other. */
  final class Source(val code: Tree)

  /** The part at `steps` of what the name `root` is bound to, or of what the code `root` gives. */
  final case class Place(root: Either[SymbolId, Source], steps: List[Step] = Nil):
    def /(step: Step): Place = copy(steps = steps :+ step)

  enum Found:
    case Code(t: Tree, scope: Scope)
    case At(place: Place)

    /** The value is of another variant than the one asked for. */
    case Other
