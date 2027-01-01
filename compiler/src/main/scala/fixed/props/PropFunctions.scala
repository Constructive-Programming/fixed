package fixed.props

import fixed.ast.{Tree, Trees}
import fixed.core.Type
import fixed.props.PropBody.{Env, outside}
import fixed.prover.{Obligation, Products, Prover, Sort, Term, VarType}
import fixed.typer.{Effects, Members, Program, Resolution}

/** A function that a call in a prop body is given (`spec/properties.md` Rule P4.2.c): one that the program writes, with
  * the scope of its body, or one that a `forall` binds, of which the prover knows that equal arguments give equal
  * results.
  */
private[props] enum Passed:
  case Written(l: Trees.LambdaExpr, scope: Env)
  case Unknown(name: String)

/** The calls of functions that call themselves and take a function, as calls of functions that take none
  * (`spec/properties.md` Rule P4.2.c): `map(a, (x) -> x + n)` is `map[(x) -> x + n](a, n)`, whose name holds what the
  * passed function computes, and which gets what that function reads of its scope as further arguments.
  */
private[props] object PropFunctions:
  /** ponytail: the most choices of functions for one prop as a premise of another. */
  private val maxChoices = 16

  /** A passed function that reads the variables `holds` in the place of the values of its scope: each with its sort and
    * the value.
    */
  final case class Closed(function: Passed, holds: List[(String, Sort, Term)])

  /** The first-order functions that the calls read so far stand for, each with its definition, and the trees made for
    * them, whose calls have definitions too. Reading a definition finds more.
    */
  final class Found:
    private val definitions = java.util.LinkedHashMap[String, () => Option[Premises.Premise]]()
    private val made = java.util.ArrayList[(Tree, Env)]()
    private val names = java.util.concurrent.atomic.AtomicInteger()
    private val taken = java.util.LinkedHashMap[String, (String, Passed)]()

    /** Note the closed function `f` of the type `t`, passed in some call, by its `shape`. */
    def pass(t: String, shape: String, f: Passed): Unit =
      val _ = taken.putIfAbsent(s"$t: $shape", t -> f)

    /** The functions of the type `t` that some call was taken. */
    def passed(t: String): List[Passed] =
      taken.values.toArray(Array.empty[(String, Passed)]).toList.collect { case (`t`, f) => f }

    def add(name: String, trees: List[(Tree, Env)], definition: () => Option[Premises.Premise]): Unit =
      if Option(definitions.putIfAbsent(name, definition)).isEmpty then trees.foreach(made.add)

    /** A name that no other parameter has. */
    def fresh(): String = s"$$${names.incrementAndGet()}"

    /** The definition of the function found at `i`, in their order. */
    def definition(i: Int): Option[() => Option[Premises.Premise]] =
      definitions.values.toArray(Array.empty[() => Option[Premises.Premise]]).lift(i)

    /** The trees made after the first `n`. */
    def trees(n: Int): List[(Tree, Env)] = made.toArray(Array.empty[(Tree, Env)]).toList.drop(n)

  /** `t`, a tree that no program writes, with the type `at`. */
  def typed[T <: Tree](unit: Program, t: T, at: Type): T =
    unit.typing.foreach(_.types.make(t, at))
    t

  /** The parameters of a function that takes `from`. */
  def parameters(from: Type): List[Type] = Members.params(from)

  /** `f(args)`, a value of the type `at`, with the call in each branch of `f`. */
  def applied(unit: Program, f: Tree, args: List[Tree], at: Type): Tree =
    def in(t: Tree) = applied(unit, t, args, at)
    typed(
      unit,
      Trees.bare(f) match
        case Trees.Block(ss, s)        => Trees.Block(ss.init :+ in(ss.last), s)
        case Trees.IfExpr(c, x, y, s)  => Trees.IfExpr(c, in(x), in(y), s)
        case Trees.MatchExpr(x, cs, s) => Trees.MatchExpr(x, cs.map(c => c.copy(body = in(c.body))), s)
        case other                     => Trees.Apply(other, args, f.span)
      ,
      at
    )

  /** `e`, whose value is a function from `from` to `to`, as a lambda. */
  def expanded(e: Tree, from: Type, to: Type, env: Env): Trees.LambdaExpr =
    val ps = parameters(from).map(env.found.fresh() -> _)
    Trees.LambdaExpr(
      ps.map((n, t) => typed(env.unit, Trees.LambdaParam(n, None, None, e.span), t)),
      applied(env.unit, e, ps.map((n, t) => typed(env.unit, Trees.Ident(n, e.span), t)), to),
      e.span
    )

  /** Whether a function of the type `t` performs nothing but what one that it is given does. */
  def pure(unit: Program, t: Type): Boolean = t match
    case Type.ArrowType(_, _, row) =>
      unit.typing.exists(s =>
        Effects.expand(s, row.effects).forall(e =>
          unit.symbols(e.sym).kind == fixed.core.SymKind.TypeParam || unit.symbols.silent(e.sym) ||
            e.args.exists { case Type.TypeVar(_) => true; case _ => false }
        )
      )
    case _ => false

  /** `fs`, each with variables for the values that it reads of its scope. */
  def closed(fs: List[Passed]): Either[String, List[Closed]] =
    fs.foldLeft[Either[String, List[Closed]]](Right(Nil))((acc, f) =>
      acc.flatMap(had => closed(f, had.map(_.holds.size).sum).map(had :+ _))
    )

  private def closed(f: Passed, from: Int): Either[String, Closed] = f match
    case Passed.Unknown(_)        => Right(Closed(f, Nil))
    case Passed.Written(l, scope) =>
      val own = l.params.map(_.name).toSet
      val names = Trees.subtrees(l.body).collect { case Trees.Ident(n, _) if !own(n) && scope.binds(n) => n }.distinct
      val start: Either[String, (Env, List[(String, Sort, Term)])] = Right(scope.bare -> Nil)
      names.foldLeft(start) { (acc, n) =>
        acc.flatMap { (env, had) =>
          val next = from + had.size
          scope.functions.get(n).map(closed(_, next).map(c => env.passing(List(n -> c.function)) -> (had ++ c.holds)))
            .getOrElse(scope.held(n).filterOrElse(h => !unbounded(h._1), unidentified(n)).map { (s, t) =>
              val v = s"?$next"
              PropMatch.hold(n, s, Term.Var(v), env) -> (had :+ (v, s, t))
            })
        }
      }.map((env, holds) => Closed(Passed.Written(l, env), holds))

  private def unidentified(n: String) = s"`$n` in a passed function: the `==` of its bound is not identity"

  def unbounded(s: Sort): Boolean = s match
    case _: Sort.Unbounded => true
    case _                 => false

  /** What the closed function `f` computes, as text that two functions share only where they compute the same. */
  def shape(f: Passed): Either[String, String] = f match
    case Passed.Unknown(name)     => Right(name)
    case Passed.Written(l, scope) =>
      saturated(l, scope).flatMap { whole =>
        val start: Either[String, (Env, List[String])] = Right(scope -> Nil)
        for
          (env, sorts) <- whole.params.zipWithIndex.foldLeft(start) { case (acc, (p, i)) =>
            for
              (env, had) <- acc
              t <- scope.typed(p).toRight(outside(p))
              s <- spelled(scope.unit, t)
              next <- t match
                case _: Type.ArrowType => Right(env.passing(List(p.name -> Passed.Unknown(s"#$i"))))
                case _                 => PropMatch.bind(p.name, t, Term.Var(s"#$i"), env)
            yield next -> (had :+ s)
          }
          value <- if env.sortOfTree(whole.body).contains(VarType.Bool) then
            PropBody.cond(whole.body, env).map(f => Obligation.show(Products.replaced(f, precise)))
          else PropValues.term(whole.body, env).map(t => Obligation.show(precise(t), identity))
        yield s"(${sorts.mkString(", ")}) -> $value"
      }

  /** `t` with the names of constructors and fields that say which type and which variant they are of. */
  private def precise(t: Term): Term = Products.mapped(t) {
    case Term.Ctor(d, v, as)    => Term.Ctor(d, s"$d.$v", as.map(precise))
    case Term.Field(d, v, f, a) => Term.Field(d, v, s"$v.$f", precise(a))
    case Term.Ite(c, a, b)      => Term.Ite(Products.replaced(c, precise), precise(a), precise(b))
  }

  /** `l` with the parameters of the functions that it returns. */
  private def saturated(l: Trees.LambdaExpr, scope: Env): Either[String, Trees.LambdaExpr] =
    scope.typed(l.body).toRight(outside(l.body)).flatMap {
      case Type.ArrowType(from, to, _) =>
        val inner = expanded(l.body, from, to, scope)
        saturated(Trees.LambdaExpr(l.params ++ inner.params, inner.body, l.span), scope)
      case _ => Right(l)
    }

  /** The type `t` by the sorts in it. */
  def spelled(unit: Program, t: Type): Either[String, String] = t match
    case Type.ArrowType(from, to, _) =>
      for
        ps <- Prover.all(parameters(from).map(spelled(unit, _)))
        r <- spelled(unit, to)
      yield s"(${ps.mkString(", ")}) -> $r"
    case _ => PropData.sortOf(unit, t).map(_.spelling)

  /** The choices of a function that a call was given for each function that a `forall` in `body` binds, by its name, with
    * the variables that these functions read. One choice of none where `body` binds no function.
    */
  def choices(body: Tree, env: Env): List[(Map[String, Passed], List[(String, Sort)])] =
    val binders = Trees.subtrees(body).collect { case f: Trees.ForallExpr => f.binders }.flatten
      .flatMap(b => env.typed(b).filter(PropCalls.arrow).flatMap(spelled(env.unit, _).toOption).map(b.name -> _))
    val all = binders.foldRight(LazyList(List.empty[Passed])) { case ((_, t), acc) =>
      env.found.passed(t).to(LazyList).flatMap(f => acc.map(f :: _))
    }
    all.take(maxChoices).toList.flatMap(closed(_).toOption).map(fs =>
      binders.map(_._1).zip(fs.map(_.function)).toMap -> fs.flatMap(_.holds.map((n, s, _) => n -> s))
    )

  /** The trees that `f` reads, each with its scope. */
  def trees(f: Passed): List[(Tree, Env)] = f match
    case Passed.Unknown(_)        => Nil
    case Passed.Written(l, scope) => (l -> scope.bare) :: scope.functions.values.toList.flatMap(trees)

  /** The body of a derived `fold`, `para` or `map`, as a program would write it. */
  final case class Derived(name: String, params: List[(String, Type)], body: Tree)

  /** What the derived member that `m` calls runs on a value of the data type `t` with the functions `args`, whose types
    * are `given`; `result`: the type of the call. None where a field holds values of the type in another data type.
    */
  def derived(m: Trees.MethodCall, t: Type, passed: List[Type], result: Type, env: Env): Option[Derived] =
    val unit = env.unit
    val symbols = unit.symbols
    val at = m.span
    def is[T <: Tree](tree: T, t: Type): T = typed(unit, tree, t)
    def name(n: String, t: Type) = is(Trees.Ident(n, at), t)
    (t, unit.resolutionOf(m)) match
      case (Type.TypeRef(data, args), Some(how)) if PropData.isData(unit, data) && !PropData.closed(unit, data) =>
        val self = Members.declaredSelf(symbols, data)
        val fs = passed.map(env.found.fresh() -> _)
        def again(x: Tree): Tree =
          val call = is(Trees.MethodCall(x, Trees.Selection(m.method, Some(fs.map(name))), at), result)
          unit.typing.foreach(_.types.resolved(call, how))
          call
        def cases(of: (fixed.core.Denotation, List[(Tree, Type)], Int) => Option[Tree]): Option[Tree] =
          val made = symbols.variantsOf(data).toList.zipWithIndex.map { (v, i) =>
            val fields = symbols.fieldsOf(v.id).toList.map(f => (env.found.fresh(), f.info))
            val pattern = Trees.DataVariantPat(None, v.name, Some(fields.map(f => Trees.BinderPat(f._1, at))), at)
            val read = fields.map((n, d) => name(n, PropData.fieldType(unit, t, d)) -> d)
            of(v, read, i).map(Trees.MatchCase(pattern, None, _, at))
          }
          Option.when(made.forall(_.nonEmpty))(is(Trees.MatchExpr(name("self", t), made.flatten, at), result))
        val body = how match
          case Resolution.DerivedFold(_, form) =>
            cases { (_, fields, i) =>
              val passing = fields.map { (x, d) =>
                import fixed.typer.Paras.Form
                if d == self then
                  Some(form match
                    case Form.Fold  => List(again(x))
                    case Form.Eager => List(x, again(x))
                    case Form.Lazy  =>
                      val later = Trees.LambdaExpr(Nil, again(x), at)
                      List(x, is(later, Type.ArrowType(Type.TupleType(Nil), result, fixed.core.EffectRow(Nil)))))
                else Option.when(Members.foldedSelf(symbols, data, d, Type.UnitType) == d)(List(x))
              }
              fs.lift(i).filter(_ => passing.forall(_.nonEmpty))
                .map(f => is(Trees.Apply(name.tupled(f), passing.flatten.flatten, at), result))
            }
          case Resolution.CapMember(cap, member)
              if symbols.preludeName(cap) == "Functor" && symbols(member).name == "map" =>
            symbols.typeParamsOf(data).lastOption.flatMap { p =>
              cases { (v, fields, _) =>
                val made = fields.map { (x, d) =>
                  if d == self then Some(again(x))
                  else if d == Type.TypeRef(p, Nil) then
                    fs.headOption.map(f =>
                      is(Trees.Apply(name.tupled(f), List(x), at), PropData.fieldType(unit, result, d))
                    )
                  else Option.when(!d.refersTo(p))(x)
                }
                Option.when(made.forall(_.nonEmpty))(
                  is(Trees.StaticCall(symbols(data).name, Trees.Selection(v.name, Some(made.flatten)), at), result)
                )
              }
            }
          case _ => None
        body.map(Derived(s"${symbols(data).name}.${m.method}", ("self" -> t) :: fs, _))
      case _ => None
