package fixed.typer

import fixed.ast.*
import fixed.ast.Trees.*
import fixed.core.{SymKind, SymbolId, SymbolTable, Type}
import fixed.diagnostics.DiagCode
import fixed.source.Span

/** Codata (`spec/type_system.md` §7.7): a type given by what can be observed of a value, each observation run when it is
  * asked for. The parser makes it a data type of one variant that no program can name, with a function for each
  * observation; `unfold` is the only way to build one.
  */
private[fixed] object Codata:

  def is(symbols: SymbolTable, data: SymbolId): Boolean =
    symbols(data).kind == SymKind.Data &&
      symbols.variantsOf(data).exists(_.name == Trees.codataVariant(symbols(data).name))

  /** The type `t` of a codata value known as `pt` expects it, before the functions in it extend its row (Rule 7.7.b). */
  def expecting(s: TyperState, t: Type, pt: Proto): TyperState = (t, pt.expected) match
    case (Type.TypeRef(data, _), Some(e)) if is(s.symbols, data) => s.tryUnify(e, t).getOrElse(s)
    case _                                                       => s

  /** Why an `unfold` of codata is not accepted: where, what, and how it is written. */
  final case class Refused(code: DiagCode, at: Span, what: String, how: String)

  def refused(symbols: SymbolTable, data: SymbolId, c: StaticCall): Option[Refused] =
    delayed(symbols, data, c, None).left.toOption

  /** The step of `c`, an `unfold` of codata type `data`, with each observation behind a function. `self`: the type that
    * `Self` is.
    */
  def delayed(symbols: SymbolTable, data: SymbolId, c: StaticCall, self: Option[String]): Either[Refused, Tree] =
    val name = symbols(data).name
    (c.method, c.args) match
      case ("unfold", Some(List(_, LambdaExpr(List(seed, build), body, at)))) =>
        val variant = Trees.codataVariant(name)
        val seen = symbols.variantsOf(data).flatMap(v => symbols.fieldsOf(v.id)).size
        val names = Set(name, c.qualifier) ++ self.filter(_ == name).map(_ => "Self")
        val step = Step(symbols, names, build.name)
        step.unproductive(body).orElse(step.short(body, seen)).toLeft {
          val fields = List.tabulate(seen)(i => LambdaExpr(Nil, step.observed(body, i), body.span))
          LambdaExpr(List(seed, build), StaticCall(c.qualifier, Selection(variant, Some(fields)), c.span), at)
        }
      case ("unfold", _) =>
        Left(Refused(
          DiagCode.T006,
          c.span,
          s"`$name.unfold` takes a seed and a step written at the call",
          s"write `$name.unfold(seed, (s, build) -> …)`, with `build(s2)` where the value made from the next seed stands"
        ))
      case _ =>
        Left(Refused(
          DiagCode.T006,
          c.span,
          s"`$name` is codata, whose values have no depth to limit",
          s"write `$name.unfold(seed, (s, build) -> …)`"
        ))

  final private class Step(symbols: SymbolTable, names: Set[String], build: String):

    private def mentions(t: Tree): Boolean = NameUses.free(t)(build)

    /** The observations a branch of the step lists, `T.T(a, b)`. */
    private object Listed:
      def unapply(t: Tree): Option[List[Tree]] = t match
        case StaticCall(q, v, Some(args), _) if names(q) && names(v) => Some(args)
        case _                                                       => None

    /** What each branch of `t` returns. */
    private def ends(t: Tree): List[Tree] = t match
      case IfExpr(_, a, b, _)                => ends(a) ++ ends(b)
      case Block(stmts, _) if stmts.nonEmpty => ends(stmts.last)
      case MatchExpr(_, cases, _)            => cases.flatMap(c => ends(c.body))
      case other                             => List(other)

    /** A branch that does not list the `count` observations of the type; one alone may stand by itself. */
    def short(body: Tree, count: Int): Option[Refused] =
      ends(body).find {
        case Listed(as)     => as.size != count
        case _: Unreachable => false
        case _              => count != 1
      }.map(t =>
        val name = names.head
        Refused(
          DiagCode.T006,
          t.span,
          s"a branch of the step does not give the $count observation(s) of `$name`",
          s"end each branch with `$name.$name(…)`, one argument for each observation in the order of the declaration"
        )
      )

    /** Observation `i` of what `body` gives. */
    def observed(body: Tree, i: Int): Tree = body match
      case IfExpr(c, a, b, at)                => IfExpr(c, observed(a, i), observed(b, i), at)
      case Block(stmts, at) if stmts.nonEmpty => Block(stmts.init :+ observed(stmts.last, i), at)
      case MatchExpr(on, cases, at)           =>
        MatchExpr(on, cases.map(c => c.copy(body = observed(c.body, i))), at)
      case Listed(as) => as(i)
      case other      => other

    /** The first use of `build` that is no call standing for a part of an observation's result (Rule 7.7.b). */
    def unproductive(t: Tree): Option[Refused] =
      def apart(ts: List[Tree]) = ts.find(mentions).map(refusal)
      def every(ts: List[Tree]) = ts.flatMap(unproductive(_)).headOption
      t match
        case _ if !mentions(t)                    => None
        case Apply(Ident(`build`, _), List(e), _) => apart(List(e))
        case Pipe(e, Ident(`build`, _), _)        => apart(List(e))
        case IfExpr(c, a, b, _)                   => apart(List(c)).orElse(every(List(a, b)))
        case Block(stmts, _)                      => apart(stmts.init).orElse(every(List(stmts.last)))
        case MatchExpr(on, cases, _)              =>
          apart(on :: cases.flatMap(_.guard)).orElse(every(cases.map(_.body)))
        case TupleExpr(es, _)                                   => every(es)
        case ListExpr(es, _)                                    => every(es)
        case Listed(as)                                         => every(as)
        case StaticCall(q, v, Some(as), _) if constructor(q, v) => every(as)
        case _                                                  => Some(refusal(t))

    private def constructor(q: String, v: String): Boolean =
      symbols.scope.get(q).exists(d => symbols(d).kind == SymKind.Data && symbols.variantsOf(d).exists(_.name == v))

    private def refusal(t: Tree): Refused =
      val at = Trees.subtrees(t).collectFirst { case i @ Ident(`build`, _) => i.span }.getOrElse(t.span)
      Refused(
        DiagCode.T036,
        at,
        s"`$build` is used before the observation has a result, which may then never come",
        s"call `$build(seed)` only as the result of an observation, or inside a constructor, a tuple or a list there"
      )
