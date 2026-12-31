package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, Type}

import Totality.{Code, Edge, Node}

/** Rule 7.4.i: whether an `unfold` ends. Its step is a function of the seed that calls itself with every next seed, and
  * the check is that of recursive functions ([[Ranking]]).
  *
  * `s`: the typed state of the program `tree`.
  */
final private[typer] class UnfoldTermination(s: TyperState, tree: Tree):
  private lazy val ranking = Ranking(s, tree)
  private lazy val places = Origins(s, Nil)

  /** Whether the layered `unfold` of `data` by `step` ends. */
  def layered(data: SymbolId, step: Tree): Boolean = ends(step)(l => layers(data, l.body))

  /** Whether the plain `unfold` ([[Unfolding]]) by `step` ends. */
  def plain(step: Tree): Boolean = ends(step)(l =>
    s.contextOf(l.body).flatMap(at => l.params.lastOption.flatMap(p => at.local.get(p.name)).flatMap(calls(l.body, _)))
  )

  /** Whether each lambda that `step` may be ends, whose next seeds are `seeds`, or none where one is not seen. */
  private def ends(step: Tree)(seeds: Trees.LambdaExpr => Option[List[Tree]]): Boolean = step match
    case Trees.Ascribed(inner, _, _) => ends(inner)(seeds)
    case Trees.IfExpr(_, a, b, _)    => ends(a)(seeds) && ends(b)(seeds)
    case l: Trees.LambdaExpr         =>
      val node = Node.Fn(SymbolId(-1))
      val fn = Trees.FnDecl(
        Trees.FnSig(
          "",
          Nil,
          l.params.take(1).map(p => Trees.FnParam(Trees.Binding(p.name, p, None), p.span)),
          None,
          None,
          Some(l.body)
        ),
        l.span
      )
      seeds(l).exists(next =>
        ranking.ends(next.map(seed =>
          Code(node, "", fn, prelude = false, None) ->
            Edge(node, seed.span, List(seed), Map.empty, Map.empty, call = true, table = false, open = false)
        ))
      )
    case _ => false

  /** The branches of `t` that return. */
  private def returns(t: Tree): List[Tree] = Ranges.tails(t).filterNot(s.typeOf(_).contains(Type.NeverType))

  private def all[A](as: List[A])(f: A => Option[List[Tree]]): Option[List[Tree]] =
    as.foldLeft(Option(List.empty[Tree]))((before, a) => before.flatMap(b => f(a).map(b ++ _)))

  private def arguments(t: Type): List[Type] = t match
    case Type.TypeRef(_, as) => as
    case _                   => Nil

  /** The next seeds in the layers of `data` that `body` returns. */
  private def layers(data: SymbolId, body: Tree): Option[List[Tree]] =
    val self = Members.declaredSelf(s.symbols, data)

    /** The seeds in `a`, which stands for a value of type `t`. */
    def held(t: Type, a: Tree): Option[List[Tree]] =
      if t == self then Some(returns(a))
      else if Members.foldedSelf(s.symbols, data, t, Type.UnitType) == t then Some(Nil)
      else
        all(returns(a)) {
          case Trees.Ascribed(inner, _, _) => held(t, inner)
          case Trees.ListExpr(es, _)       => all(es)(held(arguments(t).last, _))
          case places.Built(Some(v), args) => fields(v, t, args)
          case _                           => None
        }
    def fields(v: SymbolId, t: Type, args: List[Tree]) =
      val at = s.symbols.argumentsOf(s.symbols(v).owner, arguments(t))
      all(s.symbols.fieldsOf(v).toList.map(_.info.substituted(at)).zip(args))(held(_, _))
    all(returns(body)) {
      case Trees.StaticCall(_, Unfolding.done, _, _)                => Some(Nil)
      case Trees.StaticCall(_, Unfolding.skip, Some(List(seed)), _) => Some(returns(seed))
      case places.Built(Some(v), args)                              => fields(v, self, args)
      case _                                                        => None
    }

  /** The seed of each call of `build` in `t`; none where it is used otherwise. */
  private def calls(t: Tree, build: SymbolId): Option[List[Tree]] =
    def builds(f: Tree) = f match
      case Trees.Ident(n, _) => n == s.symbols(build).name && s.contextOf(f).forall(_.local.get(n).contains(build))
      case _                 => false
    t match
      case Trees.Apply(f, List(e), _) if builds(f) => calls(e, build).map(returns(e) ++ _)
      case Trees.Pipe(e, f, _) if builds(f)        => calls(e, build).map(returns(e) ++ _)
      case _ if builds(t)                          => None
      case _                                       => all(Trees.children(t))(calls(_, build))
