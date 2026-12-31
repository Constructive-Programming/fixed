package fixed.typer

import fixed.ast.*
import fixed.core.{SymbolId, Type}
import fixed.prover.CmpOp

import Lists.flatTraverse
import Totality.{Code, Edge, Node}

/** Rule 7.4.i: whether an `unfold` ends. Its step is a function of the seed that calls itself with every next seed, and
  * the check is that of recursive functions ([[Ranking]]).
  *
  * `s`: the typed state of the program `tree`.
  */
final private[typer] class UnfoldTermination(s: TyperState, tree: Tree):
  private lazy val ranking = Ranking(s, tree)
  import ranking.places.Built

  /** Whether the layered `unfold` of `data` by `step` ends. */
  def layered(data: SymbolId, step: Tree): Boolean = ends(step)(l => layers(data, l.body))

  /** Whether the plain `unfold` ([[Unfolding]]) by `step` ends. */
  def plain(step: Tree): Boolean = ends(step)(l =>
    s.contextOf(l.body).flatMap(at => l.params.lastOption.flatMap(p => at.local.get(p.name)).flatMap(built(l.body, _)))
  )

  /** Whether every next seed of the layered `unfold` of `data` by `step` has, at `steps`, a value that is `op` the one
    * there in the seed it comes from.
    */
  def keeps(data: SymbolId, step: Trees.LambdaExpr, steps: List[Origins.Step], op: CmpOp): Boolean =
    layers(data, step.body).exists(next => ranking.keep(calls(step, next), steps, op))

  /** Whether each lambda that `step` may be ends, whose next seeds are `seeds`, or none where one is not seen. */
  private def ends(step: Tree)(seeds: Trees.LambdaExpr => Option[List[Tree]]): Boolean = step match
    case Trees.Ascribed(inner, _, _) => ends(inner)(seeds)
    case Trees.IfExpr(_, a, b, _)    => ends(a)(seeds) && ends(b)(seeds)
    case l: Trees.LambdaExpr         => seeds(l).exists(next => ranking.ends(calls(l, next)))
    case _                           => false

  /** The calls of `step`, as a function of the seed, to itself with each of `next`. */
  private def calls(step: Trees.LambdaExpr, next: List[Tree]): List[Ranking.Call] =
    val node = Node.Fn(SymbolId(-1))
    val seed = step.params.take(1).map(p => Trees.FnParam(Trees.Binding(p.name, p, None), p.span))
    val fn = Trees.FnDecl(Trees.FnSig("", Nil, seed, None, None, Some(step.body)), step.span)
    next.map(e =>
      Code(node, "", fn, prelude = false, None) ->
        Edge(node, e.span, List(e), Map.empty, Map.empty, call = true, table = false, open = false)
    )

  private def returns(t: Tree): List[Tree] = Ranges.returns(s, t)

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
        returns(a).flatTraverse {
          case Trees.Ascribed(inner, _, _) => held(t, inner)
          case Trees.ListExpr(es, _)       => es.flatTraverse(held(arguments(t).last, _))
          case Built(Some(v), args)        => fields(v, t, args)
          case _                           => None
        }
    def fields(v: SymbolId, t: Type, args: List[Tree]) =
      val at = s.symbols.argumentsOf(s.symbols(v).owner, arguments(t))
      s.symbols.fieldsOf(v).toList.map(_.info.substituted(at)).zip(args).flatTraverse(held(_, _))
    returns(body).flatTraverse {
      case Trees.StaticCall(_, Unfolding.done, _, _)                => Some(Nil)
      case Trees.StaticCall(_, Unfolding.skip, Some(List(seed)), _) => Some(returns(seed))
      case Built(Some(v), args)                                     => fields(v, self, args)
      case _                                                        => None
    }

  /** The seed of each call of `build` in `t`; none where it is used otherwise. */
  private def built(t: Tree, build: SymbolId): Option[List[Tree]] =
    def builds(f: Tree) = f match
      case Trees.Ident(n, _) => n == s.symbols(build).name && s.contextOf(f).forall(_.local.get(n).contains(build))
      case _                 => false
    val passed = t match
      case Trees.Apply(f, List(e), _) => Some(f -> e)
      case Trees.Pipe(e, f, _)        => Some(f -> e)
      case _                          => None
    passed.filter((f, _) => builds(f)) match
      case Some((_, e))   => built(e, build).map(returns(e) ++ _)
      case _ if builds(t) => None
      case _              => Trees.children(t).flatTraverse(built(_, build))
