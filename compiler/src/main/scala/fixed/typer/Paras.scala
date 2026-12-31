package fixed.typer

import fixed.ast.*
import fixed.ast.Trees.*
import fixed.core.Type
import fixed.source.Span

/** The two forms of a derived `para` (`spec/type_system.md` Rule 7.4.g). As the rule is written, a callback gets a
  * function for each recursive field, and the field is folded where the callback calls it. Where every callback calls
  * each of these on every path, the call is one of `$para`, whose callbacks get the results themselves: it builds no
  * function, and folds linear data in two loops.
  */
private[fixed] object Paras:

  /** How each recursive field reaches a callback of a derived fold: as its result, as it is with its result, or as it is
    * with the function that gives its result.
    */
  enum Form(val method: String):
    case Fold extends Form("fold")
    case Eager extends Form("$para")
    case Lazy extends Form("para")

  def form(method: String): Option[Form] = Form.values.find(_.method == method)

  /** The places of the parameters of each callback that stand for a function of a recursive field. */
  type Results = List[Set[Int]]

  /** `tree` with the calls of `eager` as calls of `$para`. */
  def apply(tree: Tree, eager: Map[Span, Results]): Tree =
    if eager.isEmpty then tree
    else
      Trees.mapChildren(tree)(apply(_, eager)) match
        case MethodCall(on, Form.Lazy.method, Some(args), at) if eager.contains(at) =>
          MethodCall(on, Selection(Form.Eager.method, Some(args.zip(eager(at)).map(taken(_, _)))), at)
        case other => other

  /** The calls of `para` in `tree` that may be calls of `$para`: with callbacks that call each function on every path and
    * use it for nothing else. A callback has no effect but the arithmetic ones, since those of the fields come first.
    */
  def eager(tree: Tree, typed: TyperState): Map[Span, Results] =
    Trees.subtrees(tree).collect(Function.unlift {
      case m @ MethodCall(_, Form.Lazy.method, Some(args), at) =>
        typed.types.resolution(m).collect { case Resolution.DerivedFold(data, Form.Lazy) =>
          at -> typed.symbols.variantsOf(data).toList.map { v =>
            typed.symbols.fieldsOf(v.id).toList.foldLeft((0, Set.empty[Int])) { case ((i, found), f) =>
              if Members.foldedSelf(typed.symbols, data, f.info, Type.UnitType) == f.info then (i + 1, found)
              else (i + 2, found + (i + 1))
            }._2
          }
        }.filter((_, results) =>
          results.sizeCompare(args) == 0 &&
            args.zip(results).forall((a, r) => !typed.typeOf(a).exists(Unfolding.loud(typed, _)) && calls(a, r))
        )
      case _ => None
    }).toMap

  private val result = "$result"

  private object Result:
    def unapply(t: Tree): Option[Span] =
      t match
        case Apply(Ident(`result`, _), Nil, at) => Some(at)
        case _                                  => None

  private def calls(callback: Tree, results: Set[Int]): Boolean =
    callback match
      case l: LambdaExpr => results.forall { i =>
          l.params.lift(i).exists { p =>
            val body = NameUses.renamed(l.body, p.name, result)
            p.typeAnn.isEmpty && certain(body) && only(body)
          }
        }
      case _ => results.isEmpty

  /** Whether each evaluation of `t` calls the function. */
  private def certain(t: Tree): Boolean =
    t match
      case Result(_)                                          => true
      case IfExpr(c, a, b, _)                                 => certain(c) || certain(a) && certain(b)
      case MatchExpr(on, cases, _)                            => certain(on) || cases.map(_.body).forall(certain)
      case BinOp(BinOperator.And | BinOperator.Or, a, _, _)   => certain(a)
      case Implies(a, _, _)                                   => certain(a)
      case _: (LambdaExpr | FnLike | HandleExpr | ForallExpr) => false
      case _                                                  => Trees.children(t).exists(certain)

  /** Whether `t` uses the function for nothing but calls. */
  private def only(t: Tree): Boolean =
    t match
      case Result(_)          => true
      case Ident(`result`, _) => false
      case _                  => Trees.children(t).forall(only)

  /** `callback` with the result for each call of the function that gives it. */
  private def taken(callback: Tree, results: Set[Int]): Tree =
    callback match
      case l: LambdaExpr => l.copy(body = results.flatMap(l.params.lift(_)).foldLeft(l.body) { (body, p) =>
          def in(t: Tree): Tree =
            t match
              case Result(at) => Ident(p.name, at)
              case _          => Trees.mapChildren(t)(in)
          in(NameUses.renamed(body, p.name, result))
        })
      case other => other
