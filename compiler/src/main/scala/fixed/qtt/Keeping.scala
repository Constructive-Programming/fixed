package fixed.qtt

import fixed.ast.{Tree, Trees}
import fixed.core.Type
import fixed.typer.NameUses

/** Which closures that read an owner a value keeps. None may outlive the owner (`spec/quantities.md` Rule Q7.6). A
  * value made by a call keeps the closures that the call was given, if its type has room for one.
  */
final private[qtt] class Keeping(types: Types, typeOf: Tree => Option[Type], expanded: Tree => Tree):
  import Keeping.{Known, Names, Reads}

  /** The closure that reads the owner `name`, bound at `binder`, in the value of `scope`. */
  def closure(scope: Tree, binder: Tree, name: String): Option[Tree] =
    val owner: Names = Map(name -> Known(Some(binder), Map.empty))
    val kept: Reads = expanded(scope) match
      case Trees.Block(stmts, _)    => block(stmts, Map.empty, Some(binder))
      case Trees.DoExpr(stmts, _)   => block(stmts, Map.empty, Some(binder))
      case c: Trees.MatchCase       => value(c.body, owner)
      case c: Trees.OperationClause => value(c.body, owner)
      case c: Trees.ReturnClause    => value(c.body, owner)
      case l: Trees.LambdaExpr      => value(l.body, owner)
      case f: Trees.FnLike          => f.body.fold(Map.empty)(value(_, owner))
      case _                        => Map.empty
    kept.get(binder)

  /** The statements of a block. The owner bound at `binder` is known from the `let` that binds it on. */
  private def block(stmts: List[Tree], names: Names, binder: Option[Tree]): Reads =
    val known = stmts.foldLeft(names) { (at, s) =>
      s match
        case Trees.LetExpr(p, init, _) => bound(p, value(init, at), at, binder)
        case Trees.DoBind(p, e, _)     => bound(p, value(e, at), at, binder)
        case f: Trees.FnDecl           => at.updated(f.name, Known(None, captured(f, at)))
        case _                         => at
    }
    stmts.lastOption.fold(Map.empty)(value(_, known))

  /** `names` inside pattern `p`, which takes apart a value that keeps `kept`. */
  private def bound(p: Tree, kept: Reads, names: Names, binder: Option[Tree] = None): Names =
    Trees.subtrees(p).collect { case b: Trees.BinderPat => b }.foldLeft(names) { (at, b) =>
      at.updated(b.name, Known(binder.filter(_ eq b), part(b, kept)))
    }

  /** What of `kept` the part of a value that `b` names may keep. */
  def part(b: Tree, kept: Reads): Reads = if typeOf(b).forall(types.keepsClosure) then kept else Map.empty

  /** The owners that a closure or local function `f` reads, and those of the closures it reads. */
  def captured(f: Tree, names: Names): Reads =
    if names.isEmpty then Map.empty
    else
      names.view.filterKeys(NameUses.free(f)).values.foldLeft(Map.empty: Reads)((all, n) =>
        all ++ n.reads ++ n.owner.map(_ -> f)
      )

  /** The closures anywhere in `t`, which an operation in it may hand to a clause. */
  def within(t: Tree, names: Names): Reads =
    if names.isEmpty then Map.empty
    else
      Trees.subtrees(t).foldLeft(Map.empty: Reads) { (all, s) =>
        s match
          case l: Trees.LambdaExpr => all ++ captured(l, names)
          case f: Trees.FnDecl     => all ++ captured(f, names)
          case Trees.Ident(n, _)   => all ++ names.get(n).fold(Map.empty)(_.reads)
          case _                   => all
      }

  def value(t: Tree, names: Names): Reads =
    def all(ts: List[Tree]) = ts.foldLeft(Map.empty: Reads)((kept, e) => kept ++ value(e, names))
    if names.isEmpty then Map.empty
    else
      expanded(t) match
        case Trees.Ident(n, _)                          => names.get(n).fold(Map.empty)(_.reads)
        case l: Trees.LambdaExpr                        => captured(l, names)
        case Trees.Ascribed(e, _, _)                    => value(e, names)
        case _ if !typeOf(t).forall(types.keepsClosure) => Map.empty
        case Trees.Block(stmts, _)                      => block(stmts, names, None)
        case Trees.DoExpr(stmts, _)                     => block(stmts, names, None)
        case Trees.IfExpr(_, a, b, _)                   => all(List(a, b))
        case m: Trees.MatchExpr                         =>
          val kept = value(m.scrutinee, names)
          m.cases.foldLeft(Map.empty: Reads)((all, c) => all ++ value(c.body, bound(c.pattern, kept, names)))
        case h: Trees.HandleExpr =>
          val kept = value(h.subject, names)
          val handed = within(h.subject, names)
          h.operationClauses.foldLeft(h.returnClause.fold(kept)(r => value(r.body, bound(r.param, kept, names)))) {
            (all, c) => all ++ value(c.body, c.params.foldLeft(names)((at, p) => bound(p, handed, at)))
          }
        case other => all(Trees.children(other))

private[qtt] object Keeping:

  /** The owners, by what binds them, that the closures a value keeps read, each with one that does. */
  type Reads = Map[Tree, Tree]

  /** What a name stands for: an owner, a value that keeps closures, or both. */
  final case class Known(owner: Option[Tree], reads: Reads)

  type Names = Map[String, Known]
