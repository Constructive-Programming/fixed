package fixed.qtt

import fixed.ast.{Tree, Trees}
import fixed.core.Type
import fixed.typer.NameUses

/** Which closure that reads an owner the value of a scope keeps: one that outlives the owner, which is cleaned where
  * the scope ends (`spec/quantities.md` Rule Q7.6). A value made by a call keeps the closures that the call was given,
  * if its type has room for one.
  *
  * ponytail: a closure given to an abort, or called after an explicit release of what it reads, is not followed. That
  * needs the closure to be a borrower in the live state of the walk.
  */
final private[qtt] class Keeping(types: Types, typeOf: Tree => Option[Type], expanded: Tree => Tree):

  /** What a name stands for: the owner itself (`None`), or a value that keeps a closure that reads it. */
  private type Names = Map[String, Option[Tree]]

  /** The closure that reads the owner `name`, bound at `binder`, in the value of `scope`. */
  def closure(scope: Tree, binder: Tree, name: String): Option[Tree] =
    val owner: Names = Map(name -> None)
    expanded(scope) match
      case Trees.Block(stmts, _)    => block(stmts, Map.empty, binder)
      case Trees.DoExpr(stmts, _)   => block(stmts, Map.empty, binder)
      case c: Trees.MatchCase       => value(c.body, owner)
      case c: Trees.OperationClause => value(c.body, owner)
      case c: Trees.ReturnClause    => value(c.body, owner)
      case l: Trees.LambdaExpr      => value(l.body, owner)
      case f: Trees.FnLike          => f.body.flatMap(value(_, owner))
      case _                        => None

  /** The statements of a block. The owner is known from the `let` that binds it on. */
  private def block(stmts: List[Tree], names: Names, binder: Tree): Option[Tree] =
    val known = stmts.foldLeft(names) { (at, s) =>
      s match
        case Trees.LetExpr(p, init, _) => bound(p, value(init, at), at, binder)
        case Trees.DoBind(p, e, _)     => bound(p, value(e, at), at, binder)
        case f: Trees.FnDecl           => at - f.name ++ captured(f, at).map(c => f.name -> Some(c))
        case _                         => at
    }
    stmts.lastOption.flatMap(value(_, known))

  /** `names` inside pattern `p`, which takes apart a value that keeps `kept`. */
  private def bound(p: Tree, kept: Option[Tree], names: Names, binder: Tree): Names =
    Trees.subtrees(p).collect { case b: Trees.BinderPat => b }.foldLeft(names) { (at, b) =>
      if b eq binder then at + (b.name -> None)
      else at - b.name ++ kept.filter(_ => typeOf(b).forall(types.keepsClosure)).map(c => b.name -> Some(c))
    }

  /** A closure or local function `f`, if it reads the owner; the one that does, if it reads another closure. */
  private def captured(f: Tree, names: Names): Option[Tree] =
    val read = names.view.filterKeys(NameUses.free(f)).values.toList
    if read.contains(None) then Some(f) else read.flatten.headOption

  private def value(t: Tree, names: Names): Option[Tree] =
    def first(ts: List[Tree]) = ts.iterator.flatMap(value(_, names)).nextOption()
    if names.isEmpty then None
    else
      expanded(t) match
        case Trees.Ident(n, _)                          => names.get(n).flatten
        case l: Trees.LambdaExpr                        => captured(l, names)
        case Trees.Ascribed(e, _, _)                    => value(e, names)
        case _ if !typeOf(t).forall(types.keepsClosure) => None
        case Trees.Block(stmts, _)                      => block(stmts, names, t)
        case Trees.DoExpr(stmts, _)                     => block(stmts, names, t)
        case Trees.IfExpr(_, a, b, _)                   => first(List(a, b))
        case m: Trees.MatchExpr                         =>
          val kept = value(m.scrutinee, names)
          m.cases.iterator.flatMap(c => value(c.body, bound(c.pattern, kept, names, t))).nextOption()
        case h: Trees.HandleExpr =>
          val kept = value(h.subject, names)
          val returned = h.returnClause.fold(kept)(r => value(r.body, bound(r.param, kept, names, t)))
          returned.orElse(h.operationClauses.iterator.flatMap { c =>
            value(c.body, c.params.foldLeft(names)((at, p) => bound(p, None, at, t)))
          }.nextOption())
        case other => first(Trees.children(other))
