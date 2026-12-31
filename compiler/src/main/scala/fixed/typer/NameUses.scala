package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.source.Span

/** The replacement of names where they are used, before the names are indexed: a parameter, a `let`, a nested function
  * or a pattern hides a name as it hides a function.
  */
abstract private[fixed] class NameUses:

  /** What stands for a use of `name` at `at`; `None` where it stays. */
  protected def replacement(name: String, at: Span): Option[Tree]

  /** `t` where the names `hidden` are bound to something else. */
  def in(t: Tree, hidden: Set[String]): Tree =
    def under(names: Iterable[String]) = Trees.mapChildren(t)(in(_, hidden ++ names))
    t match
      case Trees.Ident(n, at) if !hidden(n) => replacement(n, at).getOrElse(t)
      case Trees.Block(stmts, at)           => Trees.Block(sequence(stmts, hidden), at)
      case Trees.DoExpr(stmts, at)          => Trees.DoExpr(sequence(stmts, hidden), at)
      case f: Trees.FnLike                  => under(f.params.map(_.name))
      case l: Trees.LambdaExpr              => under(l.params.map(_.name))
      case f: Trees.ForallExpr              => under(f.binders.map(_.name))
      case a: Trees.TypeAlias               => under(a.valueParams.map(_.name))
      case c: Trees.MatchCase               => under(Patterns.binders(c.pattern))
      case o: Trees.OperationClause         => under(o.params.flatMap(Patterns.binders))
      case r: Trees.ReturnClause            => under(Patterns.binders(r.param))
      case c: Trees.CapDecl                 => under((c.valueParams ++ c.ofParams ++ c.body).flatMap(NameUses.declared))
      case d: Trees.DataDecl      => under((d.ofParams ++ d.variants.flatMap(_.fields)).flatMap(NameUses.declared))
      case e: Trees.EffectDecl    => under(e.members.flatMap(NameUses.declared))
      case s: Trees.SatisfiesDecl => under(s.mappings.flatMap(NameUses.declared))
      case _                      => under(Nil)

  /** Statements in order: each name one binds is hidden in those after it, a nested function's in its body too. */
  private def sequence(stmts: List[Tree], hidden: Set[String]): List[Tree] =
    stmts.foldLeft((List.empty[Tree], hidden)) { case ((done, hidden), s) =>
      val (within, after) = s match
        case f: Trees.FnDecl        => (hidden + f.name, hidden + f.name)
        case Trees.LetExpr(p, _, _) => (hidden, hidden ++ Patterns.binders(p))
        case Trees.DoBind(p, _, _)  => (hidden, hidden ++ Patterns.binders(p))
        case _                      => (hidden, hidden)
      (in(s, within) :: done, after)
    }._1.reverse

private[fixed] object NameUses:

  /** The names of values that `t` uses and does not bind. */
  def free(t: Tree): Set[String] =
    val found = scala.collection.mutable.Set.empty[String]
    val uses = new NameUses:
      protected def replacement(n: String, at: Span): Option[Tree] =
        found += n
        None
    val _ = uses.in(t, Set.empty)
    found.toSet

  /** The name that declaration `t` gives a value. */
  def declared(t: Tree): Option[String] =
    t match
      case f: Trees.FnLike => Some(f.name)
      case b: Trees.Binder => Some(b.name)
      case _               => None

  /** `t` with `to` for each use of `name`. */
  def renamed(t: Tree, name: String, to: String): Tree =
    val uses = new NameUses:
      protected def replacement(n: String, at: Span): Option[Tree] = Option.when(n == name)(Trees.Ident(to, at))
    uses.in(t, Set.empty)
