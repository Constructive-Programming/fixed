package fixed.qtt

import fixed.CompilationUnit
import fixed.ast.Trees
import fixed.core.{Phase, SymKind, SymbolId, Type}
import fixed.typer.{Resolution, TyperPhase}
import fixed.util.{DiagCode, Diagnostic, Severity}

/** The notice `W111` (`spec/memory_management.md` Rule MM5.5.a): a `clone` whose result is only
  * read where it is made. The compiler honours every `clone` with a heap cell; where the result is
  * only read (a field read or a `match` that binds no whole value) in the function that makes it,
  * the program could have named the receiver instead and let the compiler place it. Two shapes:
  * `let q = p.clone()` with every later use of `q` in the block a read, and a read of
  * `p.clone()` itself, with at least one read. A use in a lambda or a nested `fn`, a block that
  * binds the name again, a receiver of parameter type and a type whose `clone` has a written body
  * (which may return another value) give no notice.
  */
object CloneNotice extends Phase:
  def run(unit: CompilationUnit): CompilationUnit =
    unit.tree.fold(unit)(t => unit.report(Notices(unit).of(t).sortBy(_.span.start)))

final private class Notices(unit: CompilationUnit):
  private type Tree = fixed.ast.Tree

  def of(t: Tree): List[Diagnostic] =
    Trees.subtrees(t).flatMap {
      case Trees.Block(stmts, _) => stmts.tails.toList.flatMap(named)
      case t => readOf(t).flatMap(cloneOf).map(c => notice(c, "its result is only read", receiver(c)))
    }

  /** `let q = p.clone()` followed by `rest` that only reads `q`. */
  private def named(stmts: List[Tree]): Option[Diagnostic] =
    stmts match
      case Trees.LetExpr(Trees.BinderPat(q, _), init, _) :: rest =>
        cloneOf(init).filter(_ => onlyRead(q, rest.flatMap(Trees.subtrees))).map { c =>
          notice(c, s"`$q` is only read in this function", s"let $q = ${receiver(c)}")
        }
      case _ => None

  /** Whether every occurrence of `q` in `trees` is read, none is in a lambda or a nested `fn`, and none binds `q` again. */
  private def onlyRead(q: String, trees: List[Tree]): Boolean =
    val named = (t: Tree) =>
      t match
        case Trees.Ident(`q`, _) => true
        case _                   => false
    val reads = trees.flatMap(readOf).filter(named)
    val closed = trees.collect {
      case l: Trees.LambdaExpr => l.body
      case f: Trees.FnDecl     => f
    }.flatMap(Trees.subtrees)
    val rebound = trees.exists {
      case Trees.BinderPat(`q`, _) => true
      case b: Trees.Binder         => b.name == q
      case p: Trees.LambdaParam    => p.name == q
      case _                       => false
    }
    reads.nonEmpty && !rebound && !closed.exists(named) && trees.filter(named).forall(o => reads.exists(_ eq o))

  /** The value `t` reads: the receiver of a field read, or the scrutinee of a `match` no case of which binds it whole. */
  private def readOf(t: Tree): Option[Tree] =
    t match
      case m: Trees.MethodCall if m.args.isEmpty && unit.resolutionOf(m).forall(field) => Some(m.receiver)
      case Trees.MatchExpr(s, cases, _) if !cases.exists(c => whole(c.pattern))        => Some(s)
      case _                                                                           => None

  private def field(r: Resolution): Boolean =
    r match
      case _: Resolution.Field => true
      case _                   => false

  private def whole(p: Tree): Boolean =
    p match
      case _: Trees.BinderPat => true
      case _                  => false

  /** `t` if it is a call of the prelude's `Clone.clone` that returns its receiver: on a scalar or on
    * a data type whose `clone` is derived.
    */
  private def cloneOf(t: Tree): Option[Trees.MethodCall] =
    t match
      case m: Trees.MethodCall if m.method == "clone" && m.args.forall(_.isEmpty) && derived(m.receiver) =>
        unit.resolutionOf(m).collect {
          case Resolution.CapMember(cap, _) if unit.symbols.preludeName(cap) == "Clone" => m
        }
      case _ => None

  private def derived(receiver: Tree): Boolean =
    unit.typeOf(receiver).exists {
      case Type.TypeRef(id, _) => unit.symbols(id).kind == SymKind.Data && !written(id)
      case Type.PrimType(_)    => true
      case _                   => false
    }

  /** The data types whose `satisfies Clone`, the program's or the prelude's, gives `clone` a body. */
  private lazy val written: Set[SymbolId] =
    val own = unit.tree.toList.flatMap {
      case Trees.CompilationUnit(items, _) => items
      case _                               => Nil
    }
    val prelude = TyperPhase.preludeSatisfactions
    (for
      case d @ Trees.SatisfiesDecl(name, Trees.CapRef("Clone", _, _), methods, _) <- prelude ++ own
      case m: Trees.InstanceMethod <- methods if m.name == "clone" && m.body.isDefined
      id <- unit.symbols.scopeFor(prelude.exists(_ eq d)).get(name)
    yield id).toSet

  private def text(t: Tree): String = unit.source.content.substring(t.span.start, t.span.end)

  /** The receiver of `c` as written, on one line: a span ends at the next token, past any `.`,
    * line comment and line break that follow the receiver.
    */
  private def receiver(c: Trees.MethodCall): String =
    text(c.receiver).replaceAll("//[^\n]*", " ").replaceAll("\\s+", " ").trim.stripSuffix(".").trim

  private def notice(c: Trees.MethodCall, why: String, instead: String): Diagnostic =
    Diagnostic(
      Severity.Warning,
      DiagCode.W111,
      c.span,
      s"`clone` not needed: $why",
      Some(s"write `$instead`: `clone` always makes a heap cell, and nothing here needs one")
    )
