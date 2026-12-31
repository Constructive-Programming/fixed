package fixed.typer

import fixed.ast.*
import fixed.core.SymbolicTerm

/** What the tree of a signature says by its form alone, before any name in it is looked up ([[Namer]]). */
private[typer] object Written:

  /** Whether `fn` makes a capability: nothing calls it when the program runs. */
  def generates(fn: Trees.FnLike): Boolean =
    fn.returnType.exists { case _: Trees.CapType => true; case _ => false }

  /** The calls that the cap-generating function `fn` is made from: those whose sum ends its body. */
  def madeFrom(fn: Trees.FnLike): List[Trees.RefinementCall] = fn.body.flatMap(summands).getOrElse(Nil)

  private def summands(t: Tree): Option[List[Trees.RefinementCall]] = Trees.bare(t) match
    case Trees.Block(ts, _)                            => ts.lastOption.flatMap(summands)
    case Trees.BinOp(Trees.BinOperator.Add, a, b, _)   => summands(a).zip(summands(b)).map(_ ++ _)
    case Trees.Apply(Trees.Ident(name, _), args, span) => Some(List(Trees.RefinementCall(name, args, span)))
    case _                                             => None

  def selfType(t: Tree): Boolean = t match
    case _: Trees.SelfType => true
    case _                 => false

  def primitive(t: Tree): Boolean = t match
    case _: Trees.PrimitiveType => true
    case _                      => false

  def refines(t: Tree): Boolean = t match
    case _: Trees.RefinementCall => true
    case _                       => false

  /** A summand of `extends` without its merge items, which [[Namer]] reported. */
  def withoutMerges(t: Tree): Tree = t match
    case a: Trees.AdaptedCap =>
      a.copy(items = a.items.filter { case i: Trees.AdaptItem => i.merge.isEmpty; case _ => true })
    case other => other

  /** The literal `tree` as a term, if it is one. */
  def literalTerm(tree: Tree): Option[SymbolicTerm] = tree match
    case Trees.IntLit(v, _)                                                            => Some(SymbolicTerm.LitInt(v))
    case Trees.FloatLit(v, _)                                                          => Some(SymbolicTerm.LitFloat(v))
    case Trees.UnaryOp(Trees.UnaryOperator.Neg, e: (Trees.IntLit | Trees.FloatLit), _) =>
      literalTerm(e).collect {
        case SymbolicTerm.LitInt(v)   => SymbolicTerm.LitInt(-v)
        case SymbolicTerm.LitFloat(v) => SymbolicTerm.LitFloat(-v)
      }
    case Trees.BoolLit(v, _)   => Some(SymbolicTerm.LitBool(v))
    case Trees.StringLit(v, _) => Some(SymbolicTerm.LitString(v))
    case Trees.CharLit(v, _)   => Some(SymbolicTerm.LitChar(v))
    case _                     => None

  /** The effects that a `with` clause or its row names. */
  def effectList(row: Tree): List[Tree] = row match
    case Trees.WithClause(r, _)      => effectList(r)
    case Trees.EffectRow(effects, _) => effects
    case single                      => List(single)
