package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.*
import fixed.typer.Ranges.{bounded, unproved}

/** Refinements among the bounds of a type parameter (`spec/effects.md` Rule E3.6.e.12): what the type of the argument
  * admits, where [[Ranges]] proves one at a call.
  */
private[typer] object TypeParamRefinements:

  /** `a` names a parameter that has refinement `r` itself (`spec/type_system.md` Rule 6.3.1), with the parameters that `r`
    * names standing for the bindings that `args` passes. It holds of a type parameter, whose values the prover does not
    * read.
    */
  def stands(s: TyperState, r: Type.RefinementType, args: List[Argument], a: Tree)(using ctx: Context) =
    val passed = r.valueArgs.map {
      case SymbolicTerm.BoundVar(q) =>
        args.collectFirst { case (`q`, Trees.Ident(n, _), scope) => scope.get(n) }.flatten.map(SymbolicTerm.BoundVar(_))
      case literal => Some(literal)
    }
    a match
      case Trees.Ident(n, _) if passed.forall(_.isDefined) =>
        ctx.lookup(n).exists(s.symbols.refinementsOf(_).contains(r.copy(valueArgs = passed.flatten)))
      case _ => false

  def typeParam(s: TyperState, t: Type): Boolean = t match
    case Type.TypeRef(p, _) => s.symbols(p).kind == SymKind.TypeParam
    case _: Type.IsBound    => true
    case _                  => false

  /** Whether the integers of the prover are the values of `arg`, passed for a `ty`, and their order its order: `ty` is a
    * primitive type, or `arg` is of an integer type. A data type that satisfies `Numeric` takes literals too, in an order
    * of its own, and so may a type parameter, whatever laws its bound has.
    */
  def number(s: TyperState, ty: Type, arg: Tree): Boolean = ty match
    case _: Type.PrimType => true
    case _                => s.typeOf(arg).exists(integer)

  /** Whether the value of `a` is computed from an integer literal that is not known to be of an integer type. */
  def unknownLiteral(s: TyperState, a: Tree): Boolean = Trees.bare(a) match
    case l: Trees.IntLit         => !s.typeOf(l).exists(integer)
    case Trees.UnaryOp(_, x, _)  => unknownLiteral(s, x)
    case Trees.BinOp(_, x, y, _) => unknownLiteral(s, x) || unknownLiteral(s, y)
    case Trees.Ascribed(x, _, _) => unknownLiteral(s, x)
    case _                       => false

  private def integer(t: Type): Boolean = t match
    case Type.PrimType(n) => bounded(n).isDefined
    case _                => false

  /** `E107` for each refinement that nothing establishes ([[SymbolTable.unestablished]]). */
  def checkTrusted(s: TyperState): TyperState =
    s.symbols.trusted.distinct.reverse.foldLeft(s) { case (si, (r, at)) =>
      unproved(si, at, s"refinement ${s.symbols.render(r)} on a type parameter is not proved here: ${Namer.places}")
    }
