package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.*
import fixed.typer.Ranges.{bounded, checkArrays, unproved}
import fixed.util.{DiagCode, Diagnostic, Severity}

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
    * primitive type, or `arg` is of an integer type, or its type is not known yet (`open`) and it is not written as a
    * float. A data type that satisfies `Numeric` takes literals too, in an order of its own, and so may a type parameter,
    * whatever laws its bound has.
    */
  def number(s: TyperState, ty: Type, arg: Tree, open: Boolean): Boolean = (ty, Trees.bare(arg)) match
    case (_: Type.PrimType, _)  => true
    case (_, _: Trees.FloatLit) => false
    case _                      => open || s.typeOf(arg).exists(integer)

  /** The variable that is the type of `arg` for a type parameter `ty`, taken as `i64` ([[checkOpen]]). */
  def open(s: TyperState, ty: Type, arg: Tree): Option[(Int, fixed.prover.VarType)] =
    s.typeOf(arg).filter(_ => typeParam(s, ty)).collect { case Type.TypeVar(v) => v -> fixed.prover.VarType.I64 }

  /** The `E107` that [[checkOpen]] reports where `arg`, of an open type, is not what the proof of `on` took. */
  def later(s: TyperState, arg: Tree, constant: Boolean, on: String): TyperState =
    val message = s"$on is not proved here: the type of the argument was not known where the proof needs it"
    val d = Diagnostic(Severity.Error, DiagCode.E107, arg.span, message, Some("write the type where the value is"))
    s.copy(openArgs = (arg, constant, d) :: s.openArgs)

  /** The integer literals that the value of `a` is computed from and whose type is not known yet. */
  def literals(s: TyperState, a: Tree): List[Tree] = Trees.bare(a) match
    case l: Trees.IntLit         => List(l).filter(s.typeOf(_).exists { case _: Type.TypeVar => true; case _ => false })
    case Trees.UnaryOp(_, x, _)  => literals(s, x)
    case Trees.BinOp(_, x, y, _) => literals(s, x) ++ literals(s, y)
    case Trees.Ascribed(x, _, _) => literals(s, x)
    case _                       => Nil

  /** An invariant of `data` was proved of the literals `on` as integers: `E111` for one that is then of no integer type. */
  def assumed(s: TyperState, data: SymbolId, on: List[Tree]): TyperState =
    val message = s"an invariant of `${s.symbols(data).name}` is shown here only of a literal of an integer type"
    s.copy(openArgs =
      on.map(l => (l, true, Diagnostic(Severity.Error, DiagCode.E111, l.span, message, None))) ++ s.openArgs
    )

  private def integer(t: Type): Boolean = t match
    case Type.PrimType(n) => bounded(n).isDefined
    case _                => false

  /** `E107` for each argument that a proof took as an `i64` ([[TyperState.openArgs]]) and that is not, nor a constant of
    * another type of integers; and for each refinement that nothing establishes ([[SymbolTable.unestablished]]).
    */
  def checkOpen(s0: TyperState): TyperState =
    val s = checkArrays(s0)
    val told = s.openArgs.reverse.filterNot((arg, constant, _) =>
      s.typeOf(arg).exists(t => t == Type.PrimType("i64") || constant && integer(t))
    ).map(_._3).distinct.foldLeft(s)(unproved)
    s.symbols.trusted.distinct.reverse.foldLeft(told) { case (si, (r, at)) =>
      unproved(si, at, s"refinement ${s.symbols.render(r)} on a type parameter is not proved here: ${Namer.places}")
    }
