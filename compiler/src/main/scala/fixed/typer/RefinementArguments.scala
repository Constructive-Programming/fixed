package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.*
import fixed.diagnostics.DiagCode
import fixed.prover.{Obligation, Term}
import fixed.source.Span
import fixed.typer.Namer.Ctx

/** Resolve the parameters and fold the constant arithmetic of a refinement argument. */
private[typer] object RefinementArguments:
  /** Arithmetic in an argument of a refinement (`spec/type_system.md` Rule 6.3.3): of integer literals it is one, any
    * other stands as written, for the prover.
    */
  private def arithmetic(c: Ctx, op: Trees.BinOperator, a: Tree, b: Tree, span: Span): (Ctx, Option[SymbolicTerm]) =
    import SymbolicTerm.{LitInt, Op}
    def operand(ci: Ctx, t: Tree) = symbolicTerm(ci, t) match
      case (cj, Some(v)) if !whole(cj, v) =>
        (cj.error(DiagCode.T005, t.span, "arithmetic in a refinement argument is on integers"), None)
      case other => other
    val (c1, x) = operand(c, a)
    val (c2, y) = operand(c1, b)
    val divides = op == Trees.BinOperator.Div || op == Trees.BinOperator.Mod
    x.zip(y).fold((c2, None)) {
      case (_, LitInt(w)) if divides && w == 0 =>
        (c2.error(DiagCode.T025, span, "constant arithmetic: division by zero"), None)
      case (LitInt(v), LitInt(w)) =>
        (
          c2,
          Obligation.constant(Conditions.arithmetic(Conditions.operators(op))(
            Term.Const(v),
            Term.Const(w)
          )).map(LitInt(_))
        )
      case (_, _: (SymbolicTerm.BoundVar | Op)) if divides =>
        (c2.error(DiagCode.T005, b.span, "a refinement argument divides by a constant only"), None)
      case (v, w) => (c2, Some(Op(Conditions.operators(op), v, w)))
    }

  /** Whether `v` is a whole number: a literal, arithmetic, or a parameter of an integer type. */
  private def whole(c: Ctx, v: SymbolicTerm): Boolean = v match
    case _: (SymbolicTerm.LitInt | SymbolicTerm.Op) => true
    case SymbolicTerm.BoundVar(p)                   => Members.expandAliases(c.table, List(c.table(p).info)).exists {
        case Type.PrimType(n) => fixed.prover.VarType.integer(n).isDefined
        case _                => false
      }
    case _ => false

  /** A refinement-call argument as a symbolic term. */
  def symbolicTerm(c: Ctx, tree: Tree): (Ctx, Option[SymbolicTerm]) =
    Trees.bare(tree) match
      case _ if literalTerm(Trees.bare(tree)).isDefined => (c, literalTerm(Trees.bare(tree)))
      case Trees.Ident(name, span)                      =>
        c.resolve(name, span, "value")(identity) match
          case (c1, Some(id)) if !Set(SymKind.ValueParam, SymKind.Local)(c1.table(id).kind) =>
            (c1.error(DiagCode.T005, span, s"refinement argument $name is not a parameter"), None)
          case (c1, id) => (c1, id.map(SymbolicTerm.BoundVar(_)))
      case Trees.BinOp(op, a, b, span) if Conditions.operators.contains(op) => arithmetic(c, op, a, b, span)
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, span)                  =>
        arithmetic(c, Trees.BinOperator.Sub, Trees.IntLit(0, span), a, span)
      case other =>
        val what = "refinement argument must be a literal, a parameter or arithmetic on these"
        (c.error(DiagCode.T005, other.span, what), None)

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
