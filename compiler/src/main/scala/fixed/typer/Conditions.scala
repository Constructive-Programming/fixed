package fixed.typer

import fixed.ast.{IntLiteral, Tree, Trees}
import fixed.core.Arithmetic
import fixed.prover.{CmpOp, Formula, Term, VarType}

/** The operators of a condition as the prover has them. */
object Conditions:
  /** The comparison operators of Fixed and the prover's. */
  val comparison: Map[Trees.BinOperator, CmpOp] =
    import Trees.BinOperator as B
    Map(B.Eq -> CmpOp.Eq, B.Neq -> CmpOp.Neq, B.Lt -> CmpOp.Lt, B.Le -> CmpOp.Le, B.Gt -> CmpOp.Gt, B.Ge -> CmpOp.Ge)

  /** The arithmetic operators of Fixed as a type has them. */
  val inType: Map[Trees.BinOperator, Arithmetic] =
    import Trees.BinOperator as B
    import Arithmetic.*
    Map(B.Add -> Add, B.Sub -> Sub, B.Mul -> Mul, B.Div -> Div, B.Mod -> Mod)

  /** The arithmetic operators of a type as the prover has them. */
  def term(op: Arithmetic): (Term, Term) => Term = op match
    case Arithmetic.Add => Term.Add.apply
    case Arithmetic.Sub => Term.Sub.apply
    case Arithmetic.Mul => Term.Mul.apply
    case Arithmetic.Div => Term.Div.apply
    case Arithmetic.Mod => Term.Mod.apply

  /** The arithmetic operators of Fixed and the prover's. */
  val arithmetic: Map[Trees.BinOperator, (Term, Term) => Term] = inType.map((b, op) => b -> term(op))

  /** The position `x` is one below `n`. */
  def placed(n: Term, x: Term): List[Formula] =
    List(Formula.Cmp(CmpOp.Ge, x, RangeGoal.zeroC), Formula.Cmp(CmpOp.Lt, x, n))

  /** `v` is a value of the type `vt`. */
  def inRange(v: Term, vt: VarType): Formula =
    Formula.And(Formula.Cmp(CmpOp.Ge, v, Term.Const(vt.lo)), Formula.Cmp(CmpOp.Le, v, Term.Const(vt.hi)))

  /** `a && b`, `a || b` and `a implies b`: the operands, and the formula the connective makes of theirs. */
  object Connective:
    def unapply(e: Tree): Option[(Tree, Tree, (Formula, Formula) => Formula)] = e match
      case Trees.BinOp(Trees.BinOperator.And, a, b, _) => Some((a, b, Formula.And(_, _)))
      case Trees.BinOp(Trees.BinOperator.Or, a, b, _)  => Some((a, b, Formula.Or(_, _)))
      case Trees.Implies(a, b, _)                      => Some((a, b, Formula.Implies(_, _)))
      case _                                           => None

  /** A literal as a constant, or a name as what `named` makes of it; `None` for any other tree. */
  def leaf(e: Tree)(named: String => Either[String, Term]): Option[Either[String, Term]] = e match
    case IntLiteral(v)     => Some(Right(Term.Const(v)))
    case Trees.Ident(n, _) => Some(named(n))
    case _                 => None
