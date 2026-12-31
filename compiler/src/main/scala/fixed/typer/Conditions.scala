package fixed.typer

import fixed.ast.{IntLiteral, Tree, Trees}
import fixed.core.ArithmeticOp
import fixed.prover.{CmpOp, Formula, Term}

/** The operators of a condition as the prover has them. */
object Conditions:
  val operators: Map[Trees.BinOperator, ArithmeticOp] =
    import Trees.BinOperator as B
    Map(
      B.Add -> ArithmeticOp.Add,
      B.Sub -> ArithmeticOp.Sub,
      B.Mul -> ArithmeticOp.Mul,
      B.Div -> ArithmeticOp.Div,
      B.Mod -> ArithmeticOp.Mod
    )

  def arithmetic(op: ArithmeticOp): (Term, Term) => Term = op match
    case ArithmeticOp.Add => Term.Add.apply
    case ArithmeticOp.Sub => Term.Sub.apply
    case ArithmeticOp.Mul => Term.Mul.apply
    case ArithmeticOp.Div => Term.Div.apply
    case ArithmeticOp.Mod => Term.Mod.apply

  /** The comparison operators of Fixed and the prover's. */
  val comparison: Map[Trees.BinOperator, CmpOp] =
    import Trees.BinOperator as B
    Map(B.Eq -> CmpOp.Eq, B.Neq -> CmpOp.Neq, B.Lt -> CmpOp.Lt, B.Le -> CmpOp.Le, B.Gt -> CmpOp.Gt, B.Ge -> CmpOp.Ge)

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
