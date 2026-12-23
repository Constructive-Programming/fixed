package fixed.prover

import fixed.typer.TyperPhase

/** The laws of the prelude's `Integral` that the reading of products and quotients applies by itself ([[Products]];
  * `spec/stdlib.md` Rule S4.9.k): what they say is what the prelude writes.
  */
private[prover] object IntegralLaws:
  /** A law `(a + b) * c == right`. */
  final case class Distributes(a: String, b: String, c: String, right: Term)

  lazy val distributes: Option[Distributes] = TyperPhase.integralLaws.map(_.body).collectFirst {
    case Formula.Cmp(CmpOp.Eq, Term.Mul(Term.Add(Term.Var(a), Term.Var(b)), Term.Var(c)), right) =>
      Distributes(a, b, c, right)
  }

  /** The laws that speak of a quotient or a remainder, each with the names of the dividend and of the divisor. */
  lazy val division: List[(Law, String, String)] = TyperPhase.integralLaws.flatMap { law =>
    Products.terms(law.body).flatMap(parts).collectFirst {
      case Term.Div(Term.Var(a), Term.Var(b)) => (law, a, b)
      case Term.Mod(Term.Var(a), Term.Var(b)) => (law, a, b)
    }
  }

  private def parts(t: Term): List[Term] =
    t :: Obligation.operands(t).fold(Nil)((l, r) => parts(l) ++ parts(r))
