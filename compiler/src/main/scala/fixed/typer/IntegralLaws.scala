package fixed.typer

import fixed.ast.{PropDecls, Trees}
import fixed.prover.{Law, Obligation, Products, Sort, Term}
import fixed.typer.Invariants.Value

/** What the prelude states of integers (`spec/stdlib.md` Rules S4.9.k, S4.9.k.1), read of its text: a goal on products
  * and quotients rests on it before any program is typed.
  */
object IntegralLaws:
  /** The laws of `Integral`, and the prelude's props at the top level, which the compiler's tests prove. */
  lazy val products: Products = Products(
    TyperPhase.preludeLaws.filter(_.name == "Integral").flatMap(d => laws(PropDecls.declaredIn(d.body), "is Integral")),
    laws(PropDecls.declaredIn(Stdlib.prelude), "N")
  )

  /** Those of `props` that speak of nothing but the arithmetic of their binders, which are of the type `named`. */
  private def laws(props: List[Trees.PropDecl], named: String): List[Law] =
    props.map(p => p.name -> p.body).collect { case (name, Trees.ForallExpr(binders, None, body, _)) =>
      val names = binders.map(_.name)
      Invariants.read(Namer.bare, body, names.map(n => n -> Value.Num(Term.Var(n))).toMap).toOption
        .map(f => Law(name, names.map(_ -> Sort.Unbounded(named)), Products.replaced(f, folded)))
    }.flatten

  /** `t` with each part that has a constant value as that constant: `0 + 1` is `1`. */
  private def folded(t: Term): Term =
    def constant(t: Term) = Obligation.constant(t).map(Term.Const(_))
    Products.mapped(t)(Function.unlift(constant))
