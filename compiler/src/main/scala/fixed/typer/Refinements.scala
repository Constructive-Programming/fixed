package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymKind, SymbolTable, SymbolicTerm, Type}
import fixed.prover.{CmpOp, Formula, Obligation, Props, Prover, Term, VarType}

/** What a refinement of an integer type claims (`spec/effects.md` Rule E3.6.e, "Where a refinement is established"):
  * `u64 is between(0, 9)` with `fn between(min: N is Ord, max: N) -> cap of N = prop inRange: min <= Self && Self <=
  * max` claims `0 <= x && x <= 9` of a value `x`. The fragment: props built from `Self`, the generator's parameters,
  * integer literals, comparisons, `&&`, `||`, `!` and `implies`, the parameters given integer literals.
  */
object Refinements:

  /** The claim of `r` on the value `self`: every prop of its generator; `Left` with why it is outside the fragment.
    * `accepted` keeps only the props a facts-lane decision may use (`spec/properties.md` Rule P7.8).
    */
  def claim(
      symbols: SymbolTable,
      r: Type.RefinementType,
      self: Term,
      accepted: fixed.util.Span => Boolean = _ => true
  ): Either[String, Formula] =
    val name = symbols(r.generator).name
    val params = symbols.membersOf(r.generator).filter(_.kind == SymKind.ValueParam).map(_.name).toList
    val args = r.valueArgs.map {
      case SymbolicTerm.LitInt(v) => Right(Term.Const(v))
      case _                      => Left(s"an argument of $name is not an integer literal")
    }
    val props = symbols.propsOf(r.generator).filter(p => accepted(p.span))
    for
      _ <- Either.cond(props.nonEmpty, (), s"$name is not a cap-generating function with a prop")
      _ <- Either.cond(params.size == args.size, (), s"$name takes ${params.size} argument(s)")
      values <- Prover.all(args)
      env = params.zip(values).toMap + ("Self" -> self)
      fs <- Prover.all(props.map(p => formula(p.body, env, name)))
    yield fs.reduce(Formula.And(_, _))

  private def formula(t: Tree, env: Map[String, Term], gen: String): Either[String, Formula] =
    Invariants.logical(t) {
      case Trees.BinOp(op, a, b, _) if Props.comparison.contains(op) =>
        term(a, env, gen).flatMap(x => term(b, env, gen).map(Formula.Cmp(Props.comparison(op), x, _)))
      case other => Left(s"a prop of $gen is outside the fragment (${other.getClass.getSimpleName})")
    }

  private def term(t: Tree, env: Map[String, Term], gen: String): Either[String, Term] =
    Props.leaf(t)(n => env.get(n).toRight(s"`$n` in a prop of $gen is outside the fragment"))
      .getOrElse(Left(s"a prop of $gen is outside the fragment (${t.getClass.getSimpleName})"))

  /** `known here: <premises>; ` for the premises `used` that [[shown]] keeps, or nothing. */
  def knownHere(used: List[Formula]): String = shown(used).map(f => s"known here: $f; ").getOrElse("")

  /** The premises `used` as Fixed-like text, but those that only state a value's type's range; `None` if none is left. */
  private def shown(used: List[Formula]): Option[String] =
    val ranges = VarType.values.map(t => (t.lo, t.hi)).toSet
    val kept = used.filter {
      case Formula.And(Formula.Cmp(CmpOp.Ge, _, Term.Const(lo)), Formula.Cmp(CmpOp.Le, _, Term.Const(hi))) =>
        !ranges((lo, hi))
      case _ => true
    }
    Option.when(kept.nonEmpty)(kept.map(show).mkString(", "))

  /** `f` as Fixed-like text, each variable by the binding it stands for (`n#12~3` as `n`, a fresh one as `_`). */
  private def show(f: Formula): String = Obligation.show(f, binding)

  private def binding(n: String): String =
    val base = n.takeWhile(c => c != '#' && c != '~')
    if base.isEmpty then "_" else base
