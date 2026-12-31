package fixed.props

import fixed.ast.{IntLiteral, Tree, Trees}
import fixed.core.{Denotation, SymbolId, Type, render}
import fixed.props.PropBody.{Env, Local, outside}
import fixed.prover.{CmpOp, Formula, IntSort, Prover, Sort, Term, VarType}
import fixed.typer.{Program, Resolution}

/** Data values and `match` in a prop body (`spec/properties.md` §4.5, Rule P7.2.a): a
  * constructor `T.V(args)` is the ADT's constructor, a field `x.f` its selector, and a `match` a chain of tests in case
  * order. A case's pattern is a variant (its fields' patterns nested), a binder, a wildcard, an integer or `bool`
  * literal, or an or-pattern that binds nothing; a guard joins its case's test. Some case matches: the typer checks
  * that the cases are exhaustive (`E091`).
  */
private[props] object PropMatch:

  /** `T.V(args)`: a value of the data type the typer gave the call (the typer checked the number of fields). */
  def construct(call: Trees.StaticCall, args: List[Term], env: Env): Either[String, Term] =
    dataType(call, env).toRight(outside(call)).flatMap { (t, id) =>
      findVariant(id, call.method, env).map(v => Term.Ctor(env.unit.symbols.render(t), v.name, args))
    }

  /** `x.f`, when the typer resolved it to a field of a data value. */
  def field(call: Trees.MethodCall, env: Env): Option[Either[String, Term]] =
    (env.unit.resolutionOf(call), dataType(call.receiver, env)) match
      case (Some(Resolution.Field(variant, index)), Some((t, _))) if call.args.forall(_.isEmpty) =>
        env.unit.symbols.fieldsOf(variant).toList.lift(index).map { f =>
          val name = env.unit.symbols.render(t)
          PropValues.over(call.receiver, env)(selected(name, env.unit.symbols(variant).name, f.name, index, _))
        }
      case _ => None

  /** Field `field`, at `index`, of `t` as the variant `variant`: what a constructor of it was given. */
  private def selected(data: String, variant: String, field: String, index: Int, t: Term): Term = t match
    case Term.Ctor(_, `variant`, args) if args.isDefinedAt(index) => args(index)
    case _                                                        => Term.Field(data, variant, field, t)

  private def tested(data: String, variant: String, t: Term): Formula = t match
    case Term.Ctor(_, v, _) => Formula.Lit(v == variant)
    case _                  => Formula.Test(data, variant, t)

  /** Whether a value of the data type `data` that is one of `cs` is the variant `v`. */
  def isVariant(data: String, cs: PropValues.Cases, v: String): Formula =
    PropValues.chosen(cs.map((c, t) => c -> tested(data, v, t)))(Formula.choice)

  /** `l == r` at `t`, of the sort `sort`: where the compiler derives it and one side is a constructor, that the other is
    * the same variant with equal fields (`spec/stdlib.md` §4.7); else the predicate of the type's `==`.
    */
  def equal(unit: Program, t: Type, sort: Sort, l: Term, r: Term): Formula = (t, l, r) match
    case (Type.TypeRef(id, _), Term.Ctor(name, v, xs), _) if derived(unit, t) =>
      val declared = unit.symbols.variantsOf(id).filter(_.name == v).flatMap(w => unit.symbols.fieldsOf(w.id))
      declared.toList.zip(xs).zipWithIndex.map { case ((f, x), i) =>
        field(unit, PropData.fieldType(unit, t, f.info), x, selected(name, v, f.name, i, r))
      }.foldLeft(tested(name, v, r))(Formula.And(_, _))
    case (_, _, _: Term.Ctor) if derived(unit, t) => equal(unit, t, sort, r, l)
    case _                                        => PropBody.equal(sort, List(l, r))

  /** `l == r` of a field of type `t`, whose laws no premise states: identity where `==` is that. */
  private def field(unit: Program, t: Type, l: Term, r: Term): Formula = PropData.sortOf(unit, t) match
    case Right(sort) if !Premises.identical(unit, t) && Premises.opaque(sort) => equal(unit, t, sort, l, r)
    case _                                                                    => Formula.Cmp(CmpOp.Eq, l, r)

  private def derived(unit: Program, t: Type): Boolean =
    Premises.concrete(unit, t) && !unit.typing.exists(fixed.typer.PropTyper.declaresEq(_, t))

  /** A `match` at `bool`, each case's body read by `body`: the first case whose test holds gives the value. */
  def cond(m: Trees.MatchExpr, env: Env)(
      body: (Tree, Env) => Either[String, Formula] = PropBody.cond
  ): Either[String, Formula] =
    lowered(m, env)((c, inner) => body(c.body, inner)).map { cases =>
      cases.foldRight[Formula](Formula.Lit(false)) { case (lc, acc) =>
        Formula.Or(Formula.And(lc.test, lc.body), Formula.And(Formula.Not(lc.test), acc))
      }
    }

  /** A `match` at the integer type `t`: an `if` chain whose last case's body is the base, since some case matches
    * (the typer checks that the cases are exhaustive, `E091`).
    */
  def num(m: Trees.MatchExpr, t: IntSort, env: Env): Either[String, Term] =
    lowered(m, env)((c, inner) => PropBody.num(c.body, t, inner)).map { cases =>
      cases.init.foldRight(cases.last.body)((lc, acc) => Term.Ite(lc.test, lc.body, acc))
    }

  /** A `match` at a data type: the values of each case under its test. */
  def values(m: Trees.MatchExpr, env: Env): Either[String, List[(Formula, PropValues.Cases)]] =
    lowered(m, env)((c, inner) => PropValues.cases(c.body, inner)).map(_.map(c => c.test -> c.body))

  /** One case, lowered: its full test (the pattern's and the guard's) and its body. */
  final private case class Lowered[A](test: Formula, body: A)

  /** The cases of `m` with their bodies lowered by `body`. */
  private def lowered[A](m: Trees.MatchExpr, env: Env)(
      body: (Trees.MatchCase, Env) => Either[String, A]
  ): Either[String, List[Lowered[A]]] =
    for
      t <- env.unit.typeOf(m.scrutinee).map(env.ambient.resolve).toRight(outside(m.scrutinee))
      scrutinee <- scrutineeTerm(m.scrutinee, t, env)
      cases <- Prover.all(m.cases.map { c =>
        for
          (pat, inner) <- pattern(c.pattern, t, scrutinee, env)
          guard <- c.guard.fold[Either[String, Formula]](Right(Formula.Lit(true)))(PropBody.cond(_, inner))
          b <- body(c, inner)
        yield Lowered(Formula.And(pat, guard), b)
      })
      _ <- Either.cond(cases.nonEmpty, (), "a match without a case")
    yield cases

  /** The scrutinee as a term: an integer by its value, anything else uninterpreted. */
  private def scrutineeTerm(e: Tree, t: Type, env: Env): Either[String, Term] =
    PropData.sortOf(env.unit, t).flatMap {
      case i: IntSort if i != VarType.Bool => PropBody.num(e, i, env)
      case _                               => PropBody.raw(e, env)
    }

  /** A pattern against `term`, a value of type `t`: its test, and the scope of the case's guard and body. */
  private def pattern(pat: Tree, t: Type, term: Term, env: Env): Either[String, (Formula, Env)] = pat match
    case Trees.WildcardPat(_)                     => Right((Formula.Lit(true), env))
    case Trees.BinderPat(n, _)                    => bind(n, t, term, env).map((Formula.Lit(true), _))
    case Trees.LiteralPat(IntLiteral(k), _)       => Right((Formula.Cmp(CmpOp.Eq, term, Term.Const(k)), env))
    case Trees.LiteralPat(Trees.BoolLit(b, _), _) =>
      Right((Formula.Cmp(CmpOp.Eq, term, Term.Const(if b then 1 else 0)), env))
    case vp: Trees.DataVariantPat => variantPattern(term, vp, t, env)
    case Trees.OrPat(l, r, _)     =>
      for
        (tl, envL) <- pattern(l, t, term, env)
        (tr, envR) <- pattern(r, t, term, env)
        _ <- Either.cond(envL == env && envR == env, (), "an or-pattern that binds a name is outside the fragment")
      yield (Formula.Or(tl, tr), env)
    case other => Left(outside(other))

  /** `env` with the binder `n` for `term`, a value of type `t`. */
  def bind(n: String, t: Type, term: Term, env: Env): Either[String, Env] =
    PropData.sortOf(env.unit, t).map(hold(n, _, term, env))

  /** `env` with `n` for `term`, a value of the sort `sort`. */
  def hold(n: String, sort: Sort, term: Term, env: Env): Env = env.hiding(Set(n))(e =>
    sort match
      case VarType.Bool =>
        val holds = term match
          case Term.Var(v) => Formula.BoolVar(v)
          case _           => Formula.Cmp(CmpOp.Eq, term, Term.Const(1))
        e.copy(conds = e.conds.updated(n, holds))
      case i: IntSort => e.copy(nums = e.nums.updated(n, Local(i, term)))
      case other      => e.copy(values = e.values.updated(n, (other, term)))
  )

  /** `V(p1, …)` against `term` of the data type `t`: the variant's tester, and each field's pattern on its selector. */
  private def variantPattern(term: Term, pat: Trees.DataVariantPat, t: Type, env: Env): Either[String, (Formula, Env)] =
    val (variant, fields) = (pat.variant, pat.fields.getOrElse(Nil))
    t match
      case Type.TypeRef(id, _) if PropData.isData(env.unit, id) =>
        findVariant(id, variant, env).flatMap { v =>
          val declared = env.unit.symbols.fieldsOf(v.id).toList
          val name = env.unit.symbols.render(t)
          fields.zip(declared).zipWithIndex.foldLeft[Either[String, (Formula, Env)]](Right((
            tested(name, variant, term),
            env
          ))) {
            case (acc, ((p, f), i)) =>
              acc.flatMap { (test, inner) =>
                val ft = PropData.fieldType(env.unit, t, f.info)
                pattern(p, ft, selected(name, variant, f.name, i, term), inner).map((pt, next) =>
                  (Formula.And(test, pt), next)
                )
              }
          }
        }
      case other => Left(s"not a data type: ${env.unit.symbols.render(other)}")

  /** The data type the typer gave `e`, `Self` resolved, and its symbol. */
  private def dataType(e: Tree, env: Env): Option[(Type, SymbolId)] =
    env.unit.typeOf(e).map(env.ambient.resolve).collect {
      case t @ Type.TypeRef(id, _) if PropData.isData(env.unit, id) => (t, id)
    }

  private def findVariant(id: SymbolId, name: String, env: Env): Either[String, Denotation] =
    env.unit.symbols.variantsOf(
      id
    ).find(_.name == name).toRight(s"not a variant of ${env.unit.symbols(id).name}: $name")
