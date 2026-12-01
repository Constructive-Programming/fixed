package fixed.prover

import fixed.ast.{Tree, Trees}
import fixed.core.{Denotation, SymbolId, Type, render}
import fixed.prover.PropBody.{Env, Local, outside}
import fixed.typer.Resolution

/** Data values and `match` in a prop body (`spec/properties.md` §4.5, Rule P7.2.a): a
  * constructor `T.V(args)` is the ADT's constructor, a field `x.f` its selector, and a `match` a chain of tests in case
  * order. A case's pattern is a variant (its fields' patterns nested), a binder, a wildcard, an integer or `bool`
  * literal, or an or-pattern that binds nothing; a guard joins its case's test. Some case matches: the typer checks
  * that the cases are exhaustive (`T020`).
  */
private[prover] object PropMatch:

  /** `T.V(args)`: a value of the data type the typer gave the call (the typer checked the number of fields). */
  def construct(call: Trees.StaticCall, env: Env): Either[String, Term] =
    dataType(call, env).toRight(outside(call)).flatMap { (t, id) =>
      findVariant(id, call.method, env).flatMap { v =>
        Prover.all(call.args.getOrElse(Nil).map(PropBody.raw(_, env))).map(Term.Ctor(
          env.unit.symbols.render(t),
          v.name,
          _
        ))
      }
    }

  /** `x.f`, when the typer resolved it to a field of a data value. */
  def field(call: Trees.MethodCall, env: Env): Option[Either[String, Term]] =
    (env.unit.resolutionOf(call), dataType(call.receiver, env)) match
      case (Some(Resolution.Field(variant, index)), Some((t, _))) if call.args.forall(_.isEmpty) =>
        env.unit.symbols.fieldsOf(variant).toList.lift(index).map { f =>
          val name = env.unit.symbols.render(t)
          PropBody.raw(call.receiver, env).map(Term.Field(name, env.unit.symbols(variant).name, f.name, _))
        }
      case _ => None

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
    * (the typer checks that the cases are exhaustive, `T020`).
    */
  def num(m: Trees.MatchExpr, t: VarType, env: Env): Either[String, Term] =
    lowered(m, env)((c, inner) => PropBody.num(c.body, t, inner)).map { cases =>
      cases.init.foldRight(cases.last.body)((lc, acc) => Term.Ite(lc.test, lc.body, acc))
    }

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
      case i: VarType if i != VarType.Bool => PropBody.num(e, i, env)
      case _                               => PropBody.raw(e, env)
    }

  /** A pattern against `term`, a value of type `t`: its test, and the scope of the case's guard and body. */
  private def pattern(pat: Tree, t: Type, term: Term, env: Env): Either[String, (Formula, Env)] = pat match
    case Trees.WildcardPat(_)                     => Right((Formula.Lit(true), env))
    case Trees.BinderPat(n, _)                    => bind(n, t, term, env).map((Formula.Lit(true), _))
    case Trees.LiteralPat(Props.IntLiteral(k), _) => Right((Formula.Cmp(CmpOp.Eq, term, Term.Const(k)), env))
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
  private def bind(n: String, t: Type, term: Term, env: Env): Either[String, Env] =
    PropData.sortOf(env.unit, t).map {
      case VarType.Bool =>
        env.hiding(Set(n))(e => e.copy(conds = e.conds.updated(n, Formula.Cmp(CmpOp.Eq, term, Term.Const(1)))))
      case i: VarType => env.hiding(Set(n))(e => e.copy(nums = e.nums.updated(n, Local(i, term))))
      case other      => env.hiding(Set(n))(e => e.copy(values = e.values.updated(n, (other, term))))
    }

  /** `V(p1, …)` against `term` of the data type `t`: the variant's tester, and each field's pattern on its selector. */
  private def variantPattern(term: Term, pat: Trees.DataVariantPat, t: Type, env: Env): Either[String, (Formula, Env)] =
    val (variant, fields) = (pat.variant, pat.fields.getOrElse(Nil))
    t match
      case Type.TypeRef(id, _) if PropData.isData(env.unit, id) =>
        findVariant(id, variant, env).flatMap { v =>
          val declared = env.unit.symbols.fieldsOf(v.id).toList
          val name = env.unit.symbols.render(t)
          fields.zip(declared).foldLeft[Either[String, (Formula, Env)]](Right((
            Formula.Test(name, variant, term),
            env
          ))) {
            case (acc, (p, f)) =>
              acc.flatMap { (test, inner) =>
                val ft = PropData.fieldType(env.unit, t, f.info)
                pattern(p, ft, Term.Field(name, variant, f.name, term), inner).map((pt, next) =>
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
