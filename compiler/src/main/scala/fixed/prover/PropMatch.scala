package fixed.prover

import fixed.ast.{Tree, Trees}
import fixed.core.{Denotation, SymbolId, Type, render}
import fixed.prover.PropBody.{Cond, Env, Local, Num, ok, outside}
import fixed.typer.Resolution

/** Data values and `match` in a prop body (`spec/properties.md` §4.5, Rule P7.2.a): a
  * constructor `T.V(args)` is the ADT's constructor, a field `x.f` its selector, and a `match` a chain of tests in case
  * order. A case's pattern is a variant (its fields' patterns nested), a binder, a wildcard, an integer or `bool`
  * literal, or an or-pattern that binds nothing; a guard joins its case's test. A case's guard and body are evaluated
  * only where the case is reached (Rule P6.2.a), and a `match` is defined only where one of its cases matches, so a
  * prop is false, never proved, where none does.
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

  /** A `match` at `bool`: the first case whose test holds gives the value. */
  def cond(m: Trees.MatchExpr, env: Env): Either[String, Cond] =
    lowered(m, env)((c, inner) => PropBody.cond(c.body, inner))(_.wd).map { (cases, wd) =>
      val value = cases.foldRight[Formula](Formula.Lit(false)) { case (lc, acc) =>
        Formula.Or(Formula.And(lc.test, lc.body.value), Formula.And(Formula.Not(lc.test), acc))
      }
      Cond(value, wd)
    }

  /** A `match` at the integer type `t`: an `if` chain whose last case's body is the base, since the `match` is
    * defined only where a case matches.
    */
  def num(m: Trees.MatchExpr, t: VarType, env: Env): Either[String, Num] =
    lowered(m, env)((c, inner) => PropBody.num(c.body, t, inner))(_.wd).map { (cases, wd) =>
      val value = cases.init.foldRight(cases.last.body.value)((lc, acc) => Term.Ite(lc.test, lc.body.value, acc))
      Num(value, wd)
    }

  /** One case, lowered: the test of its pattern alone, its full test (with the guard), its guard's definedness goals,
    * and its body.
    */
  final private case class Lowered[A](pattern: Formula, test: Formula, guard: Formula, body: A)

  /** The cases of `m` with their bodies lowered by `body`, and the definedness goals of the whole: every guard and body
    * only where its case is reached, and some case matching.
    */
  private def lowered[A](m: Trees.MatchExpr, env: Env)(
      body: (Trees.MatchCase, Env) => Either[String, A]
  )(bodyWd: A => Formula): Either[String, (List[Lowered[A]], Formula)] =
    for
      t <- env.unit.typeOf(m.scrutinee).map(env.ambient.resolve).toRight(outside(m.scrutinee))
      (scrutinee, scrutineeWd) <- scrutineeTerm(m.scrutinee, t, env)
      cases <- Prover.all(m.cases.map { c =>
        for
          (pat, inner) <- pattern(c.pattern, t, scrutinee, env)
          guard <- c.guard.fold[Either[String, Cond]](Right(Cond(Formula.Lit(true), ok)))(PropBody.cond(_, inner))
          b <- body(c, inner)
        yield Lowered(pat, Formula.And(pat, guard.value), guard.wd, b)
      })
      _ <- Either.cond(cases.nonEmpty, (), "a match without a case")
    yield (cases, Formula.And(scrutineeWd, reached(cases.map(c => (c, bodyWd(c.body))))))

  /** Each guard's and body's goals where its case is reached, and some case matching. */
  private def reached[A](bodies: List[(Lowered[A], Formula)]): Formula =
    val (_, goals) = bodies.foldLeft((Formula.Lit(true): Formula, ok)) { case ((before, acc), (lc, bodyWd)) =>
      val here = Formula.And(
        Formula.Implies(Formula.And(before, lc.pattern), lc.guard),
        Formula.Implies(Formula.And(before, lc.test), bodyWd)
      )
      (Formula.And(before, Formula.Not(lc.test)), Formula.And(acc, here))
    }
    val covered = bodies.map(_._1.test).reduceLeft[Formula](Formula.Or(_, _))
    Formula.And(goals, covered)

  /** The scrutinee as a term, with its definedness goals: an integer by its value, anything else uninterpreted. */
  private def scrutineeTerm(e: Tree, t: Type, env: Env): Either[String, (Term, Formula)] =
    PropData.sortOf(env.unit, t).flatMap {
      case i: VarType if i != VarType.Bool => PropBody.num(e, i, env).map(n => (n.value, n.wd))
      case _                               => PropBody.raw(e, env).map((_, ok))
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
        env.hiding(Set(n))(e =>
          e.copy(conds = e.conds.updated(n, Cond(Formula.Cmp(CmpOp.Eq, term, Term.Const(1)), ok)))
        )
      case i: VarType => env.hiding(Set(n))(e => e.copy(nums = e.nums.updated(n, Local(i, Num(term, ok)))))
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
