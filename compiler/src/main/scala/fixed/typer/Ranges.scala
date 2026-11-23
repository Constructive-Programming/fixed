package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, EffectBound, EffectRow, SymKind, SymbolId, Type}
import fixed.prover.{CmpOp, Formula, Obligation, Prover, Result, Term, VarType}
import fixed.util.DiagCode

/** The arithmetic effects of integer operations (`spec/effects.md` §3.6). An operation `+`, `-`,
  * `*`, `/`, `%` or unary `-` performs `Overflow` (and `/`, `%` also `DivideByZero`) as Rule E3.6.b
  * says, unless Rule E3.6.d removes it: on constant operands the compiler evaluates it (`T025` when
  * the result does not fit, checked when the unit finishes), and on a bounded integer type the static
  * prover may prove the range goal. The goal's premises are the ranges of the operands' types and
  * the conditions of the enclosing `if` branches and `match` guards ([[Context.facts]]); a goal is
  * decided while the body is typed, so that a lambda's row is known where it is passed. A
  * refinement is not a premise: no refinement is established by proof yet (`E107`, not built). The
  * budget of a goal is the prover's default, whatever `--prover-steps` says for props: a row is
  * part of a signature and must not depend on a flag.
  * Each decision is recorded as [[Resolution.Arith]] for the backend.
  */
object Ranges:
  private val f64 = Type.PrimType("f64")

  /** Operation `t` on operands of type `ty`. */
  def operation(s: TyperState, t: Tree, ty: Type)(using ctx: Context): TyperState =
    val div = t match
      case Trees.BinOp(Trees.BinOperator.Div | Trees.BinOperator.Mod, _, _, _) => true
      case _                                                                   => false
    s.unifier.resolve(ty) match
      case Type.PrimType(n) =>
        bounded(n).fold(s) { vt =>
          if constant(s, t) then folded(s, t, unsolved = false)
          else
            val (overflow, zero) = decide(s, t, vt, div, None)
            perform(s, t, !overflow, div && !zero)
        }
      case Type.NeverType                                               => s
      case Type.TypeVar(id) if s.unifier.defaults.get(id).contains(f64) => s
      case Type.TypeVar(_) if constant(s, t)                            => folded(s, t, unsolved = true)
      case Type.TypeVar(id) if s.unifier.numericVars(id)                => unsolved(s, t, id, div)
      case _                                                            => perform(s, t, true, div)

  /** An operation whose type is a literal's variable not solved yet: a goal is removed only where it
    * holds at every bounded integer type the variable may take ([[settle]] covers the others).
    */
  private def unsolved(s: TyperState, t: Tree, id: Int, div: Boolean)(using Context): TyperState =
    val proved = VarType.values.toList.filter(_ != VarType.Bool).map(decide(s, t, _, div, Some(id)))
    val (overflow, zero) = (proved.forall(_._1), div && proved.forall(_._2))
    val kept = perform(s, t, !overflow, div && !zero)
    if overflow || zero then kept.copy(assumed = (t, div) :: kept.assumed) else kept

  /** An integer literal of a type parameter's type reaches it through `fromI64` (Rule E3.6.c, item 2);
    * one whose type is not known yet is [[settle]]d.
    */
  def literal(s: TyperState, lit: Tree, t: Type): TyperState =
    s.unifier.resolve(t) match
      case Type.TypeVar(_)                  => s.copy(assumed = (lit, false) :: s.assumed)
      case r if !Members.abstractType(s, r) => s
      case _                                => perform(s, lit, true, false)

  /** Once types are solved and before rows are checked: an operation or literal decided before its
    * type was known whose type is a type parameter or a capability performs the requirement's row
    * (Rule E3.6.c) after all, in the innermost body whose row is checked.
    */
  def settle(s: TyperState): TyperState =
    s.assumed.foldLeft(s) { case (si, (t, div)) =>
      val generic = si.typeOf(t).exists(ty => Members.abstractType(si, ty))
      val within = si.rowChecks.filter(c =>
        c.span.file == t.span.file && c.span.start <= t.span.start &&
          t.span.end <= c.span.end
      ).minByOption(_.span.length)
      within.filter(_ => generic).fold(si) { c =>
        val fx = (effect(si, "Overflow").toList ++ effect(si, "DivideByZero").filter(_ => div)).map(_ -> t.span)
        val updated = c.copy(performed = fx ++ c.performed)
        si.copy(
          types = si.types.resolved(t, Resolution.Arith(true, div)),
          rowChecks = si.rowChecks.map(r => if r eq c then updated else r)
        )
      }
    }

  /** A member called by name at `span` on a receiver of type `recv` performs its requirement's row,
    * less what the type's member performs (Rule E3.6.c, item 1): `Numeric`'s members on `f32` and
    * `f64` nothing, `div` and `rem` on an unsigned type no `Overflow`; and a `List`'s `length`, which
    * the backend runs as the generated member (Rule E3.6.g), nothing.
    */
  def member(s: TyperState, cap: SymbolId, name: String, recv: Type, span: fixed.util.Span): TyperState =
    val dropped = (s.symbols.preludeName(cap), recv) match
      case ("Numeric", Type.PrimType("f32" | "f64")) => List("Overflow", "DivideByZero")
      case ("Numeric", Type.PrimType(u)) if u.startsWith("u") && Set("div", "rem")(name) => List("Overflow")
      case ("Sequencing", Type.TypeRef(d, _)) if s.symbols.prelude.get("List").contains(d) && name == "length" =>
        List("Overflow")
      case _ => Nil
    val gone = dropped.flatMap(s.symbols.prelude.get)
    if gone.isEmpty then s else s.copy(row = s.row.filterNot((e, at) => at == span && gone.contains(e.sym)))

  /** `let name = init`: a constant binding is an operand of constant arithmetic (Rule 6.3.3, v0). */
  def let(s: TyperState, init: Tree, bound: Option[SymbolId])(using Context): TyperState =
    bound.filter(_ => constant(s, init)).flatMap(id => value(s, init).toOption.map(id -> _)).fold(s) { (id, v) =>
      s.copy(constants = s.constants.updated(id.toInt, v))
    }

  /** `T025` for each constant operation whose result does not fit its type, once types are solved. */
  def checkFolded(s: TyperState): TyperState =
    s.folded.reverse.foldLeft(s) { case (si, (t, result)) =>
      val typed = si.typeOf(t).collect { case Type.PrimType(n) => n }.flatMap(bounded)
      (typed, result) match
        case (Some(vt), Right(v)) if !vt.contains(v) =>
          si.error(DiagCode.T025, t.span, s"constant arithmetic does not fit ${vt.spelling}: the result is $v")
        case (Some(_), Left(why)) => si.error(DiagCode.T025, t.span, s"constant arithmetic: $why")
        case _                    => si
    }

  private def bounded(n: String): Option[VarType] = VarType.named(n).filter(_ != VarType.Bool)

  private def effect(s: TyperState, name: String): Option[EffectBound] =
    s.symbols.prelude.get(name).map(EffectBound(_, Nil))

  /** Perform `Overflow` if `overflow`, `DivideByZero` if `zero`, at `t`, and record those checks. */
  private def perform(s: TyperState, t: Tree, overflow: Boolean, zero: Boolean): TyperState =
    val fx = List(overflow -> "Overflow", zero -> "DivideByZero").collect { case (true, n) => n }.flatMap(effect(s, _))
    val recorded = s.copy(types = s.types.resolved(t, Resolution.Arith(overflow, zero)))
    Effects.perform(recorded, EffectRow(fx), t.span)

  private def isArith(op: Trees.BinOperator): Boolean =
    import Trees.BinOperator.*
    op == Add || op == Sub || op == Mul || op == Div || op == Mod

  private def constant(s: TyperState, t: Tree)(using ctx: Context): Boolean = t match
    case _: Trees.IntLit                              => true
    case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, _) => constant(s, a)
    case Trees.BinOp(op, a, b, _) if isArith(op)      => constant(s, a) && constant(s, b)
    case Trees.Ident(n, _)                            => ctx.lookup(n).exists(id => s.constants.contains(id.toInt))
    case _                                            => false

  /** The mathematical value of constant `t`, or why it has none. */
  private def value(s: TyperState, t: Tree)(using ctx: Context): Either[String, BigInt] =
    import Trees.BinOperator.*
    t match
      case Trees.IntLit(v, _)                           => Right(v)
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, _) => value(s, a).map(-_)
      case Trees.Ident(n, _)                            =>
        ctx.lookup(n).flatMap(id => s.constants.get(id.toInt)).toRight(s"$n is not a constant")
      case Trees.BinOp(op, a, b, _) =>
        for
          x <- value(s, a)
          y <- value(s, b)
          v <- op match
            case Add                 => Right(x + y)
            case Sub                 => Right(x - y)
            case Mul                 => Right(x * y)
            case Div | Mod if y == 0 => Left("division by zero")
            case Div                 => Right(x / y)
            case _                   => Right(x % y)
        yield v
      case _ => Left("not a constant")

  /** A constant operation: no effect, no check; its value is checked against its type at the end. */
  private def folded(s: TyperState, t: Tree, unsolved: Boolean)(using Context): TyperState =
    val operands = t match
      case Trees.BinOp(_, a, b, _) => List(a, b)
      case Trees.UnaryOp(_, a, _)  => List(a)
      case _                       => Nil
    val recorded = s.copy(types = s.types.resolved(t, Resolution.Arith(false, false)))
    val negatedLiteral = t match
      case Trees.UnaryOp(_, _: Trees.IntLit, _) => true
      case _                                    => false
    val typed = if unsolved then recorded.copy(assumed = (t, false) :: recorded.assumed) else recorded
    if negatedLiteral || operands.exists(value(s, _).isLeft) then typed
    else typed.copy(folded = (t, value(s, t)) :: typed.folded)

  /** Rule E3.6.d, item 2: whether the range goals of `t` at type `vt` are proved, the one of
    * `Overflow` and the one of `DivideByZero`. `assumed`: the literal variable taken as `vt`.
    */
  private def decide(s: TyperState, t: Tree, vt: VarType, div: Boolean, assumed: Option[Int])(using
      ctx: Context
  ): (Boolean, Boolean) =
    import Trees.BinOperator.*
    val g = Goal(s, ctx, assumed.map(_ -> vt))
    def inRange(v: Term) = g.inRange(v, vt)
    val (overflow, zero) = t match
      case Trees.BinOp(op, a, b, _) =>
        val (x, y) = (g.term(a, ctx.local), g.term(b, ctx.local))
        val both = x.zip(y)
        op match
          case Add => (both.map((p, q) => inRange(Term.Add(p, q))), None)
          case Sub => (both.map((p, q) => inRange(Term.Sub(p, q))), None)
          case Mul => (both.map((p, q) => inRange(Term.Mul(p, q))), None)
          case _   =>
            val notMinByMinusOne = both.map((p, q) =>
              Formula.Or(Formula.Cmp(CmpOp.Neq, p, Term.Const(vt.lo)), Formula.Cmp(CmpOp.Neq, q, Term.Const(-1)))
            )
            (if vt.lo < 0 then notMinByMinusOne else Some(Formula.Lit(true)), y.map(Formula.Cmp(CmpOp.Neq, _, zeroC)))
      case Trees.UnaryOp(_, a, _) =>
        val opnd = g.term(a, ctx.local)
        (
          opnd.map(p =>
            if vt.lo < 0 then Formula.Cmp(CmpOp.Neq, p, Term.Const(vt.lo)) else Formula.Cmp(CmpOp.Eq, p, zeroC)
          ),
          None
        )
      case _ => (None, None)
    g.assumeFacts()
    (overflow.exists(g.proves), div && zero.exists(g.proves))

  private val zeroC = Term.Const(0)

  /** One range goal under construction: its variables (a binding by its symbol, any other integer
    * expression as a fresh variable of its type) and premises.
    */
  final private class Goal(s: TyperState, ctx: Context, assumed: Option[(Int, VarType)]):
    private val vars = scala.collection.mutable.LinkedHashMap.empty[String, VarType]
    private val hyps = scala.collection.mutable.ListBuffer.empty[Formula]
    private val opaque = Iterator.from(1)

    def inRange(v: Term, vt: VarType): Formula =
      Formula.And(Formula.Cmp(CmpOp.Ge, v, Term.Const(vt.lo)), Formula.Cmp(CmpOp.Le, v, Term.Const(vt.hi)))

    /** The type of the prover a Fixed type has: a primitive one, or the assumed literal variable. */
    private def typed(t: Type): Option[VarType] = s.unifier.resolve(t) match
      case Type.PrimType(p)                               => VarType.named(p)
      case Type.TypeVar(id) if assumed.exists(_._1 == id) => assumed.map(_._2)
      case _                                              => None

    private def intType(t: Tree): Option[VarType] = s.types.get(t).flatMap(typed).filter(_ != VarType.Bool)

    private def fresh(vt: VarType): Term =
      val name = s"#${opaque.next()}"
      vars(name) = vt
      Term.Var(name)

    private def binding(n: String, scope: Map[String, SymbolId]): Option[(String, VarType)] =
      scope.get(n).orElse(ctx.global.get(n)).filter { id =>
        val k = s.symbols(id).kind
        k == SymKind.ValueParam || k == SymKind.Local
      }.flatMap(id => typed(s.symbols(id).info).map(vt => s"${s.symbols(id).name}#${id.toInt}" -> vt))

    /** `t` as an integer term. Where `sure` that `t` was evaluated, its operations' results are in
      * their types' ranges, or the program would have aborted.
      */
    def term(t: Tree, scope: Map[String, SymbolId], sure: Boolean = true): Option[Term] =
      import Trees.BinOperator.*
      def ranged(v: Term) =
        if sure then intType(t).foreach(vt => hyps += inRange(v, vt))
        v
      t match
        case Trees.IntLit(v, _) => Some(Term.Const(v))
        case Trees.Ident(n, _)  =>
          binding(n, scope).filter(_._2 != VarType.Bool).map { (name, vt) =>
            vars(name) = vt
            Term.Var(name)
          }.orElse(intType(t).map(fresh))
        case Trees.BinOp(op @ (Add | Sub | Mul), a, b, _) =>
          term(a, scope, sure).zip(term(b, scope, sure)).map { (x, y) =>
            ranged(if op == Add then Term.Add(x, y) else if op == Sub then Term.Sub(x, y) else Term.Mul(x, y))
          }
        case Trees.UnaryOp(Trees.UnaryOperator.Neg, a, _) => term(a, scope, sure).map(x => ranged(Term.Sub(zeroC, x)))
        case Trees.BinOp(Div, a, Trees.IntLit(k, _), _) if k > 0 =>
          intType(t).map { vt =>
            val q = fresh(vt)
            val kq = Term.Mul(Term.Const(k), q)
            term(a, scope, sure).foreach { x =>
              val (low, high) = (Term.Sub(kq, Term.Const(k - 1)), Term.Add(kq, Term.Const(k - 1)))
              val (le, ge) = (Formula.Cmp(CmpOp.Le, _, _), Formula.Cmp(CmpOp.Ge, _, _))
              hyps += Formula.Implies(ge(x, zeroC), Formula.And(le(kq, x), le(x, high)))
              hyps += Formula.Implies(Formula.Cmp(CmpOp.Lt, x, zeroC), Formula.And(ge(kq, x), ge(x, low)))
            }
            q
          }

        /** `x % y` that ran had `y != 0` (else it aborted), and its result is nearer zero than `y`
          * (truncating); a nonzero literal `y` gives that even where it did not run.
          */
        case Trees.BinOp(Mod, a, b, _) if sure || nonzeroLiteral(b) =>
          intType(t).map { vt =>
            val r = fresh(vt)
            term(b, scope, sure).foreach { y =>
              val (lt, gt) = (Formula.Cmp(CmpOp.Lt, _, _), Formula.Cmp(CmpOp.Gt, _, _))
              val neg = Term.Sub(zeroC, y)
              hyps += Formula.Implies(gt(y, zeroC), Formula.And(lt(r, y), gt(r, neg)))
              hyps += Formula.Implies(lt(y, zeroC), Formula.And(gt(r, y), lt(r, neg)))
              hyps += Formula.Cmp(CmpOp.Neq, y, zeroC)
            }
            term(a, scope, sure).foreach(x =>
              hyps += Formula.Implies(Formula.Cmp(CmpOp.Ge, x, zeroC), Formula.Cmp(CmpOp.Ge, r, zeroC))
            )
            r
          }
        case _ =>
          intType(t).map(vt =>
            path(t, scope).fold(fresh(vt)) { name =>
              vars(name) = vt
              Term.Var(name)
            }
          )

    private def nonzeroLiteral(t: Tree): Boolean = t match
      case Trees.IntLit(k, _) => k != 0
      case _                  => false

    /** A field read on a binding, `p.x` or `p.a.b`: the same value wherever it is written. */
    private def path(t: Tree, scope: Map[String, SymbolId]): Option[String] = t match
      case Trees.Ident(n, _) => scope.get(n).orElse(ctx.global.get(n)).map(id => s"$n#${id.toInt}")
      case m @ Trees.MethodCall(recv, field, None, _) =>
        s.types.resolution(m).collect { case _: Resolution.Field => field }.flatMap(f =>
          path(recv, scope).map(_ + "." + f)
        )
      case _ => None

    /** `t`, known to be `positive`ly true or false, as a formula. The right operand of `&&` was
      * evaluated only if the `&&` is true, that of `||` only if it is false; `sure` holds while the
      * part being read was certainly evaluated.
      */
    private def formula(t: Tree, scope: Map[String, SymbolId], sure: Boolean, positive: Boolean): Option[Formula] =
      import Trees.BinOperator.*
      val cmp = Map(Eq -> CmpOp.Eq, Neq -> CmpOp.Neq, Lt -> CmpOp.Lt, Le -> CmpOp.Le, Gt -> CmpOp.Gt, Ge -> CmpOp.Ge)
      t match
        case Trees.BoolLit(b, _)                          => Some(Formula.Lit(b))
        case Trees.UnaryOp(Trees.UnaryOperator.Not, a, _) => formula(a, scope, sure, !positive).map(Formula.Not(_))
        case Trees.BinOp(op @ (And | Or), a, b, _)        =>
          val right = formula(b, scope, sure && positive == (op == And), positive)
          formula(a, scope, sure, positive).zip(right).map((x, y) =>
            if op == And then Formula.And(x, y) else Formula.Or(x, y)
          )
        case Trees.BinOp(op, a, b, _) if cmp.contains(op) && intType(a).orElse(intType(b)).isDefined =>
          term(a, scope, sure).zip(term(b, scope, sure)).map((x, y) => Formula.Cmp(cmp(op), x, y))
        case Trees.Ident(n, _) =>
          binding(n, scope).filter(_._2 == VarType.Bool).map { (name, vt) =>
            vars(name) = vt
            Formula.BoolVar(name)
          }
        case _ => None

    /** Each conjunct of each condition known to hold that lies in the fragment is a premise. */
    def assumeFacts(): Unit =
      def conjuncts(t: Tree): List[Tree] = t match
        case Trees.BinOp(Trees.BinOperator.And, a, b, _) => conjuncts(a) ++ conjuncts(b)
        case _                                           => List(t)
      ctx.facts.foreach((c, scope) => conjuncts(c).foreach(formula(_, scope, true, true).foreach(hyps += _)))

    /** Whether `goal` is proved: evaluated if it has no variable, else by the prover over the premises
      * that share a variable with it, transitively.
      */
    def proves(goal: Formula): Boolean =
      val vs = (f: Formula) => Obligation.mentioned(Obligation(Nil, Nil, f))
      val goalVars = vs(goal)
      if goalVars.isEmpty then Obligation.eval(goal, Map.empty)
      else
        @scala.annotation.tailrec
        def close(seen: Set[String], kept: List[Formula], rest: List[Formula]): (Set[String], List[Formula]) =
          val (linked, other) = rest.partition(h => vs(h).exists(seen))
          if linked.isEmpty then (seen, kept)
          else close(seen ++ linked.flatMap(vs), kept ++ linked, other)
        val (used, premises) = close(goalVars, Nil, hyps.toList)
        val ob = Obligation(vars.toList.filter((n, _) => used(n)), premises, goal)
        Prover.prove(ob, Prover.defaultBudget) match
          case Result.Proved(_) => true
          case _                => false
