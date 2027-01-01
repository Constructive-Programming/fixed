package fixed.backend

import fixed.ast.{Tree, Trees}
import fixed.core.render
import fixed.typer.MemberBodies

/** Unary and binary operators and integer literals, lowered. On scalars an operator is a primitive
  * with the checks the typer left ([[Arith]]), or a comparison by the program's own body. On a value
  * of a type parameter it calls its capability's member through a table ([[Lower.tableCall]]); on a
  * data value arithmetic does too, and `==` and ordering use the type's equality and order. A
  * literal of a type parameter is `fromI64` of its value.
  */
private[backend] trait Operators:
  this: Lower =>

  private[backend] def binOp(b: Trees.BinOp, sc: Scope)(k: K): Expr =
    import Trees.BinOperator.*
    b.op match
      case And =>
        expr(b.lhs, sc)(l => bind(Rhs.If(l, tail(b.rhs, sc), Expr.Ret(Atom.BoolC(false))), b, sc)(k))
      case Or =>
        expr(b.lhs, sc)(l => bind(Rhs.If(l, Expr.Ret(Atom.BoolC(true)), tail(b.rhs, sc)), b, sc)(k))
      case op =>
        /** An operator that moves an owner while a later one is live takes its operands through `all`, as a call's arguments, for the call boundary of [[Cleanups.untilMoved]]; any other evaluates them in order. */
        def operands(k2: (Atom, Atom) => Expr): Expr =
          if sc.atCall.isEmpty then expr(b.lhs, sc)(l => expr(b.rhs, sc)(r => k2(l, r)))
          else all(List(b.lhs, b.rhs), sc)(lr => k2(lr.head, lr(1)))
        operands { (l, r) =>
          (op, l.tpe) match
            case (_, _: CType.Slot) => slotOp(b, List(l, r), sc)(k)
            case (Add | Sub | Mul | Div | Mod, CType.Boxed | _: CType.Imm | _: CType.Flat) =>
              slotOp(b, List(l, r), sc)(k)
            case (Eq | Neq, CType.Boxed | _: CType.Imm | _: CType.Flat) =>
              val (v, t) = (fresh("eq", CType.Bool), typeOf(b.lhs, sc))
              def result = if op == Eq then k(v) else bind(Rhs.Prim(PrimOp.Not, List(v)), b, sc)(k)
              equality(t, l, r).fold(unsupported(b.span, s"`${op.symbol}` on ${symbols.render(t)}", k))(
                Expr.Let(v, _, result)
              )
            case (Lt | Le | Gt | Ge, CType.Boxed) if isByteBuffer(typeOf(b.lhs, sc)) =>
              stringOrder(l, r)(c => bind(Rhs.Prim(PrimOp.of(op), List(c, zeroOrder)), b, sc)(k))
            case (Lt | Le | Gt | Ge, CType.Boxed | _: CType.Imm | _: CType.Flat) =>
              ordered(typeOf(b.lhs, sc), op, l, r)
                .fold(unsupported(b.span, s"`${op.symbol}` on boxed values", k))(bind(_, b, sc)(k))
            case (_, CType.Boxed | _: CType.Imm | _: CType.Flat) =>
              unsupported(b.span, s"`${op.symbol}` on data values", k)
            case _ =>
              ownOp(b, List(l, r), sc)(k).getOrElse(
                bind(Rhs.Prim(checked(PrimOp.of(op), b, List(l, r), sc), List(l, r)), b, sc)(k)
              )
        }

  /** `b` on its two operands' values `args`, of a type parameter, through the tables of its bound set (Rule CM4.1):
    * `>` and `>=` are `lt` and `le` with the operands swapped
    * (`docs/plans/phase-4.1-baseline-specialiser.md` §2), `!=` is `eq` negated.
    */
  private def slotOp(b: Trees.BinOp, args: List[Atom], sc: Scope)(k: K): Expr =
    val call = (cap: String, member: String, args: List[Atom]) =>
      tableCall(TableCall(typeOf(b.lhs, sc), symbols.prelude(cap), member, args), b, sc)
    MemberBodies.operators.get(b.op) match
      case Some(member) => call("Numeric", member, args)(k)
      case None         =>
        compared(b.op, args).fold(unsupported(b.span, s"`${b.op.symbol}` on a value of parameter type", k)) {
          (cap, member, operands, negate) => call(cap, member, operands)(negated(negate, b, sc)(k))
        }

  /** The member a comparison `op` calls, its operands, and whether its result is negated: `!=` is `eq` negated, `>`
    * and `>=` are `lt` and `le` with the operands swapped; `None` for another operator.
    */
  private def compared(op: Trees.BinOperator, args: List[Atom]): Option[(String, String, List[Atom], Boolean)] =
    import Trees.BinOperator.*
    op match
      case Eq  => Some(("Eq", "eq", args, false))
      case Neq => Some(("Eq", "eq", args, true))
      case Lt  => Some(("StrictPartialOrd", "lt", args, false))
      case Le  => Some(("PartialOrd", "le", args, false))
      case Gt  => Some(("StrictPartialOrd", "lt", args.reverse, false))
      case Ge  => Some(("PartialOrd", "le", args.reverse, false))
      case _   => None

  /** `k` after `!` where `negate`. */
  private def negated(negate: Boolean, b: Trees.BinOp, sc: Scope)(k: K): K =
    if negate then e => bind(Rhs.Prim(PrimOp.Not, List(e)), b, sc)(k) else k

  /** Comparison `b` on two scalars by the program's own body of its member (`spec/stdlib.md` Rule S4.9.f,
    * [[ownScalar]]); `None` for an arithmetic operator or where the program writes no such body.
    */
  private def ownOp(b: Trees.BinOp, args: List[Atom], sc: Scope)(k: K): Option[Expr] =
    compared(b.op, args).flatMap((_, member, operands, negate) =>
      ownScalar(typeOf(b.lhs, sc), member).map(f => bind(f(operands), b, sc)(negated(negate, b, sc)(k)))
    )

  /** Integer literal `l` lowered with value `v`, which includes a leading `-` (but not on `0`, whose
    * negation is a float's `-0.0`), so that at a type parameter `-9223372036854775808` reaches
    * `fromI64` as the most negative `i64` instead of wrapping before it is negated.
    */
  private[backend] def intLit(v: BigInt, l: Trees.IntLit, sc: Scope)(k: K): Expr =
    val t = typeOf(l, sc)
    ctype(t, l.span) match
      case f: CType.Float                                             => k(Atom.FloatC(BigDecimal(v), f))
      case _: CType.Slot | CType.Boxed | _: CType.Imm | _: CType.Flat =>
        val n = Atom.IntC(v, CType.Int(64, signed = true))
        tableCall(TableCall(t, symbols.prelude("FromInteger"), "fromI64", List(n)), l, sc)(k)

      /** In a clone, a literal of a type parameter that does not fit the instance's type: `fromI64` overflows. */
      case CType.Int(bits, signed) if !Arith.fits(v, bits, signed) =>
        val n = Atom.IntC(v, CType.Int(64, signed = true))
        bind(Rhs.Prim(PrimOp.Checked(PrimOp.Convert, position(l.span), true, false), List(n)), l, sc)(k)
      case c => k(Atom.IntC(v, c))

  /** Literal `l` with a point or an exponent, which is `t` with its sign, lowered with value `v`: a constant at a float
    * type, and the call of the member it stands for at any other.
    */
  private[backend] def floatLit(v: BigDecimal, t: Tree, l: Trees.FloatLit, sc: Scope)(k: K): Expr =
    ctype(typeOf(l, sc), l.span) match
      case c: CType.Float => k(Atom.FloatC(v, c))
      case _              =>
        MemberBodies.literal(t).fold(unsupported(l.span, "this literal", k)) { call =>
          val args = call.args.map(n => Atom.IntC(n.value, CType.Int(64, signed = true)))
          tableCall(TableCall(typeOf(l, sc), symbols.prelude(call.cap), call.member, args), l, sc)(k)
        }

  private[backend] def unaryOp(u: Trees.UnaryOp, sc: Scope)(k: K): Expr =
    val op = u.op match
      case Trees.UnaryOperator.Neg => PrimOp.Neg
      case Trees.UnaryOperator.Not => PrimOp.Not
    expr(u.operand, sc)(a =>
      if a.tpe.slot || dataOf(typeOf(u.operand, sc)).isDefined then
        val (cap, member) = if op == PrimOp.Neg then ("Numeric", "negate") else ("Boolean", "not")
        tableCall(TableCall(typeOf(u.operand, sc), symbols.prelude(cap), member, List(a)), u, sc)(k)
      else bind(Rhs.Prim(checked(op, u, List(a), sc), List(a)), u, sc)(k)
    )
