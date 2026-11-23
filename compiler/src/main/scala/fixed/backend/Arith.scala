package fixed.backend

import fixed.ast.Tree
import fixed.typer.Resolution
import fixed.util.Span

/** Integer operations with the checks the typer left ([[Resolution.Arith]], `spec/effects.md`
  * §3.6, "Compilation"): the machine operation and a branch to the abort ([[EmitLLVM]]). */
private[backend] trait Arith:
  this: Lower =>

  /** The arithmetic effects a lowered `handle` names: with one, a failed check aborts to the
    * handler ([[Aborts]]); else it ends the program, as `main`'s handler does (Rule E3.6.j). */
  private[backend] val arithHandled: scala.collection.mutable.Set[String] = scala.collection.mutable.Set.empty

  /** `file:line:column` of `span`. */
  private[backend] def position(span: Span): String =
    val file = span.file.getOrElse(unit.source)
    val (line, column) = file.lineColumn(span.start)
    s"${file.path}:$line:$column"

  /** `op` on `args` at `tree` with the checks the typer left; none recorded (a member called by
    * name): every check. */
  private[backend] def checked(op: PrimOp, tree: Tree, args: List[Atom]): PrimOp =
    args.headOption.map(_.tpe) match
      case Some(_: CType.Int) if Arith.ops(op) =>
        val (overflow, zero) = unit.resolutionOf(tree) match
          case Some(Resolution.Arith(o, z)) => (o, z)
          case _                            => (true, op == PrimOp.Div || op == PrimOp.Rem)
        if overflow || zero then PrimOp.Checked(op, position(tree.span), overflow, zero) else op
      case _ => op

  /** Sets the position a table entry's check reports (`fx_arith_at`) to `tree`'s, then `rest`. */
  private[backend] def site(tree: Tree)(rest: Expr): Expr =
    Expr.Let(
      fresh("site", CType.Unit),
      Rhs.Call("fx_arith_at", List(Atom.StrC(position(tree.span))), runtime = true),
      rest
    )

object Arith:
  /** The integer operations that may leave their type's range or divide by zero. */
  val ops: Set[PrimOp] = Set(PrimOp.Add, PrimOp.Sub, PrimOp.Mul, PrimOp.Div, PrimOp.Rem, PrimOp.Neg, PrimOp.Convert)

  /** Whether `v` is in the range of an integer of `bits` bits. */
  def fits(v: BigInt, bits: Int, signed: Boolean): Boolean =
    fixed.prover.VarType.named(s"${if signed then "i" else "u"}$bits").exists(_.contains(v))
