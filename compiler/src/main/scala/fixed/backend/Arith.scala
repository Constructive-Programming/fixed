package fixed.backend

import fixed.ast.Tree
import fixed.source.Span
import fixed.typer.Resolution

/** Integer operations with the checks the typer left ([[Resolution.Arith]], `spec/effects.md`
  * §3.6, "Compilation"): the machine operation and a branch to the abort ([[EmitLLVM]]). */
private[backend] trait Arith:
  this: Lower =>

  /** The arithmetic effects a lowered `handle` names: with one in code that `main` reaches
    * (`Backend.handles`), or in a package, a failed check aborts to the handler ([[Aborts]]); else it
    * ends the program, as `main`'s handler does (Rule E3.6.j). */
  private[backend] val arithHandled: scala.collection.mutable.Set[String] = scala.collection.mutable.Set.empty

  /** `file:line:column` of `span`. */
  private[backend] def position(at: Span): String =
    val span = calledAt.value.getOrElse(at)
    val file = span.file.getOrElse(unit.source)
    val (line, column) = file.lineColumn(span.start)
    s"${file.path}:$line:$column"

  /** `op` on `args` at `tree` in `sc` with the checks the typer left, less that of a result proved to fit in its own
    * body or at the call this version is for ([[ReadVersions]]); none recorded (a member called by name): every check. */
  private[backend] def checked(op: PrimOp, tree: Tree, args: List[Atom], sc: Scope): PrimOp =
    args.headOption.map(_.tpe) match
      case Some(_: CType.Int) if Arith.ops(op) =>
        val (overflow, zero) = unit.resolutionOf(tree) match
          case Some(Resolution.Arith(o, z)) => (o && !inRange(tree, sc), z)
          case _                            => (true, op == PrimOp.Div || op == PrimOp.Rem)
        if overflow || zero then PrimOp.Checked(op, position(tree.span), overflow, zero)
        else if Arith.exact(op) then PrimOp.Exact(op)
        else op
      case _ => op

object Arith:
  /** The integer operations that may leave their type's range or divide by zero. */
  val ops: Set[PrimOp] = Set(PrimOp.Add, PrimOp.Sub, PrimOp.Mul, PrimOp.Div, PrimOp.Rem, PrimOp.Neg, PrimOp.Convert)

  /** The operations that LLVM can be told not to leave their type's range. */
  val exact: Set[PrimOp] = Set(PrimOp.Add, PrimOp.Sub, PrimOp.Mul)

  /** Whether `v` is in the range of an integer of `bits` bits. */
  def fits(v: BigInt, bits: Int, signed: Boolean): Boolean =
    fixed.prover.VarType.named(s"${if signed then "i" else "u"}$bits").exists(_.contains(v))

  /** The operation of `Numeric`'s member `name` without `Overflow` (Rule E3.6.i), on an integer
    * (`int`) or a float, at position `at`: `wrapping…` wraps (`MIN / -1` is `MIN`), `saturating…`
    * gives the nearest bound; their `/` and `%` still check the divisor.
    */
  def unchecked(name: String, t: CType, at: String): Option[PrimOp] =
    val ops = Map("Add" -> PrimOp.Add, "Sub" -> PrimOp.Sub, "Mul" -> PrimOp.Mul, "Negate" -> PrimOp.Neg) ++
      Map("Div" -> PrimOp.Div, "Rem" -> PrimOp.Rem)
    val int = t match
      case _: CType.Int => true
      case _            => false
    name match
      case s"wrapping$o" =>
        ops.get(o).map(p =>
          if int && (p == PrimOp.Div || p == PrimOp.Rem) then PrimOp.Checked(p, at, false, true) else p
        )
      case s"saturating$o" => ops.get(o).filter(_ != PrimOp.Rem).map(p => if int then PrimOp.Saturating(p, at) else p)
      case _               => None
