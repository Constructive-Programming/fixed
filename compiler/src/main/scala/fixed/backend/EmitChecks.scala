package fixed.backend

import scala.collection.mutable

import fixed.backend.Atom.Var
import fixed.backend.EmitLLVM.Label

/** The checked integer operations of [[EmitLLVM]], and where a check that fails goes. */
private[backend] trait EmitChecks:
  this: EmitLLVM =>

  /** The tests for an abort right after a checked operation ([[Aborts.exit]]), by flag, each with the number of its
    * branch: a check that fails goes there itself, and after one that holds nothing is tested.
    */
  private[backend] val exits = mutable.Map.empty[String, String]

  /** That of the operation being emitted. */
  private val failing = scala.util.DynamicVariable(Option.empty[String])

  /** `emit` of `x = r`, before `body`: a failed check of `r` branches to the way out that `body` begins with, unless
    * the function resets its `area` between the two.
    */
  private[backend] def leaving[A](x: Var, r: Rhs, body: Expr, area: Option[Frames.Scope])(emit: => A): A =
    val exit = Aborts.exit(x, r, body).filter((flag, y) =>
      arithmetic.isDefined && !area.exists(s => s.resets(flag.name) || s.resets(y.name))
    ).map((flag, _) => exits.getOrElseUpdate(flag.name, ids.next()))
    failing.withValue(exit)(emit)

  /** `x = c(args)` on integers, starting in block `label`; the block emission continues in. A checked
    * operation has the checks `overflow` (Rule E3.6.b: the result is out of range, `MIN / -1`, a narrowing
    * `fromI64`) and `zero` (a zero divisor); each failure branches to the abort with kind 0 or 1 and
    * position `at` (none: the last argument's, a table entry's position, Rule CM4.6). A saturating one
    * has no overflow check, its result out of range being the nearest bound instead (Rule E3.6.i),
    * but a zero divisor still aborts.
    */
  private[backend] def checkedOp(x: Var, c: PrimOp.Checked | PrimOp.Saturating, args: List[Atom], label: Label): Label =
    val checked: (PrimOp.Checked, Boolean) = c match
      case c: PrimOp.Checked            => (c, false)
      case PrimOp.Saturating(inner, at) => (PrimOp.Checked(inner, at, false, inner == PrimOp.Div), true)
    val (PrimOp.Checked(op, at, overflow, zero), saturate) = checked

    /** The integer type checked: the operands', or the result's for a float truncated to it. */
    val CType.Int(bits, signed) = (if op == PrimOp.Truncate then x.ctype else args.head.tpe): @unchecked
    val n = ids.next()
    val ty = s"i$bits"
    val (operands, where) =
      if at.isEmpty && (overflow || zero) then (args.init, args.last) else (args, Atom.StrC(at))
    val List(a, b) = (operands.map(operand) :+ "").take(2): @unchecked
    val min = if signed then -(BigInt(1) << (bits - 1)) else BigInt(0)
    val max = (BigInt(1) << (bits - 1)) - 1
    val blocks = mutable.ListBuffer(label)
    def guard(cond: String, kind: Int): Unit =
      val k = ids.next()
      line(s"  br i1 $cond, label %fail.$k, label %ok.$k")
      line(s"fail.$k:")
      arithmetic match
        case None =>
          line(s"  call void @fx_panic_arith(i32 $kind, ptr ${operand(where)})")
          line("  unreachable")
        case Some((o, z)) =>
          line(s"  call void @fx_abort_arith(i64 ${if kind == 0 then o else z}, i32 $kind, ptr ${operand(where)})")
          line(s"  br label %${failing.value.fold(s"ok.$k")(n => s"then.$n")}")
      line(s"ok.$k:")
      blocks += Label(s"ok.$k")

    op match
      case PrimOp.Truncate =>
        /** In range when `lo < a < hi` before truncation toward zero: `lo` is `-1` for an unsigned
          * type, `-2^(bits-1) - 1` for a signed one, as the nearest float above it (`>=` `-2^(bits-1)`);
          * `hi` is `2^bits` or `2^(bits-1)`. Both are powers of two, exact in either float type. NaN
          * compares false (`ordered`), so it overflows.
          */
        val fty = EmitLLVM.llType(args.head.tpe)
        val hi = math.pow(2, if signed then bits - 1 else bits)
        val (loCmp, lo) = if signed then ("oge", -hi) else ("ogt", -1.0)
        line(s"  %lo.$n = fcmp $loCmp $fty $a, ${EmitLLVM.hexDouble(lo)}")
        line(s"  %hi.$n = fcmp olt $fty $a, ${EmitLLVM.hexDouble(hi)}")
        line(s"  %in.$n = and i1 %lo.$n, %hi.$n")
        line(s"  %ovf.$n = xor i1 %in.$n, true")
        guard(s"%ovf.$n", 0)
        line(s"  %${x.name} = ${Instructions.truncated(args.head.tpe, a, x.ctype)}")
      case PrimOp.Add | PrimOp.Sub | PrimOp.Mul | PrimOp.Neg if saturate =>
        /** LLVM's saturating intrinsics; a negation is `0 - a`, a product a fixed-point one of scale 0. */
        val s = if signed then "s" else "u"
        val (name, operands) = op match
          case PrimOp.Mul => (s"${s}mul.fix.sat.$ty", (s"$ty $a, $ty $b, i32 0", s"$ty, $ty, i32"))
          case PrimOp.Neg => (s"${s}sub.sat.$ty", (s"$ty 0, $ty $a", s"$ty, $ty"))
          case _          => (s"$s${op.toString.toLowerCase}.sat.$ty", (s"$ty $a, $ty $b", s"$ty, $ty"))
        declared(name) = s"declare $ty @llvm.$name(${operands._2})"
        line(s"  %${x.name} = call $ty @llvm.$name(${operands._1})")
      case PrimOp.Add | PrimOp.Sub | PrimOp.Mul if overflow =>
        val name = s"${if signed then "s" else "u"}${op.toString.toLowerCase}.with.overflow.$ty"
        declared(name) = s"declare { $ty, i1 } @llvm.$name($ty, $ty)"
        line(s"  %ov.$n = call { $ty, i1 } @llvm.$name($ty $a, $ty $b)")
        line(s"  %${x.name} = extractvalue { $ty, i1 } %ov.$n, 0")
        line(s"  %ovf.$n = extractvalue { $ty, i1 } %ov.$n, 1")
        guard(s"%ovf.$n", 0)
      case PrimOp.Neg if overflow =>
        line(s"  %ovf.$n = icmp ${if signed then "eq" else "ne"} $ty $a, $min")
        guard(s"%ovf.$n", 0)
        line(s"  %${x.name} = sub $ty 0, $a")
      case PrimOp.Div | PrimOp.Rem if counted(op, args).isDefined =>
        if zero then
          line(s"  %zero.$n = icmp eq $ty $b, 0")
          guard(s"%zero.$n", 1)
        counted(op, args).foreach(move(x, _))
      case PrimOp.Div | PrimOp.Rem =>
        line(s"  %zero.$n = icmp eq $ty $b, 0")
        if zero then guard(s"%zero.$n", 1)
        if signed then
          line(s"  %min.$n = icmp eq $ty $a, $min")
          line(s"  %m1.$n = icmp eq $ty $b, -1")
          line(s"  %ovf.$n = and i1 %min.$n, %m1.$n")
        if overflow && signed then guard(s"%ovf.$n", 0)

        /** Divide by 1 where `MIN / -1` is not checked (`wrappingDiv`: `MIN`), and after an abort
          * after which the code goes on ([[exits]]), whose result is discarded.
          */
        val returns = arithmetic.isDefined && failing.value.isEmpty
        val bad = Option.when(signed && (!overflow || returns))(s"%ovf.$n").toList ++
          Option.when(zero && returns)(s"%zero.$n")
        val divisor = if bad.isEmpty then b else s"%d.$n"
        if bad.nonEmpty then
          if bad.sizeIs == 2 then line(s"  %bad.$n = or i1 ${bad.mkString(", ")}")
          line(s"  %d.$n = select i1 ${if bad.sizeIs == 2 then s"%bad.$n" else bad.head}, $ty 1, $ty $b")
        val name = if op == PrimOp.Div then "div" else "rem"
        val result = if saturate && signed then s"%q.$n" else s"%${x.name}"
        line(s"  $result = ${if signed then "s" else "u"}$name $ty $a, $divisor")
        if saturate && signed then line(s"  %${x.name} = select i1 %ovf.$n, $ty $max, $ty $result")
      case PrimOp.Convert if overflow =>
        x.ctype match
          case CType.Int(to, true) if signed =>
            line(s"  %${x.name} = trunc $ty $a to i$to")
            line(s"  %back.$n = sext i$to %${x.name} to $ty")
            line(s"  %ovf.$n = icmp ne $ty %back.$n, $a")
            guard(s"%ovf.$n", 0)
          case CType.Int(to, toSigned) =>
            val most = (BigInt(1) << (if toSigned then to - 1 else to)) - 1
            line(s"  %ovf.$n = icmp ${if to >= bits && signed then s"slt $ty $a, 0" else s"ugt $ty $a, $most"}")
            guard(s"%ovf.$n", 0)
            blocks += prim(x, op, operands, blocks.last)
          case _ => blocks += prim(x, op, operands, label)
      case _ => blocks += prim(x, op, operands, label)
    blocks.last
