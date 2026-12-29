package fixed.backend

/** The LLVM instruction or intrinsic of each primitive operation. */
private[backend] object Instructions:

  /** The LLVM intrinsic of each float operation of one operand (`spec/stdlib.md` Rules S4.9.h, S4.9.i). */
  val floatIntrinsic: Map[PrimOp, String] = Map(
    PrimOp.Sqrt -> "sqrt",
    PrimOp.Abs -> "fabs",
    PrimOp.Sin -> "sin",
    PrimOp.Cos -> "cos",
    PrimOp.Exp -> "exp",
    PrimOp.Log -> "log",
    PrimOp.Floor -> "floor"
  )

  val u64: CType = CType.Int(64, signed = false)

  /** The runtime's function that converts between `u64` and a float, from `from` to `to`. */
  private def converts(from: CType, to: CType): String =
    def spelled(t: CType) = t match
      case CType.Float(bits) => s"f$bits"
      case _                 => "u64"
    s"@fx_${spelled(from)}_to_${spelled(to)}"

  /** The declarations of these functions. */
  lazy val declarations: List[String] =
    List(32, 64).map(CType.Float(_)).flatMap(f => List(u64 -> f, f -> u64)).map((from, to) =>
      unsigned(from, "", to).replaceFirst("call", "declare")
    )

  /** `a` converted between `u64` and a float by the runtime, whose function suits the processor (Rule S4.9.j). */
  def unsigned(from: CType, a: String, to: CType): String =
    s"call ${EmitLLVM.llType(to)} ${converts(from, to)}(${EmitLLVM.llType(from)} $a)"

  /** `a` of the float type `from`, truncated to the integer type `to`, which it fits. */
  def truncated(from: CType, a: String, to: CType): String =
    if to == u64 then unsigned(from, a, to)
    else
      s"fpto${if to == CType.Int(64, true) then "si" else "ui"} ${EmitLLVM.llType(from)} $a to ${EmitLLVM.llType(to)}"

  /** The conversion of an integer of `from` bits, `signed` or not, to type `to` of another width or a float. */
  def conversion(from: Int, signed: Boolean, to: CType): String = to match
    case CType.Int(bits, _) if bits < from => "trunc"
    case CType.Int(_, _)                   => if signed then "sext" else "zext"
    case _                                 => if signed then "sitofp" else "uitofp"

  def instruction(op: PrimOp, t: CType): String =
    (op, t) match
      case (PrimOp.Add, CType.Float(_)) => "fadd"
      case (PrimOp.Sub, CType.Float(_)) => "fsub"
      case (PrimOp.Mul, CType.Float(_)) => "fmul"
      case (PrimOp.Div, CType.Float(_)) => "fdiv"
      case (PrimOp.Rem, CType.Float(_)) => "frem"
      case (PrimOp.Add, _)              => "add"
      case (PrimOp.Sub, _)              => "sub"
      case (PrimOp.Mul, _)              => "mul"
      case (PrimOp.BitAnd, _)           => "and"
      case (PrimOp.BitOr, _)            => "or"
      case (PrimOp.BitXor, _)           => "xor"
      case (cmp, CType.Float(_))        => "fcmp " + floatCmp(cmp)
      case (cmp, _)                     => "icmp " + intCmp(cmp, t)

  private def floatCmp(op: PrimOp): String =
    op match
      case PrimOp.Eq => "oeq"
      case PrimOp.Ne => "une"
      case PrimOp.Lt => "olt"
      case PrimOp.Le => "ole"
      case PrimOp.Gt => "ogt"
      case _         => "oge"

  /** Comparison `op` on integers of Core type `t`: signed or unsigned as `t` is; any other type unsigned. */
  private def intCmp(op: PrimOp, t: CType): String =
    val s = t match
      case CType.Int(_, true) => "s"
      case _                  => "u"
    op match
      case PrimOp.Eq => "eq"
      case PrimOp.Ne => "ne"
      case PrimOp.Lt => s + "lt"
      case PrimOp.Le => s + "le"
      case PrimOp.Gt => s + "gt"
      case _         => s + "ge"
