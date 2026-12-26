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
