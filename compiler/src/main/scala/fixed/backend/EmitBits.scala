package fixed.backend

import EmitLLVM.Label

/** LLVM emission for fixed-width shifts, zero-defined bit counts and funnel-shift rotations
  * (`spec/stdlib.md` Rule S4.9.m, `formal/Fixed/BitOps.lean`).
  */
private[backend] trait EmitBits:
  this: EmitLLVM =>

  /** Lower total shifts, zero-defined counts (`ctpop`/`ctlz`/`cttz`) and rotations (`fshl`/`fshr`)
    * on a fixed-width integer operand of width `bits`.
    */
  protected def emitBitOp(x: Atom.Var, op: PrimOp, args: List[Atom], bits: Int, label: Label): Label =
    val ty = s"i$bits"
    val a = operand(args.head)
    op match
      case PrimOp.Shl | PrimOp.LShr | PrimOp.AShr =>
        val instr = if op == PrimOp.Shl then "shl" else if op == PrimOp.LShr then "lshr" else "ashr"
        def emitArithShift(amt: String): Unit = line(s"  %${x.name} = ashr $ty $a, $amt")
        args(1) match
          case Atom.IntC(raw, _) =>
            val u = raw.mod(BigInt(1) << 64)
            if u == 0 then aliases(x.name) = a
            else if op == PrimOp.AShr then emitArithShift(u.min(BigInt(bits - 1)).toString)
            else if u >= bits then aliases(x.name) = "0"
            else line(s"  %${x.name} = $instr $ty $a, $u")
          case distAtom =>
            val n = ids.next()
            val d = operand(distAtom)
            val fallback = if op == PrimOp.AShr then bits - 1 else 0
            line(s"  %sh.in.$n = icmp ult i64 $d, $bits")
            line(s"  %sh.d64.$n = select i1 %sh.in.$n, i64 $d, i64 $fallback")
            val shiftAmt =
              if bits == 64 then s"%sh.d64.$n"
              else
                line(s"  %sh.dw.$n = trunc i64 %sh.d64.$n to $ty")
                s"%sh.dw.$n"
            if op == PrimOp.AShr then emitArithShift(shiftAmt)
            else
              line(s"  %sh.v.$n = $instr $ty $a, $shiftAmt")
              line(s"  %${x.name} = select i1 %sh.in.$n, $ty %sh.v.$n, $ty 0")
      case PrimOp.Ctpop | PrimOp.Ctlz | PrimOp.Cttz =>
        val (base, zeroFlag) = op match
          case PrimOp.Ctpop => ("ctpop", false)
          case PrimOp.Ctlz  => ("ctlz", true)
          case _            => ("cttz", true)
        val name = s"$base.$ty"
        declared(name) = if zeroFlag then s"declare $ty @llvm.$name($ty, i1)" else s"declare $ty @llvm.$name($ty)"
        val callExpr = if zeroFlag then s"call $ty @llvm.$name($ty $a, i1 false)" else s"call $ty @llvm.$name($ty $a)"
        if bits == 64 then line(s"  %${x.name} = $callExpr")
        else
          val n = ids.next()
          line(s"  %bc.$n = $callExpr")
          line(s"  %${x.name} = zext $ty %bc.$n to i64")
      case _ =>
        val base = if op == PrimOp.Rotl then "fshl" else "fshr"
        val name = s"$base.$ty"
        def funnel(amt: String): Unit =
          declared(name) = s"declare $ty @llvm.$name($ty, $ty, $ty)"
          line(s"  %${x.name} = call $ty @llvm.$name($ty $a, $ty $a, $ty $amt)")
        args(1) match
          case Atom.IntC(raw, _) =>
            val r = raw.mod(BigInt(bits)).toInt
            if r == 0 then aliases(x.name) = a else funnel(r.toString)
          case distAtom =>
            val d = operand(distAtom)
            if bits == 64 then funnel(d)
            else
              val n = ids.next()
              line(s"  %rot.w.$n = trunc i64 $d to $ty")
              funnel(s"%rot.w.$n")
    label
