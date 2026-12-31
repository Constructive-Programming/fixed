package fixed.backend

import java.nio.file.Files

import scala.sys.process.{Process, ProcessLogger}

import fixed.diagnostics.DiagCode
import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.SourceFile

/** End-to-end verification of `Bits`, `SignedBits`, `BitSize`, `BitComposition` and `BitRotation`
  * (`docs/plans/bit-manipulation.md`, `spec/stdlib.md` §4.9.m).
  */
class BitManipulationRunSuite extends munit.FunSuite, EmitHarness:

  /** The test of all eight widths builds one large program in three modes: 162 s on a slow CI runner. */
  override val munitTimeout: scala.concurrent.duration.Duration =
    scala.concurrent.duration.Duration(300, "s")

  private val u64Mask = (BigInt(1) << 64) - 1

  /** Independent Scala bit-vector oracle matching `spec/stdlib.md` §4.9.m. */
  private object Oracle:
    def u(v: BigInt, w: Int): BigInt = v.mod(BigInt(1) << w)
    def wrap(v: BigInt, w: Int, signed: Boolean): BigInt =
      val m = u(v, w)
      if signed && m.testBit(w - 1) then m - (BigInt(1) << w) else m
    def and(a: BigInt, b: BigInt, w: Int, s: Boolean): BigInt = wrap(u(a, w) & u(b, w), w, s)
    def or(a: BigInt, b: BigInt, w: Int, s: Boolean): BigInt = wrap(u(a, w) | u(b, w), w, s)
    def xor(a: BigInt, b: BigInt, w: Int, s: Boolean): BigInt = wrap(u(a, w) ^ u(b, w), w, s)
    def not(a: BigInt, w: Int, s: Boolean): BigInt = wrap(u(a, w) ^ ((BigInt(1) << w) - 1), w, s)
    def shl(a: BigInt, d: BigInt, w: Int, s: Boolean): BigInt =
      val du = d & u64Mask
      if du >= w then BigInt(0) else wrap((u(a, w) << du.toInt) & ((BigInt(1) << w) - 1), w, s)
    def lshr(a: BigInt, d: BigInt, w: Int, s: Boolean): BigInt =
      val du = d & u64Mask
      if du >= w then BigInt(0) else wrap(u(a, w) >> du.toInt, w, s)
    def ashr(a: BigInt, d: BigInt, w: Int): BigInt =
      val du = d & u64Mask
      wrap(wrap(a, w, signed = true) >> du.min(BigInt(w - 1)).toInt, w, signed = true)
    def countOnes(a: BigInt, w: Int): BigInt = BigInt(u(a, w).bitCount)
    def leadingZeros(a: BigInt, w: Int): BigInt =
      val ua = u(a, w)
      BigInt(if ua == 0 then w else w - ua.bitLength)
    def trailingZeros(a: BigInt, w: Int): BigInt =
      val ua = u(a, w)
      BigInt(if ua == 0 then w else ua.lowestSetBit)
    def bitIndex(a: BigInt, i: BigInt, w: Int): Boolean =
      val iu = i & u64Mask
      iu < w && u(a, w).testBit(iu.toInt)
    def rotl(a: BigInt, d: BigInt, w: Int, s: Boolean): BigInt =
      val ua = u(a, w)
      val r = ((d & u64Mask) % w).toInt
      val res = if r == 0 then ua else ((ua << r) | (ua >> (w - r))) & ((BigInt(1) << w) - 1)
      wrap(res, w, s)
    def rotr(a: BigInt, d: BigInt, w: Int, s: Boolean): BigInt =
      val ua = u(a, w)
      val r = ((d & u64Mask) % w).toInt
      val res = if r == 0 then ua else ((ua >> r) | (ua << (w - r))) & ((BigInt(1) << w) - 1)
      wrap(res, w, s)

  private def mixDigest(h: BigInt, v: BigInt): BigInt = ((h * BigInt(1315423911)) + (v & u64Mask) + BigInt(1)) & u64Mask

  private def diagCodes(src: String): List[DiagCode] =
    Compiler.compile(CompilationUnit(SourceFile("<unit>", src))).diagnostics.map(_.code)

  test("exhaustive byte oracle: all 256x256 u8 and i8 pairs, complements and boundary shifts/rotations/counts"):
    val pairHash = (0 until 256).foldLeft(BigInt(0)) { (h0, a) =>
      (0 until 256).foldLeft(h0) { (h, b) =>
        val (ua, ub) = (BigInt(a), BigInt(b))
        val (sa, sb) = (Oracle.wrap(ua, 8, true), Oracle.wrap(ub, 8, true))
        List(
          Oracle.and(ua, ub, 8, false),
          Oracle.or(ua, ub, 8, false),
          Oracle.xor(ua, ub, 8, false),
          Oracle.and(sa, sb, 8, true),
          Oracle.or(sa, sb, 8, true),
          Oracle.xor(sa, sb, 8, true)
        ).foldLeft(h)(mixDigest)
      }
    }
    val dists =
      List(BigInt(0), BigInt(1), BigInt(7), BigInt(8), BigInt(9), BigInt(255), BigInt(256), BigInt(1) << 32, u64Mask)
    val expected = (0 until 256).foldLeft(pairHash) { (h0, a) =>
      val ua = BigInt(a)
      val sa = Oracle.wrap(ua, 8, true)
      val h1 = List(
        Oracle.not(ua, 8, false),
        Oracle.not(sa, 8, true),
        Oracle.countOnes(ua, 8),
        Oracle.leadingZeros(ua, 8),
        Oracle.trailingZeros(ua, 8),
        Oracle.countOnes(sa, 8),
        Oracle.leadingZeros(sa, 8),
        Oracle.trailingZeros(sa, 8)
      ).foldLeft(h0)(mixDigest)
      dists.foldLeft(h1) { (h, d) =>
        List(
          Oracle.shl(ua, d, 8, false),
          Oracle.lshr(ua, d, 8, false),
          Oracle.rotl(ua, d, 8, false),
          Oracle.rotr(ua, d, 8, false),
          BigInt(if Oracle.bitIndex(ua, d, 8) then 1 else 0),
          Oracle.shl(sa, d, 8, true),
          Oracle.lshr(sa, d, 8, true),
          Oracle.ashr(sa, d, 8),
          Oracle.rotl(sa, d, 8, true),
          Oracle.rotr(sa, d, 8, true),
          BigInt(if Oracle.bitIndex(sa, d, 8) then 1 else 0)
        ).foldLeft(h)(mixDigest)
      }
    }

    val src =
      """use std.io.Console
        |
        |fn mix(h: u64, v: u64) -> u64 = h.wrappingMul(1315423911).wrappingAdd(v).wrappingAdd(1)
        |
        |fn s2uExact(x: i8) -> u64 =
        |    if x < 0: (0 is u64).wrappingSub((0 - x.toI64()).toU64())
        |    else: x.toU64()
        |
        |fn toI8Raw(n: u64) -> i8 with Overflow =
        |    if n < 128: n.toI8()
        |    else: (n.toI64() - 256).toI8()
        |
        |fn stepPair(h: u64, a: u64, b: u64) -> u64 with Overflow =
        |    let ua = (a.and(255)).toU8()
        |    let ub = (b.and(255)).toU8()
        |    let sa = toI8Raw(a.and(255))
        |    let sb = toI8Raw(b.and(255))
        |    let h1 = mix(h, ua.and(ub).toU64())
        |    let h2 = mix(h1, ua.or(ub).toU64())
        |    let h3 = mix(h2, ua.xor(ub).toU64())
        |    let h4 = mix(h3, s2uExact(sa.and(sb)))
        |    let h5 = mix(h4, s2uExact(sa.or(sb)))
        |    mix(h5, s2uExact(sa.xor(sb)))
        |
        |rec fn pairsInner(a: u64, b: u64, h: u64) -> u64 with Overflow =
        |    if b >= 256: h
        |    else: pairsInner(a, b + 1, stepPair(h, a, b))
        |
        |rec fn pairsOuter(a: u64, h: u64) -> u64 with Overflow =
        |    if a >= 256: h
        |    else: pairsOuter(a + 1, pairsInner(a, 0, h))
        |
        |fn stepDist(h: u64, ua: u8, sa: i8, d: u64) -> u64 =
        |    let h1 = mix(h, ua.shiftLeft(d).toU64())
        |    let h2 = mix(h1, ua.shiftRightLogical(d).toU64())
        |    let h3 = mix(h2, ua.rotateLeft(d).toU64())
        |    let h4 = mix(h3, ua.rotateRight(d).toU64())
        |    let h5 = mix(h4, if ua.bitIndex(d): 1 else: 0)
        |    let h6 = mix(h5, s2uExact(sa.shiftLeft(d)))
        |    let h7 = mix(h6, s2uExact(sa.shiftRightLogical(d)))
        |    let h8 = mix(h7, s2uExact(sa.shiftRightArithmetic(d)))
        |    let h9 = mix(h8, s2uExact(sa.rotateLeft(d)))
        |    let h10 = mix(h9, s2uExact(sa.rotateRight(d)))
        |    mix(h10, if sa.bitIndex(d): 1 else: 0)
        |
        |rec fn singles(a: u64, h: u64) -> u64 with Overflow =
        |    if a >= 256: h
        |    else:
        |        let ua = (a.and(255)).toU8()
        |        let sa = toI8Raw(a.and(255))
        |        let h1 = mix(h, ua.not().toU64())
        |        let h2 = mix(h1, s2uExact(sa.not()))
        |        let h3 = mix(h2, ua.countOnes())
        |        let h4 = mix(h3, ua.leadingZeros())
        |        let h5 = mix(h4, ua.trailingZeros())
        |        let h6 = mix(h5, sa.countOnes())
        |        let h7 = mix(h6, sa.leadingZeros())
        |        let h8 = mix(h7, sa.trailingZeros())
        |        let ds = [0 is u64, 1, 7, 8, 9, 255, 256, 4294967296, u64.max]
        |        let h9 = ds.fold(h8, (acc, d) -> stepDist(acc, ua, sa, d))
        |        singles(a + 1, h9)
        |
        |fn main() -> () with Console + Overflow =
        |    let h = singles(0, pairsOuter(0, 0))
        |    Console.printLine(h.show())
        |""".stripMargin
    for (label, mode) <- List(("default", Mode.Default), ("no_spec", Mode.NoSpecialise)) do
      val (code, out, err) = run(s"bit_byte_oracle_$label", src, "", mode)
      assertEquals(code, 0, s"$label: $err")
      assertEquals(out, s"$expected\n", label)

  test("all eight integer widths: runtime, generic tables, and constant folding match oracle"):
    final case class WidthCase(
        tpe: String,
        bits: Int,
        signed: Boolean,
        vals: List[BigInt],
        dists: List[BigInt]
    )
    val cases = List(
      WidthCase(
        "u8",
        8,
        false,
        List(0, 1, 44, 0x55, 0xaa, 128, 255),
        List(0, 1, 5, 7, 8, 9, 256, BigInt(1) << 32, u64Mask)
      ),
      WidthCase(
        "i8",
        8,
        true,
        List(0, 1, -1, -2, 44, -86, 85, -128, 127),
        List(0, 1, 5, 7, 8, 9, 256, BigInt(1) << 32, u64Mask)
      ),
      WidthCase(
        "u16",
        16,
        false,
        List(0, 1, 0x5555, 0xaaaa, 0x8000, 0xffff, 0x1234),
        List(0, 1, 15, 16, 17, 256, BigInt(1) << 32, u64Mask)
      ),
      WidthCase(
        "i16",
        16,
        true,
        List(0, 1, -1, -2, 0x5555, -21846, -32768, 32767),
        List(0, 1, 15, 16, 17, 256, BigInt(1) << 32, u64Mask)
      ),
      WidthCase(
        "u32",
        32,
        false,
        List(0, 1, 0x55555555L, 0xaaaaaaaaL, 0x80000000L, 0xffffffffL, 0x12345678L).map(BigInt(_)),
        List(0, 1, 13, 17, 31, 32, 33, 256, BigInt(1) << 32, u64Mask)
      ),
      WidthCase(
        "i32",
        32,
        true,
        List(0, 1, -1, -2, 0x55555555, -1431655766, Int.MinValue, Int.MaxValue).map(BigInt(_)),
        List(0, 1, 13, 17, 31, 32, 33, 256, BigInt(1) << 32, u64Mask)
      ),
      WidthCase(
        "u64",
        64,
        false,
        List(
          BigInt(0),
          BigInt(1),
          BigInt("6148914691236517205"),
          BigInt("12297829382473034410"),
          BigInt(1) << 63,
          u64Mask
        ),
        List(0, 1, 13, 63, 64, 65, 256, BigInt(1) << 32, u64Mask)
      ),
      WidthCase(
        "i64",
        64,
        true,
        List(
          BigInt(0),
          BigInt(1),
          BigInt(-1),
          BigInt(-2),
          BigInt("6148914691236517205"),
          BigInt(Long.MinValue),
          BigInt(Long.MaxValue)
        ),
        List(0, 1, 13, 63, 64, 65, 256, BigInt(1) << 32, u64Mask)
      )
    )
    def lit(v: BigInt, tpe: String): String =
      if tpe == "i64" && v == BigInt(Long.MinValue) then "i64.min"
      else s"($v is $tpe)"
    val expectedLines = scala.collection.mutable.ListBuffer.empty[String]
    val decls = new StringBuilder
    val calls = new StringBuilder
    decls.append(
      """use std.io.Console
        |
        |fn genBits(x: W is Bits, y: W, d: u64) -> W =
        |    x.and(y).xor(x.or(y.not())).xor(x.shiftLeft(d)).xor(x.shiftRightLogical(d))
        |
        |fn genSigned(x: W is SignedBits, d: u64) -> W = x.shiftRightArithmetic(d)
        |
        |fn genComp(x: W is BitComposition, i: u64) -> u64 =
        |    x.bitSize().wrappingAdd(x.countOnes().wrappingMul(100))
        |        .wrappingAdd(x.leadingZeros().wrappingMul(10000))
        |        .wrappingAdd(x.trailingZeros().wrappingMul(1000000))
        |        .wrappingAdd(if x.bitIndex(i): 1 else: 0)
        |
        |fn genRot(x: W is BitRotation, d: u64) -> (W, W) = (x.rotateLeft(d), x.rotateRight(d))
        |
        |""".stripMargin
    )
    for (c, ci) <- cases.zipWithIndex do
      val x = c.vals(c.vals.size / 2)
      val y = c.vals.last
      val xs = lit(x, c.tpe)
      val ys = lit(y, c.tpe)
      val bAcc = c.dists.foldLeft(BigInt(0)) { (acc, d) =>
        val bRes = Oracle.xor(
          Oracle.xor(
            Oracle.xor(
              Oracle.and(x, y, c.bits, c.signed),
              Oracle.or(x, Oracle.not(y, c.bits, c.signed), c.bits, c.signed),
              c.bits,
              c.signed
            ),
            Oracle.shl(x, d, c.bits, c.signed),
            c.bits,
            c.signed
          ),
          Oracle.lshr(x, d, c.bits, c.signed),
          c.bits,
          c.signed
        )
        Oracle.xor(acc, bRes, c.bits, c.signed)
      }
      val cAcc = c.dists.foldLeft(BigInt(0)) { (acc, d) =>
        val compRes = BigInt(c.bits) + Oracle.countOnes(x, c.bits) * 100 +
          Oracle.leadingZeros(x, c.bits) * 10000 + Oracle.trailingZeros(x, c.bits) * 1000000 +
          (if Oracle.bitIndex(x, d, c.bits) then 1 else 0)
        (acc + compRes) & u64Mask
      }
      val rlAcc =
        c.dists.foldLeft(BigInt(0))((acc, d) => Oracle.xor(acc, Oracle.rotl(x, d, c.bits, c.signed), c.bits, c.signed))
      val rrAcc =
        c.dists.foldLeft(BigInt(0))((acc, d) => Oracle.xor(acc, Oracle.rotr(x, d, c.bits, c.signed), c.bits, c.signed))
      val bBody = c.dists.map(d => s"genBits($xs, $ys, ($d is u64))").reduce((a, b) => s"$a.xor($b)")
      val cBody = c.dists.map(d => s"genComp($xs, ($d is u64))").reduce((a, b) => s"$a.wrappingAdd($b)")
      val rlBody = c.dists.map(d => s"genRot($xs, ($d is u64)).first").reduce((a, b) => s"$a.xor($b)")
      val rrBody = c.dists.map(d => s"genRot($xs, ($d is u64)).second").reduce((a, b) => s"$a.xor($b)")
      decls.append(s"fn fb$ci() -> ${c.tpe} = $bBody\nlet cb$ci: ${c.tpe} = fb$ci()\n")
      decls.append(s"fn fc$ci() -> u64 = $cBody\nlet cc$ci: u64 = fc$ci()\n")
      decls.append(s"fn frl$ci() -> ${c.tpe} = $rlBody\nlet crl$ci: ${c.tpe} = frl$ci()\n")
      decls.append(s"fn frr$ci() -> ${c.tpe} = $rrBody\nlet crr$ci: ${c.tpe} = frr$ci()\n")
      calls.append(s"    Console.printLine(cb$ci.show())\n    Console.printLine(fb$ci().show())\n")
      calls.append(s"    Console.printLine(cc$ci.show())\n    Console.printLine(fc$ci().show())\n")
      calls.append(s"    Console.printLine(crl$ci.show())\n    Console.printLine(frl$ci().show())\n")
      calls.append(s"    Console.printLine(crr$ci.show())\n    Console.printLine(frr$ci().show())\n")
      expectedLines ++= List(bAcc, bAcc, cAcc, cAcc, rlAcc, rlAcc, rrAcc, rrAcc).map(_.toString)
      if c.signed then
        val sAcc = c.dists.foldLeft(BigInt(0))((acc, d) => Oracle.xor(acc, Oracle.ashr(x, d, c.bits), c.bits, true))
        val sBody = c.dists.map(d => s"genSigned($xs, ($d is u64))").reduce((a, b) => s"$a.xor($b)")
        decls.append(s"fn fs$ci() -> ${c.tpe} = $sBody\nlet cs$ci: ${c.tpe} = fs$ci()\n")
        calls.append(s"    Console.printLine(cs$ci.show())\n    Console.printLine(fs$ci().show())\n")
        expectedLines ++= List(sAcc.toString, sAcc.toString)

    val src = s"$decls\nfn main() -> () with Console =\n$calls"
    val (warnings, _) = Backend.build(Native.compiled("<unit>", src)).fold(ds => fail(ds.toString), identity)
    assertEquals(warnings, Nil)
    val expected = expectedLines.mkString("", "\n", "\n")
    for (label, mode) <- List(
        ("default", Mode.Default),
        ("no_spec", Mode.NoSpecialise),
        ("no_rec_inline", Mode.Default.copy(recursiveInline = false))
      )
    do
      val (code, out, err) = run(s"bit_widths_$label", src, "", mode)
      assertEquals(code, 0, s"$label: $err")
      assertEquals(out, expected, label)

  test("Boolean.not preserved, independent capabilities compile alone, invalid satisfactions and E066 rejected"):
    val okSrc =
      """use std.io.Console
        |
        |fn onlySize(x: W is BitSize) -> u64 = x.bitSize()
        |fn onlyRot(x: W is BitRotation, d: u64) -> W = x.rotateLeft(d).rotateRight(d)
        |fn onlyComp(x: W is BitComposition) -> u64 = x.countOnes().wrappingAdd(x.bitSize())
        |
        |fn main() -> () with Console =
        |    Console.printLine((true).not().show())
        |    Console.printLine((!false).show())
        |    Console.printLine((0 is u8).not().show())
        |    Console.printLine(onlySize(44 is u8).show())
        |    Console.printLine(onlyRot(44 is u8, 5).show())
        |    Console.printLine(onlyComp(44 is u8).show())
        |""".stripMargin
    val _ = check("bit_indep_bool", okSrc, "false\ntrue\n255\n8\n44\n11\n")

    assert(diagCodes("fn f(x: u8) -> u8 = x.shiftRightArithmetic(1)\nfn main() -> () = ()\n").nonEmpty)
    assert(diagCodes("fn f(x: bool) -> bool = x.xor(true)\nfn main() -> () = ()\n").nonEmpty)
    assert(diagCodes("fn f(x: f64) -> f64 = x.and(1.0)\nfn main() -> () = ()\n").nonEmpty)
    assert(diagCodes("fn f(x: u8, y: u16) -> u8 = x.and(y)\nfn main() -> () = ()\n").nonEmpty)
    assert(diagCodes("fn f(x: u8) -> u8 = x.shiftLeft(-1)\nfn main() -> () = ()\n").nonEmpty)

    val e066Cases = List(
      "u8 satisfies Bits:\n    fn and(other: u8) -> u8 = 0\n    fn or(other: u8) -> u8 = 0\n    fn xor(other: u8) -> u8 = 0\n    fn not -> u8 = 0\n    fn shiftLeft(d: u64) -> u8 = 0\n    fn shiftRightLogical(d: u64) -> u8 = 0\n",
      "i8 satisfies SignedBits:\n    fn shiftRightArithmetic(d: u64) -> i8 = 0\n",
      "u32 satisfies BitSize:\n    fn bitSize -> u64 = 99\n",
      "u64 satisfies BitComposition:\n    fn countOnes -> u64 = 0\n    fn leadingZeros -> u64 = 0\n    fn trailingZeros -> u64 = 0\n    fn bitIndex(i: u64) -> bool = false\n    fn foldSetBits(init: R, f: (R, u64) -> R with E) -> R with E = init\n",
      "u16 satisfies BitRotation:\n    fn rotateLeft(d: u64) -> u16 = self\n    fn rotateRight(d: u64) -> u16 = self\n"
    )
    for c <- e066Cases do
      assert(diagCodes(c + "fn main() -> () = ()\n").contains(DiagCode.E066), s"expected E066 for:\n$c")

  test("custom data provider and unrelated same-named user capability methods keep user semantics"):
    val src =
      """use std.io.Console
        |
        |data Mask:
        |    Mask(v: u8)
        |
        |Mask satisfies Bits:
        |    fn and(other: Mask) -> Mask = Mask.Mask(self.v.or(other.v))
        |    fn or(other: Mask) -> Mask = Mask.Mask(self.v.and(other.v))
        |    fn xor(other: Mask) -> Mask = Mask.Mask(self.v.xor(other.v).xor(1))
        |    fn not -> Mask = Mask.Mask(self.v.wrappingAdd(1))
        |    fn shiftLeft(d: u64) -> Mask = Mask.Mask(self.v.shiftLeft(d).or(1))
        |    fn shiftRightLogical(d: u64) -> Mask = Mask.Mask(self.v.shiftRightLogical(d))
        |
        |Mask satisfies BitSize:
        |    fn bitSize -> u64 = 12
        |
        |Mask satisfies BitComposition:
        |    fn countOnes -> u64 = self.v.countOnes().wrappingAdd(100)
        |    fn leadingZeros -> u64 = self.v.leadingZeros()
        |    fn trailingZeros -> u64 = self.v.trailingZeros()
        |    fn bitIndex(i: u64) -> bool = !self.v.bitIndex(i)
        |    fn foldSetBits(init: R, f: (R, Mask) -> R with E) -> R with E =
        |        self.v.foldSetBits(init, (acc, bit) -> f(acc, Mask.Mask(bit)))
        |
        |Mask satisfies BitRotation:
        |    fn rotateLeft(d: u64) -> Mask = Mask.Mask(self.v.rotateRight(d))
        |    fn rotateRight(d: u64) -> Mask = Mask.Mask(self.v.rotateLeft(d))
        |
        |cap CustomNot:
        |    fn not -> Self
        |
        |u8 satisfies CustomNot:
        |    fn not -> u8 = self.wrappingAdd(7)
        |
        |fn useBits(a: W is Bits, b: W) -> W = a.and(b).xor(a.not())
        |fn useComp(a: W is BitComposition) -> u64 = a.countOnes().wrappingAdd(a.bitSize())
        |fn useFold(a: W is BitComposition) -> u64 = a.foldSetBits(0, (n, _) -> n.wrappingAdd(1))
        |fn useCustom(a: W is CustomNot) -> W = a.not()
        |
        |fn main() -> () with Console =
        |    let a = Mask.Mask(6)
        |    let b = Mask.Mask(3)
        |    Console.printLine(useBits(a, b).v.show())
        |    Console.printLine(useComp(a).show())
        |    Console.printLine(useFold(a).show())
        |    Console.printLine(CustomNot.not(10 is u8).show())
        |    Console.printLine(useCustom(10 is u8).show())
        |    Console.printLine(Bits.not(10 is u8).show())
        |""".stripMargin

    /** Mask: a.and(b) = 6|3 = 7, a.not() = 7, xor = 7^7^1 = 1; countOnes(6)+100+12 = 114; fold visits 2 bits. */
    val _ = check("bit_custom_provider", src, "1\n114\n2\n17\n17\n245\n")

  test(
    "foldSetBits: order, reconstruction, signed min, zero, all-ones, aborting, multi-shot, linear & zero heap allocs"
  ):
    val src =
      """use std.io.Console
        |
        |effect Stop:
        |    fn stop(v: u64) -> !
        |
        |multishot effect Choice:
        |    fn pick() -> bool
        |
        |linear effect Tally:
        |    fn add(n: u64) -> ()
        |
        |data Scan:
        |    Scan(acc: u64, cnt: u64, prev: u64, good: bool)
        |
        |fn checkWord(x: u64) -> bool =
        |    let res = x.foldSetBits(Scan.Scan(0, 0, 0, true), (st, bit) ->
        |        let pos = bit.trailingZeros()
        |        let ordered = if st.cnt == 0: true else: pos > st.prev
        |        Scan.Scan(st.acc.or(bit), st.cnt.wrappingAdd(1), pos, st.good && ordered && bit.countOnes() == 1)
        |    )
        |    res.good && res.acc == x && res.cnt == x.countOnes()
        |
        |fn main() -> () with Console =
        |    Console.printLine(checkWord(0).show())
        |    Console.printLine(checkWord(44).show())
        |    Console.printLine(checkWord((1 is u64).shiftLeft(63)).show())
        |    Console.printLine(checkWord(u64.max).show())
        |    // Signed minimum single-bit mask
        |    let smin = -128 is i8
        |    let sres = smin.foldSetBits(0 is i64, (acc, bit) -> acc.wrappingAdd(bit.toI64()))
        |    Console.printLine(sres.show())
        |    // Order check for 44 (00101100 -> 4, 8, 32)
        |    let ord = (44 is u8).foldSetBits(0 is u64, (acc, bit) -> acc.wrappingMul(100).wrappingAdd(bit.toU64()))
        |    Console.printLine(ord.show())
        |    // Aborting callback stops at second set bit (8)
        |    let aborted = handle (44 is u8).foldSetBits(0 is u64, (acc, bit) ->
        |        if bit == 8: Stop.stop(acc.wrappingAdd(bit.toU64()))
        |        else: acc.wrappingAdd(bit.toU64())
        |    ):
        |        Stop.stop(v) => v
        |    Console.printLine(aborted.show())
        |    // Multi-shot callback sums all subsets of {4, 8, 32}: 4 * (4 + 8 + 32) = 176
        |    let subsetSum = handle (44 is u8).foldSetBits(0 is u64, (acc, bit) ->
        |        if Choice.pick(): acc.wrappingAdd(bit.toU64()) else: acc
        |    ):
        |        Choice.pick() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(subsetSum.show())
        |    // Linear effect callback
        |    let lin = handle (44 is u8).foldSetBits(0 is u64, (acc, bit) ->
        |        Tally.add(bit.toU64())
        |        acc.wrappingAdd(1)
        |    ):
        |        Tally.add(n) => resume(())
        |    Console.printLine(lin.show())
        |""".stripMargin
    val counts = check("bit_fold_set_bits", src, "true\ntrue\ntrue\ntrue\n-128\n40832\n12\n176\n3\n")

    /** Verify zero memory or frame leaks in all modes. */
    for (m, c) <- counts do
      assertEquals(c("allocs"), c("frees"), s"$m alloc leak")
      assertEquals(c("frame_allocs"), c("frame_frees"), s"$m frame leak")

    /** Verify a pure foldSetBits loop allocates zero heap cells (only the printed String). */
    val pureFold =
      """use std.io.Console
        |fn sumBits(x: u64) -> u64 = x.foldSetBits(0, (acc, b) -> acc.wrappingAdd(b))
        |fn main() -> () with Console = Console.printLine(sumBits(u64.max).show())
        |""".stripMargin
    val pureCounts = check("bit_fold_zero_alloc", pureFold, s"$u64Mask\n")
    assertEquals(pureCounts(Mode.Default)("allocs"), 1L)
    assertEquals(pureCounts(Mode.Default)("frame_allocs"), 0L)

  test("foldSetBits preserves linear Resource cleanup on normal and abort paths, rejects multi-shot duplication"):
    val okSrc =
      """use std.io.Console
        |
        |effect Stop:
        |    fn stop(v: u64) -> !
        |
        |data Handle:
        |    Handle(n: u64)
        |
        |Handle satisfies Resource of Console:
        |    fn release = Console.printLine("rel ".concat(self.n.show()))
        |
        |fn main() -> () with Console =
        |    let normal = (10 is u8).foldSetBits(0 is u64, (acc, bit) ->
        |        let h = Handle.Handle(bit.toU64())
        |        acc.wrappingAdd(h.n)
        |    )
        |    Console.printLine(normal.show())
        |    let aborted = handle (44 is u8).foldSetBits(0 is u64, (acc, bit) ->
        |        let h = Handle.Handle(bit.toU64())
        |        if bit == 8: Stop.stop(acc.wrappingAdd(h.n))
        |        else: acc.wrappingAdd(h.n)
        |    ):
        |        Stop.stop(v) => v
        |    Console.printLine(aborted.show())
        |""".stripMargin
    val _ = check("bit_fold_resource", okSrc, "rel 2\nrel 8\n10\nrel 4\nrel 8\n12\n")

    /** An owned Resource live across a multi-shot resumption inside or spanning foldSetBits must fail with E072. */
    val badMultiInside =
      """use std.io.Console
        |multishot effect Choice:
        |    fn pick() -> bool
        |data Handle:
        |    Handle(n: u64)
        |Handle satisfies Resource of Console:
        |    fn release = Console.printLine(self.n.show())
        |fn f() -> u64 with Console + Choice =
        |    (4 is u8).foldSetBits(0 is u64, (acc, _) ->
        |        let h = Handle.Handle(1)
        |        let add = if Choice.pick(): h.n else: 0
        |        h.release()
        |        acc.wrappingAdd(add)
        |    )
        |fn main() -> () = ()
        |""".stripMargin
    val badMultiAcross =
      """use std.io.Console
        |multishot effect Choice:
        |    fn pick() -> bool
        |data Handle:
        |    Handle(n: u64)
        |Handle satisfies Resource of Console:
        |    fn release = Console.printLine(self.n.show())
        |fn f() -> u64 with Console + Choice =
        |    let h = Handle.Handle(1)
        |    let s = (4 is u8).foldSetBits(0 is u64, (acc, _) ->
        |        if Choice.pick(): acc.wrappingAdd(1) else: acc
        |    )
        |    h.release()
        |    s
        |fn main() -> () = ()
        |""".stripMargin
    assert(diagCodes(badMultiInside).contains(DiagCode.E072), "expected E072 inside foldSetBits callback")
    assert(diagCodes(badMultiAcross).contains(DiagCode.E072), "expected E072 spanning multi-shot foldSetBits")

  test("custom Bits provider does not get built-in range facts, and pure bit-Queens fuses to zero Moves heap cells"):
    /** A custom Bits provider returning 999 from `and` must NOT discharge Overflow on `.toU8()`. */
    val noCustomRange =
      """data FakeBits:
        |    FakeBits(v: u32)
        |FakeBits satisfies Bits:
        |    fn and(other: FakeBits) -> FakeBits = FakeBits.FakeBits(999)
        |    fn or(other: FakeBits) -> FakeBits = self
        |    fn xor(other: FakeBits) -> FakeBits = self
        |    fn not -> FakeBits = self
        |    fn shiftLeft(d: u64) -> FakeBits = self
        |    fn shiftRightLogical(d: u64) -> FakeBits = self
        |fn narrow(x: FakeBits) -> u8 = (x.and(FakeBits.FakeBits(255))).v.toU8()
        |fn main() -> () = ()
        |""".stripMargin
    assert(diagCodes(noCustomRange).nonEmpty, "custom provider must not receive built-in integer range facts")

    /** Pure bit-Queens producer fuses completely (zero heap cells for Moves; 92 solutions for N=8). */
    val queens8 =
      """use std.io.Console
        |data BState:
        |    BState(rows: u32, cols: u32, left: u32, right: u32, free: u32)
        |data Moves:
        |    Done(count: u32)
        |    Forced(next: Moves)
        |    Either(take: Moves, pass: Moves)
        |fn solve8() -> u32 with Overflow =
        |    let full = 255 is u32
        |    Moves.unfoldN(70, BState.BState(8, 0, 0, 0, full), Moves.Done(0), (s, build) ->
        |        if s.rows == 0: Moves.Done(1)
        |        else:
        |            if s.free == 0: Moves.Done(0)
        |            else:
        |                let bit = s.free.and(s.free.wrappingNegate())
        |                let rem = s.free.xor(bit)
        |                let nc = s.cols.or(bit)
        |                let nl = s.left.or(bit).shiftLeft(1)
        |                let nr = s.right.or(bit).shiftRightLogical(1)
        |                let nf = full.and(nc.or(nl).or(nr).not())
        |                let next = BState.BState(s.rows - 1, nc, nl, nr, nf)
        |                if rem == 0: Moves.Forced(build(next))
        |                else: Moves.Either(build(next), build(BState.BState(s.rows, s.cols, s.left, s.right, rem)))
        |    ).fold((v) -> v, (v) -> v, (a, b) -> a + b)
        |fn main() -> () with Console + Overflow =
        |    Console.printLine(solve8().show())
        |""".stripMargin
    val qCounts = check("bit_queens8_fused", queens8, "92\n")
    assertEquals(qCounts(Mode.Default)("allocs"), 1L, "expected zero Moves heap cells (only printed String)")
    assertEquals(qCounts(Mode.Default)("frame_allocs"), 0L)

  test("range proofs discharge bounds on built-in integers, parallel lanes accept bit ops, IR has native word ops"):
    val src =
      """use std.io.Console
        |
        |type Words32 = RandomAccess of (u32, u64) + Updating of (u32, u64)
        |type Words64 = RandomAccess of (u64, u64) + Updating of (u64, u64)
        |
        |fn mix(x: N is Bits) -> N =
        |    let a = x.xor(x.shiftLeft(13))
        |    let b = a.xor(a.shiftRightLogical(17))
        |    b.xor(b.shiftLeft(5))
        |
        |fn sumBitsGeneric(x: N is BitComposition) -> u64 =
        |    x.foldSetBits(0, (acc, bit) -> acc.wrappingAdd(bit.trailingZeros()))
        |
        |fn makeWords(n: u64) -> Words32 with Overflow =
        |    Updating.tabulate(n, (i) -> mix(i.toU32().wrappingAdd(1)))
        |
        |fn emptyBins() -> Words64 = Updating.tabulate(256, (_) -> 0 is u64)
        |
        |fn provedRange(v: u32) -> u64 with OutOfBounds =
        |    let bins = emptyBins()
        |    let idx = v.and(255).toU64()
        |    let lowByte = v.and(255).toU8()
        |    let topByte = v.shiftRightLogical(24).toU8()
        |    let popOk = (v.countOnes() + 1).toU8()
        |    let lzOk = (v.leadingZeros() + 1).toU8()
        |    let tzOk = (v.trailingZeros() + 1).toU8()
        |    let szOk = (v.bitSize() + 1).toU8()
        |    let updated = bins.set(idx, lowByte.toU64().wrappingAdd(topByte.toU64())
        |        .wrappingAdd(popOk.toU64()).wrappingAdd(lzOk.toU64()).wrappingAdd(tzOk.toU64()).wrappingAdd(szOk.toU64()))
        |    updated.at(idx)
        |
        |fn main() -> () with Console + Overflow + OutOfBounds =
        |    let a = makeWords(64)
        |    Console.printLine(provedRange(a.at(0)).show())
        |    Console.printLine(mix(44 is u8).show())
        |    Console.printLine(mix(12345 is u16).show())
        |    Console.printLine(mix(1 is u32).show())
        |    Console.printLine(mix(1 is u64).show())
        |    Console.printLine(mix(-44 is i32).show())
        |    Console.printLine(sumBitsGeneric(44 is u8).show())
        |""".stripMargin

    /** `provedRange` declares no Overflow and `bins.set(idx, ...)` discharges `within(self)` statically. */
    val unit = Compiler.compile(CompilationUnit(SourceFile("<unit>", src)))
    assert(!unit.hasErrors, unit.diagnostics)
    val emitted = ir("bit_range_and_ir", src, Mode.Default)

    /** Specialized `mix[u32]` emits native constant-folded xor/shl/lshr with no table calls. */
    assert(emitted.contains("shl i32"), "expected native shl i32")
    assert(emitted.contains("lshr i32"), "expected native lshr i32")
    assert(emitted.contains("xor i32"), "expected native xor i32")
    assert(emitted.contains("@llvm.ctpop.i32"), "expected llvm.ctpop.i32")
    assert(emitted.contains("@llvm.ctlz.i32"), "expected llvm.ctlz.i32")
    assert(emitted.contains("@llvm.cttz.i32"), "expected llvm.cttz.i32")
    val (code, out, err) = run("bit_range_and_ir", src, "", Mode.Default)
    assertEquals(code, 0, err)
    assertEquals(out.linesIterator.size, 7, out)

  test("target IR lowering: GPU runtime check and llc lowering for wasm32, amdgcn, aarch64 and riscv64"):
    val src =
      """use std.io.Console
        |fn allOps(a: u8, b: i16, c: u32, d: i64, k: u64) -> u64 =
        |    let r1 = a.and(c.and(255).toU8()).or(a.not()).shiftLeft(k).rotateLeft(k).countOnes()
        |    let r2 = b.shiftRightArithmetic(k).rotateRight(k).leadingZeros()
        |    let r3 = c.xor(c.shiftRightLogical(k)).trailingZeros()
        |    let r4 = if d.bitIndex(k): d.bitSize() else: d.foldSetBits(0, (acc, bit) -> acc.wrappingAdd(bit.countOnes()))
        |    r1.wrappingAdd(r2).wrappingAdd(r3).wrappingAdd(r4)
        |fn main() -> () with Console =
        |    Console.printLine(allOps(44, -44, 305419896, -1234567, 5).show())
        |""".stripMargin
    val gpu = ir("bit_targets", src, Mode.Default.on(Some("amdgcn")))
    assertEquals(Gpu.unsupported(gpu), None)
    val tmp = Files.createTempFile("fixed-bit-targets-", ".ll")
    try
      val text = ir("bit_targets", src, Mode.Default)
      val targets = List(
        ("wasm32", Seq("llc", "-march=wasm32", "-filetype=obj", "-o", "/dev/null", tmp.toString)),
        ("amdgcn", Seq("llc", "-march=amdgcn", "-mcpu=gfx1100", "-filetype=asm", "-o", "/dev/null", tmp.toString)),
        ("aarch64", Seq("llc", "-march=aarch64", "-filetype=obj", "-o", "/dev/null", tmp.toString)),
        ("riscv64", Seq("llc", "-march=riscv64", "-filetype=obj", "-o", "/dev/null", tmp.toString))
      )
      for (name, cmd) <- targets do
        val _ = Files.writeString(tmp, if name == "amdgcn" then gpu else text)
        val log = new StringBuilder
        val rc = Process(cmd).!(ProcessLogger(
          s => { val _ = log.append(s).append('\n') },
          s => {
            val _ = log.append(s).append('\n')
          }
        ))
        assertEquals(rc, 0, s"llc $name failed:\n$log")
    finally
      val _ = Files.deleteIfExists(tmp)
