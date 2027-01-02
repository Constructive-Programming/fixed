package fixed.typer

import fixed.diagnostics.DiagCode

/** A plain float is compared by name; the subset `Ordered` has `Eq` and `Ord`; `sqrt`, `abs` and `pi` are members of
  * `Float` (`spec/stdlib.md` Rules S4.9.f, S4.9.g, S4.9.h).
  */
class FloatsSuite extends munit.FunSuite, TyperTestSupport:

  private def diags(code: String) =
    typedUnit(code).diags.map(d => (d.code, code.take(d.span.start).count(_ == '\n') + 1))

  test("==, !=, <=, >= on a plain float are T010 with the members to use; < and > type; on the subset all type"):
    val code = "fn a(x: f64, y: f64) -> bool = x == y\nfn b(x: f32, y: f32) -> bool = x >= y\n" +
      "fn c(x: f64, y: f64) -> bool = x != y\nfn d(x: f64) -> bool = 1.5 <= x\n"
    val ds = typedUnit(code).diags
    assertEquals(
      ds.map(d => (d.code, d.message)),
      List(
        (DiagCode.T010, "`==` on f64: f64 does not satisfy Eq"),
        (DiagCode.T010, "`>=` on f32: f32 does not satisfy PartialOrd"),
        (DiagCode.T010, "`!=` on f64: f64 does not satisfy Eq"),
        (DiagCode.T010, "`<=` on f64: f64 does not satisfy PartialOrd")
      )
    )
    val strict =
      "fn lt(x: f64, y: f64) -> bool = x < y && y > 1.5\nfn g(a: T is StrictPartialOrd, b: T) -> bool = a < b\n" +
        "fn h(x: f32, y: f32) -> bool = g(x, y)\n"
    assertEquals(diags(strict), Nil, "a plain float has < and >, and StrictPartialOrd")
    val generic = "fn m(a: N is Numeric + StrictPartialOrd, b: N) -> N = if a < b: a else: b\n" +
      "fn x(p: f64, q: f64) -> f64 = m(p, q)\nfn y(p: f32, q: f32) -> f32 = m(p, q)\n"
    assertEquals(diags(generic), Nil, "the bound spec/stdlib.md §4.9 names for code that uses only < and >")
    val above = "fn s(a: T is PartialOrd, b: T) -> bool = a <= b\nfn h(x: f64, y: f64) -> bool = s(x, y)\n" +
      "fn o(a: T is Ord, b: T) -> bool = a < b\nfn k(x: f64, y: f64) -> bool = o(x, y)\n"
    assertEquals(diags(above).map(_._1), List(DiagCode.T010, DiagCode.T010), "no PartialOrd, no Ord")
    assert(ds.forall(_.suggestion.exists(h => h.contains("ieeeEq") && h.contains("ordered()"))), ds)
    val subset = "fn lt(a: Ordered of f64, b: Ordered of f64) -> bool = a < b && a != b\n" +
      "fn m(a: T is Ord, b: T) -> T = if a < b: b else: a\nfn n(a: Ordered of f32, b: Ordered of f32) -> Ordered of f32 = m(a, b)\n"
    assertEquals(diags(subset), Nil)

  test("Ordered is built by ordered() alone: T033 at a call, a value or a satisfies mapping; a pattern reads it"):
    val code = "fn c() -> Ordered of f64 = Ordered.Ordered(1.5)\n" +
      "fn d(x: f64) -> is Optional of (Ordered of f64) = x.ordered()\n" +
      "fn e(o: Ordered of f64) -> f64 with Rounding = match o:\n    Ordered.Ordered(v) => v + 1.0\n" +
      "fn g() -> f64 -> Ordered of f64 = Ordered.Ordered\n" +
      "cap Wrap of T:\n    Self.fn wrap(value: T) -> Self\nOrdered satisfies Wrap of F:\n    Ordered as wrap\n"
    assertEquals(diags(code).sortBy(_._2), List((DiagCode.T033, 1), (DiagCode.T033, 5), (DiagCode.T033, 9)))

  test("a float literal pattern: E098 on a plain float, allowed as the field of Ordered.Ordered"):
    val code = "fn d(x: f64) -> u8 = match x:\n    1.5 => 1\n    _ => 0\n" +
      "fn e(p: (f32, u8)) -> u8 = match p:\n    (2.5, n) => n\n    _ => 0\n" +
      "fn f(o: Ordered of f64) -> u8 = match o:\n    Ordered.Ordered(2.5) => 1\n    Ordered.Ordered(_) => 2\n" +
      "fn h(p: (Ordered of f64, f64)) -> u8 = match p:\n    (Ordered.Ordered(1.5), 2.5) => 1\n    _ => 0\n" +
      "fn i(m: Maybe of f64) -> u8 = match m:\n    Maybe.Just(1.5) | Maybe.Nothing => 1\n    _ => 0\n" +
      "fn j(o: Ordered of f64) -> u8 = match o:\n    Ordered { value: 2.5 } => 1\n" +
      "    Ordered.Ordered(1.5) | Ordered.Ordered(3.5) => 2\n    _ => 0\n"
    assertEquals(diags(code), List((DiagCode.E098, 2), (DiagCode.E098, 5), (DiagCode.E098, 11), (DiagCode.E098, 14)))
    val decimal = "fn f(d: Decimal64) -> u64 = match d:\n    1.5 => 1\n    _ => 2\n"
    assertEquals(diags(decimal), List((DiagCode.T002, 2)), "a data type: its variants, and nothing of a float")

  test("Rule S4.9.h: sqrt and abs are members of a float at its own type, pi a static; sqrt rounds; T001 elsewhere"):
    val members =
      "fn a(x: f64) -> f64 with Rounding = x.sqrt()\nfn b(x: f32) -> f32 = x.abs()\nfn c() -> f64 = f64.pi\n" +
        "fn d() -> f32 with Rounding = f32.pi * 2.0\nfn e(x: F is Float) -> F with Rounding = x.sqrt().abs()\n" +
        "fn f(_x: F is Float) -> F = F.pi\n" +
        "fn g(x: f64) -> f64 with Rounding = e(x) + f(x)\n"
    assertEquals(diags(members), Nil, "typed, with no other effect in any row")
    val silent = members.replace(" with Rounding", "")
    assertEquals(diags(silent).distinct, List(1, 4, 5, 7).map(DiagCode.E080 -> _), "sqrt and the operators round")
    val wrong =
      "fn w(n: u64) -> u64 = n.sqrt()\nfn v() -> u64 = u64.pi\nfn e(x: f64) -> f32 with Rounding = x.sqrt()\n" +
        "fn s(x: bool) -> bool = x.abs()\n"
    assertEquals(
      typedUnit(wrong).diags.map(d => (d.code, d.message)),
      List(
        (DiagCode.T001, "not found: member sqrt of u64"),
        (DiagCode.T001, "not found: member pi of u64"),
        (DiagCode.T002, "expected f32, got f64"),
        (DiagCode.T001, "not found: member abs of bool")
      )
    )

  test(
    "Rules S4.9.i, S4.9.j: sin, cos, exp, log round, floor does not; truncations overflow; toF64, toF32 on numbers"
  ):
    val members = "fn a(x: f64) -> f64 with Rounding = x.sin() + x.cos() + x.exp() + x.log() + x.floor()\n" +
      "fn b(x: f32) -> f32 with Rounding = x.sin().floor()\nfn c(x: F is Float) -> F with Rounding = x.exp().log()\n" +
      "fn d(x: f64) -> i64 with Overflow = x.truncateToI64()\nfn e(x: F is Float) -> u64 with Overflow = x.truncateToU64()\n" +
      "fn f(n: u16) -> f64 = n.toF64()\nfn g(n: i64) -> f32 with Rounding = n.toF32()\nfn h(x: f32) -> f64 = x.toF64()\n" +
      "fn i(n: N is ToFloat) -> f64 with Rounding = n.toF64()\n"
    assertEquals(diags(members), Nil, "typed; the truncations perform Overflow, the rest Rounding or nothing")
    assertEquals(diags(members.replace(" with Rounding", "")).map(_._2).distinct, List(1, 2, 3, 7, 9))
    assertEquals(diags("fn a(x: f64) -> f64 = x.floor()\n"), Nil)
    val wrong = "fn w(n: u64) -> u64 = n.sin()\nfn s(x: bool) -> f64 = x.toF64()\n" +
      "fn t(x: String) -> f64 = x.toF64()\n"
    assertEquals(
      typedUnit(wrong).diags.map(d => (d.code, d.message)),
      List(
        (DiagCode.T001, "not found: member sin of u64"),
        (DiagCode.T001, "not found: member toF64 of bool"),
        (DiagCode.T001, "not found: member toF64 of String")
      )
    )

  test(
    "Rule S4.9.l: a conversion performs Overflow where the type may not have the value and nothing proves that it does"
  ):
    val below = "fn below(m: u64) -> cap of u16 =\n    prop inside: Self.toU64() < m\n"
    val free = below + "fn a(x: u8, y: u16, z: i32) -> i64 = x.toI64() * 2 + y.toI64() + z.toI64()\n" +
      "fn b(n: u64) -> u8 = (n % 256).toU8()\nfn c(n: u64) -> u16 = if n < 65536: n.toU16() else: 0\n" +
      "fn d(n: i64) -> u64 = if n >= 0: n.toU64() else: 0\nfn e(x: u32, y: u32) -> u64 = x.toU64() + y.toU64()\n" +
      "fn f(n: u64) -> u8 with Overflow = n.toU8()\nfn g(n: u64) -> u8 = f(n % 100)\n" +
      "fn h(n: N is ToInteger) -> u64 with Overflow = n.toU64()\nfn i(n: u16 is below(9)) -> u8 = n.toU8()\n" +
      "fn j(n: u16) -> u8 = if n.toU64() < 9: i(n) else: 0\n" +
      "prop back: forall (n: u16) -> n.toU64().toU16() == n\n"
    assertEquals(diags(free), Nil, "widened, or proved: by a condition, a caller, a refinement")
    val wrong = below + "fn a(n: u64) -> u8 = n.toU8()\nfn b(n: i8) -> u64 = n.toU64()\n" +
      "fn c(n: N is ToInteger) -> u64 = n.toU64()\nfn d(n: u64) -> u8 = if n <= 256: n.toU8() else: 0\n" +
      "fn e(n: bool) -> u64 = n.toU64()\nfn f(n: u16 is below(9)) -> u16 = n\n" +
      "fn g(n: u16) -> u16 = if n.toU64() < 10: f(n) else: 0\n" +
      "prop p: forall (n: u64) -> n.toU8().toU64() == n\n"
    assertEquals(
      typedUnit(wrong).diags.map(_.code).sortBy(_.toString),
      List(DiagCode.E080, DiagCode.E080, DiagCode.E080, DiagCode.E080, DiagCode.E103, DiagCode.E107, DiagCode.T001)
    )

  test(
    "Rule S4.9.h (E19, A): a program's type that satisfies Float writes the three; a member of its own named so is E067"
  ):
    val fx =
      "data Fx:\n    Fx(v: f64)\nFx satisfies Float:\n    fn ieeeEq(other: Fx) -> bool = self.v.ieeeEq(other.v)\n" +
        "    fn ieeeLt(other: Fx) -> bool = self.v.ieeeLt(other.v)\n    fn ieeeLe(other: Fx) -> bool = self.v.ieeeLe(other.v)\n" +
        "    fn isNaN -> bool = self.v.isNaN()\n    fn ordered -> is Optional of (Ordered of Fx) = Optional.none\n"
    assertEquals(
      typedUnit(fx).diags.map(d => (d.code, d.message)),
      List((
        DiagCode.T010,
        "Fx does not satisfy Float: missing pi, abs, cos, exp, floor, log, sin, sqrt, truncateToI64, truncateToU64, truncateToU8"
      ))
    )
    val eight = fx + "    fn sqrt -> Fx = Fx.Fx(self.v.sqrt())\n    fn abs -> Fx = Fx.Fx(self.v.abs())\n" +
      "    Self.fn pi -> Fx = Fx.Fx(f64.pi)\n    fn sin -> Fx = Fx.Fx(self.v.sin())\n" +
      "    fn cos -> Fx = Fx.Fx(self.v.cos())\n    fn exp -> Fx = Fx.Fx(self.v.exp())\n" +
      "    fn log -> Fx = Fx.Fx(self.v.log())\n    fn floor -> Fx = Fx.Fx(self.v.floor())\n" +
      "    fn truncateToI64 -> i64 with Overflow = self.v.truncateToI64()\n" +
      "    fn truncateToU64 -> u64 with Overflow = self.v.truncateToU64()\n" +
      "    fn truncateToU8 -> u8 with Overflow = self.v.truncateToU8()\n"
    assertEquals(diags(eight), Nil, "modes/float_own runs it")
    val mag =
      "cap Mag:\n    fn abs -> Self\nf64 satisfies Mag:\n    fn abs -> f64 = if self < 0.0: -self else: self\n" +
        "fn twice(x: F is Mag) -> F = x.abs()\n"
    val ambiguous = typedUnit(mag + "fn f(n: f64) -> f64 = n.abs()\n").diags
    assertEquals(ambiguous.map(_.code), List(DiagCode.E067))
    assert(ambiguous.head.message.contains("Float.abs, Mag.abs"), ambiguous)
    assert(ambiguous.head.suggestion.exists(h => h.contains("Mag.abs(x, …)") && h.contains("rename")), ambiguous)
    assertEquals(
      diags(mag + "fn f(n: f64) -> f64 = Mag.abs(n)\nfn g(n: f64) -> f64 with Rounding = Float.abs(n) + twice(n)\n"),
      Nil
    )

  test(
    "Rule 5.7: a member of a literal's default type bounds the literal; a later use still fixes it, else the default"
  ):
    val takes = "fn takesF32(x: f32) -> f32 = x\nfn takesU8(x: u8) -> u8 = x\nfn takesF64(x: f64) -> f64 = x\n"
    val members =
      "fn a() -> bool with Rounding =\n    let z = 2.0\n    let _ = z.sqrt().abs() + 2.0.sqrt() + (0.0 - 9.0).abs()\n" +
        "    z.isNaN()\nfn b() -> f64 with Rounding = (1.0 + 2.0).sqrt()\n" +
        "fn c() -> f32 with Rounding = (2.0 is f32).sqrt()\n"
    assertEquals(diags(takes + members), Nil, "modes/literal_members runs them")
    val orders =
      "fn d() -> f32 with Rounding =\n    let z = 2.0\n    let r = z.sqrt()\n    let _ = takesF32(z)\n    r\n" +
        "fn e() -> f32 with Rounding =\n    let z = 2.0\n    let _ = takesF32(z)\n    z.sqrt()\n" +
        "fn g() -> f32 with Rounding =\n    let z = 2.0\n    let _ = z.show()\n    let _ = z.add(0.1)\n    takesF32(z)\n" +
        "fn h() -> f64 with Rounding =\n    let n = 4\n    (n + 2.5).sqrt()\n" +
        "fn i(x: u64) -> u64 = 3.xor(x)\nfn j(x: u8) -> u8 =\n    let n = 3\n    n.shiftLeft(2).or(x)\n" +
        "fn k() -> i64 = 3.not().shiftRightArithmetic(1)\n"
    assertEquals(diags(takes + orders), Nil, "the call and the use fix f32 in either order")
    val twice = "cap Twice:\n    fn twice -> Self\ni64 satisfies Twice:\n    fn twice -> i64 = self\n"
    val refused = "fn i() -> u8 =\n    let n = 4\n    let _ = n.twice()\n    takesU8(n)\n" +
      "fn j() -> f64 =\n    let m = 4\n    let _ = m.twice()\n    takesF64(m)\n" +
      "fn k() -> i64 = 4.sqrt()\nfn l() -> u8 = takesU8(2.0.sqrt())\nfn m() -> u8 =\n    let w = 300\n    takesU8(w)\n"
    val code = takes + twice + refused
    assertEquals(
      typedUnit(code).diags.map(d => (d.code, code.take(d.span.start).count(_ == '\n') + 1, d.message)).sortBy(_._2),
      List(
        (DiagCode.T010, 10, "u8 does not satisfy Twice"),
        (DiagCode.T010, 14, "f64 does not satisfy Twice"),
        (DiagCode.T010, 16, "i64 does not satisfy Float"),
        (DiagCode.T002, 17, "expected u8, got f64"),
        (DiagCode.T023, 19, "300 is out of the range of u8 (0 to 255)")
      )
    )
    val mag = "cap Mag:\n    fn abs -> Self\nf64 satisfies Mag:\n    fn abs -> f64 = self\n"
    assertEquals(typedUnit(mag + "fn f() -> f64 = 2.0.abs()\n").diags.map(_.code), List(DiagCode.E067), "as on f64")
    val dbl = "cap Dbl:\n    fn dbl -> Self\nu64 satisfies Dbl:\n    fn dbl -> u64 = self\n" +
      "fn a() -> u64 = 3.dbl()\nfn b() -> u64 =\n    let n = 3\n    let r = Dbl.dbl(n)\n    let _ = n.xor(r)\n    r\n" +
      "fn c(x: N is Numeric + Dbl) -> N with Arithmetic = x + 3.dbl()\n" +
      "fn d() -> f64 with Rounding =\n    let n = 4\n    let _ = takesF64(n)\n    n.sqrt()\n"
    assertEquals(diags(takes + dbl), Nil, "a member i64 lacks: the one capability in scope that declares it")
    assertEquals(
      diags(dbl.linesIterator.take(4).mkString("\n") + "\nfn f() -> i64 = 3.dbl()\n"),
      List((DiagCode.T010, 5))
    )
    val two = twice + twice.replace("Twice:", "Again:").replace("i64", "u8").replace("Twice", "Again")
    assertEquals(
      typedUnit(two.replace("i64", "u64") + "fn f() -> u64 = 3.twice()\n").diags.map(_.code),
      List(DiagCode.T001),
      "two capabilities declare it"
    )
    val once = twice + "fn f() -> f64 with Rounding =\n    let n = 4\n    let _ = n.twice()\n    n + 2.5\n"
    assertEquals(diags(once), List((DiagCode.T010, 7)), "one T010, at the call")
    val conv = "cap Conv of A:\n    fn conv -> A\ni64 satisfies Conv of u8:\n    fn conv -> u8 = 1\n" +
      "fn f() -> u8 =\n    let n = 4\n    n.conv()\n"
    assertEquals(typedUnit(conv).diags.map(_.code), List(DiagCode.T001), "a capability with arguments is not reached")
    val qualified =
      "fn f() -> f64 with Rounding = Float.sqrt(2.0)\nfn g() -> f32 =\n    let z = 2.0\n    let r = Float.abs(z)\n" +
        "    let _ = takesF32(z)\n    r\n"
    assertEquals(diags(takes + qualified), Nil, "the qualified form too")
