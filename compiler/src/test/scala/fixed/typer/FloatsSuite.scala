package fixed.typer

import fixed.util.DiagCode

/** A plain float is compared by name; the subset `Ordered` has `Eq` and `Ord` (`spec/stdlib.md` Rules S4.9.f,
  * S4.9.g).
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
      "fn e(o: Ordered of f64) -> f64 = match o:\n    Ordered.Ordered(v) => v + 1.0\n" +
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
