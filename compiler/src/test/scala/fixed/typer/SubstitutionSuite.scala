package fixed.typer

import fixed.compileCode
import fixed.prover.PropStatus
import fixed.util.DiagCode

/** `Substitutive` (`spec/stdlib.md` §4.7.a, Rule S4.7.b): derived where `Eq` is, declared with the props of its
  * readers, and a premise of the prover where it holds by derivation or a bound has it.
  */
class SubstitutionSuite extends munit.FunSuite, TyperTestSupport:

  private def holds(code: String, t: String): Boolean =
    val s = typedUnit(code + "fn main() -> () = ()\n")
    val ty = s.symbols.dataNamed(t).fold(fixed.core.Type.PrimType(t))(fixed.core.Type.TypeRef(_, Nil))
    Satisfaction.holds(s, ty, s.symbols.prelude("Substitutive"), Nil).isDefined

  test("derived where Eq is derived and every field is Substitutive; a primitive but a float has it"):
    val data = "data Pt:\n    Pt(x: u8, s: String)\ndata F:\n    F(x: f64)\ndata Q:\n    Q(a: u8)\n" +
      "Q satisfies Eq:\n    fn eq(other: Q) = true\ndata W:\n    W(q: Q)\n"
    List("u8", "i64", "bool", "char", "Pt").foreach(t => assert(holds(data, t), t))
    List("f64", "f32", "F", "Q", "W").foreach(t => assert(!holds(data, t), t))
    assert(holds(data + "Q satisfies Substitutive\n", "W"), "a field with a declared one")

  /** The laws of an equivalence, assumed: `Mod`'s field of a function type is outside the prover's reach. */
  private val eqLaws = List("reflexive", "symmetric", "transitive").map(l => s"    assume prop $l\n").mkString

  private val mod = "data Mod:\n    Mod(n: u8, tag: Tag)\ndata Tag:\n    Tag(f: () -> u8)\n" +
    "Mod satisfies Eq:\n    fn eq(other: Mod) = self.n % 10 == other.n % 10\n" + eqLaws +
    "Mod satisfies Show:\n    fn show = \"mod\"\n"

  private def errors(code: String) =
    compileCode(code + "fn main() -> () = ()\n").diagnostics.filter(_.isError).map(d => (d.code, d.message))

  test("a declared one: each reader of the structure carries a proved or assumed prop and has an empty row (E109)"):
    val digit = "fn lastDigit(m: Mod) -> u8 = m.n % 10\n"
    val prop = "    prop digit: forall (a: Mod, b: Mod) -> a == b implies lastDigit(a) == lastDigit(b)\n"
    val block = (p: String) => mod + digit + "Mod satisfies Substitutive:\n" + p
    assertEquals(errors(block("    assume" + prop.drop(3))), Nil)
    assertEquals(
      errors(block(prop)),
      List((
        DiagCode.E109,
        "Mod is not Substitutive: lastDigit reads the structure of Mod without a proved or " +
          "assumed prop of its substitution"
      )),
      "an open prop does not count"
    )
    val more = block("    assume" + prop.drop(3)) + "fn noisy(m: Mod) -> u8 with Overflow = m.n + 1\n" +
      "fn label(m: Mod) -> String = m.show()\n"
    assertEquals(
      errors(more).map(_._2),
      List("Mod is not Substitutive: noisy reads the structure of Mod and performs effects"),
      "a function that reads no structure and calls only readers needs nothing"
    )
    val derivedShow = mod.replace("Mod satisfies Show:\n    fn show = \"mod\"\n", "")
      .replace("tag: Tag", "flag: bool") + digit + "Mod satisfies Substitutive:\n    assume" + prop.drop(3)
    assertEquals(
      errors(derivedShow).map(_._2),
      List(
        "Mod is not Substitutive: show reads the structure of Mod without a proved or assumed prop of its substitution"
      ),
      "the derived show reads it (a bool field has no order)"
    )

  test("a declared one on a type that writes an order is E109; a declared Eq alone derives none"):
    val code = "data R:\n    R(n: u8)\nR satisfies Eq:\n    fn eq(other: R) = true\nR satisfies Substitutive\n"
    val order = "R is not Substitutive: it has an order, whose substitution no prop states"
    val show = (
      DiagCode.E109,
      "R is not Substitutive: show reads the structure of R without a proved or assumed prop " +
        "of its substitution"
    )
    assertEquals(errors(code), List(show), "R derives no order beside its declared Eq; its derived show reads it")
    val written = code + "R satisfies Ord:\n    fn compare(other: R) = Order.Equal\n"
    assertEquals(errors(written), List((DiagCode.E109, order), show))
    val hint =
      compileCode(written + "fn main() -> () = ()\n").diagnostics.find(_.message == order).flatMap(_.suggestion)
    assertEquals(hint, Some("drop the satisfaction of PartialOrd or Ord of R, or keep its Eq derived"))

  private def statuses(code: String) =
    compileCode(code + "fn main() -> () = ()\n").props.map(v => v.name -> (v.status, v.premises)).toMap

  private val generic =
    "fn h(x: N is Eq) -> u8 = 1\ndata Pt:\n    Pt(x: u8, y: u8)\n" +
      "cap S of (N is Substitutive):\n    fn s -> N\n    prop sub: forall (a: N, b: N) -> a == b implies h(a) == h(b)\n" +
      "cap E of (N is Eq):\n    fn e -> N\n    prop sub: forall (a: N, b: N) -> a == b implies h(a) == h(b)\n" +
      "cap D:\n    fn d -> Pt\n    prop pt: forall (a: Pt, b: Pt) -> a == b implies a.x == b.x\n"

  test("the prover takes `a == b` as identity at a bound or a derived Substitutive"):
    val v = statuses(generic)
    assertEquals(v("S.sub"), (PropStatus.Proved, List("Substitutive[N]")))
    assertEquals(v("E.sub")._1, PropStatus.Open, "Eq alone gives no substitution")
    assertEquals(v("D.pt"), (PropStatus.Proved, List("Substitutive[Pt]")))

  test("never at a declared one, a type resting on one, nor at a bound where the unit declares one"):
    val declared = "data Wrap:\n    Wrap(m: Mod)\ndata Mod:\n    Mod(n: u8, flag: bool)\n" +
      "Mod satisfies Eq:\n    fn eq(other: Mod) = self.n % 10 == other.n % 10\ncap HasN:\n    fn n -> u8\n" +
      "Mod satisfies HasN\ncap Sub2 extends Substitutive\nMod satisfies Sub2\n" +
      "cap M:\n    fn m -> Mod\n    prop modulo: forall (a: Mod, b: Mod) -> a == b implies a.n == b.n\n" +
      "    prop wrap: forall (a: Wrap, b: Wrap) -> a == b implies a.m.n == b.m.n\n" +
      "cap G of (N is Substitutive + HasN):\n    fn g -> N\n    prop n: forall (a: N, b: N) -> a == b implies a.n() == b.n()\n"
    val v = statuses(generic + declared)
    List("M.wrap", "G.n", "S.sub").foreach(n => assertEquals(v(n)._1, PropStatus.Open, n))
    assertEquals(v("M.modulo")._1, PropStatus.Failed, "Mod(0, false) == Mod(10, false), refuted by the written eq")
    assertEquals(v("D.pt"), (PropStatus.Proved, List("Substitutive[Pt]")), "a concrete derived one stays")
    assertEquals(
      errors(declared + "fn peek(t: (Mod, u8)) -> u8 = match t:\n    (m, _) => m.n\n").filter(_._1 == DiagCode.E109)
        .map(_._2.split(" ")(4)),
      List("peek", "show"),
      "through a capability that extends it, a reader of a tuple holding it"
    )

  test("BigDecimal is PartialOrd, Ord and Substitutive, and so is a Json number"):
    List("PartialOrd", "Ord", "Substitutive").foreach { c =>
      val s = typedUnit("fn main() -> () = ()\n")
      val big = fixed.core.Type.TypeRef(s.symbols.prelude("BigDecimal"), Nil)
      assert(Satisfaction.holds(s, big, s.symbols.prelude(c), Nil).isDefined, c)
    }
    val code = "fn f(j: Json, k: Json) -> bool = match j:\n    Json.Number(a) => match k:\n" +
      "        Json.Number(b) => a < b && a == b\n        _ => false\n    _ => false\n"
    assertEquals(typedUnit(code).diags, Nil)

  private def angle(eq: String, prop: String) =
    "data Angle:\n    Angle(degrees: u16, clockwise: bool)\n" +
      s"Angle satisfies Eq:\n    fn eq(other: Angle) = $eq\n" +
      "Angle satisfies Show:\n    fn show = turn(self).show()\nAngle satisfies Substitutive:\n" +
      s"    $prop turn: forall (a: Angle, b: Angle) -> a == b implies turn(a) == turn(b)\n" +
      "fn turn(a: Angle) -> u16 = if a.clockwise: (360 - a.degrees % 360) % 360 else: a.degrees % 360\n" +
      "cap Uses:\n    fn u -> Angle\n    prop same: forall (a: Angle, b: Angle) -> a == b implies turn(a) <= turn(b)\n" +
      "    prop raw: forall (a: Angle, b: Angle) -> a == b implies a.degrees == b.degrees\n"

  test("item 5: a function's substitution is proved from the written eq, or assumed, and is a premise"):
    val proved = statuses(angle("turn(self) == turn(other)", "prop"))
    assertEquals(proved("Angle.Substitutive.turn"), (PropStatus.Proved, List("Angle.eq#body")))
    assertEquals(proved("Uses.same")._1, PropStatus.Proved)
    assertEquals(proved("Uses.raw")._1, PropStatus.Open, "Angle(0, false) == Angle(360, false)")
    val opaque = "match self:\n        Angle.Angle(d, c) => turn(Angle.Angle(d, c)) == turn(other)"
    val assumed = statuses(angle(opaque, "assume prop"))
    assertEquals(assumed("Uses.same"), (PropStatus.Assumed, List("Angle.Substitutive.turn")))
    assertEquals(assumed("Uses.raw")._1, PropStatus.Open)

  test("item 5: no definition of eq where another member named eq exists: a capability's own, or a second body"):
    val uses = "cap Uses:\n    fn u -> T\n    prop all: forall (a: T, b: T) -> a == b\n"
    val own =
      "data T:\n    T(x: u8)\ncap Foo extends Eq:\n    fn eq(n: u8) -> bool\nT satisfies Foo:\n    fn eq(n: u8) = true\n"
    val two = "data T:\n    T(x: u8)\nT satisfies Eq:\n    fn eq(other: T) = self.x == other.x\n" +
      "T satisfies PartialOrd:\n    fn eq(other: T) = true\n    fn lt(other: T) = false\n    fn le(other: T) = true\n" +
      "    assume prop eq == Eq.eq\n"
    List(own, two).foreach(c => assertEquals(statuses(c + uses)("Uses.all")._1, PropStatus.Open, c))

  test("item 6: a constructor pattern with a literal field against a declared Eq is W063, at any depth"):
    val code = "data Ratio:\n    Ratio(num: u8, den: u8)\nRatio satisfies Eq:\n    fn eq(other: Ratio) = true\n" +
      "data Pt:\n    Pt(x: u8, y: u8)\n" +
      "fn half(r: Ratio) -> bool = match r:\n    Ratio.Ratio(1, 2) => true\n    Ratio.Ratio(n, _) => n == 0\n" +
      "fn origin(p: Pt) -> bool = match p:\n    Pt.Pt(0, 0) => true\n    _ => false\n" +
      "fn nested(m: Maybe of Ratio) -> bool = match m:\n    Maybe.Just(Ratio { num: 1, den: _ }) => true\n    _ => false\n" +
      "fn alt(r: Ratio) -> bool = match r:\n    Ratio.Ratio(1, 2) | Ratio.Ratio(2, 4) => true\n    _ => false\n" +
      "data Outer:\n    O(p: Pt)\nOuter satisfies Eq:\n    fn eq(other: Outer) = true\n" +
      "fn deep(o: Outer) -> bool = match o:\n    Outer.O(Pt.Pt(1, _)) => true\n    _ => false\n" +
      "fn ordered(o: Ordered of f64) -> bool = match o:\n    Ordered.Ordered(1.5) => true\n    _ => false\n"
    val ws = typedUnit(code).diags.map(d => (d.code, code.take(d.span.start).count(_ == '\n') + 1))
    assertEquals(ws, List(8, 14, 17, 17, 24).map(DiagCode.W063 -> _))
