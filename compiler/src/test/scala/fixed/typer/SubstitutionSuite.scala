package fixed.typer

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.driver.{CompilationUnit, Compiler}
import fixed.prover.{PropStatus, Unread}
import fixed.source.SourceFile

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

  /** `R` declares its `Eq` by `n` alone and satisfies `Substitutive`; `flag` is never compared. */
  private val unordered =
    "data R:\n    R(n: u8, flag: bool)\nR satisfies Eq:\n    fn eq(other: R) = self.n == other.n\n" +
      "R satisfies Show:\n    fn show = \"r\"\nR satisfies Substitutive\n"

  /** `R` with a written `compare` by `n`. */
  private val ordered = unordered + "R satisfies Ord:\n    fn compare(other: R) = if self.n < other.n: Order.Less " +
    "else: if self.n == other.n: Order.Equal else: Order.Greater\n"

  test("a declared one beside a written order: lt, le, compare read freely, their laws stand for them (item 4b)"):
    val code = "data R:\n    R(n: u8)\nR satisfies Eq:\n    fn eq(other: R) = true\nR satisfies Substitutive\n"
    val show = (
      DiagCode.E109,
      "R is not Substitutive: show reads the structure of R without a proved or assumed prop " +
        "of its substitution"
    )
    assertEquals(errors(code), List(show), "R derives no order beside its declared Eq; its derived show reads it")
    assertEquals(errors(ordered), Nil, "compare reads both values; congruent, congruentRight, consistent proved")
    val partial = unordered + "R satisfies PartialOrd:\n    fn lt(other: R) = self.n < other.n\n" +
      "    fn le(other: R) = self.n <= other.n\n"
    assertEquals(errors(partial), Nil, "a written lt and le")
    val looseLe = partial.replace("self.n <= other.n\n", "self.n < other.n || (self.n == other.n && self.flag)\n")
    assertEquals(
      errors(looseLe).map(_._2.takeWhile(_ != ';')),
      List("prop failed: R.PartialOrd.nonStrict"),
      "an le that reads more than eq equates refutes nonStrict"
    )
    val leaky =
      ordered.replace("if self.n < other.n:", "if self.n < other.n || (self.n == other.n && !self.flag && other.flag):")
    assertEquals(
      errors(leaky).map(_._2.takeWhile(_ != ';')),
      List("prop failed: R.PartialOrd.congruent", "prop failed: R.PartialOrd.congruentRight"),
      "an order that reads more than eq equates refutes congruent"
    )
    val strict = unordered + "R satisfies StrictPartialOrd:\n    fn lt(other: R) = self.n < other.n\n"
    assertEquals(
      errors(strict).map(_._2),
      List("R is not Substitutive: lt reads the structure of two values of R; a prop states one"),
      "StrictPartialOrd has no congruent: its lt stays a reader"
    )

  test("item 4b: a member that is not lt, le or compare is still a reader and E109 without its prop"):
    val max = ordered + "cap Maxed:\n    fn max(other: Self) -> Self\n" +
      "R satisfies Maxed:\n    fn max(other: R) = if self.n < other.n: other else: self\n"
    val bigger = ordered + "cap Bigger:\n    fn bigger(other: Self) -> bool\n" +
      "R satisfies Bigger:\n    fn bigger(other: R) = self.flag && !other.flag\n"
    assertEquals(
      errors(max).map(_._2),
      List("R is not Substitutive: max reads the structure of two values of R; a prop states one")
    )
    assertEquals(
      errors(bigger).map(_._2),
      List("R is not Substitutive: bigger reads the structure of two values of R; a prop states one")
    )
    val restated = unordered + "cap MyP extends PartialOrd:\n    fn rank -> u8\n" +
      "R satisfies MyP:\n    fn lt(other: R) = self.n < other.n\n    fn rank = 0\n"
    assert(
      errors(restated).contains((
        DiagCode.E109,
        "R is not Substitutive: lt reads the structure of two values of R; a prop states one"
      )),
      "an lt in a block of a program's capability stays a reader"
    )

  test("a law that stands for the substitution of == or the order may not rest on Substitutive (unit test)"):
    /** No program reaches the circle today (no law of a declared one is offered `Substitutive[T]`): the check is
      * called with the prover's answer, whether a law rests on `Substitutive`, given by hand.
      */
    def flagged(code: String, aided: String => Boolean) =
      val unit = compileCode(code + "fn main() -> () = ()\n")
      val ds = Substitution.unproved(unit.typing.get, unit.items, _ => true, l => !aided(l))
      (
        unit.props.map(_.name).toSet,
        ds.filter(_.message.contains("on which the substitution")).map(d => (d.code, d.message))
      )
    val (names, none) = flagged(ordered, _ => false)
    assertEquals(none, Nil)
    val laws = Substitution.standIns.map("R." + _)
    assert(laws.filterNot(_ == "R.Ord.consistent").forall(names), (laws, names))
    assertEquals(
      flagged(ordered, _ == "R.PartialOrd.congruent")._2,
      List((
        DiagCode.E109,
        "R is not Substitutive: the law R.PartialOrd.congruent, on which the substitution of its `==` or order " +
          "rests, is proved through Substitutive"
      ))
    )
    assertEquals(flagged(ordered, _ => true)._2.size, laws.size)
    val strict = unordered + "R satisfies StrictPartialOrd:\n    fn lt(other: R) = self.n < other.n\n"
    assertEquals(flagged(strict, _ => true)._2.size, 3, "lt is a reader there: Eq's laws alone stand in")

  test("item 4b: generic props resting on Substitutive[N] over <, <= and compare are proved"):
    val src = java.nio.file.Files.readString(
      java.nio.file.Path.of("compiler", "src", "test", "fixed", "modes", "substitutive_order.fixed")
    )
    val v = statuses(src.replace("fn main() -> () with Console =", "fn unused() -> () with Console ="))
    List("Laws.lt", "Laws.le", "Laws.less").foreach(p =>
      assertEquals(v(p), (PropStatus.Proved, List("Substitutive[N]")), p)
    )

  private def statuses(code: String) = verdicts(compileCode(code + "fn main() -> () = ()\n"))

  private def verdicts(unit: CompilationUnit) = unit.props.map(v => v.name -> (v.status, v.premises)).toMap

  /** `statuses` where no body is given to the prover. */
  private def unread(code: String) = verdicts(unreadUnit(code + "fn main() -> () = ()\n"))

  private def unreadUnit(code: String) =
    Compiler.compile(CompilationUnit(SourceFile.fromString("<unit>", code), prover = Unread.prove))

  private val generic =
    "cap Hash:\n    fn hash -> u8\ndata Pt:\n    Pt(x: u8, y: u8)\n" +
      "cap S of (N is Substitutive + Hash):\n    fn s -> N\n    prop sub: forall (a: N, b: N) -> a == b implies a.hash == b.hash\n" +
      "cap E of (N is Eq + Hash):\n    fn e -> N\n    prop sub: forall (a: N, b: N) -> a == b implies a.hash == b.hash\n" +
      "cap D:\n    fn d -> Pt\n    prop pt: forall (a: Pt, b: Pt) -> a == b implies a.x == b.x\n"

  test("the prover takes `a == b` as identity at a bound or a derived Substitutive"):
    val v = statuses(generic)
    assertEquals(v("S.sub"), (PropStatus.Proved, List("Substitutive[N]")))
    assertEquals(v("E.sub")._1, PropStatus.Open, "Eq alone gives no substitution")
    assertEquals(v("D.pt"), (PropStatus.Proved, List("Substitutive[Pt]")))

  test("never at a declared one or a type resting on one; at a bound unless a declared one is unchecked"):
    val declared = "data Wrap:\n    Wrap(m: Mod)\ndata Mod:\n    Mod(n: u8, flag: bool)\n" +
      "Mod satisfies Eq:\n    fn eq(other: Mod) = self.n % 10 == other.n % 10\ncap HasN:\n    fn n -> u8\n" +
      "Mod satisfies HasN\ncap Sub2 extends Substitutive\nMod satisfies Sub2\n" +
      "cap M:\n    fn m -> Mod\n    prop modulo: forall (a: Mod, b: Mod) -> a == b implies a.n == b.n\n" +
      "    prop wrap: forall (a: Wrap, b: Wrap) -> a == b implies a.m.n == b.m.n\n" +
      "cap G of (N is Substitutive + HasN):\n    fn g -> N\n    prop n: forall (a: N, b: N) -> a == b implies a.n() == b.n()\n"
    val v = statuses(generic + declared)
    assertEquals(v("M.wrap")._1, PropStatus.Open)
    List("G.n", "S.sub").foreach(n => assertEquals(v(n), (PropStatus.Proved, List("Substitutive[N]")), n))
    assertEquals(v("M.modulo")._1, PropStatus.Failed, "Mod(0, false) == Mod(10, false), refuted by the written eq")
    assertEquals(v("D.pt"), (PropStatus.Proved, List("Substitutive[Pt]")), "a concrete derived one stays")
    assertEquals(
      errors(declared + "fn peek(t: (Mod, u8)) -> u8 = match t:\n    (m, _) => m.n\n").filter(_._1 == DiagCode.E109)
        .map(_._2.split(" ")(4)),
      List("peek", "show", "n"),
      "through a capability that extends it, a reader of a tuple holding it, and HasN's n served by the field"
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
    val assumed = unread(angle(opaque, "assume prop"))
    assertEquals(assumed("Uses.same"), (PropStatus.Assumed, List("Angle.Substitutive.turn")))
    assertEquals(assumed("Uses.raw")._1, PropStatus.Open)

  test("item 5: no definition of eq where another member named eq exists: a capability's own, or a second body"):
    val uses = "cap Uses:\n    fn u -> T\n    prop all: forall (a: T, b: T) -> a == b\n"
    val own =
      "data T:\n    T(x: u8)\ncap Foo extends Eq:\n    fn eq(n: u8) -> bool\nT satisfies Foo:\n    fn eq(n: u8) = true\n"
    val two = "data T:\n    T(x: u8)\nT satisfies Eq:\n    fn eq(other: T) = self.x == other.x\n" +
      "T satisfies PartialOrd:\n    fn eq(other: T) = true\n    fn lt(other: T) = false\n    fn le(other: T) = true\n" +
      "    assume prop eq == Eq.eq\n"
    assertEquals(statuses(two + uses)("Uses.all")._1, PropStatus.Open)
    assertEquals(
      statuses(own + uses)("Uses.all")._1,
      PropStatus.Failed,
      "Foo's own eq is not Eq.eq: T's == stays the derived one, and T(0) == T(1) is false"
    )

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

  /** `Ratio`, whose `eq` compares parities, a declared `Substitutive`, with `more`. */
  private def ratio(more: String) =
    "data Ratio:\n    Ratio(num: u8, den: u8)\nRatio satisfies Eq:\n    fn eq(other: Ratio) = self.num % 2 == other.num % 2\n" +
      "Ratio satisfies Show:\n    fn show = \"r\"\nRatio satisfies Substitutive\n" + more

  private val key = "cap HasNum:\n    fn num -> u8\ncap H of (N is Substitutive + HasNum):\n    fn h -> N\n" +
    "    prop s: forall (a: N, b: N) -> a == b implies a.num() == b.num()\n"

  test("item 6: a derived accessor that serves a capability is a reader; with it checked, the bound is a premise"):
    val served = ratio("Ratio satisfies HasNum\n" + key)
    assertEquals(statuses(served)("H.s"), (PropStatus.Proved, List("Substitutive[N]")), "the premise at the bound")
    assertEquals(
      errors(served),
      List((
        DiagCode.E109,
        "Ratio is not Substitutive: num reads the structure of Ratio without a proved or assumed prop of its substitution"
      )),
      "Ratio(0, 1) == Ratio(2, 1), and num tells them apart: the unit does not compile"
    )
    val written = ratio(
      "cap HasRest:\n    fn rest -> u8\nRatio satisfies HasRest:\n    fn rest = self.num % 2\n" +
        "cap K:\n    fn k -> Ratio\n    assume prop rest: forall (a: Ratio, b: Ratio) -> a == b implies a.rest() == b.rest()\n"
    )
    assertEquals(errors(written), Nil, "a written member with its assumed prop")

  test("item 6: a declared one with arguments or a served fold keeps the premise withheld at a bound"):
    val boxed = "data Box of A:\n    Box(a: A)\nBox satisfies Eq:\n    fn eq(other: Box of A) = true\n" +
      "    assume prop reflexive\n    assume prop symmetric\n    assume prop transitive\nBox satisfies Show:\n" +
      "    fn show = \"b\"\nBox satisfies Substitutive\n" + key
    assertEquals(statuses(boxed)("H.s")._1, PropStatus.Open, "Box has arguments: its derived Functor and Folding")
    val mapped = ratio("cap Opt:\n    fn fold(f: u8 -> u8) -> u8\nRatio satisfies Opt\n" + key)
    assertEquals(statuses(mapped)("H.s")._1, PropStatus.Open, "a capability's fold served by the derived fold")
    val writtenFold =
      ratio("cap Opt:\n    fn fold(f: u8 -> u8) -> u8\nRatio satisfies Opt:\n    fn fold(f: u8 -> u8) = f(0)\n" + key)
    assertEquals(statuses(writtenFold)("H.s")._1, PropStatus.Proved, "a written fold is checked as a reader instead")
    assertEquals(statuses(ratio(key))("H.s")._1, PropStatus.Proved, "the control: no trigger")

  test("item 6: a read through another type, a nested pattern, a holder are E109 at the site"):
    val k = "cap HasK:\n    fn k -> u8\ncap G of (N is Substitutive + HasK):\n    fn g -> N\n" +
      "    prop kk: forall (a: N, b: N) -> a == b implies a.k() == b.k()\n"
    def ratioE109(more: String) = errors(ratio(k + more)).filter(_._1 == DiagCode.E109).map(_._2.split(':').last.trim)
    val wrap = "data Wrap:\n    Wrap(r: Ratio)\nWrap satisfies HasK:\n    fn k = self.r.num\n"
    assertEquals(
      ratioE109(wrap),
      List("Wrap.k reads the structure of Ratio here, not through a parameter of its own")
    )
    val nested = "Ratio satisfies HasK:\n    fn k = match (self, 0):\n        (Ratio.Ratio(n, _), _) => n\n"
    assertEquals(
      ratioE109(nested),
      List("k reads the structure of Ratio here, not through a parameter of its own")
    )
    val holder = "data Wrap:\n    Wrap(r: Ratio)\nfn peek(w: Wrap) -> u8 = w.r.num\n"
    assertEquals(
      ratioE109(holder),
      List("peek reads the structure of Ratio here, not through a parameter of its own")
    )

  /** The coordinator's `Mod`, a declared `Substitutive` whose `eq` compares residues mod 4. */
  private val mod4 =
    "data Mod:\n    Mod(n: u8)\nMod satisfies Eq:\n    fn eq(other: Mod) -> bool = self.n % 4 == other.n % 4\n" +
      "Mod satisfies Substitutive\nMod satisfies Show:\n    fn show() -> String = \"m\"\n"

  /** The `E109` messages of the whole program `code`, which writes its own `main`; it has no other error. */
  private def e109(code: String, compile: String => CompilationUnit = compileCode(_)): List[String] =
    val errors = compile(code).diagnostics.filter(_.isError)
    assertEquals(errors.map(_.code).filterNot(_ == DiagCode.E109), Nil, code)
    errors.map(_.message)

  private val loose = (owner: String) =>
    s"Mod is not Substitutive: $owner reads the structure of Mod here, not through a parameter of its own"

  test("item 6, by read sites: a read on a call result in generic code is E109 (coordinator's program 1)"):
    val program1 = mod4 + "cap Conv:\n    fn toMod() -> Mod\nMod satisfies Conv:\n    fn toMod() -> Mod = self\n" +
      "fn viaCap(x: N is Substitutive + Conv) -> u8 = x.toMod().n\ncap Holder of (N is Substitutive + Conv):\n" +
      "    fn h() -> u8\n    prop s: forall (a: N, b: N) -> a == b implies viaCap(a) == viaCap(b)\n" +
      "fn main() -> u8 = viaCap(Mod.Mod(5))\n"
    assertEquals(e109(program1), List(loose("viaCap")))

  test("item 6, by read sites: a read inside a lambda is E109 (coordinator's program 2, and app)"):
    val program2 = mod4 + "cap HasK:\n    fn k() -> u8\nfn mkReader() -> (Mod) -> u8 = (m) -> m.n\n" +
      "fn rdr(m: Mod) -> u8 = mkReader()(m)\nMod satisfies HasK:\n    fn k() -> u8 = rdr(self)\n" +
      "cap Holder of (N is Substitutive + HasK):\n    fn h() -> u8\n" +
      "    prop s: forall (a: N, b: N) -> a == b implies a.k() == b.k()\nfn main() -> u8 = Mod.Mod(1).k()\n"
    assertEquals(e109(program2), List(loose("mkReader")))
    val app = mod4 + "fn app(x: A, f: A -> u8) -> u8 = f(x)\nfn main() -> u8 = app(Mod.Mod(1), (m) -> m.n)\n"
    assertEquals(e109(app), List(loose("main")))

  test("item 6, by read sites: a reader's other T value, and a prop proved only through the premise, do not count"):
    val other = mod4 + "fn mk(x: u8) -> Mod = Mod.Mod(x)\nfn r(p: Mod) -> u8 = p.n % 4 + mk(p.n % 4).n % 4\n" +
      "cap K:\n    fn k -> Mod\n    prop r: forall (a: Mod, b: Mod) -> a == b implies r(a) == r(b)\nfn main() -> u8 = 0\n"
    assertEquals(e109(other), List(loose("r")), "the prop of r is proved from the bodies of r and mk")
    assertEquals(
      e109(other, unreadUnit),
      List(
        loose("r"),
        "Mod is not Substitutive: r reads the structure of Mod without a proved or assumed prop of its substitution"
      ),
      "the read of mk's result is loose; the read of p needs r's prop, which is open"
    )
    val viaPremise = mod4.replace("Mod satisfies Substitutive\n", "") +
      "cap X extends Substitutive:\n    fn key -> u8\n" +
      "    prop sub: forall (a: Self, b: Self) -> a == b implies a.key() == b.key()\nMod satisfies X:\n" +
      "    fn key = self.n\n    prop keyed: forall (a: Mod, b: Mod) -> a == b implies a.key() == b.key()\n" +
      "fn main() -> u8 = 0\n"
    val proved = unreadUnit(viaPremise).props.find(_.name == "Mod.X.keyed").map(v => (v.status, v.premises))
    assertEquals(
      proved,
      Some((fixed.prover.PropStatus.Proved, List("X.sub"))),
      "X.sub rests on Substitutive of its Self"
    )
    assertEquals(
      e109(viaPremise, unreadUnit),
      List(
        "Mod is not Substitutive: key reads the structure of Mod without a proved or assumed prop of its substitution"
      ),
      "a prop proved through the premise is no evidence: the circle"
    )
    val honest = mod4 + "fn r(p: Mod) -> u8 = p.n % 4\ncap L:\n    fn l -> Mod\n" +
      "    assume prop r: forall (a: Mod, b: Mod) -> a == b implies r(a) == r(b)\nfn main() -> u8 = 0\n"
    assertEquals(e109(honest), Nil, "a reader of its parameter, its prop assumed without the premise")

  test("item 6, adversarial: an effect, a tuple from a member, a let from a match"):
    val printing = mod4 + "use std.io.Console\nfn say(p: Mod) -> () with Console = Console.printLine(p.n.show())\n" +
      "fn main() -> u8 = 0\n"
    assertEquals(
      e109(printing),
      List("Mod is not Substitutive: say reads the structure of Mod and performs effects")
    )
    val tupled = mod4 + "cap Pairs:\n    fn pair() -> (Mod, u8)\nMod satisfies Pairs:\n    fn pair() = (self, 0)\n" +
      "fn first(x: N is Pairs) -> u8 = match x.pair():\n    (m, _) => m.n\nfn main() -> u8 = 0\n"
    assertEquals(e109(tupled), List(loose("first")))
    val fromMatch = mod4 + "data Box:\n    Box(m: Mod)\nfn get(b: Box) -> u8 =\n    let m = match b:\n" +
      "        Box.Box(x) => x\n    m.n\nfn main() -> u8 = 0\n"
    assertEquals(e109(fromMatch), List(loose("get")))

  test("item 6, adversarial: a static member, a capability's default, two parameters, a same-named function"):
    val static = mod4 +
      "cap Mk:\n    Self.fn pick(m: Mod) -> u8\nMod satisfies Mk:\n    Self.fn pick(m: Mod) -> u8 = m.n\n" +
      "fn main() -> u8 = 0\n"
    assertEquals(e109(static), List(loose("Mod.pick")))
    val default = mod4 + "cap Pk:\n    fn pk(m: Mod) -> u8 = m.n\nMod satisfies Pk\nfn main() -> u8 = 0\n"
    assertEquals(e109(default), List(loose("Pk.pk")))
    val two = mod4 + "fn d(a: Mod, b: Mod) -> u8 = a.n % 4 + b.n % 4\nfn main() -> u8 = 0\n"
    assertEquals(
      e109(two),
      List("Mod is not Substitutive: d reads the structure of two values of Mod; a prop states one")
    )
    val clash = mod4 +
      "fn k(p: Mod) -> u8 = 0\ncap HasK:\n    fn k() -> u8\nMod satisfies HasK:\n    fn k() -> u8 = self.n\n" +
      "cap L:\n    fn l -> Mod\n    prop kk: forall (a: Mod, b: Mod) -> a == b implies k(a) == k(b)\nfn main() -> u8 = 0\n"
    assertEquals(
      e109(clash),
      List(
        "Mod is not Substitutive: k reads the structure of Mod without a proved or assumed prop of its substitution"
      ),
      "the prop of the function k is not the member's"
    )

  test("item 6: a destructuring let on a parameter is a reader; a nested function's read is not"):
    val let = mod4 + "fn r(p: Mod) -> u8 =\n    let Mod.Mod(n) = p\n    n % 4\ncap L:\n    fn l -> Mod\n" +
      "    assume prop r: forall (a: Mod, b: Mod) -> a == b implies r(a) == r(b)\nfn main() -> u8 = 0\n"
    assertEquals(e109(let), Nil)
    val nested = mod4 + "fn outer(p: Mod) -> u8 =\n    fn g() -> u8 = p.n\n    g()\nfn main() -> u8 = 0\n"
    assertEquals(e109(nested), List(loose("outer")))

  test("item 6: a member reading self with its assumed prop is a reader; without its prop it is E109"):
    val member = mod4 + "cap HasR:\n    fn r() -> u8\nMod satisfies HasR:\n    fn r() -> u8 = self.n % 4\n" +
      "cap L:\n    fn l -> Mod\n    assume prop r: forall (a: Mod, b: Mod) -> a == b implies a.r() == b.r()\n" +
      "fn main() -> u8 = 0\n"
    assertEquals(e109(member), Nil, "a member reading self with its assumed prop")
    assertEquals(
      e109(member.replace("    assume prop r: forall (a: Mod, b: Mod) -> a == b implies a.r() == b.r()\n", "")),
      List(
        "Mod is not Substitutive: r reads the structure of Mod without a proved or assumed prop of its substitution"
      ),
      "without its prop"
    )

  /** `Holder.g`, false at `Mod` (`Mod(1) == Mod(5)`, `rd` tells them apart), which the premise `Substitutive[N]` proves
    * wherever the unit compiles.
    */
  private val holder = "cap Rd:\n    fn rd() -> u8\ncap Holder of (N is Substitutive + Rd):\n    fn h() -> u8\n" +
    "    prop g: forall (a: N, b: N) -> a == b implies a.rd() == b.rd()\nfn main() -> u8 = Mod.Mod(5).rd()\n"

  private val unprovedBy = (f: String) =>
    s"Mod is not Substitutive: $f reads the structure of Mod without a proved or assumed prop of its substitution"

  test("a prop covers the member its call resolves to, not another of its name (coordinator's h2a)"):
    val h2a = """data Mod:
                |    Mod(n: u8)
                |Mod satisfies Eq:
                |    fn eq(other: Mod) -> bool = self.n % 4 == other.n % 4
                |Mod satisfies Show:
                |    fn show() -> String = "m"
                |cap C1:
                |    fn m() -> u8
                |cap C2:
                |    fn m(k: u8) -> u8
                |Mod satisfies C1:
                |    fn m() -> u8 = 0
                |Mod satisfies C2:
                |    fn m(k: u8) -> u8 = self.n
                |Mod satisfies Substitutive:
                |    assume prop s: forall (a: Mod, b: Mod) -> a == b implies a.m() == b.m()
                |Mod satisfies Rd:
                |    fn rd() -> u8 = self.m(1)
                |""".stripMargin
    assertEquals(e109(h2a + holder), List(unprovedBy("m")), "C2.m reads n; the prop is C1.m's")

  /** `U`, whose declared `==` holds of every two values, and `un`, which takes one apart. */
  private val u = "data U:\n    U(v: u8)\nU satisfies Eq:\n    fn eq(other: U) -> bool = true\n" +
    "U satisfies Show:\n    fn show() -> String = \"u\"\nfn un(u: U) -> u8 = u.v\n"

  private val comparing = (t: String) =>
    s"Mod is not Substitutive: the prop of f's substitution compares values of $t, which is not Substitutive"

  test("the type a reader's prop compares must be Substitutive, at any depth (coordinator's h3)"):
    val h3 = mod4.replace("Mod satisfies Substitutive\n", "") + u + "fn f(p: Mod) -> U = U.U(p.n)\n" +
      "Mod satisfies Substitutive:\n    assume prop s: forall (a: Mod, b: Mod) -> a == b implies f(a) == f(b)\n" +
      "Mod satisfies Rd:\n    fn rd() -> u8 = un(f(self))\n"
    assertEquals(e109(h3 + holder), List(comparing("U")))
    val hint = compileCode(h3 + holder).diagnostics.find(_.code == DiagCode.E109).flatMap(_.suggestion)
    assertEquals(hint, Some("let f return a Substitutive type, or make U Substitutive"))
    val tupled = h3.replace("-> U = U.U(p.n)", "-> (U, u8) = (U.U(p.n), 0)")
      .replace("un(f(self))", "match f(self):\n        (x, _) => un(x)")
    assertEquals(e109(tupled + holder), List(comparing("(U, u8)")))
    val maybe = h3.replace("-> U = U.U(p.n)", "-> Maybe of U = Maybe.Just(U.U(p.n))")
      .replace("un(f(self))", "match f(self):\n        Maybe.Just(x) => un(x)\n        Maybe.Nothing => 0")
    assertEquals(e109(maybe + holder), List(comparing("Maybe of U")))
    val honest = h3.replace("U.U(p.n)", "U.U(p.n % 4)").replace("= true", "= self.v == other.v")
    assertEquals(e109(honest + holder), List(comparing("U")), "a lawful == of U is no Substitutive")

  test("a field serves the member of its name, which is a reader; a renamed member it does not serve"):
    val sized = "cap Sz:\n    fn size() -> u8\ncap C extends {Sz size -> count}\nMod satisfies C\n" +
      "cap Holder of (N is Substitutive + Sz):\n    fn h() -> u8\n" +
      "    prop g: forall (a: N, b: N) -> a == b implies a.size() == b.size()\nfn main() -> u8 = 0\n"
    val bySize = mod4.replace("n: u8", "size: u8").replace(".n %", ".size %") + sized
    assertEquals(e109(bySize), List(unprovedBy("size")))
    val byCount = mod4.replace("n: u8", "count: u8").replace(".n %", ".count %") + sized
    assertEquals(
      errors(byCount.stripSuffix("fn main() -> u8 = 0\n")).map(_._1),
      List(DiagCode.T010),
      "the field count serves no member: C's count is missing"
    )

  test("a member whose row is a row variable performs effects"):
    val row = mod4 + "cap R2:\n    fn r2(f: () -> u8 with E) -> u8 with E\nMod satisfies R2:\n" +
      "    fn r2(f: () -> u8 with E) -> u8 with E = if f() == 0: self.n else: self.n\nfn main() -> u8 = 0\n"
    assertEquals(e109(row), List("Mod is not Substitutive: r2 reads the structure of Mod and performs effects"))

  test("a prop of a two-argument application, or with its binders swapped, covers nothing"):
    val other = mod4 + "fn f(q: Mod, r: Mod) -> u8 = r.n\ncap K:\n    fn k() -> Mod\n" +
      "    assume prop fq: forall (a: Mod, b: Mod) -> a == b implies f(a, Mod.Mod(0)) == f(b, Mod.Mod(0))\n" +
      "fn main() -> u8 = 0\n"
    assertEquals(e109(other), List(unprovedBy("f")))
    val swapped = mod4 + "fn f(q: Mod) -> u8 = q.n % 4\ncap K:\n    fn k() -> Mod\n" +
      "    prop fq: forall (a: Mod, b: Mod) -> a == b implies f(b) == f(a)\nfn main() -> u8 = 0\n"
    assertEquals(e109(swapped), List(unprovedBy("f")), "the binders swapped: not the prop's shape")

  test("a derived accessor or show is a reader though another capability's member of its name has a body"):
    val other = mod4 + "cap HasN:\n    fn n() -> u8\ncap Other:\n    fn n() -> u8\nMod satisfies HasN\n" +
      "Mod satisfies Other:\n    fn n() -> u8 = 0\nfn main() -> u8 = 0\n"
    assertEquals(e109(other), List(unprovedBy("n")), "HasN.n is the field's; Other.n's body defines not it")
    val shown = mod4.replace("Mod satisfies Show:\n    fn show() -> String = \"m\"\n", "") +
      "cap Pretty:\n    fn show() -> String\nMod satisfies Pretty:\n    fn show() -> String = \"p\"\nfn main() -> u8 = 0\n"
    assertEquals(e109(shown), List(unprovedBy("show")), "the derived Show.show; Pretty.show's body is another")

  test("a prop of the field or of the derived show covers that reader"):
    val field = mod4.replace(" % 4 == other.n % 4", " == other.n") + "cap HasN:\n    fn n() -> u8\n" +
      "Mod satisfies HasN\ncap K:\n    fn k() -> Mod\n" +
      "    prop n: forall (a: Mod, b: Mod) -> a == b implies a.n() == b.n()\nfn main() -> u8 = 0\n"
    assertEquals(e109(field), Nil, "proved from the written eq, which compares n")
    val derivedShow = mod4.replace("Mod satisfies Show:\n    fn show() -> String = \"m\"\n", "") +
      "cap K:\n    fn k() -> Mod\n" +
      "    assume prop show: forall (a: Mod, b: Mod) -> a == b implies a.show() == b.show()\nfn main() -> u8 = 0\n"
    assertEquals(e109(derivedShow), Nil)

  test("a reader into a declared and checked Substitutive type counts"):
    val checked = mod4.replace("Mod satisfies Substitutive\n", "") + u.replace("= true", "= self.v == other.v") +
      "U satisfies Substitutive:\n    prop un: forall (a: U, b: U) -> a == b implies un(a) == un(b)\n" +
      "fn f(p: Mod) -> U = U.U(p.n % 4)\n" +
      "Mod satisfies Substitutive:\n    assume prop s: forall (a: Mod, b: Mod) -> a == b implies f(a) == f(b)\n" +
      "Mod satisfies Rd:\n    fn rd() -> u8 = un(f(self))\n"
    assertEquals(e109(checked + holder), Nil)
