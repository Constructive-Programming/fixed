package fixed.prover

import fixed.compileCode
import fixed.util.DiagCode

/** The laws of `PartialOrd` and `Ord` (`spec/stdlib.md` §4.8): premises where a bound has them (`spec/properties.md`
  * Rule P7.2), and discharged by each satisfaction that declares an order of its own.
  */
class LawsSuite extends munit.FunSuite:

  /** The status and the premises of each prop of `code`, by qualified name. */
  private def verdicts(code: String): Map[String, (PropStatus, List[String])] =
    val unit = compileCode(code + "fn main() -> () = ()\n")
    assertEquals(unit.diagnostics.filter(_.isError), Nil, code)
    unit.props.map(v => v.name -> (v.status, v.premises)).toMap

  private def ranked(bound: String, props: String*): String =
    s"cap Ranked of (N is $bound):\n    fn rank -> N\n" + props.map("    " + _ + "\n").mkString

  test("a type parameter bounded by Ord has the laws as premises; a claim they do not imply stays open"):
    val v = verdicts(
      ranked(
        "Ord",
        "prop trans: forall (a: N, b: N, c: N) -> a <= b && b <= c implies a <= c",
        "prop total: forall (a: N, b: N) -> a <= b || a >= b",
        "prop antisym: forall (a: N, b: N) -> a != b implies !(a <= b && b <= a)",
        "prop wrong: forall (a: N, b: N) -> a <= b implies b <= a",
        "prop strict: forall (a: N, b: N) -> a < b || b <= a",
        "prop gt: forall (a: N, b: N) -> a > b implies b < a"
      )
    )
    assertEquals(v("Ranked.trans"), (PropStatus.Proved, List("PartialOrd.transitive[N]")))
    assertEquals(v("Ranked.total"), (PropStatus.Proved, List("Ord.total[N]")), "`a >= b` is `b <= a`")
    assertEquals(v("Ranked.antisym"), (PropStatus.Proved, List("PartialOrd.antisymmetric[N]")), "`!=` is not `==`")
    assertEquals(v("Ranked.wrong")._1, PropStatus.Open)
    assertEquals(v("Ranked.strict")._1, PropStatus.Open, "no law relates `<` to `<=`")
    assertEquals(v("Ranked.gt"), (PropStatus.Proved, Nil), "`a > b` is `b < a` without a law")

  test("a bound of PartialOrd has no totality, and a bound of Eq the laws of an equivalence"):
    val partial = verdicts(ranked("PartialOrd", "prop total: forall (a: N, b: N) -> a <= b || b <= a"))
    assertEquals(partial("Ranked.total")._1, PropStatus.Open)
    val eq = verdicts(ranked("Eq", "prop refl: forall (a: N) -> a == a"))
    assertEquals(eq("Ranked.refl"), (PropStatus.Proved, List("Eq.reflexive[N]")))
    val order = ranked("Eq", "prop trans: forall (a: N, b: N, c: N) -> a == b && c == b implies a == c")
    assertEquals(verdicts(order)("Ranked.trans")._1, PropStatus.Proved, "symmetry and transitivity of the bound")
    val pt = "data Pt:\n    Pt(x: u8)\n" + up + "cap Q:\n    fn q -> Pt\n    prop r: forall (a: Up) -> a == a\n"
    val v = verdicts(pt)
    assert(!v.keySet.exists(_.contains(".Eq.")), "a derived Eq discharges nothing")
    assertEquals(v("Q.r")._1, PropStatus.Proved, "Up's derived Eq holds its laws, though its order is declared")

  /** The errors of `code`, as code and message. */
  private def errors(code: String): List[(DiagCode, String)] =
    compileCode(code + "fn main() -> () = ()\n").diagnostics.filter(_.isError).map(d => (d.code, d.message))

  /** The status of each prop of `code`, whatever its errors. */
  private def statuses(code: String): Map[String, PropStatus] =
    compileCode(code + "fn main() -> () = ()\n").props.map(v => v.name -> v.status).toMap

  private val laws = List("PartialOrd.reflexive", "PartialOrd.transitive", "PartialOrd.antisymmetric", "Ord.total")

  /** `T satisfies Ord` with `compare`'s body `body` on `data T: T(n: u8)`, and `more` in the block. */
  private def ord(t: String, body: String, more: String*): String =
    s"data $t:\n    $t(n: u8)\n$t satisfies Ord:\n    fn compare(other: $t) = $body\n" +
      more.map("    " + _ + "\n").mkString

  private val rev = ord("Rev", "Order.Less")

  /** A lawful order: `Up`'s by its field, written through `if`. */
  private val up =
    ord("Up", "if self.n < other.n: Order.Less else: if self.n == other.n: Order.Equal else: Order.Greater")

  test("a declared order's laws are decided: proved, or refuted with a counterexample of data values (E102)"):
    assertEquals(
      errors(rev),
      List((DiagCode.E102, "prop failed: Rev.PartialOrd.antisymmetric; counterexample: a = Rev(0), b = Rev(1)"))
    )
    val st = statuses(rev)
    assertEquals(
      laws.map(l => st(s"Rev.$l")),
      List(PropStatus.Proved, PropStatus.Proved, PropStatus.Failed, PropStatus.Proved)
    )
    assertEquals(errors(up), Nil)
    assertEquals(laws.map(l => statuses(up)(s"Up.$l")).distinct, List(PropStatus.Proved), "a lawful order on one field")
    val prim = ord("Pr", "self.n.compare(other.n)")
    assertEquals(laws.map(l => statuses(prim)(s"Pr.$l")).distinct, List(PropStatus.Proved), "u8's compare, read as `<`")
    val reversed = ord(
      "Rv",
      "match self:\n        Rv.Rv(a) => if a < other.n: Order.Greater else: if a > other.n: Order.Less else: Order.Equal"
    )
    assertEquals(errors(reversed), Nil, "a match in the body")

  test("each law refuted on its own: not reflexive, not transitive, not antisymmetric, not total"):
    def failed(code: String) =
      val found = errors(code)
      assert(found.forall(_._1 == DiagCode.E102), found)
      found.map(_._2.takeWhile(_ != ';'))
    val le = (t: String, body: String) =>
      s"data $t:\n    $t(n: u8)\n$t satisfies PartialOrd:\n    fn lt(other: $t) = false\n    fn le(other: $t) = $body\n"
    assertEquals(
      failed(le("A", "self.n < other.n")),
      List("prop failed: A.PartialOrd.reflexive", "prop failed: A.Ord.total")
    )
    val hop = "self.n == other.n || self.n == 0 && other.n == 1 || self.n == 1 && other.n == 2"
    assertEquals(failed(le("B", hop)), List("prop failed: B.PartialOrd.transitive", "prop failed: B.Ord.total"))
    assertEquals(failed(le("C", "self.n % 2 <= other.n % 2")), List("prop failed: C.PartialOrd.antisymmetric"))
    assertEquals(failed(le("D", "self.n == other.n")), List("prop failed: D.Ord.total"), "D derives its Ord")
    assertEquals(
      failed(ord("E", "Order.Greater")),
      List("prop failed: E.PartialOrd.reflexive", "prop failed: E.Ord.total")
    )

  test("a law the prover does not decide is E112 until the program writes `assume prop`"):
    val call = "fn pick(a: Opq, b: Opq) -> Order = Order.Equal\n" +
      ord("Opq", "pick(self, other)")
    assertEquals(
      errors(call).map(_._1).distinct -> errors(call).size,
      List(DiagCode.E112) -> 4,
      "a call that returns a data value is outside the fragment"
    )
    val first = compileCode(call + "fn main() -> () = ()\n").diagnostics.find(_.code == DiagCode.E112).get
    assert(first.message.startsWith("the prover does not show that `Opq.PartialOrd.reflexive` holds"), first)
    assert(
      first.suggestion.exists(_.endsWith("or write `assume prop PartialOrd.reflexive` in the satisfaction")),
      first
    )
    val assumed = call + laws.map(l => s"    assume prop ${l.split('.').last}\n").mkString
    assertEquals(errors(assumed), Nil)
    assertEquals(laws.map(l => statuses(assumed)(s"Opq.$l")).distinct, List(PropStatus.Assumed))
    assertEquals(
      errors(rev + "    assume prop antisymmetric\n").map(_._1),
      List(DiagCode.E102),
      "`assume` does not cover a refutation"
    )
    val needless = compileCode(up + "    assume prop total\nfn main() -> () = ()\n").diagnostics.map(_.code)
    assertEquals(needless, List(DiagCode.W108), "a proved law with `assume` warns")

  test("`assume prop` without a body names a law of the satisfied capability, in a satisfaction"):
    assertEquals(
      errors(up + "    assume prop symmetric\n"),
      List((
        DiagCode.T001,
        "`assume prop symmetric`: no such law; it discharges PartialOrd.reflexive, PartialOrd.transitive, " +
          "PartialOrd.antisymmetric, Ord.total"
      ))
    )
    val eq = "data M:\n    M(n: u8)\nM satisfies Eq:\n    fn eq(other: M) = true\n    assume prop total\n"
    assertEquals(errors(eq).map(_._1), List(DiagCode.T001), "Eq reaches no law of order")
    assertEquals(errors("cap K:\n    fn k -> u8\n    assume prop total\n").map(_._1), List(DiagCode.T001))

  test("no false premise: a member of another name, lt and le apart, a call outside the fragment, a generic prop"):
    val other = "cap Cmp extends Eq:\n    fn compare(other: Self) -> Order\n" + ord("Two", "Order.Less") +
      "Two satisfies Cmp:\n    fn compare(other: Two) = if self.n < other.n: Order.Less else: if self.n == other.n: Order.Equal else: Order.Greater\n"
    assertEquals(statuses(other)("Two.PartialOrd.antisymmetric"), PropStatus.Open, "no definition: Cmp's or Ord's?")
    val apart = "data L:\n    L(n: u8)\nL satisfies PartialOrd:\n    fn lt(other: L) = true\n" +
      "    fn le(other: L) = self.n <= other.n\ncap P:\n    fn l -> L\n" +
      "    prop strict: forall (a: L, b: L) -> a < b implies a <= b\n"
    assertEquals(
      errors(apart).map(_._2.takeWhile(_ != ';')),
      List("prop failed: P.strict"),
      "lt is not read through le"
    )
    val generic = ranked("Ord", "prop trans: forall (a: N, b: N, c: N) -> a <= b && b <= c implies a <= c") +
      "fn opq(a: Opq, b: Opq) -> Order = Order.Equal\n" + ord("Opq", "opq(self, other)") +
      "data Hold:\n    Hold(r: Opq)\nHold satisfies Ranked:\n    fn rank = self.r\n"
    assertEquals(errors(generic).map(_._1).distinct, List(DiagCode.E112), "Opq's undecided laws stop the program")
    assertEquals(statuses(generic)("Ranked.trans"), PropStatus.Proved, "proved once for every N; Opq's laws are owed")

  test("a data type with a derived order has the laws; a prop over a declared one uses its definitions"):
    val code = "data Pt:\n    Pt(x: u8, y: u8)\n" + up +
      "cap Holds:\n    fn pt -> Pt\n    prop pt: forall (a: Pt, b: Pt) -> a <= b || b <= a\n" +
      "    prop up: forall (a: Up, b: Up) -> a <= b || b <= a\n"
    val v = verdicts(code)
    assertEquals(v("Holds.pt"), (PropStatus.Proved, List("Ord.total[Pt]")))
    assertEquals(v("Holds.up"), (PropStatus.Proved, List("Up.le#body")), "proved from the definition of `<=`")
    assertEquals(v.keySet.filter(_.startsWith("Up.")), laws.map("Up." + _).toSet)

  test("a declared eq alone derives no order; a PartialOrd alone discharges its own laws"):
    val e = "data E:\n    E(n: u8)\nE satisfies Eq:\n    fn eq(other: E) = true\n"
    val g = "data G:\n    G(n: u8)\nG satisfies Eq:\n    fn eq(other: G) = true\n" +
      "G satisfies PartialOrd:\n    fn lt(other: G) = false\n    fn le(other: G) = true\n"
    val v = verdicts(e + g)
    val eqLaws = Set("reflexive", "symmetric", "transitive").map("E.Eq." + _)
    assertEquals(v.keySet.filter(_.startsWith("E.")), eqLaws, "E declares its Eq: its laws, and no order")
    assertEquals(
      v.keySet.filter(_.startsWith("G.")),
      laws.init.map("G." + _).toSet ++ eqLaws.map(_.replace("E.", "G.")),
      "G has no Ord"
    )
    assert(v.filter(_._1.startsWith("G.")).values.forall(_._1 == PropStatus.Proved), v)

  test("a derived order over a field with a declared one offers no laws"):
    val wrap = "data Wrap:\n    Wrap(r: Up)\ncap Holds:\n    fn w -> Wrap\n" +
      "    prop w: forall (a: Wrap, b: Wrap) -> a <= b || b <= a\n"
    assertEquals(verdicts(up + wrap)("Holds.w")._1, PropStatus.Open)

  test("a counterexample of data values is not confirmed for a type with an invariant"):
    val pos = "data Pos:\n    Pos(k: u8)\n    prop pos: forall (p: Pos) -> p.k > 0\ncap C:\n    fn c -> Pos\n" +
      "    prop c: forall (p: Pos) -> p.k != 0\n    prop d: forall (p: Pos) -> p.k < 3\n"
    val v = verdicts(pos)
    assertEquals(v("C.c"), (PropStatus.Proved, List("Pos.pos")))
    assertEquals(v("C.d")._1, PropStatus.Open, "Pos(0) is no value of Pos, so no case is tried")
    val free = pos.replace("    prop pos: forall (p: Pos) -> p.k > 0\n", "")
    assertEquals(statuses(free)("C.d"), PropStatus.Failed, "without the invariant, Pos(3) refutes it")

  test("a declared order's laws, proved or assumed, are premises at the type with their status"):
    val opq = "fn opq(a: Opq, b: Opq) -> Order = Order.Equal\n" + ord("Opq", "opq(self, other)") +
      laws.map(l => s"    assume prop ${l.split('.').last}\n").mkString
    val holds = "cap Holds:\n    fn h -> Opq\n" +
      "    prop trans: forall (a: Opq, b: Opq, c: Opq) -> a <= b && b <= c implies a <= c\n" +
      "    prop total: forall (a: Opq, b: Opq) -> a <= b || b <= a\n" +
      "    prop wrong: forall (a: Opq, b: Opq) -> a <= b\n"
    val v = verdicts(opq + holds)
    assertEquals(v("Holds.trans"), (PropStatus.Assumed, List("Opq.PartialOrd.transitive")), "rests on an assumed law")
    assertEquals(v("Holds.total"), (PropStatus.Assumed, List("Opq.Ord.total")))
    assertEquals(v("Holds.wrong")._1, PropStatus.Open, "the laws do not imply it")
    val undecided = opq.replace("    assume prop transitive\n", "") + holds
    assertEquals(statuses(undecided)("Holds.trans"), PropStatus.Open, "an undecided law is no premise")
    val antisym = "fn f(r: Rev) -> u8 = 0\ncap Anti:\n    fn r -> Rev\n" +
      "    prop anti: forall (a: Rev, b: Rev) -> a <= b && b <= a implies f(a) == f(b)\n"
    val anti = compileCode(rev + antisym + "fn main() -> () = ()\n").props.find(_.name == "Anti.anti").get
    assertEquals((anti.status, anti.premises), (PropStatus.Open, Nil), "a refuted law is no premise")
    val bounded = "data Box:\n    Box(o: Opq)\ncap Boxed:\n    fn b -> Box\n" +
      "    prop w: forall (a: Box, b: Box) -> a <= b || b <= a\n"
    assertEquals(
      verdicts(opq + bounded)("Boxed.w"),
      (PropStatus.Open, Nil),
      "a derived order over a declared one: none"
    )
    val upTrans =
      "cap U:\n    fn u -> Up\n    prop t: forall (a: Up, b: Up, c: Up) -> a <= b && b <= c implies a <= c\n"
    val (st, used) = verdicts(up + upTrans)("U.t")
    assertEquals(st, PropStatus.Proved, "a proved law, or the definitions it was proved from")
    assert(used.nonEmpty && used.toSet.subsetOf(Set("Up.le#body", "Up.PartialOrd.transitive")), used)
    val named = "data Nm:\n    Nm(n: u8)\nNm satisfies PartialOrd:\n    fn lt(other: Nm) = self.n < other.n\n" +
      "    fn le(other: Nm) = self.n <= other.n\n    prop transitive: forall (a: Nm) -> a <= a\n"
    assertEquals(errors(named).map(_._1), List(DiagCode.T003), "a satisfaction's prop may not take a law's name")

  test("a declared eq discharges the laws of an equivalence: each refuted on its own, or E112 until assumed"):
    def eq(t: String, body: String) = s"data $t:\n    $t(n: u8)\n$t satisfies Eq:\n    fn eq(other: $t) = $body\n"
    def failed(code: String) = errors(code).map(e => (e._1, e._2.takeWhile(_ != ';')))
    assertEquals(
      failed(eq("Odd", "self.n < other.n")),
      List((DiagCode.E102, "prop failed: Odd.Eq.reflexive"), (DiagCode.E102, "prop failed: Odd.Eq.symmetric"))
    )
    assertEquals(
      failed(eq("Le", "self.n <= other.n")),
      List((DiagCode.E102, "prop failed: Le.Eq.symmetric"))
    )
    assertEquals(
      failed(eq("Ne", "self.n != other.n")),
      List(
        (DiagCode.E102, "prop failed: Ne.Eq.reflexive"),
        (DiagCode.E102, "prop failed: Ne.Eq.transitive")
      )
    )
    val union = "self.n / 2 == other.n / 2 || self.n / 3 == other.n / 3"
    assertEquals(
      failed(eq("Near", union)),
      List((DiagCode.E102, "prop failed: Near.Eq.transitive")),
      "2 and 3 alike by halves, 3 and 4 by thirds, 2 and 4 by neither"
    )
    val mod = eq("Mod", "self.n % 10 == other.n % 10")
    assertEquals(errors(mod), Nil)
    assertEquals(
      Set("reflexive", "symmetric", "transitive").map(l => statuses(mod)(s"Mod.Eq.$l")),
      Set(PropStatus.Proved)
    )
    val opaque = "fn same(a: Op, b: Op) -> bool = true\n" + eq("Op", "same(self, other)")
    assertEquals(errors(opaque).map(_._1), List.fill(3)(DiagCode.E112))
    val hint = compileCode(opaque + "fn main() -> () = ()\n").diagnostics.head.suggestion
    assert(hint.exists(_.endsWith("write `assume prop Eq.reflexive` in the satisfaction")), hint)
    val assumed = opaque + "    assume prop reflexive\n    assume prop symmetric\n    assume prop transitive\n"
    assertEquals(errors(assumed), Nil, "in a block of Eq alone, the short names are not ambiguous")
    val both = "fn same(a: Op, b: Op) -> bool = true\n" +
      "data Op:\n    Op(n: u8)\nOp satisfies Eq:\n    fn eq(other: Op) = same(self, other)\n" +
      "Op satisfies PartialOrd:\n    fn lt(other: Op) = false\n    fn le(other: Op) = true\n    assume prop transitive\n"
    assertEquals(
      errors(both).map(_._1).filter(_ != DiagCode.E112),
      List(DiagCode.E067),
      "Op discharges the transitive laws of Eq and of PartialOrd"
    )
    val qualified = both.replace("assume prop transitive", "assume prop Eq.transitive")
    assertEquals(statuses(qualified)("Op.Eq.transitive"), PropStatus.Assumed)
    assertEquals(statuses(qualified)("Op.PartialOrd.transitive"), PropStatus.Proved, "le is true")

  test("the laws of a declared eq are premises with their status; a refuted one is none"):
    val mod = "data Mod:\n    Mod(n: u8)\nMod satisfies Eq:\n    fn eq(other: Mod) = self.n % 10 == other.n % 10\n"
    val use = "fn h(m: Mod) -> u8 = 0\ncap U:\n    fn u -> Mod\n" +
      "    prop sym: forall (a: Mod, b: Mod) -> a == b implies b == a\n" +
      "    prop wrong: forall (a: Mod, b: Mod) -> a == b implies h(a) == h(b)\n"
    val v = verdicts(mod + use)
    assertEquals(v("U.sym")._1, PropStatus.Proved)
    assertEquals(v("U.wrong")._1, PropStatus.Open, "a declared eq gives no substitution")
    val opaque = "fn same(a: Op, b: Op) -> bool = true\ndata Op:\n    Op(n: u8)\nOp satisfies Eq:\n" +
      "    fn eq(other: Op) = same(self, other)\n    assume prop reflexive\n    assume prop symmetric\n" +
      "    assume prop transitive\ncap V:\n    fn v -> Op\n    prop t: forall (a: Op, b: Op, c: Op) -> a == b && c == b implies a == c\n"
    val (st, used) = verdicts(opaque)("V.t")
    assertEquals(st, PropStatus.Assumed)
    assertEquals(used.toSet, Set("Op.Eq.symmetric", "Op.Eq.transitive"), "rests on the assumed laws")
    val odd =
      "fn f(x: Odd) -> u8 = 0\ndata Odd:\n    Odd(n: u8)\nOdd satisfies Eq:\n    fn eq(other: Odd) = self.n < other.n\n" +
        "cap W:\n    fn w -> Odd\n    prop s: forall (a: Odd, b: Odd) -> a == b implies b == a || f(a) == 0\n"
    val s = compileCode(odd + "fn main() -> () = ()\n").props.find(_.name == "W.s").get
    assertEquals((s.status, s.premises), (PropStatus.Open, Nil), "the refuted symmetry proves nothing")

  test("lt, le and compare written in one Ord block are read as the code runs them"):
    val rev = "data Rev:\n    Rev(n: u8)\nRev satisfies Eq:\n    fn eq(other: Rev) -> bool = self.n == other.n\n" +
      "Rev satisfies Ord:\n    fn lt(other: Rev) -> bool = other.n < self.n\n" +
      "    fn le(other: Rev) -> bool = other.n <= self.n\n" +
      "    fn compare(other: Rev) -> is Ordering = other.n.compare(self.n)\n"
    assertEquals(errors(rev), Nil, "the coordinator's probe: a correct reversed order")
    val v = verdicts(rev)
    assert(v.filter(_._1.startsWith("Rev.")).values.forall(_._1 == PropStatus.Proved), v)
    val wrong = rev.replace("fn le(other: Rev) -> bool = other.n <= self.n", "fn le(other: Rev) -> bool = false")
    assertEquals(errors(wrong).map(_._2.takeWhile(_ != ';')).head, "prop failed: Rev.PartialOrd.reflexive")

  test("a componentwise order under PartialOrd alone: its laws proved, totality none and false"):
    val pair =
      "data P:\n    P(x: u8, y: u8)\nP satisfies Eq:\n    fn eq(other: P) = self.x == other.x && self.y == other.y\n" +
        "P satisfies PartialOrd:\n    fn lt(other: P) = self.x <= other.x && self.y <= other.y && !(self.x == other.x && " +
        "self.y == other.y)\n    fn le(other: P) = self.x <= other.x && self.y <= other.y\n" +
        "cap T:\n    fn t -> P\n    prop total: forall (a: P, b: P) -> a <= b || b <= a\n"
    val unit = compileCode(pair + "fn main() -> () = ()\n")
    assertEquals(
      unit.diagnostics.filter(_.isError).map(_.message),
      List("prop failed: T.total; counterexample: a = P(0, 1), b = P(1, 0)")
    )
    val st = unit.props.map(v => v.name -> v.status).toMap
    assert(!st.contains("P.Ord.total"), "no Ord, no totality")
    assert(st.filter(_._1.startsWith("P.")).values.forall(_ == PropStatus.Proved), st)

  test("BigDecimal's laws are premises, assumed and trusted from the runtime"):
    val code = "cap D:\n    fn d -> BigDecimal\n" +
      "    prop t: forall (a: BigDecimal, b: BigDecimal, c: BigDecimal) -> a <= b && b <= c implies a <= c\n" +
      "    prop wrong: forall (a: BigDecimal, b: BigDecimal) -> a <= b\n"
    val unit = compileCode(code + "fn main() -> () = ()\n")
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    val v = unit.props.map(p => p.name -> p).toMap
    assertEquals(v("D.t").status, PropStatus.Assumed)
    assert(v("D.t").premises.contains("BigDecimal.PartialOrd.transitive"), v("D.t").premises)
    assertEquals(v("D.wrong").status, PropStatus.Open)
    val law = v("BigDecimal.PartialOrd.transitive")
    assertEquals((law.status, law.result), (PropStatus.Assumed, Result.Open(Premises.runtimeReason, 0)))
    assert(!compileCode("fn main() -> () = ()\n").props.exists(_.name.startsWith("BigDecimal.")), "only where named")
    val wrap =
      "data W:\n    W(d: BigDecimal)\ncap E:\n    fn e -> W\n    prop w: forall (a: W, b: W) -> a <= b || b <= a\n"
    assertEquals(verdicts(wrap)("E.w"), (PropStatus.Open, Nil), "a derived order over the runtime's offers none")
    val eq =
      "cap F:\n    fn f -> BigDecimal\n    prop s: forall (a: BigDecimal, b: BigDecimal) -> a == b implies b == a\n"
    assertEquals(verdicts(eq)("F.s")._1, PropStatus.Proved, "its derived Eq: identity, its laws by construction")
