package fixed.prover

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.props.Premises

/** The laws of `StrictPartialOrd`, `PartialOrd` and `Ord` (`spec/stdlib.md` §4.8): premises where a bound has them (`spec/properties.md`
  * Rule P7.2), and discharged by each satisfaction that declares an order of its own.
  */
class LawsSuite extends fixed.SlowTests:

  /** The status and the premises of each prop of `code`, by qualified name. */
  private def verdicts(code: String): Map[String, (PropStatus, List[String])] =
    val unit = compileCode(code + "fn main() -> () = ()\n")
    assertEquals(unit.diagnostics.filter(_.isError), Nil, code)
    unit.props.map(v => v.name -> (v.status, v.premises)).toMap

  private def ranked(bound: String, props: String*): String =
    s"cap Ranked of (N is $bound):\n    fn rank -> N\n" + props.map("    " + _ + "\n").mkString

  /** A type whose `compare` looks at coarser steps of its field first: lawful, but the laws need a claim for every
    * step `k`, which no prop states ([[InductionSuite]] shows them with it).
    */
  private val coarse =
    """rec fn coarse(a: u8, b: u8, k: u8) -> Order = if k == 0: Order.Equal else: (a / k).compare(b / k).fold(
      |    () -> Order.Less, () -> coarse(a, b, k - 1), () -> Order.Greater)
      |""".stripMargin + ord("Opq", "coarse(self.n, other.n, 8)")

  test("a type parameter bounded by Ord has the laws as premises; a claim they do not imply stays open"):
    val v = verdicts(
      ranked(
        "Ord",
        "prop trans: forall (a: N, b: N, c: N) -> a < b && b < c implies a < c",
        "prop total: forall (a: N, b: N) -> a <= b || a >= b",
        "prop irr: forall (a: N) -> !(a < a)",
        "prop wrong: forall (a: N, b: N) -> a <= b implies b <= a",
        "prop strict: forall (a: N, b: N) -> a < b || b <= a",
        "prop gt: forall (a: N, b: N) -> a > b implies b < a"
      )
    )
    assertEquals(v("Ranked.trans"), (PropStatus.Proved, List("StrictPartialOrd.transitive[N]")))
    assertEquals(v("Ranked.total"), (PropStatus.Proved, List("Ord.total[N]")), "`a >= b` is `b <= a`")
    assertEquals(v("Ranked.irr"), (PropStatus.Proved, List("StrictPartialOrd.irreflexive[N]")))
    assertEquals(v("Ranked.wrong")._1, PropStatus.Open)
    assertEquals(
      v("Ranked.strict"),
      (PropStatus.Proved, List("PartialOrd.nonStrict[N]", "Ord.consistent[N]")),
      "nonStrict relates `<` to `<=`, consistent makes the three cases cover all"
    )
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

  private val laws = List(
    "StrictPartialOrd.irreflexive",
    "StrictPartialOrd.transitive",
    "PartialOrd.nonStrict",
    "PartialOrd.congruent",
    "PartialOrd.congruentRight",
    "Ord.total"
  )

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
      List((DiagCode.E102, "prop failed: Rev.StrictPartialOrd.irreflexive; counterexample: a = Rev(0)"))
    )
    val st = statuses(rev)
    assertEquals(laws.map(l => st(s"Rev.$l")), PropStatus.Failed :: List.fill(5)(PropStatus.Proved))
    assertEquals(errors(up), Nil)
    assertEquals(laws.map(l => statuses(up)(s"Up.$l")).distinct, List(PropStatus.Proved), "a lawful order on one field")
    val prim = ord("Pr", "self.n.compare(other.n)")
    assertEquals(laws.map(l => statuses(prim)(s"Pr.$l")).distinct, List(PropStatus.Proved), "u8's compare, read as `<`")
    val reversed = ord(
      "Rv",
      "match self:\n        Rv.Rv(a) => if a < other.n: Order.Greater else: if a > other.n: Order.Less else: Order.Equal"
    )
    assertEquals(errors(reversed), Nil, "a match in the body")

  test("an ascribed body of compare is read as the body (Rule 5.11)"):
    assertEquals(
      errors(ord("Ra", "(Order.Less is Order)")).map(_._2.takeWhile(_ != ';')),
      List("prop failed: Ra.StrictPartialOrd.irreflexive")
    )
    val prim = ord("Pa", "self.n.compare(other.n) is Order")
    assertEquals(laws.map(l => statuses(prim)(s"Pa.$l")).distinct, List(PropStatus.Proved))

  test("each law refuted on its own: irreflexive, transitive, nonStrict, congruent, total"):
    def failed(code: String) =
      val found = errors(code)
      assert(found.forall(_._1 == DiagCode.E102), found)
      found.map(_._2.takeWhile(_ != ';'))
    val strict = (t: String, body: String) =>
      s"data $t:\n    $t(n: u8)\n$t satisfies StrictPartialOrd:\n    fn lt(other: $t) = $body\n"
    assertEquals(failed(strict("I", "self.n <= other.n")), List("prop failed: I.StrictPartialOrd.irreflexive"))
    val hop = "self.n == 0 && other.n == 1 || self.n == 1 && other.n == 2"
    assertEquals(failed(strict("H", hop)), List("prop failed: H.StrictPartialOrd.transitive"))
    val partial = (t: String, eq: String, lt: String, le: String) =>
      s"data $t:\n    $t(n: u8)\n$t satisfies Eq:\n    fn eq(other: $t) = $eq\n" +
        s"$t satisfies PartialOrd:\n    fn lt(other: $t) = $lt\n    fn le(other: $t) = $le\n"
    val same = "self.n == other.n"
    assertEquals(
      failed(partial("A", same, "self.n < other.n", "self.n < other.n")),
      List("prop failed: A.PartialOrd.nonStrict"),
      "A has no Ord: it declares PartialOrd, and derives no higher tier"
    )
    val parity = "self.n % 2 == other.n % 2"
    assertEquals(
      failed(partial("C", parity, "self.n < other.n", "self.n < other.n || self == other")),
      List("prop failed: C.PartialOrd.congruent", "prop failed: C.PartialOrd.congruentRight"),
      "0 == 2 by parity, 0 < 1 and not 2 < 1"
    )
    assertEquals(
      errors(partial("C", parity, "self.n < other.n", "self.n < other.n || self == other")).head._2,
      "prop failed: C.PartialOrd.congruent; counterexample: a = C(2), b = C(0), c = C(1)"
    )
    val apart = "if self.n == other.n: Order.Equal else: Order.Greater"
    assertEquals(failed(ord("E", apart)), List("prop failed: E.Ord.total"))

  test("a law the prover does not decide is E112 until the program writes `assume prop`"):
    val call = coarse
    assertEquals(
      errors(call).map(_._1).distinct -> errors(call).size,
      List(DiagCode.E112) -> 4,
      "the laws need a claim for every step; congruent holds by the derived =="
    )
    val first = compileCode(call + "fn main() -> () = ()\n").diagnostics.find(_.code == DiagCode.E112).get
    assert(first.message.startsWith("the prover does not show that `Opq.StrictPartialOrd.irreflexive` holds"), first)
    assert(
      first.suggestion.exists(_.endsWith("or write `assume prop irreflexive` in the satisfaction")),
      first
    )
    val open = laws.filterNot(_.contains("congruent"))
    assertEquals(
      laws.filter(_.contains("congruent")).map(l => statuses(call)(s"Opq.$l")).distinct,
      List(PropStatus.Proved),
      "congruent holds where == is the derived identity"
    )
    val assumed = call + open.map(l => s"    assume prop ${l.split('.').last}\n").mkString
    assertEquals(errors(assumed), Nil)
    assertEquals(open.map(l => statuses(assumed)(s"Opq.$l")).distinct, List(PropStatus.Assumed))
    assertEquals(
      errors(rev + "    assume prop irreflexive\n").map(_._1),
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
        "`assume prop symmetric`: no such law; it discharges StrictPartialOrd.irreflexive, " +
          "StrictPartialOrd.transitive, PartialOrd.nonStrict, PartialOrd.congruent, PartialOrd.congruentRight, Ord.total, " +
          "Ord.consistent"
      ))
    )
    val eq = "data M:\n    M(n: u8)\nM satisfies Eq:\n    fn eq(other: M) = true\n    assume prop total\n"
    assertEquals(errors(eq).map(_._1), List(DiagCode.T001), "Eq reaches no law of order")
    assertEquals(errors("cap K:\n    fn k -> u8\n    assume prop total\n").map(_._1), List(DiagCode.T001))

  test("no false premise: a member of another name, lt and le apart, a call outside the fragment, a generic prop"):
    val other = "cap Cmp extends Eq:\n    fn compare(other: Self) -> Order\n" + ord("Two", "Order.Less") +
      "Two satisfies Cmp:\n    fn compare(other: Two) = if self.n < other.n: Order.Less else: if self.n == other.n: Order.Equal else: Order.Greater\n"
    assertEquals(
      statuses(other)("Two.StrictPartialOrd.irreflexive"),
      PropStatus.Failed,
      "by identity Ord's compare, `Order.Less`, is what `<` runs; Cmp's own is another member"
    )
    val apart = "data L:\n    L(n: u8)\nL satisfies PartialOrd:\n    fn lt(other: L) = true\n" +
      "    fn le(other: L) = self.n <= other.n\ncap P:\n    fn l -> L\n" +
      "    prop strict: forall (a: L, b: L) -> a < b implies a <= b\n"
    assertEquals(
      errors(apart).map(_._2.takeWhile(_ != ';')),
      List(
        "prop failed: P.strict",
        "prop failed: L.StrictPartialOrd.irreflexive",
        "prop failed: L.PartialOrd.nonStrict"
      ),
      "lt is not read through le; L's own laws fail"
    )
    val generic = ranked("Ord", "prop trans: forall (a: N, b: N, c: N) -> a <= b && b <= c implies a <= c") +
      coarse +
      "data Hold:\n    Hold(r: Opq)\nHold satisfies Ranked:\n    fn rank = self.r\n"
    assertEquals(errors(generic).map(_._1).distinct, List(DiagCode.E112), "Opq's undecided laws stop the program")
    assertEquals(statuses(generic)("Ranked.trans"), PropStatus.Proved, "proved once for every N; Opq's laws are owed")

  test("a data type with a derived order has the laws; a prop over a declared one uses its definitions"):
    val code = "data Pt:\n    Pt(x: u8, y: u8)\n" + up +
      "cap Holds:\n    fn pt -> Pt\n    prop pt: forall (a: Pt, b: Pt) -> a <= b || b <= a\n" +
      "    prop up: forall (a: Up, b: Up) -> a <= b || b <= a\n"
    val v = verdicts(code)
    assertEquals(v("Holds.pt"), (PropStatus.Proved, List("Ord.total[Pt]")))
    val bodies = List("Up.le#body", "Up.compareLess#body", "Up.compareEqual#body")
    assertEquals(v("Holds.up"), (PropStatus.Proved, bodies), "proved from the definition of `<=`")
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
    val opq = coarse +
      laws.map(l => s"    assume prop ${l.split('.').last}\n").mkString
    val holds = "cap Holds:\n    fn h -> Opq\n" +
      "    prop trans: forall (a: Opq, b: Opq, c: Opq) -> a < b && b < c implies a < c\n" +
      "    prop total: forall (a: Opq, b: Opq) -> a <= b || b <= a\n"
    val v = verdicts(opq + holds)
    List("Holds.trans" -> "Opq.StrictPartialOrd.transitive", "Holds.total" -> "Opq.Ord.total").foreach { (name, law) =>
      val (status, uses) = v(name)
      assertEquals((status, uses.contains(law)), (PropStatus.Assumed, true), s"$name rests on an assumed law: $uses")
    }
    val wrong = opq + "prop wrong: forall (a: Opq, b: Opq) -> a <= b\n"
    assertEquals(statuses(wrong)("wrong"), PropStatus.Failed, "a value of the body that calls itself refutes it")
    val undecided = opq.replace("    assume prop transitive\n", "") + holds
    assertEquals(statuses(undecided)("Holds.trans"), PropStatus.Open, "an undecided law is no premise")
    val irr = "cap Irr:\n    fn r -> Rev\n    prop irr: forall (a: Rev) -> !(a < a)\n"
    val anti = compileCode(rev + irr + "fn main() -> () = ()\n").props.find(_.name == "Irr.irr").get
    assertEquals(anti.status, PropStatus.Failed, "refuted from Rev.lt#body, not proved from the refuted law")
    assert(!anti.premises.contains("Rev.StrictPartialOrd.irreflexive"), "a refuted law is no premise")
    val bounded = "data Box:\n    Box(o: Opq)\ncap Boxed:\n    fn b -> Box\n" +
      "    prop w: forall (a: Box, b: Box) -> a <= b || b <= a\n"
    assertEquals(
      verdicts(opq + bounded)("Boxed.w"),
      (PropStatus.Open, Nil),
      "a derived order over a declared one: none"
    )
    val upTrans =
      "cap U:\n    fn u -> Up\n    prop t: forall (a: Up, b: Up, c: Up) -> a < b && b < c implies a < c\n"
    val (st, used) = verdicts(up + upTrans)("U.t")
    assertEquals(st, PropStatus.Proved, "a proved law, or the definitions it was proved from")
    val usable = Set("Up.lt#body", "Up.compareLess#body", "Up.StrictPartialOrd.transitive")
    assert(used.nonEmpty && used.toSet.subsetOf(usable), used)
    val named = "data Nm:\n    Nm(n: u8)\nNm satisfies PartialOrd:\n    fn lt(other: Nm) = self.n < other.n\n" +
      "    fn le(other: Nm) = self.n <= other.n\n    prop nonStrict: forall (a: Nm) -> a <= a\n"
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
    val near = "cap Near:\n    fn near(other: Self) -> bool\ndata Op of (A is Near):\n    Op(a: A)\n"
    val opaque = s"${near}Op satisfies Eq:\n    fn eq(other: Self) = self.a.near(other.a)\n"
    assertEquals(errors(opaque).map(_._1), List.fill(3)(DiagCode.E112))
    val hint = compileCode(opaque + "fn main() -> () = ()\n").diagnostics.head.suggestion
    assert(hint.exists(_.endsWith("write `assume prop reflexive` in the satisfaction")), hint)
    val assumed = opaque + "    assume prop reflexive\n    assume prop symmetric\n    assume prop transitive\n"
    assertEquals(errors(assumed), Nil, "in a block of Eq alone, the short names are not ambiguous")
    val both = opaque +
      "Op satisfies PartialOrd:\n    fn lt(other: Self) = false\n    fn le(other: Self) = true\n    assume prop transitive\n"
    assertEquals(
      errors(both).map(_._1).filter(_ != DiagCode.E112),
      List(DiagCode.E067),
      "Op discharges the transitive laws of Eq and of StrictPartialOrd"
    )
    val qualified = both.replace("assume prop transitive", "assume prop Eq.transitive")
    assertEquals(statuses(qualified)("Op.Eq.transitive"), PropStatus.Assumed)
    assertEquals(statuses(qualified)("Op.StrictPartialOrd.transitive"), PropStatus.Proved, "lt is false")

  test("the laws of a declared eq are premises with their status; a refuted one is none"):
    val mod = "data Mod:\n    Mod(n: u8)\nMod satisfies Eq:\n    fn eq(other: Mod) = self.n % 10 == other.n % 10\n"
    val use = "fn h(m: Mod) -> u8 = m.n\ncap U:\n    fn u -> Mod\n" +
      "    prop sym: forall (a: Mod, b: Mod) -> a == b implies b == a\n" +
      "    prop wrong: forall (a: Mod, b: Mod) -> a == b implies h(a) == h(b)\n"
    val v = statuses(mod + use)
    assertEquals(v("U.sym"), PropStatus.Proved)
    assertEquals(v("U.wrong"), PropStatus.Failed, "a declared eq gives no substitution")
    val opaque =
      "cap Near:\n    fn near(other: Self) -> bool\ndata Op of (A is Near):\n    Op(a: A)\nOp satisfies Eq:\n" +
        "    fn eq(other: Self) = self.a.near(other.a)\n    assume prop reflexive\n    assume prop symmetric\n" +
        "    assume prop transitive\ncap V of (N is Near):\n    fn v -> Op of N\n    prop t: forall (a: Op of N, b: Op of N, c: Op of N) -> a == b && c == b implies a == c\n"
    val (st, used) = verdicts(opaque)("V.t")
    assertEquals(st, PropStatus.Assumed)
    assertEquals(used.toSet, Set("Op.Eq.symmetric", "Op.Eq.transitive"), "rests on the assumed laws")
    val odd =
      "fn f(x: Odd) -> u8 = x.n\ndata Odd:\n    Odd(n: u8)\nOdd satisfies Eq:\n    fn eq(other: Odd) = self.n < other.n\n" +
        "cap W:\n    fn w -> Odd\n    prop s: forall (a: Odd, b: Odd) -> a == b implies b == a || f(a) == 0\n"
    val s = compileCode(odd + "fn main() -> () = ()\n").props.find(_.name == "W.s").get
    assertEquals((s.status, s.premises), (PropStatus.Failed, Nil), "the refuted symmetry proves nothing")

  test("lt, le and compare written in one Ord block are read as the code runs them"):
    val rev = "data Rev:\n    Rev(n: u8)\nRev satisfies Eq:\n    fn eq(other: Rev) -> bool = self.n == other.n\n" +
      "Rev satisfies Ord:\n    fn lt(other: Rev) -> bool = other.n < self.n\n" +
      "    fn le(other: Rev) -> bool = other.n <= self.n\n" +
      "    fn compare(other: Rev) -> is Ordering = other.n.compare(self.n)\n"
    assertEquals(errors(rev), Nil, "the coordinator's probe: a correct reversed order")
    val v = verdicts(rev)
    val own = v.filter(_._1.startsWith("Rev."))
    assertEquals(own.size, laws.size + 4, "the order's laws with consistent, and Eq's")
    assert(own.values.forall(_._1 == PropStatus.Proved), v)
    val wrong = rev.replace("fn le(other: Rev) -> bool = other.n <= self.n", "fn le(other: Rev) -> bool = false")
    assertEquals(errors(wrong).map(_._2.takeWhile(_ != ';')).head, "prop failed: Rev.PartialOrd.nonStrict")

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
    val own = st.filter(_._1.startsWith("P."))
    assertEquals(
      own.keySet,
      (laws.init.map("P." + _) ++ List("reflexive", "symmetric", "transitive").map("P.Eq." + _)).toSet
    )
    assert(own.values.forall(_ == PropStatus.Proved), st)
    assertEquals(
      errors(pair + "fn f(a: P, b: P) -> Order = a.compare(b)\n").filter(_._2.contains("satisfy")),
      List((DiagCode.T010, "P does not satisfy Ord")),
      "no Ord, no compare"
    )

  test("BigDecimal's laws are premises, assumed and trusted"):
    val code = "cap D:\n    fn d -> BigDecimal\n" +
      "    prop t: forall (a: BigDecimal, b: BigDecimal, c: BigDecimal) -> a <= b && b <= c implies a <= c\n" +
      "    prop wrong: forall (a: BigDecimal, b: BigDecimal) -> a <= b\n"
    val unit = compileCode(code + "fn main() -> () = ()\n")
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    val v = unit.props.map(p => p.name -> p).toMap
    assertEquals(v("D.t").status, PropStatus.Assumed)
    assert(v("D.t").premises.contains("BigDecimal.StrictPartialOrd.transitive"), v("D.t").premises)
    assertEquals(v("D.wrong").status, PropStatus.Open)
    val law = v("BigDecimal.StrictPartialOrd.transitive")
    assertEquals((law.status, law.result), (PropStatus.Assumed, Result.Open(Premises.trustedReason, 0)))
    assert(!compileCode("fn main() -> () = ()\n").props.exists(_.name.startsWith("BigDecimal.")), "only where named")
    val wrap =
      "data W:\n    W(d: BigDecimal)\ncap E:\n    fn e -> W\n    prop w: forall (a: W, b: W) -> a <= b || b <= a\n"
    assertEquals(verdicts(wrap)("E.w"), (PropStatus.Open, Nil), "a derived order over the runtime's offers none")
    val eq =
      "cap F:\n    fn f -> BigDecimal\n    prop s: forall (a: BigDecimal, b: BigDecimal) -> a == b implies b == a\n"
    assertEquals(verdicts(eq)("F.s")._1, PropStatus.Proved, "its derived Eq: identity, its laws by construction")

  test("spec/stdlib.md Rule S4.7.f: an array has the laws of its elements' order, and no more than theirs"):
    val code =
      "data Angle:\n    Angle(n: u64)\nAngle satisfies Eq:\n    fn eq(other: Angle) = self.n % 360 == other.n % 360\n" +
        "fn first(a: Array of Angle) -> u64 = a.get(0).fold(0, (_s, x) -> x.n)\n" +
        "prop total: forall (a: Array of u64, b: Array of u64) -> a <= b || b <= a\n" +
        "prop asymmetric: forall (a: Array of (A is Ord), b: Array of A) -> a < b implies !(b < a)\n" +
        "prop same: forall (a: Array of u64, b: Array of u64) -> a <= b && b <= a implies a == b\n" +
        "prop wrong: forall (a: Array of u64, b: Array of u64) -> a <= b\n" +
        "prop told: forall (a: Array of Angle, b: Array of Angle) -> a == b implies first(a) == first(b)\n"
    val found = verdicts(code).view.mapValues(_._1)
    assertEquals(
      List("total", "asymmetric", "same", "wrong", "told").map(found),
      List(PropStatus.Proved, PropStatus.Proved, PropStatus.Proved, PropStatus.Open, PropStatus.Open)
    )

  test("three tiers: < asks StrictPartialOrd, <= PartialOrd, compare Ord; a lower tier written derives no higher"):
    val strict = "data S:\n    S(n: u8)\nS satisfies StrictPartialOrd:\n    fn lt(other: S) = self.n < other.n\n"
    assertEquals(errors(strict + "fn f(a: S, b: S) -> bool = a < b && b > a\n"), Nil)
    assertEquals(
      errors(strict + "fn f(a: S, b: S) -> bool = a <= b\n"),
      List((DiagCode.T010, "S does not satisfy PartialOrd")),
      "S's derived Eq does not lift its written lt to PartialOrd"
    )
    assertEquals(errors(strict + "fn f(a: S, b: S) -> Order = a.compare(b)\n").map(_._1), List(DiagCode.T010))
    val st = statuses(strict)
    assertEquals(st.keySet.filter(_.startsWith("S.")), laws.take(2).map("S." + _).toSet, "S discharges two laws")
    val bound = "fn g(a: N is StrictPartialOrd, b: N) -> bool = a <= b\n"
    assertEquals(errors(bound).map(_._1), List(DiagCode.T022))
    val all = "fn h(a: N is Ord, b: N) -> bool = a < b && a <= b\n" +
      "fn i(a: u8, b: String, c: String) -> bool = h(a, a) && b < c && b <= c && b.compare(c).fold(() -> true, () -> false, () -> false)\n"
    assertEquals(errors(all), Nil, "integers and String keep all three tiers")

  test("a written PartialOrd beside a bare `satisfies Ord` derives no compare: it must be written"):
    val code = "data Q:\n    Q(x: u8, y: u8)\nQ satisfies PartialOrd:\n    fn lt(other: Q) = self.y < other.y\n" +
      "    fn le(other: Q) = self.y <= other.y\nQ satisfies Ord\n"
    assertEquals(errors(code).map(_._2), List("Q does not satisfy Ord: missing compare"))

  test("item 9's theorems: at a bound of PartialOrd the prover derives the laws of <= and the order's substitution"):
    val theorems = List(
      "refl: forall (a: N) -> a <= a",
      "anti: forall (a: N, b: N) -> a <= b && b <= a implies a == b",
      "trans: forall (a: N, b: N, c: N) -> a <= b && b <= c implies a <= c",
      "subLt: forall (a: N, b: N, c: N) -> a == b implies (a < c) == (b < c)",
      "subLtRight: forall (a: N, b: N, c: N) -> a == b implies (c < a) == (c < b)",
      "subLe: forall (a: N, b: N, c: N) -> a == b implies (a <= c) == (b <= c)",
      "subLeRight: forall (a: N, b: N, c: N) -> a == b implies (c <= a) == (c <= b)"
    )
    val v = verdicts(ranked("PartialOrd", theorems.map("prop " + _)*))
    val allowed = Set("Eq.reflexive", "Eq.symmetric", "Eq.transitive") ++ laws.init
    theorems.map(_.takeWhile(_ != ':')).foreach { t =>
      val (status, premises) = v(s"Ranked.$t")
      assertEquals(status, PropStatus.Proved, t)
      assert(premises.nonEmpty && premises.forall(p => allowed(p.stripSuffix("[N]"))), (t, premises))
    }
    assertEquals(v("Ranked.subLt")._2, List("Eq.symmetric[N]", "PartialOrd.congruent[N]"))
    assertEquals(v("Ranked.subLtRight")._2, List("Eq.symmetric[N]", "PartialOrd.congruentRight[N]"))

  test("consistent: compare gives Less, Equal, Greater exactly where <, == and > hold; a premise at a bound of Ord"):
    val beside = (t: String, compare: String) =>
      s"data $t:\n    $t(n: u8)\n$t satisfies Ord:\n    fn lt(other: $t) = self.n < other.n\n" +
        s"    fn le(other: $t) = self.n <= other.n\n    fn compare(other: $t) = $compare\n"
    assertEquals(
      errors(beside("R", "Order.Less")).map(_._2),
      List("prop failed: R.Ord.consistent; counterexample: a = R(0), b = R(0)"),
      "the coordinator's probe: a correct lt and le beside compare = Order.Less"
    )
    val good = beside("G", "self.n.compare(other.n)")
    assertEquals(errors(good), Nil)
    assertEquals(statuses(good)("G.Ord.consistent"), PropStatus.Proved)
    val greaterAtEqual = "if self.n < other.n: Order.Less else: Order.Greater"
    assertEquals(
      errors(beside("Q", greaterAtEqual)).map(_._2),
      List("prop failed: Q.Ord.consistent; counterexample: a = Q(0), b = Q(0)"),
      "compare gives Greater where the values are equal"
    )
    val leOnly = "data L:\n    L(n: u8)\nL satisfies Ord:\n    fn le(other: L) = self.n <= other.n\n" +
      "    fn compare(other: L) = Order.Less\n"
    assert(statuses(leOnly).contains("L.Ord.consistent"), "le written beside compare: an obligation")
    assertEquals(errors(up), Nil)
    assert(statuses(up).contains("Up.Ord.total") && !statuses(up).contains("Up.Ord.consistent"), "compare alone")
    val restated = "cap MyOrd extends Ord:\n    fn lt(other: Self) -> bool = false\ndata M:\n    M(n: u8)\n" +
      "M satisfies MyOrd:\n    fn compare(other: M) = self.n.compare(other.n)\n"
    assertEquals(statuses(restated).get("M.Ord.consistent"), Some(PropStatus.Failed), "the restated lt `false` is read")
    val bound = ranked(
      "Ord",
      "prop less: forall (a: N, b: N) -> a.compare(b).fold(() -> true, () -> false, () -> false) implies a < b",
      "prop equal: forall (a: N, b: N) -> a.compare(b).fold(() -> false, () -> true, () -> false) implies a == b",
      "prop greater: forall (a: N, b: N) -> a.compare(b).fold(() -> false, () -> false, () -> true) implies b < a",
      "prop wrong: forall (a: N, b: N) -> a.compare(b).fold(() -> true, () -> false, () -> false)"
    )
    val v = verdicts(bound)
    assertEquals(v("Ranked.greater"), (PropStatus.Proved, List("Ord.consistent[N]")))
    assertEquals(v("Ranked.less"), (PropStatus.Proved, List("Ord.consistent[N]")))
    assertEquals(v("Ranked.equal"), (PropStatus.Proved, List("Ord.consistent[N]")))
    assertEquals(v("Ranked.wrong")._1, PropStatus.Open)
    val ints = "cap I:\n    fn i -> u8\n" +
      "    prop lt: forall (a: u8, b: u8) -> a.compare(b).fold(() -> a < b, () -> a == b, () -> a > b)\n" +
      "    prop no: forall (a: u8, b: u8) -> a.compare(b).fold(() -> a > b, () -> true, () -> true)\n"
    val iv = statuses(ints)
    assertEquals((iv("I.lt"), iv("I.no")), (PropStatus.Proved, PropStatus.Failed), "an integer's compare, by its order")
    val partial = ranked("PartialOrd", "prop t: forall (a: N, b: N) -> a < b || b < a || a == b")
    assertEquals(verdicts(partial)("Ranked.t")._1, PropStatus.Open, "no law below Ord forces totality")

  test("a derived le: lt written and no le, nonStrict by construction; both written, an obligation"):
    val ltOnly = "data P:\n    P(n: u8)\nP satisfies PartialOrd:\n    fn lt(other: P) = self.n < other.n\n" +
      "cap Q:\n    fn q -> P\n    prop refl: forall (a: P) -> a <= a\n    prop far: forall (a: P, b: P) -> a <= b\n"
    val v = statuses(ltOnly)
    assert(!v.contains("P.PartialOrd.nonStrict"), "le is a == b || a < b")
    assertEquals(v("Q.refl"), PropStatus.Proved, "from the derived le's definition")
    assertEquals(v("Q.far"), PropStatus.Failed)
    assertEquals(errors(ltOnly).map(_._2.takeWhile(_ != ';')), List("prop failed: Q.far"), "P's laws hold")
    val both = ltOnly.replace("self.n < other.n\n", "self.n < other.n\n    fn le(other: P) = self.n < other.n\n")
    assertEquals(
      errors(both).map(_._2.takeWhile(_ != ';')),
      List("prop failed: Q.refl", "prop failed: Q.far", "prop failed: P.PartialOrd.nonStrict"),
      "a written le that is lt: nonStrict is an obligation, refuted"
    )
    val lawful = ltOnly.replace("self.n < other.n\n", "self.n < other.n\n    fn le(other: P) = self.n <= other.n\n")
    assertEquals(statuses(lawful)("P.PartialOrd.nonStrict"), PropStatus.Proved)
    val apart = "data S:\n    S(n: u8)\nS satisfies StrictPartialOrd:\n    fn lt(other: S) = self.n < other.n\n" +
      "S satisfies PartialOrd\n"
    assertEquals(errors(apart), Nil)
    assert(!statuses(apart).contains("S.PartialOrd.nonStrict"), "lt in a block of its own, le derived from it")
    val beside = "data T:\n    T(n: u8)\nT satisfies Ord:\n    fn lt(other: T) = self.n < other.n\n" +
      "    fn compare(other: T) = self.n.compare(other.n)\n"
    val bv = statuses(beside)
    assert(!bv.contains("T.PartialOrd.nonStrict") && bv.get("T.Ord.consistent").contains(PropStatus.Proved), bv)
    val restated = "cap MyP extends PartialOrd:\n    fn le(other: Self) -> bool = true\ndata M:\n    M(n: u8)\n" +
      "M satisfies MyP:\n    fn lt(other: M) = self.n < other.n\n"
    assertEquals(statuses(restated).get("M.PartialOrd.nonStrict"), Some(PropStatus.Failed), "le runs MyP's `true`")

  test("`assume prop` of a law that holds by construction is W108: consistent beside compare alone, nonStrict"):
    def warned(code: String) = compileCode(code + "fn main() -> () = ()\n").diagnostics.map(d => (d.code, d.message))
    val compareOnly = "data C:\n    C(n: u8)\nC satisfies Ord:\n    fn compare(other: C) = self.n.compare(other.n)\n"
    assertEquals(
      warned(compareOnly + "    assume prop consistent\n"),
      List((DiagCode.W108, "prop C.Ord.consistent holds by construction; `assume` is unnecessary"))
    )
    val ltOnly = "data P:\n    P(n: u8)\nP satisfies PartialOrd:\n    fn lt(other: P) = self.n < other.n\n"
    assertEquals(
      warned(ltOnly + "    assume prop nonStrict\n"),
      List((DiagCode.W108, "prop P.PartialOrd.nonStrict holds by construction; `assume` is unnecessary"))
    )
    val both = ltOnly + "    fn le(other: P) = self.n <= other.n\n    assume prop nonStrict\n"
    val proved = warned(both)
    assertEquals(proved.map(_._1), List(DiagCode.W108), "a written le: the law is proved, the usual W108")
    assert(proved.head._2.endsWith("is proved; `assume` is unnecessary"), proved)

  test("a program's capability that restates le gives the prover no derived le: lt in a block of its own"):
    val code = "cap MyP extends PartialOrd:\n    fn le(other: Self) -> bool = true\ndata M:\n    M(n: u8)\n" +
      "M satisfies StrictPartialOrd:\n    fn lt(other: M) = self.n < other.n\nM satisfies MyP\n"
    assertEquals(statuses(code).get("M.PartialOrd.nonStrict"), Some(PropStatus.Failed), "le runs MyP's `true`")
    val written = code.replace("M satisfies MyP\n", "M satisfies MyP:\n    fn le(other: M) = self.n <= other.n\n")
    assertEquals(statuses(written).get("M.PartialOrd.nonStrict"), Some(PropStatus.Proved), "the written le wins")
    val two = "cap Bad extends PartialOrd:\n    fn le(other: Self) -> bool = true\ncap Good extends Bad:\n" +
      "    fn le(other: Self) -> bool = self < other || self == other\ndata M:\n    M(n: u8)\n" +
      "M satisfies StrictPartialOrd:\n    fn lt(other: M) = self.n < other.n\nM satisfies Good:\n" +
      "    assume prop le == Bad.le\n"
    assertEquals(statuses(two).get("M.PartialOrd.nonStrict"), Some(PropStatus.Open), "two defaults: which runs?")

  test("a written Ord.compare in a block of a program's capability: lt and le read from it, by identity, prove"):
    val compare = "    fn compare(other: T) -> Order = if self.n < other.n: Order.Less else: " +
      "if self.n == other.n: Order.Equal else: Order.Greater\n"
    def code(cap: String, block: String) =
      s"cap MyOrd extends Ord:\n    fn tag -> u8\n$cap" + "data T:\n    T(n: u8)\n" +
        s"T satisfies MyOrd:\n    fn tag = 0\n$block$compare"
    val through = statuses(code("", ""))
    for l <- laws do assertEquals(through.get(s"T.$l"), Some(PropStatus.Proved), l)
    assertEquals(through.get("T.Ord.consistent"), None, "lt and le are compare's: by construction")
    assertEquals(
      statuses(code("    fn le(other: Self) -> bool = true\n", "")).get("T.PartialOrd.nonStrict"),
      Some(PropStatus.Failed),
      "default"
    )
    assertEquals(
      statuses(code("", "    fn le(other: T) -> bool = true\n")).get("T.PartialOrd.nonStrict"),
      Some(PropStatus.Failed),
      "written in the block"
    )
    val right = statuses(code("    fn le(other: Self) -> bool = !(other < self)\n", ""))
    assertEquals(right.get("T.PartialOrd.nonStrict"), Some(PropStatus.Proved), "a right default le is read and proves")
    assertEquals(right.get("T.Ord.consistent"), Some(PropStatus.Proved), "owed beside a le of its own")
    val renamed = code("", "").replace("MyOrd extends Ord", "MyOrd extends {Ord compare -> cmp}")
      .replace("fn compare(other: T)", "fn cmp(other: T)")
    assertEquals(statuses(renamed).get("T.StrictPartialOrd.irreflexive"), Some(PropStatus.Proved), "cmp is compare")
    val less = "cap MyOrd extends Ord:\n    fn compare(other: Self) -> is Ordering = Order.Less\n" +
      "data T:\n    T(n: u8)\nT satisfies MyOrd\n"
    assertEquals(statuses(less).get("T.StrictPartialOrd.irreflexive"), Some(PropStatus.Failed), "a default compare")
    assertEquals(statuses(less).get("T.Ord.consistent"), None, "lt and le read from it")

  test("a default body reads its capability's parameters as the arguments the satisfaction gives them"):
    val eq = "cap K of (A is Eq) extends Eq:\n    fn k -> A\n    fn eq(other: Self) -> bool = self.k() == other.k()\n" +
      "data T:\n    T(n: u8)\nT satisfies K of u8:\n    fn k = self.n\n"
    val laws = List("T.Eq.reflexive", "T.Eq.symmetric", "T.Eq.transitive")
    assertEquals(
      laws.map(statuses(eq).get),
      laws.map(_ => Some(PropStatus.Proved)),
      "A is u8 here, not a sort of its own"
    )
    val lt = eq.replace("(A is Eq) extends Eq", "(A is StrictPartialOrd) extends StrictPartialOrd")
      .replace(
        "fn eq(other: Self) -> bool = self.k() == other.k()",
        "fn lt(other: Self) -> bool = self.k() < other.k()"
      )
    val order = List("T.StrictPartialOrd.irreflexive", "T.StrictPartialOrd.transitive")
    assertEquals(order.map(statuses(lt).get), order.map(_ => Some(PropStatus.Proved)))
    val through = eq.replace(
      "T satisfies K of u8:",
      "cap K2 of (B is Eq) extends K of B:\n    fn z -> u8\nT satisfies K2 of u8:\n    fn z = 0"
    )
    assertEquals(laws.map(statuses(through).get), laws.map(_ => Some(PropStatus.Proved)), "through extends")

  test("an order is declared by member identity: a capability's own compare is none; Ord's, through one, is"):
    val own = "cap MyEq extends Eq:\n    fn tag -> u8\n    fn compare(other: Self) -> u8\ndata A:\n    A(n: u8)\n" +
      "A satisfies MyEq:\n    fn tag = 0\n    fn compare(other: A) -> u8 = 1\n" +
      "fn lo(a: N is Ord, b: N) -> bool = a < b\nfn sub(a: N is Substitutive, b: N) -> bool = a == b\n" +
      "fn both() -> bool = lo(A.A(1), A.A(2)) && sub(A.A(1), A.A(1))\n"
    assertEquals(errors(own), Nil, "A keeps its derived order and its derived Substitutive")
    assert(!statuses(own).keySet.exists(_.startsWith("A.")), "A discharges no law")
    val ord = "cap MyOrd extends Ord:\n    fn tag -> u8\ndata A:\n    A(n: u8)\n" +
      "A satisfies MyOrd:\n    fn tag = 0\n    fn compare(other: A) -> Order = Order.Equal\n"
    assert(statuses(ord).contains("A.Ord.total"), "a written compare of Ord through a program's capability declares")

  test("a bound of StrictPartialOrd: its laws are premises, and no totality follows (a float's tier)"):
    val v = verdicts(
      ranked(
        "StrictPartialOrd",
        "prop asym: forall (a: N, b: N) -> a < b implies !(b < a)",
        "prop total: forall (a: N, b: N) -> !(a < b) implies b < a",
        "prop incomparable: forall (a: N, b: N, c: N) -> !(a < b) && !(b < a) && !(b < c) && !(c < b) implies !(a < c)"
      )
    )
    assertEquals(
      v("Ranked.asym"),
      (PropStatus.Proved, List("StrictPartialOrd.irreflexive[N]", "StrictPartialOrd.transitive[N]"))
    )
    assertEquals(v("Ranked.total")._1, PropStatus.Open, "NaN: neither a < b nor b < a")
    assertEquals(v("Ranked.incomparable")._1, PropStatus.Open, "incomparability is not transitive")

  test("one generic function at two types is two functions, and two bounds are two sorts"):
    val width = "cap Width:\n    fn width -> u8\nu8 satisfies Width:\n    fn width = 8\nu16 satisfies Width:\n" +
      "    fn width = 16\nfn w(x: is Width) -> u8 = x.width\n"
    val calls = width + "prop same: forall (a: u8, b: u16) -> (a == 5 && b == 5) implies w(a) == w(b)\n" +
      "prop one: forall (a: u8, b: u8) -> a == b implies w(a) == w(b)\n"
    assertEquals(statuses(calls)("same"), PropStatus.Open, "w is 8 at u8 and 16 at u16")
    assertEquals(statuses(calls)("one"), PropStatus.Proved)
    val bounds = "cap Tagged extends Eq:\n    fn tag -> u64\ncap C extends Substitutive:\n    fn c -> u8\n" +
      "    prop bad: forall (x: is Tagged, y: is Tagged) -> x == y implies x.tag == y.tag\n" +
      "    prop good: forall (x: Self, y: Self) -> x == y implies x.c == y.c\ncap O extends Ord:\n    fn o -> u8\n" +
      "    prop total: forall (x: is PartialOrd, y: is PartialOrd) -> x <= y || y <= x\n"
    val v = statuses(bounds)
    assertEquals(List("C.bad", "C.good", "O.total").map(v), List(PropStatus.Open, PropStatus.Proved, PropStatus.Open))

  test("an invariant is no premise at a constructor that stands under a condition"):
    val pos = "data Pos:\n    Pos(k: i32)\n    prop pos: self.k > 0\n"
    val guarded = pos +
      "prop bad: forall (d: Pos, x: i32) -> d.k > 0 && (if x > 0: Pos.Pos(x).k > 0 else: x > 5)\n" +
      "prop good: forall (d: Pos, x: i32) -> x > 0 implies Pos.Pos(x).k > 0\n"
    assertEquals(List("bad", "good").map(statuses(guarded)), List(PropStatus.Open, PropStatus.Proved))
