package fixed.prover

import fixed.compileCode
import fixed.util.DiagCode

/** Props through the static prover, right after the typer (`spec/properties.md` Rule P7.1). */
class PropsSuite extends munit.FunSuite:

  private def compile(
      props: List[String],
      steps: Long = Prover.defaultBudget,
      members: List[String] = Nil,
      extendsCaps: String = "",
      requireProved: Boolean = false
  ) =
    val head = if extendsCaps.isEmpty then "cap Checked:" else s"cap Checked extends $extendsCaps:"
    val code = ((head :: members.map("    " + _)) ++ props.map("    " + _))
      .mkString("", "\n", "\nfn main() -> () = ()\n")
    compileCode(code, steps, requireProved)

  /** The results by prop name, after checking that a second compile gives the same results, steps included. */
  private def results(props: String*): Map[String, Result] = checked(Nil, "", props.toList)

  private def resultsExtending(members: List[String], extendsCaps: String, props: String*): Map[String, Result] =
    checked(members, extendsCaps, props.toList)

  private def checked(members: List[String], extendsCaps: String, props: List[String]): Map[String, Result] =
    val unit = compile(props, members = members, extendsCaps = extendsCaps)
    assertEquals(compile(props, members = members, extendsCaps = extendsCaps).props, unit.props)
    unit.props.map(v => v.name.stripPrefix("Checked.") -> v.result).toMap

  private def isProved(r: Result) = r match
    case _: Result.Proved => true
    case _                => false

  test("DenseIndexed.validIndex is per satisfaction, including through extends, and can stay open"):
    val code =
      """|cap Positions extends DenseIndexed of (u64, u64)
         |data One:
         |    One(value: u64)
         |One satisfies Positions:
         |    fn size = 1
         |    fn get(key: u64) = if key == 0: Optional.some(self.value) else: Optional.none
         |""".stripMargin
    val unit = compileCode(code)
    assertEquals(unit.diagnostics, Nil)
    assertEquals(unit.props.map(p => p.name -> p.status), List("One.DenseIndexed.validIndex" -> PropStatus.Open))
    val trusted = compileCode(code + "    assume prop validIndex\n")
    assertEquals(trusted.props.map(_.status), List(PropStatus.Assumed))
    val sparse = code.replace("One satisfies Positions:", "One satisfies Sized of (u64, u64):")
      .replace("    fn get", "One satisfies Map of (u64, u64):\n    fn get").replace("key == 0", "key == 35")
    val valid = compileCode(sparse)
    assertEquals(valid.diagnostics, Nil)
    assertEquals(valid.props, Nil)
    val invalid =
      compileCode(sparse + "fn need(_x: is DenseIndexed of (u64, u64)) -> () = ()\nfn f() -> () = need(One.One(7))\n")
    assert(invalid.diagnostics.exists(_.code == DiagCode.T010))

  test("a prop in the fragment is proved, refuted with E102 and its counterexample, or left open by the budget"):
    val fits = "prop fits: forall (x: u8) suchThat x <= 150 -> x + 100 <= 255"
    val r = results(fits, "prop tooMuch: forall (x: u8) suchThat x <= 140 -> x + 100 < 240")
    assert(isProved(r("fits")), r)
    assertEquals(r("tooMuch"), Result.Refuted(Map("x" -> BigInt(140)), r("tooMuch").steps))
    val unit = compile(List(fits, "prop tooMuch: forall (x: u8) suchThat x <= 140 -> x + 100 < 240"))
    assertEquals(
      unit.diagnostics.map(d => (d.code, d.message)),
      List((DiagCode.E102, "prop failed: Checked.tooMuch; counterexample: x = 140"))
    )
    val within = "prop within: forall (x: u8) suchThat x <= 150 -> x <= 200"
    assertEquals(compile(List(within), steps = 0).props.map(_.result), List(Result.Open("budget exhausted", 0)))
    assertEquals(compile(List(fits), steps = 0).diagnostics.map(_.code), List(DiagCode.E103), "its range goal too")

  /** The code of `props` in a `cap`, beside `fn g(d: E) -> u8`, whose result the range goals know by its type only (a
    * saturating member's value has no term, `spec/effects.md` Rule E3.6.e.4).
    */
  private def withG(props: String*): String =
    "data E:\n    A\n    B\nfn g(d: E) -> u8 = match d:\n    E.A => 1\n    E.B => (1).saturatingAdd(1)\ncap C:\n" +
      props.map("    " + _ + "\n").mkString + "fn main() -> () = ()\n"

  /** Each diagnostic of `code` as the text it spans from the first occurrence of one of `at` that starts there (`?`
    * where none does), its code and its message.
    */
  private def spanned(code: String, at: String*): List[(String, DiagCode, String)] =
    compileCode(code).diagnostics.map(d => (at.find(code.indexOf(_) == d.span.start).getOrElse("?"), d.code, d.message))

  private val overflowOn = (op: String, t: String) =>
    s"`$op` on $t in a prop may perform Overflow: the prover does not show that it cannot"
  private val zeroOn = (op: String, t: String) =>
    s"`$op` on $t in a prop may perform DivideByZero: the prover does not show that it cannot"

  test("Rule P4.2 (owner's examples): an operation of a prop not proved free of Overflow or DivideByZero is E103"):
    val errors = List(
      "prop bad: forall (d: E) -> g(d) + g(d) <= 255" -> ("g(d) + g(d)", overflowOn("+", "u8")),
      "prop bad2: forall (d: E) -> g(d) % 0 == 0" -> ("g(d) % 0", zeroOn("%", "u8")),
      "prop risky: forall (d: E, n: u8) -> g(d) % n < 255" -> ("g(d) % n", zeroOn("%", "u8")),
      "prop grows: forall (x: u8) -> x + 1 > x" -> ("x + 1", overflowOn("+", "u8"))
    )
    errors.foreach { case (p, (at, message)) =>
      val code = withG(p, "prop fine: forall (x: u8) -> x <= 255")
      assertEquals(spanned(code, at), List((at, DiagCode.E103, message)), p)
      assertEquals(compileCode(code).props, Nil, "the unit stops at the typer: no prop reaches a verdict")
    }
    val hint = compileCode(withG(errors.head._1)).diagnostics.flatMap(_.suggestion)
    assertEquals(
      hint,
      List(
        "state the operands' bounds with `implies` (`x < 255 implies x + 1 > x`), or write the operation as " +
          "Numeric's `wrappingAdd` or `saturatingAdd`"
      )
    )
    val accepted = compileCode(
      withG(
        "prop good: forall (d: E) -> g(d) / 2 + g(d) / 2 <= 254",
        "prop ok: forall (d: E, n: u8) -> n > 0 implies g(d) % n < n",
        "prop grows: forall (x: u8) -> x < 255 implies x + 1 > x",
        "prop same: forall (d: E) -> g(d) > 0 implies g(d) - 1 < g(d)"
      )
    )
    assertEquals(accepted.diagnostics, Nil)
    assertEquals(
      accepted.props.map(v => v.name -> v.status),
      List("C.good", "C.ok", "C.grows", "C.same").map(_ -> PropStatus.Proved)
    )
    val twoTypes =
      "prop p: forall (w: i8, x: u8) ->\n        w == (5).wrappingNegate && w < 0 && x == (5).wrappingNegate implies x + 255 > x"
    assertEquals(
      spanned(withG(twoTypes), "x + 255").map(e => (e._1, e._2)),
      List("x + 255" -> DiagCode.E103),
      "one call at two types is two values: -5 at i8, 251 at u8"
    )
    assertEquals(
      fixed.Main.exitCode(compileCode(withG(errors.head._1)).diagnostics),
      10,
      "E103 is class 10, a malformed prop (Rule RP5.5)"
    )

  test("Rule P4.2: a call written twice is one term in a premise and an operation, its callee's result term too"):
    val code = (p: String) =>
      s"fn g(d: E) -> u8 = d.k\nfn h(d: E) -> u8 = if d.j < 0: d.k else: 99\ndata E:\n    E(k: u8, j: i8)\n    $p\nfn main() -> () = ()\n"
    val same = compileCode(code("prop c02: forall (d: E) -> g(d) < 10 implies g(d) + 240 > 0"))
    assertEquals(same.diagnostics, Nil)
    assertEquals(same.props.map(_.status), List(PropStatus.Proved))
    val other = code("prop c03: forall (d: E) -> g(d) < 10 implies h(d) + 240 > 0")
    assertEquals(
      spanned(other, "h(d) + 240").map(e => (e._1, e._2)),
      List("h(d) + 240" -> DiagCode.E103),
      "another function is another term"
    )
    val otherArg = code("prop c04: forall (d: E, e: E) -> g(d) < 10 implies g(e) + 240 > 0")
    assertEquals(spanned(otherArg, "g(e) + 240").map(e => (e._1, e._2)), List("g(e) + 240" -> DiagCode.E103))

  test("Rule P4.2: an operation's premises are the conditions under which it is evaluated"):
    val proved = List(
      "prop implied: forall (x: u8) -> x < 255 implies x + 1 > x",
      "prop such: forall (x: u8) suchThat x > 0 -> x - 1 < x",
      "prop andRight: forall (x: u8) -> x > 0 && x - 1 < x || x == 0",
      "prop orRight: forall (x: u8) -> x == 0 || x - 1 < x",
      "prop branch: forall (x: u8) -> if x < 10: x + 1 > 0 else: true",
      "prop arm: forall (x: u8) ->\n        match x:\n            0 => true\n            y => y - 1 < y",
      "prop guard: forall (x: u8) ->\n        match x:\n            y if y < 9 => y + 1 > y\n            _ => true"
    )
    val unit = compileCode(withG(proved*))
    assertEquals(unit.diagnostics, Nil)
    val names = List("implied", "such", "andRight", "orRight", "branch", "arm", "guard").map("C." + _)
    assertEquals(unit.props.map(v => v.name -> v.status), names.map(_ -> PropStatus.Proved))
    val unguarded = List(
      "prop suchOther: forall (x: u8) suchThat x > 0 -> x + 1 > x" -> "x + 1",
      "prop otherArm: forall (x: u8) ->\n        match x:\n            y if y < 9 => true\n            z => z + 1 > z" ->
        "z + 1",
      "prop andLeft: forall (x: u8) -> x - 1 < x && x > 0" -> "x - 1",
      "prop orWrong: forall (x: u8) -> x != 0 || x - 1 < x" -> "x - 1",
      "prop elseBranch: forall (x: u8) -> if x < 10: true else: x + 1 > 0" -> "x + 1"
    )
    unguarded.foreach((p, at) =>
      assertEquals(spanned(withG(p), at).map(e => (e._1, e._2)), List(at -> DiagCode.E103), p)
    )

  test("Rule P4.2: signed overflow: negation of the most negative value and its division by -1 are E103"):
    val errors = List(
      "prop neg: forall (x: i8) -> -x != 5" -> ("-x", overflowOn("-", "i8")),
      "prop sum: forall (x: i8) -> x + x >= x" -> ("x + x", overflowOn("+", "i8")),
      "prop quot: forall (x: i8, y: i8) -> y != 0 implies x / y <= 127" -> ("x / y", overflowOn("/", "i8")),
      "prop rem: forall (x: i8, y: i8) -> y != 0 implies x % y < 127" -> ("x % y", overflowOn("%", "i8")),
      "prop unsigned: forall (x: u8) -> -x <= 0" -> ("-x", overflowOn("-", "u8"))
    )
    errors.foreach { case (p, (at, message)) =>
      assertEquals(spanned(withG(p), at), List((at, DiagCode.E103, message)), p)
    }
    val accepted = compileCode(
      withG(
        "prop neg: forall (x: i8) -> x != -128 implies -x != 5 || x == -5",
        "prop quot: forall (x: i8, y: i8) -> y != 0 && (x != -128 || y != -1) implies x / y <= 127",
        "prop half: forall (x: i8) -> x / 2 <= 63"
      )
    )
    assertEquals(accepted.diagnostics, Nil)
    assertEquals(accepted.props.map(_.status), List.fill(3)(PropStatus.Proved))

  test("Rule P4.2: every operation of a prop body is checked: in a constructor, a scrutinee, a guard, an unused let"):
    val code = (p: String) => s"data R:\n    R(x: u8)\n    $p\nfn main() -> () = ()\n"
    val errors = List(
      "prop ctor: forall (a: u8) -> R.R(a + 1).x <= 255" -> "a + 1",
      "prop scrutinee: forall (a: u8) ->\n        match R.R(a + 1):\n            R.R(y) => y <= 255" -> "a + 1",
      "prop guard: forall (v: u8) ->\n        match v:\n            w if 10 / w > 0 => true\n            _ => true" ->
        "10 / w",
      "prop unused: forall (a: u8) ->\n        let y = a + 1\n        true" -> "a + 1"
    )
    errors.foreach((p, at) => assertEquals(spanned(code(p), at).map(e => (e._1, e._2)), List(at -> DiagCode.E103), p))

  test("Rule P4.2: arithmetic on a type parameter is E103; Numeric's wrapping and saturating members are calls"):
    val generic =
      "cap Sum of (N is Numeric + Eq):\n    prop comm: forall (a: N, b: N) -> a + b == b + a\nfn main() -> () = ()\n"
    val message = "`+` on N in a prop may perform Overflow: N has no range the prover knows"
    assertEquals(
      spanned(generic, "a + b", "b + a"),
      List(("a + b", DiagCode.E103, message), ("b + a", DiagCode.E103, message))
    )
    assertEquals(
      compileCode(generic).diagnostics.flatMap(_.suggestion).distinct,
      List("write the operation as Numeric's `wrappingAdd` or `saturatingAdd`")
    )
    val members = compileCode(
      "cap Sum of (N is Numeric + Eq):\n    prop wrap: forall (a: N, b: N) -> a.wrappingAdd(b) == b.wrappingAdd(a)\n" +
        "    prop sat: forall (a: N, b: N) -> a.saturatingMul(b) == a.saturatingMul(b)\nfn main() -> () = ()\n"
    )
    assertEquals(members.diagnostics, Nil)
    assertEquals(
      members.props.map(_.status),
      List(PropStatus.Open, PropStatus.Open),
      "calls the prover does not look into"
    )
    val literal = "cap Sum of (N is Numeric + Eq):\n    prop lit: forall (a: N) -> 1 + 1 == a\nfn main() -> () = ()\n"
    assertEquals(
      spanned(literal, "1 + 1"),
      List(("1 + 1", DiagCode.E103, "`+` on N in a prop may perform Overflow: N has no range the prover knows")),
      "an operation on literals whose type is solved to `N` later"
    )

  test("Rule P4.2: constant arithmetic that does not fit is T025, as in code; a prop's range goals are recorded"):
    val constant = spanned(withG("prop wide: forall (x: u8) -> x <= 255 + 255"), "255 + 255")
    assertEquals(constant.map(e => (e._1, e._2)), List("255 + 255" -> DiagCode.T025))
    val before = compileCode(withG()).goals.size
    assert(compileCode(withG("prop grows: forall (x: u8) -> x < 255 implies x + 1 > x")).goals.size > before)

  test(
    "Rule P6.2: `implies` is proved, refuted with a counterexample, and evaluates its right operand only when the left holds"
  ):
    val r = results(
      "prop weaker: forall (x: u8) -> x > 3 implies x > 2",
      "prop stronger: forall (x: u8) -> x > 2 implies x > 3",
      "prop guarded: forall (x: u8, d: u8) -> d != 0 implies x / d <= x",
      "prop shortAnd: forall (x: u8, d: u8) -> d != 0 && x / d <= x || d == 0",
      "prop shortOr: forall (x: u8, d: u8) -> d == 0 || x / d <= x",
      "prop chain: forall (a: bool, b: bool) -> a implies b implies a"
    )
    List("weaker", "guarded", "shortAnd", "shortOr", "chain").foreach(n => assert(isProved(r(n)), n -> r(n)))
    assertEquals(r("stronger"), Result.Refuted(Map("x" -> BigInt(3)), r("stronger").steps))
    val unguarded = compile(List("prop unguarded: forall (x: u8, d: u8) -> x <= 255 implies x / d <= x")).diagnostics
    assertEquals(unguarded.map(d => (d.code, d.message)), List((DiagCode.E103, zeroOn("/", "u8"))))

  test("Rule 5.11: an ascription in a prop body is in the fragment where its expression is"):
    val r = results(
      "prop fits: forall (x: u8) suchThat (x is u8) <= 150 -> (x + 100 is u8) <= 255",
      "prop either: forall (a: bool) -> (a is bool) || !a",
      "prop tooMuch: forall (x: u8) suchThat x <= 140 -> (x is u8) + 100 < 240"
    )
    List("fits", "either").foreach(n => assert(isProved(r(n)), n -> r(n)))
    assertEquals(r("tooMuch"), Result.Refuted(Map("x" -> BigInt(140)), r("tooMuch").steps))
    assert(isProved(results("prop flip: forall (a: bool) -> (a is bool) != (!a is bool)")("flip")))
    val calls =
      List("prop arg: forall (d: E) -> g(d is E) == g(d)", "prop callee: forall (d: E) -> (g is E -> u8)(d) <= 255")
    val unit = compileCode(withG(calls*))
    assertEquals(unit.diagnostics, Nil)
    unit.props.foreach(p => assert(isProved(p.result), p))

  test("bool binders, bool equality, constants, and u64 at its top"):
    val r = results(
      "prop excluded: forall (a: bool, b: bool) -> (a == b) == (b == a) && (a || !a)",
      "prop closed: 2 * 3 + 1 == 7 || true",
      "prop top: forall (x: u64) -> x <= 18446744073709551615",
      "prop bool: forall (a: bool) -> a"
    )
    List("excluded", "top").foreach(n => assert(isProved(r(n)), n -> r(n)))
    assertEquals(r("closed"), Result.Open("a comparison of literals alone", 0))
    assertEquals(r("bool"), Result.Refuted(Map("a" -> BigInt(0)), r("bool").steps))
    assertEquals(
      compile(List("prop bool: forall (a: bool) -> a")).diagnostics.map(_.message),
      List("prop failed: Checked.bool; counterexample: a = false")
    )

  test("a prop outside the fragment stays open, without a prover step"):
    val r = results(
      "prop ofSelf: forall (s: Self) -> true",
      "prop shadow: forall (x: u8) -> forall (x: u8) -> x >= 0"
    )
    assertEquals(
      r,
      Map(
        "ofSelf" -> Result.Open("binder s of a type outside the fragment", 0),
        "shadow" -> Result.Open("a variable declared twice", 0)
      )
    )
    val rejected = List(
      "prop unsignedNeg: forall (x: u8) -> -x <= 0" -> DiagCode.E103,
      "prop product: forall (x: u8, y: u8) -> x < 16 && y < 16 implies x * y >= 0" -> DiagCode.E103,
      "prop mixed: forall (x: u8, y: i8) -> x + y >= 0" -> DiagCode.T002,
      "prop wide: forall (x: u8) -> x <= 300" -> DiagCode.T023,
      "prop free: forall (x: u8) -> x <= limit" -> DiagCode.T001
    )
    rejected.foreach { (p, code) =>
      val unit = compile(List(p))
      assertEquals(unit.diagnostics.map(_.code), List(code), p)
      assertEquals(unit.props, Nil, p)
    }

  test("a binder hides a `let` of its name, so the prover does not read the `let`'s value for it"):
    val r = results("prop hidden: forall (y: u8) ->\n        let x = y - y\n        forall (x: u8) -> x == 0")
    r("hidden") match
      case Result.Refuted(values, _, _) => assert(values("x") != 0, values)
      case other                        => fail(s"expected a counterexample, got $other")

  test("Rule 6.2: two members of one name that the arguments tell apart are two functions to the prover"):
    val code = "cap A:\n    fn k(v: u8) -> u8\ncap B:\n    fn k(v: u16) -> u8\ncap Checked extends A + B:\n" +
      "    prop one: forall (x: Self, a: u8) -> x.k(a) == x.k(a)\n" +
      "    prop two: forall (x: Self, a: u8, b: u16) suchThat a == 1 && b == 1 -> x.k(a) == x.k(b)\n" +
      "fn main() -> () = ()\n"
    val r = compileCode(code).props.map(v => v.name -> v.result).toMap
    assert(isProved(r("Checked.one")), r)

    /** At the base the prover proved it, reading both calls as one function `Self.k`; an opaque receiver leaves it open. */
    r("Checked.two") match
      case _: Result.Open => ()
      case other          => fail(s"two members of one name were one function: $other")

  test("Rule 6.2.e: a qualified call in a prop is the member call it names"):
    val code =
      "cap TaskQueue:\n    fn push(v: u8) -> Self\n    fn front -> u8\ncap Stack:\n    fn push(v: u8) -> Self\n" +
        "    fn top -> u8\n    assume prop law: forall (x: Self, v: u8) -> x.push(v).top == v\n" +
        "cap Checked extends Stack + TaskQueue:\n" +
        "    prop viaStack: forall (x: Self, v: u8) -> Stack.top(Stack.push(x, v)) == v\n" +
        "    prop viaQueue: forall (x: Self, v: u8) -> Stack.top(TaskQueue.push(x, v)) == v\n" +
        "fn main() -> () = ()\n"
    val unit = compileCode(code)
    val r = unit.props.map(v => v.name -> v.result).toMap
    assert(isProved(r("Checked.viaStack")), r)
    assertEquals(unit.props.find(_.name == "Checked.viaStack").map(_.premises), Some(List("Stack.law")))
    r("Checked.viaQueue") match
      case _: Result.Open => ()
      case other          => fail(s"TaskQueue.push was read as Stack.push: $other")

  test("Rule 6.2.f: a prop follows the member through an alias, not its local name"):
    val code = "cap Sized:\n    fn size -> u8\n    assume prop small: forall (x: Self) -> x.size <= 10\n" +
      "cap C extends {Sized size -> count}:\n    prop viaAlias: forall (x: Self) -> x.count <= 20\n" +
      "fn main() -> () = ()\n"
    val unit = compileCode(code)
    assert(unit.props.find(_.name == "C.viaAlias").exists(v => isProved(v.result)), unit.props)
    assertEquals(unit.props.find(_.name == "C.viaAlias").map(_.premises), Some(List("Sized.small")))
    val excluded = compileCode(code.replace("{Sized size -> count}", "{Sized -size}").replace("x.count", "x.size"))
    assertEquals(
      excluded.diagnostics.filter(_.isError).map(d => (d.code, d.message)),
      List((DiagCode.T001, "not found: member size of is C"))
    )

  test("Rule P10.2: two parents' props of one name are two props, both premises"):
    val code = "cap Sized:\n    fn size -> u8\n" +
      "cap Pa extends Sized:\n    assume prop p: forall (x: Self) -> x.size <= 10\n" +
      "cap Pb extends Sized:\n    assume prop p: forall (x: Self) -> x.size >= 5\n" +
      "cap C extends Pa + Pb:\n    prop both: forall (x: Self) -> x.size <= 10 && x.size >= 5\n" +
      "fn main() -> () = ()\n"
    val unit = compileCode(code)
    assertEquals(unit.diagnostics.map(_.code), List(DiagCode.W060), "no E104: props never conflict; `Sized` hides")
    assert(unit.props.find(_.name == "C.both").exists(v => isProved(v.result)), unit.props)
    assertEquals(unit.props.find(_.name == "C.both").map(_.premises.sorted), Some(List("Pa.p", "Pb.p")))

    assertEquals(unit.props.map(_.name).filter(_.endsWith(".p")).sorted, List("Pa.p", "Pb.p"))

  test("Rule P10.2: props of one type's satisfactions of one capability at two instantiations are named apart"):
    val code = "cap Holder of A:\n    fn put(a: A) -> u8\ndata Both:\n    Both(n: u8)\n" +
      "Both satisfies Holder of u8:\n    fn put(a: u8) = 1\n    prop p: forall (x: u8) -> x <= 255\n" +
      "Both satisfies Holder of u16:\n    fn put(a: u16) = 2\n    prop p: forall (x: u16) -> x <= 65535\n" +
      "fn main() -> () = ()\n"
    val unit = compileCode(code)
    assertEquals(unit.diagnostics, Nil)
    assertEquals(unit.props.map(_.name).sorted, List("Both.Holder[u16].p", "Both.Holder[u8].p"))

  test("Rule 6.2.d: one member at two instantiations is two functions to the prover"):
    val code = "cap Holder of A:\n    fn put(a: A) -> u8\ncap Checked extends Holder of u8 + Holder of u16:\n" +
      "    prop two: forall (x: Self, a: u8, b: u16) suchThat a == 1 && b == 1 -> x.put(a) == x.put(b)\n" +
      "fn main() -> () = ()\n"
    compileCode(code).props.map(v => v.name -> v.result).toMap.apply("Checked.two") match
      case _: Result.Open => ()
      case other          => fail(s"one member at two instantiations was one function: $other")

  test("props of data types, satisfactions and refinement bodies are found and named by their owner"):
    val code =
      """data Box:
        |    Box(v: u8)
        |    prop small: forall (x: i8) suchThat x < 60 && x > -60 -> x * 2 <= 120
        |cap Sized:
        |    fn size -> u64
        |Box satisfies Sized:
        |    fn size = 1
        |    prop sized: forall (x: u16) -> x >= 0
        |fn bounded() -> cap of i64 =
        |    prop low: forall (y: i32) -> y <= 2147483647
        |fn main() -> () = ()
        |""".stripMargin
    val unit = compileCode(code)
    assertEquals(unit.props.map(_.name), List("Box.small", "Box.Sized.sized", "bounded.low"))
    assert(unit.props.map(_.result).forall(isProved), unit.props)

  test("--prover-steps=N is taken from any position; a malformed one stays for the usage error"):
    assertEquals(
      fixed.Main.proverSteps(List("compile", "--prover-steps=500", "f.fixed")),
      (Some(500L), List("compile", "f.fixed"))
    )
    assertEquals(fixed.Main.proverSteps(List("--prover-steps=7", "f.fixed")), (Some(7L), List("f.fixed")))
    assertEquals(fixed.Main.proverSteps(List("f.fixed", "--prover-steps=7")), (Some(7L), List("f.fixed")))
    assertEquals(fixed.Main.proverSteps(List("f.fixed")), (None, List("f.fixed")))
    assertEquals(fixed.Main.proverSteps(List("--prover-steps=-1")), (None, List("--prover-steps=-1")))
    assertEquals(fixed.Main.proverSteps(List("--prover-steps=x")), (None, List("--prover-steps=x")))

  test("E102 stops the compile before quantity inference; the count names proved, open and failed props"):
    val failed = compile(List("prop bounded: forall (x: u8) -> x < 255", "prop ofSelf: forall (s: Self) -> true"))
    assert(failed.hasErrors && failed.quantities.isEmpty)
    assertEquals(fixed.Main.props(failed), "props: 0 proved, 0 assumed, 1 open, 1 failed")
    assertEquals(fixed.Main.exitCode(failed.diagnostics), 11, "a failed prop is class 11 (Rule RP5.5)")
    val typeError = compileCode("fn f() -> u64 = true\n")
    assertEquals(fixed.Main.exitCode(failed.diagnostics ++ typeError.diagnostics), 6, "a type error ranks first")
    val passed = compile(List("prop fits: forall (x: u8) -> x <= 255", "prop k: forall (x: i8) -> x * (2 - 1) == x"))
    assert(!passed.hasErrors && passed.quantities.isDefined)
    assertEquals(fixed.Main.props(passed), "props: 2 proved, 0 assumed, 0 open, 0 failed")

  test(
    "Rule P7.1, step 4: `assume prop` is assumed when open, E102 when refuted, W108 when proved; E106 under --require-proved"
  ):
    val props = List(
      "assume prop openAssume: forall (s: Self) -> true",
      "assume prop provedAssume: forall (x: u8) -> x <= 255",
      "assume prop refutedAssume: forall (x: u8) -> x < 10",
      "prop plain: forall (s: Self) -> true"
    )
    val unit = compile(props)
    assertEquals(
      unit.props.map(v => v.name.stripPrefix("Checked.") -> v.status),
      List(
        "openAssume" -> PropStatus.Assumed,
        "provedAssume" -> PropStatus.Proved,
        "refutedAssume" -> PropStatus.Failed,
        "plain" -> PropStatus.Open
      )
    )
    assertEquals(
      unit.diagnostics.map(d => (d.code, d.message)),
      List(
        (DiagCode.W108, "prop Checked.provedAssume is proved; `assume` is unnecessary"),
        (DiagCode.E102, "prop failed: Checked.refutedAssume; counterexample: x = 255")
      )
    )
    assert(unit.quantities.isEmpty, "a counterexample to an assumption stops the compile")
    assertEquals(fixed.Main.exitCode(unit.diagnostics), 11, "Rule RP5.5: class 11, as for a plain prop")
    assertEquals(fixed.Main.props(unit), "props: 1 proved, 1 assumed, 1 open, 1 failed")
    val strict = compile(props, requireProved = true)
    assertEquals(
      strict.diagnostics.filter(_.code == DiagCode.E106).map(_.message),
      List(
        "prop Checked.openAssume is not proved (status: assumed)",
        "prop Checked.plain is not proved (status: open)"
      ),
      "a refuted assumption is E102, never E106"
    )
    assert(strict.diagnostics.exists(_.code == DiagCode.W108), "W108 stays beside E106")
    assertEquals(fixed.Main.exitCode(strict.diagnostics), 11, "Rule RP5.5: class 11 ranks before class 20")

  test("Rule P7.1, step 4: a refuted `assume prop` is failed and weakens what rests on it as any failed prop"):
    val st = Premises.weaken(
      List(
        ("A.false1", true, Result.Refuted(Map("x" -> 255), 1), Nil),
        ("A.fromFalse", false, Result.Proved(1), List("A.false1")),
        ("A.assumedFromFalse", true, Result.Proved(1), List("A.false1"))
      )
    )
    assertEquals(st("A.false1"), PropStatus.Failed)
    assertEquals(st("A.fromFalse"), PropStatus.Open, "a proof resting on a refuted assumption proves nothing")
    assertEquals(st("A.assumedFromFalse"), PropStatus.Assumed, "an `assume prop` stays assumed by its own `assume`")

  test("Rule P4.2: division and modulo in props truncate toward zero; a divisor not proved non-zero is E103"):
    val r = results(
      "prop half: forall (x: u8) -> x / 2 <= x",
      "prop trunc: forall (x: i8) -> x == -7 implies x / 2 == -3",
      "prop remainder: forall (x: u8, d: u8) -> d >= 1 implies x % d < d",
      "prop minDiv: forall (x: i8) -> x < 0 && x > -128 implies x / -1 > 0"
    )
    List("half", "trunc", "remainder", "minDiv").foreach(n => assert(isProved(r(n)), n -> r(n)))
    val errors = List(
      "prop divZero: forall (x: u8, d: u8) -> x / d <= x" -> zeroOn("/", "u8"),
      "prop minDiv: forall (x: i8) -> x < 0 implies x / -1 > 0" -> overflowOn("/", "i8")
    )
    errors.foreach((p, message) => assertEquals(compile(List(p)).diagnostics.map(_.message), List(message), p))

  test("if and let in props: a branch is evaluated only when taken, a let where it stands (Rules P6.2, P6.2.a)"):
    val r = results(
      "prop abs: forall (x: i8) -> x > -128 implies (if x >= 0: x else: -x) >= 0",
      "prop branch: forall (x: u8, d: u8) -> (if d == 0: 0 else: x / d) <= x",
      "prop letHalf: forall (x: u8) ->\n        let y = x / 2\n        y <= x"
    )
    List("abs", "branch", "letHalf").foreach(n => assert(isProved(r(n)), n -> r(n)))
    val letDiv = "prop letDiv: forall (x: u8, d: u8) ->\n        let q = x / d\n        d != 0 implies q <= x"
    assertEquals(
      compile(List(letDiv)).diagnostics.map(_.message),
      List(zeroOn("/", "u8")),
      "a `let` runs where it stands"
    )

  test("uninterpreted calls: congruence is proved, a non-congruence stays open, Self's comparisons are its own"):
    val members = List("fn hash(x: u8) -> u8", "fn f(x: Self) -> Self")
    val r = resultsExtending(
      members,
      "Eq",
      "prop cong: forall (a: u8, b: u8) -> a == b implies hash(a) == hash(b)",
      "prop nonCong: forall (a: u8, b: u8) -> a != b implies hash(a) == hash(b)",
      "prop selfCong: forall (a: Self, b: Self) -> a == b implies f(a) == f(b)",
      "prop selfSame: forall (a: Self, b: Self) -> a == b implies a == b"
    )
    assert(isProved(r("cong")), r("cong"))
    assertEquals(r("nonCong"), Result.Open("countermodel has uninterpreted symbols", r("nonCong").steps))
    assertEquals(
      r("selfCong"),
      Result.Open("countermodel has uninterpreted symbols", r("selfCong").steps),
      "Self's == is its own, not the prover's equality"
    )
    assert(isProved(r("selfSame")), r("selfSame"))

  test("compile-time finite enumeration decides small finite domains (Rule P7.3)"):
    val r = results(
      "prop square: forall (x: u8) -> x < 16 implies x * x <= 255",
      "prop squareBad: forall (x: u8) -> x < 16 implies x * x != 49"
    )
    assertEquals(r("square"), Result.Proved(256))
    assertEquals(r("squareBad"), Result.Refuted(Map("x" -> BigInt(7)), 8))
    val overflow = spanned(withG("prop square: forall (x: u8) -> x <= 16 implies x * x <= 255"), "x * x")
    assertEquals(overflow, List(("x * x", DiagCode.E103, overflowOn("*", "u8"))), "its range goal fails at x = 16")

  /** A whole program compiled twice: its props by qualified name, after checking that both compiles agree. */
  private def verdictsOf(code: String): Map[String, PropVerdict] =
    val unit = compileCode(code + "\nfn main() -> () = ()\n")
    assertEquals(compileCode(code + "\nfn main() -> () = ()\n").props, unit.props)
    unit.props.map(v => v.name -> v).toMap

  private def statusOf(vs: Map[String, PropVerdict])(name: String) = vs(name).status

  test("§4.5: a match over data values, guards, binderless or-patterns, nested and recursive patterns"):
    val code =
      """data D:
        |    A(x: u8)
        |    B(y: u8)
        |cap DP:
        |    prop exhaustive: forall (d: D) ->
        |        match d:
        |            D.A(_) => true
        |            D.B(_) => true
        |    prop falseMatch: forall (d: D) ->
        |        match d:
        |            D.A(_) => true
        |            D.B(_) => false
        |    prop guarded: forall (d: D) ->
        |        match d:
        |            D.A(v) if v > 3 => v > 3
        |            D.A(v) => v <= 3
        |            D.B(_) => true
        |    prop guardedWrong: forall (d: D) ->
        |        match d:
        |            D.A(v) if v > 3 => v > 4
        |            D.A(_) => true
        |            D.B(_) => true
        |    prop orPat: forall (d: D) ->
        |        match d:
        |            D.A(_) | D.B(_) => true
        |    prop orBinder: forall (d: D) ->
        |        match d:
        |            D.A(v) | D.B(v) => v <= 255
        |    prop numMatch: forall (d: D) ->
        |        let n = match d:
        |            D.A(v) => v
        |            D.B(w) => w
        |        n <= 255
        |    prop numWrong: forall (d: D) ->
        |        let n = match d:
        |            D.A(v) => v
        |            D.B(w) => w
        |        n < 255
        |    prop dataEq: forall (d: D) -> d == d
        |    prop dataEqTaut: forall (d: D, e: D) -> d == e implies d == e
        |data L:
        |    Nil
        |    Cons(h: u8, t: L)
        |cap LP:
        |    prop nested: forall (l: L) ->
        |        match l:
        |            L.Cons(a, L.Cons(b, _)) => a / 2 + b / 2 <= 254
        |            L.Cons(a, L.Nil) => a <= 255
        |            L.Nil => true
        |    prop nestedWrong: forall (l: L) ->
        |        match l:
        |            L.Cons(a, L.Cons(b, _)) => a / 2 + b / 2 < 254
        |            _ => true
        |    prop recWrong: forall (l: L) ->
        |        match l:
        |            L.Cons(h, _) => h > 0
        |            L.Nil => true
        |    prop called: forall (l: L) ->
        |        match tailOf(l):
        |            L.Nil => true
        |            L.Cons(_, _) => true
        |fn tailOf(l: L) -> L = l
        |""".stripMargin
    val vs = verdictsOf(code)
    val st = statusOf(vs)
    List("DP.exhaustive", "DP.guarded", "DP.orPat", "DP.numMatch", "LP.nested").foreach(n =>
      assertEquals(st(n), PropStatus.Proved, n -> vs(n))
    )
    List("DP.falseMatch", "DP.guardedWrong", "DP.numWrong", "LP.nestedWrong", "LP.recWrong").foreach(n =>
      assertEquals(vs(n).status, PropStatus.Failed, n -> vs(n))
    )
    assertEquals(vs("DP.falseMatch").counterexample, Some("d = B(0)"), "a counterexample of a data value")
    assertEquals(vs("DP.orBinder").result, Result.Open("an or-pattern that binds a name is outside the fragment", 0))
    assertEquals(
      (st("DP.dataEq"), vs("DP.dataEq").premises.toSet),
      (PropStatus.Proved, Set("Substitutive[D]")),
      "a data type's `==` is an uninterpreted predicate; D's derived one is identity (stdlib.md §4.7.a)"
    )
    assertEquals(st("DP.dataEqTaut"), PropStatus.Proved, "a comparison of data values is in the fragment")
    assertEquals(st("LP.called"), PropStatus.Proved, "a call of a function is what its body gives")

  test("Rule P4.2: arithmetic over call results with no typed binder is in the fragment"):
    val code =
      """data E:
        |    E(k: u8)
        |cap EP:
        |    fn g -> u8
        |    fn p -> bool
        |    fn size -> u64
        |    prop plusZero: forall (d: Self) -> d.g + 0 == d.g
        |    prop plusOne: forall (d: Self) -> d.g < 255 implies d.g + 1 == d.g
        |    prop mulDiv: forall (d: Self) -> d.g < 128 implies d.g * 2 / 2 == d.g
        |    prop minusSelf: forall (d: Self) -> d.g - d.g == 0
        |    prop noWrap: forall (d: Self) -> d.g < 255 implies d.g + 1 > d.g
        |    prop field: forall (d: E) -> d.k + 0 == d.k
        |    prop ctorField: forall (x: u8) -> E.E(x).k + 0 == x
        |    prop fieldRange: forall (d: E, z: u8) -> d.k < 100 && z < 100 implies d.k + z >= z
        |    prop boolCall: forall (d: Self) -> d.p == d.p
        |    assume prop bigSize: forall (d: Self) -> d.size > 100
        |    prop usesBig: forall (d: Self) -> d.size > 50
        |    prop usesBigArith: forall (d: Self) -> d.size / 2 >= 50
        |""".stripMargin
    val vs = verdictsOf(code)
    val st = statusOf(vs)
    val proved =
      List(
        "EP.plusZero",
        "EP.mulDiv",
        "EP.minusSelf",
        "EP.noWrap",
        "EP.field",
        "EP.ctorField",
        "EP.fieldRange",
        "EP.boolCall"
      )
    assertEquals(proved.map(st), proved.map(_ => PropStatus.Proved), vs)
    assert(st("EP.plusOne") != PropStatus.Proved, vs("EP.plusOne"))
    assertEquals((st("EP.usesBig"), vs("EP.usesBig").premises.contains("EP.bigSize")), (PropStatus.Assumed, true))
    assertEquals(
      (st("EP.usesBigArith"), vs("EP.usesBigArith").premises.contains("EP.bigSize")),
      (PropStatus.Assumed, true)
    )
    assertEquals(vs("EP.bigSize").premises, Nil, "never from `usesBigArith`, which rests on it")
    val pair = verdictsOf(
      """cap EP:
        |    fn size -> u64
        |    assume prop sa: forall (d: Self) -> d.size > 200
        |    assume prop sb: forall (d: Self) -> d.size > 199 + 1
        |""".stripMargin
    )
    assertEquals((pair("EP.sa").premises, pair("EP.sb").premises), (List("EP.sb"), Nil), "never from each other")

  test("Rule P4.2: a call's result has the range of the integer type its callee declares, wherever the call stands"):
    val code =
      """cap Sized:
        |    fn small -> u8
        |    prop member: forall (s: Self) -> s.small <= 255
        |    prop memberWrong: forall (s: Self) -> s.small < 255
        |data E:
        |    E(k: u8)
        |cap EP:
        |    fn g -> u8
        |    fn h -> i8
        |    fn k -> u16
        |    fn m -> u16
        |    prop top: forall (d: Self) -> d.g <= 255
        |    prop below: forall (d: Self) -> d.g < 255
        |    prop nonNegative: forall (d: Self) -> d.g >= 0
        |    prop signed: forall (d: Self) -> d.h >= 0
        |    prop signedRange: forall (d: Self) -> d.h >= -128 && d.h <= 127
        |    prop sum: forall (d: Self) -> d.g / 2 + d.g / 2 <= 254
        |    prop sumWrong: forall (d: Self) -> d.g / 2 + d.g / 2 <= 253
        |    prop inLet: forall (d: Self) ->
        |        let y = d.g
        |        y <= 255
        |    prop inArgument: forall (d: Self) -> E.E(d.g).k <= 255
        |    assume prop link: forall (d: Self) -> d.k > d.m
        |    prop viaLink: forall (d: Self) -> d.k > 0
        |""".stripMargin
    val vs = verdictsOf(code)
    val st = statusOf(vs)
    val proved =
      List("Sized.member", "EP.top", "EP.nonNegative", "EP.signedRange", "EP.sum", "EP.inLet", "EP.inArgument")
    assertEquals(proved.map(st), proved.map(_ => PropStatus.Proved), proved.map(vs))
    val unproved = List("Sized.memberWrong", "EP.below", "EP.signed", "EP.sumWrong")
    assert(unproved.forall(n => st(n) != PropStatus.Proved), unproved.map(vs))
    assertEquals(
      (st("EP.viaLink"), vs("EP.viaLink").premises),
      (PropStatus.Assumed, List("EP.link")),
      "the range of `m(d)`, named only in the premise's instance"
    )
    val declared = verdictsOf(
      """data L:
        |    N
        |    C(t: L)
        |fn last(l: L) -> u8 = match l:
        |    L.N => 0
        |    L.C(t) => last(t)
        |cap LP:
        |    prop top: forall (l: L) -> last(l) <= 255
        |    prop below: forall (l: L) -> last(l) < 255
        |""".stripMargin
    )
    assertEquals(
      (declared("LP.top").status, declared("LP.below").status),
      (PropStatus.Proved, PropStatus.Open),
      "a function's range needs no induction, a tighter bound does"
    )
    val hidden =
      """fn f(d: E) -> u8 = 0
        |fn get(i: u8) -> u8 = 0
        |data E:
        |    E(k: u8)
        |fn r(f: (E) -> i64) -> cap of u8 =
        |    prop param: forall (d: E) -> f(d) <= 255
        |cap S:
        |    fn get(i: u8) -> i64
        |    prop member: forall (i: u8) -> get(i) <= 255
        |E satisfies S:
        |    fn get(i: u8) = 1000
        |    prop satisfaction: forall (i: u8) -> get(i) <= 255
        |""".stripMargin
    val hv = verdictsOf(hidden)
    val names = List("r.param", "S.member", "E.S.satisfaction")
    assert(names.forall(n => hv(n).status != PropStatus.Proved), names.map(hv))

  test("§4.5: a match that misses a case is E091 at the typer, and no prop reaches the prover"):
    val unit =
      compileCode("data D:\n    A\n    B\n    prop p: forall (d: D) ->\n        match d:\n            D.A => true\n")
    assertEquals(unit.diagnostics.map(_.code), List(DiagCode.E091))
    assertEquals(unit.props, Nil)

  test("Rules P7.2, P7.7: a proof from an assumed false premise is assumed; props never rest on each other"):
    val code =
      """cap EP:
        |    fn g -> u8
        |    fn size -> u64
        |    assume prop bigSize: forall (d: Self) -> d.size > 100
        |    prop usesBig: forall (d: Self) -> d.size > 50
        |    prop c1: forall (d: Self) -> d.g == 7
        |    prop c2: forall (d: Self) -> d.g == 7
        |    prop rng: forall (d: Self, x: u8) -> x <= 255 || d.g == 1
        |    prop fromRng: forall (d: Self) -> d.g == 1
        |    prop selfProof: forall (d: Self) -> d.g == d.g
        |""".stripMargin
    val vs = verdictsOf(code)
    val st = statusOf(vs)
    assertEquals(st("EP.usesBig"), PropStatus.Assumed)
    assertEquals(vs("EP.bigSize").premises, Nil, "a prop is never its own premise")
    assert(vs("EP.usesBig").premises.contains("EP.bigSize"), vs("EP.usesBig"))
    assertEquals((st("EP.c1"), st("EP.c2"), st("EP.fromRng")), (PropStatus.Open, PropStatus.Open, PropStatus.Open))
    assertEquals((st("EP.selfProof"), vs("EP.selfProof").premises), (PropStatus.Proved, Nil))
    assertEquals((st("EP.rng"), vs("EP.rng").premises), (PropStatus.Proved, Nil))

  test(
    "Rules P7.2, P3.2: an inherited capability's prop and a data invariant are premises; their status bounds the proof"
  ):
    def code(assume: String) =
      s"""cap Sized:
         |    fn size -> u64
         |    ${assume}prop sizePos: forall (s: Self) -> s.size > 0
         |cap NonEmpty extends Sized:
         |    prop nonEmpty: forall (s: Self) -> s.size >= 1
         |data Bounded:
         |    Bounded(value: u64)
         |    ${assume}prop inRange: forall (b: Self) -> b.value <= 24
         |cap Small:
         |    fn value -> u64
         |Bounded satisfies Small:
         |    fn value = self.value
         |    prop small: forall (b: Self) -> b.value <= 30
         |""".stripMargin
    val assumed = verdictsOf(code("assume "))
    assertEquals(statusOf(assumed)("NonEmpty.nonEmpty"), PropStatus.Assumed)
    assertEquals(assumed("NonEmpty.nonEmpty").premises, List("Sized.sizePos"))
    assertEquals(statusOf(assumed)("Bounded.Small.small"), PropStatus.Assumed)
    assertEquals(assumed("Bounded.Small.small").premises, List("Bounded.inRange"))
    val open = verdictsOf(code(""))
    assertEquals(statusOf(open)("NonEmpty.nonEmpty"), PropStatus.Open, "an open premise is never offered")
    assertEquals(open("NonEmpty.nonEmpty").premises, Nil)
    assertEquals(statusOf(open)("Bounded.inRange"), PropStatus.Proved, "an invariant is proved at its sites")
    assertEquals(statusOf(open)("Bounded.Small.small"), PropStatus.Proved)
    assertEquals(open("Bounded.Small.small").premises, List("Bounded.inRange"))
    val byBinder = verdictsOf(code("assume ") + "cap K:\n    prop p: forall (b: Bounded) -> b.value <= 30\n")
    assertEquals((byBinder("K.p").status, byBinder("K.p").premises), (PropStatus.Assumed, List("Bounded.inRange")))

  test("soundness: two data sorts, a prop over another data type, a bool premise binder, an out-of-range constructor"):
    val code =
      """fn hash(d: D) -> i64 = 0
        |fn h(b: bool) -> i64 = if b: 1 else: 0
        |data D:
        |    V
        |    W
        |cap DP:
        |    prop cover: forall (x: D) ->
        |        match x:
        |            D.V => true
        |            D.W => true
        |    prop lemma: forall (p: bool, q: bool) -> (p == q) implies h(p) == h(q)
        |    prop boolBad: forall (a: bool, p: bool, q: bool) -> (p == q) implies h(a) == h(p)
        |data Box of A:
        |    Box(a: A)
        |data E:
        |    V
        |    W
        |    X
        |cap EP:
        |    prop xFalse: forall (e: E, d: D) ->
        |        match e:
        |            E.V => true
        |            E.W => true
        |            E.X => false
        |    prop dTrue: forall (e: E, d: D) ->
        |        match d:
        |            D.V => true
        |            D.W => true
        |    prop boxBad: forall (b: Box of D) ->
        |        match E.X:
        |            E.V => true
        |            E.W => true
        |            E.X => false
        |data R:
        |    R(x: u8)
        |cap RP:
        |    prop ctorGood: forall (a: u8) ->
        |        match R.R(a):
        |            R.R(y) => y <= 255
        |""".stripMargin
    val vs = verdictsOf(code)
    List("EP.xFalse", "EP.boxBad", "DP.boolBad").foreach(n =>
      assertEquals(vs(n).status, PropStatus.Failed, n -> vs(n))
    )
    List("EP.dTrue", "DP.cover", "DP.lemma", "RP.ctorGood").foreach(n =>
      assertEquals(vs(n).status, PropStatus.Proved, n)
    )

  test("Rule P7.7: an assume and a prop proved from each other are both assumed; an open premise is never offered"):
    val code =
      """cap EP:
        |    fn g -> u8
        |    fn size -> u64
        |    assume prop a: forall (d: Self) -> d.g == 7
        |    prop b: forall (d: Self) -> d.g == 7
        |    prop o: forall (d: Self) -> d.size > 5
        |    prop fromOpen: forall (d: Self) -> d.size > 4
        |    assume prop lem: forall (s: Self, p: bool) -> p implies s.size == 1
        |    prop useLem: forall (s: Self, a: bool) -> a implies s.size == 1
        |""".stripMargin
    val vs = verdictsOf(code)
    assertEquals((vs("EP.a").status, vs("EP.b").status), (PropStatus.Assumed, PropStatus.Assumed))
    assert(vs("EP.b").premises.contains("EP.a") && !vs("EP.a").premises.contains("EP.a"), vs)
    assertEquals((vs("EP.fromOpen").premises, vs("EP.fromOpen").result.productPrefix), (Nil, "Open"))
    assertEquals((vs("EP.useLem").status, vs("EP.useLem").premises.contains("EP.lem")), (PropStatus.Assumed, true))

  test("Rule P7.2: a status rests on the premises the proof used, a minimal set found in source order"):
    val code =
      """cap EP:
        |    fn h -> u64
        |    fn lemma -> u64
        |    fn lemma2 -> u64
        |    fn alt -> u64
        |    fn v -> u64
        |    fn w -> u64
        |    fn size -> u64
        |    assume prop big: forall (d: Self) -> d.size > 100
        |    prop small: forall (d: Self) -> d.lemma >= 0
        |    assume prop alt: forall (d: Self) -> d.alt > 3
        |    prop small2: forall (d: Self) -> d.lemma2 >= 0
        |    prop fromSmall: forall (d: Self) -> d.h == d.h
        |    prop fromBig: forall (d: Self) -> d.size > 50
        |    prop fromBoth: forall (d: Self) -> d.size > 50 && d.h >= 0
        |    prop fromEither: forall (d: Self) -> d.w == d.w
        |    prop fromLater: forall (d: Self) -> d.v == d.v
        |fn main() -> () = ()
        |""".stripMargin

    /** The real prover proves every true goal here alone; this one proves a goal that names `h` only from `small`
      * (the one premise that names `lemma`), one that names `w` from `small` or `alt`, and one that names `v` from
      * `small` or `small2`, as a prover proves some goals only from a lemma.
      */
    def needsSmall(ob: Obligation, budget: Long): Result =
      val lemmas = Map("h" -> List("lemma"), "w" -> List("lemma", "alt"), "v" -> List("lemma", "lemma2"))
      val needed = lemmas.collectFirst { case (g, ls) if ob.goal.toString.contains(s"EP.$g,") => ls }
      val hyps = ob.hypotheses.map(_.toString)
      if needed.exists(ls => !hyps.exists(h => ls.exists(l => h.contains(s"EP.$l,")))) then Result.Open("stub", 1)
      else Prover.prove(ob, budget)
    def verdicts() =
      val unit = fixed.Compiler.compile(
        fixed.CompilationUnit(fixed.util.SourceFile.fromString("<unit>", code), prover = needsSmall)
      )
      assert(unit.props.nonEmpty, unit.diagnostics)
      unit.props.map(v => v.name.stripPrefix("EP.") -> v).toMap
    val vs = verdicts()
    assertEquals(verdicts(), vs, "two compiles give equal verdicts and steps")
    val seen = vs.view.mapValues(v => (v.status, v.premises)).toMap
    assertEquals(seen("small"), (PropStatus.Proved, Nil))
    assertEquals(seen("fromSmall"), (PropStatus.Proved, List("EP.small")), "the assumed `big` was not needed")
    assertEquals(seen("fromBig"), (PropStatus.Assumed, List("EP.big")), "`small` was dropped")
    assertEquals(seen("fromBoth"), (PropStatus.Assumed, List("EP.big", "EP.small")), "both are needed")
    assertEquals(seen("fromEither"), (PropStatus.Proved, List("EP.small")), "the `proved` premises are tried first")
    assertEquals(seen("fromLater"), (PropStatus.Proved, List("EP.small2")), "premises are dropped in source order")

  test("§4.5: integer and bool scrutinees, literal patterns, the value of an integer match, guards evaluated in place"):
    val code =
      """data D:
        |    A(x: u8)
        |    B(y: u8)
        |cap DP:
        |    prop lit: forall (x: u8) ->
        |        match x:
        |            0 => x == 0
        |            _ => x > 0
        |    prop litWrong: forall (x: u8) ->
        |        match x:
        |            0 => x == 1
        |            _ => true
        |    prop boolMatch: forall (b: bool) ->
        |        match b:
        |            true => b
        |            false => !b
        |    prop value: forall (v: u8) ->
        |        let n = match D.A(v):
        |            D.A(x) => x
        |            D.B(_) => 0
        |        n == v
        |    prop valueWrong: forall (v: u8) ->
        |        let n = match D.A(v):
        |            D.A(x) => x
        |            D.B(_) => 0
        |        n == 0
        |    prop inPlace: forall (d: D) ->
        |        match d:
        |            D.A(v) if v != 0 => 10 / v >= 0
        |            _ => true
        |    prop eqNotNeq: forall (d: D, e: D) -> d == e implies d != e
        |data L:
        |    Nil
        |    Cons(h: u8, t: L)
        |cap LP:
        |    prop inner: forall (l: L) ->
        |        match l:
        |            L.Cons(_, L.Nil) =>
        |                match l:
        |                    L.Cons(_, L.Cons(_, _)) => false
        |                    _ => true
        |            _ => true
        |""".stripMargin
    val vs = verdictsOf(code)
    List("DP.lit", "DP.boolMatch", "DP.value", "DP.inPlace", "LP.inner").foreach(n =>
      assertEquals(vs(n).status, PropStatus.Proved, n -> vs(n))
    )
    assertEquals(vs("DP.litWrong").result, Result.Refuted(Map("x" -> BigInt(0)), vs("DP.litWrong").result.steps))
    List("DP.valueWrong", "DP.eqNotNeq").foreach(n =>
      assertEquals(vs(n).status, PropStatus.Failed, n -> vs(n))
    )

  test("a field read is the selector in arithmetic and as a condition too, with its type's range"):
    val code =
      """data R:
        |    R(x: u8, flag: bool)
        |cap RP:
        |    prop sum: forall (r: R, v: u8) -> r.x / 2 + v / 2 <= 254
        |    prop sumWrong: forall (r: R, v: u8) -> r.x / 2 + v / 2 < 254
        |    prop condAgrees: forall (r: R) ->
        |        match r:
        |            R.R(_, f) => f == r.flag
        |    prop agrees: forall (r: R, v: u8) ->
        |        match r:
        |            R.R(a, _) => a / 2 + v / 2 == r.x / 2 + v / 2
        |""".stripMargin
    val vs = verdictsOf(code)
    List("RP.sum", "RP.condAgrees", "RP.agrees").foreach(n => assertEquals(vs(n).status, PropStatus.Proved, n -> vs(n)))
    assertEquals(vs("RP.sumWrong").counterexample, Some("r = R(254, false), v = 254"))
