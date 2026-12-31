package fixed.props

import java.nio.file.{Files, Path}

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.driver.{CompilationUnit, Compiler}
import fixed.prover.PropStatus
import fixed.source.SourceFile

/** A program's own satisfaction of `Eq`, `PartialOrd`, `Ord` or `Substitutive` on a primitive type (`spec/stdlib.md`
  * Rule S4.9.f; owner's decision of 2026-12-01, evening, item 10): its laws are obligations, and the block is `W112`.
  */
class PrimitiveLawsSuite extends munit.FunSuite:

  private val eqBlock = "f64 satisfies Eq:\n    fn eq(other: f64) -> bool = self.ieeeEq(other)\n"

  private val first = eqBlock +
    "\ncap H of (N is Eq):\n    fn h() -> u8\n    prop refl: forall (a: N) -> a == a\n\n" +
    "fn same(a: N is Eq, b: N) -> bool = a == b\n\nfn main() -> bool with Rounding = same(0.0 / 0.0, 0.0 / 0.0)\n"

  private val partialLaws = List(
    "Eq.reflexive",
    "Eq.symmetric",
    "Eq.transitive",
    "StrictPartialOrd.irreflexive",
    "StrictPartialOrd.transitive",
    "PartialOrd.nonStrict",
    "PartialOrd.congruent",
    "PartialOrd.congruentRight"
  )

  /** The names `assume prop` gives [[partialLaws]]: short where one capability has the law. */
  private val partialNames = List(
    "reflexive",
    "symmetric",
    "Eq.transitive",
    "irreflexive",
    "StrictPartialOrd.transitive",
    "nonStrict",
    "congruent",
    "congruentRight"
  )

  private val second = "f64 satisfies PartialOrd:\n    fn eq(other: f64) -> bool = self.ieeeEq(other)\n" +
    "    fn lt(other: f64) -> bool = self.ieeeLt(other)\n    fn le(other: f64) -> bool = self.ieeeLe(other)\n" +
    "\nfn atMost(a: N is PartialOrd, b: N) -> bool = a <= b\n\nfn main() -> bool = atMost(1.0, 2.0)\n"

  private val warning = (
    DiagCode.W112,
    "f64 satisfies Eq in the whole program, not only where this block is seen; " +
      "IEEE comparison breaks these laws at NaN, where an assumed one is false"
  )

  /** `code` with an `assume prop` of each of `laws` after its first line's block, which ends at the first blank line. */
  private def assuming(code: String, laws: List[String]): String =
    val (block, rest) = code.splitAt(code.indexOf("\n\n") + 1)
    block + laws.map(l => s"    assume prop $l\n").mkString + rest

  private def diagnostics(code: String) = compileCode(code).diagnostics.map(d => (d.code, d.message))

  private def undecided(law: String) =
    (DiagCode.E112, s"the prover does not show that `f64.$law` holds: binder a of a type outside the fragment")

  test("f64 satisfies Eq: each law is E112 until assumed, and the block is W112 with the lawful ways"):
    assertEquals(
      diagnostics(first),
      List("Eq.reflexive", "Eq.symmetric", "Eq.transitive").map(undecided) :+ warning,
      "the float's StrictPartialOrd is the prelude's: no obligation of this block"
    )
    val w = compileCode(first).diagnostics.find(_.code == DiagCode.W112).get
    assertEquals(w.suggestion, Some("for a lawful order use `x.ordered()`, or wrap f64 in a `data` type"))
    assertEquals(w.span.start, 0, "at the satisfaction")

  test("f64 satisfies PartialOrd: eight laws are obligations; assumed, it compiles with W112 and the lock says so"):
    val pw = (DiagCode.W112, warning._2.replace("satisfies Eq", "satisfies PartialOrd"))
    assertEquals(diagnostics(second), partialLaws.map(undecided) :+ pw)
    val assumed = assuming(second, partialNames)
    assertEquals(diagnostics(assumed), List(pw))
    val unit = recorded("partial", assumed)
    assertEquals(
      partialLaws.map(l => unit.props.find(_.name == s"f64.$l").map(_.status)).distinct,
      List(Some(PropStatus.Assumed))
    )
    val lock = Files.readString(Path.of("compiler/target/primitive-laws-test/partial/props.lock"))
    assert(
      partialLaws.forall(l =>
        lock.contains(s""""file":"prog.fixed","name":"f64.$l","status":"assumed"""")
      ),
      lock
    )

  test("f64 satisfies Eq with its laws assumed: compiles with W112 alone; the generic prop rests on the bound"):
    val assumed = assuming(first, List("reflexive", "symmetric", "transitive"))
    assertEquals(diagnostics(assumed), List(warning))
    val unit = compileCode(assumed)
    assertEquals(unit.props.find(_.name == "H.refl").map(_.status), Some(PropStatus.Proved))
    assertEquals(
      unit.props.filter(_.status == PropStatus.Assumed).map(_.name).sorted,
      List("f64.Eq.reflexive", "f64.Eq.symmetric", "f64.Eq.transitive")
    )

  test("Ord, a program's capability that extends Eq, f32: obligations and one W112 each; none holds by construction"):
    val ord = "f64 satisfies Ord:\n    fn eq(other: f64) -> bool = self.ieeeEq(other)\n" +
      "    fn compare(other: f64) -> Order = if self.ieeeLt(other): Order.Less else: Order.Greater\n" +
      "fn main() -> () = ()\n"
    assertEquals(
      diagnostics(ord).init.map(_._2).sorted,
      (partialLaws ++ List("Ord.total", "Ord.consistent")).map(undecided(_)._2).sorted,
      "consistent is owed: a float's unwritten lt and le are IEEE, not read from compare"
    )
    assertEquals(
      codes(assuming(ord.replace("fn main", "\nfn main"), partialNames ++ List("total", "consistent"))),
      List(DiagCode.W112),
      "an assumed consistent is no W108 on a float"
    )
    val lt = second.replace("    fn le(other: f64) -> bool = self.ieeeLe(other)\n", "")
    assert(diagnostics(lt).contains(undecided("PartialOrd.nonStrict")), "an unwritten le is IEEE, not lt || eq")
    val mine = "cap MyEq extends Eq:\n    fn tag -> u8\nf64 satisfies MyEq:\n" +
      "    fn eq(other: f64) -> bool = self.ieeeEq(other)\n    fn tag = 0\nfn main() -> () = ()\n"
    assertEquals(codes(mine), List.fill(3)(DiagCode.E112) :+ DiagCode.W112)
    assert(diagnostics(mine).last._2.startsWith("f64 satisfies MyEq in the whole program"))
    val f32 = compileCode(eqBlock.replace("f64", "f32") + "fn main() -> () = ()\n").diagnostics
    assertEquals(f32.map(_.code), List.fill(3)(DiagCode.E112) :+ DiagCode.W112)
    assertEquals(f32.head.message, undecided("Eq.reflexive")._2.replace("f64", "f32"))
    assertEquals(
      (f32.last.message, f32.last.suggestion),
      (warning._2.replace("f64", "f32"), Some("for a lawful order use `x.ordered()`, or wrap f32 in a `data` type"))
    )
    val lawless = "cap Tag:\n    fn tag() -> u8\nf64 satisfies Tag:\n    fn tag() -> u8 = 0\nfn main() -> () = ()\n"
    assertEquals(codes(lawless), Nil, "no W112 for a capability that reaches no law")

  test("a float's Substitutive is E109 in place of its W112; without an Eq, T010"):
    val sub = eqBlock + "f64 satisfies Substitutive\nfn main() -> () = ()\n"
    assertEquals(codes(sub), List.fill(3)(DiagCode.E112) ++ List(DiagCode.W112, DiagCode.E109))
    assertEquals(
      diagnostics(sub).last._2,
      "f64 is not Substitutive: the prelude's operations read its structure without a prop of their substitution",
      "1.0 / -0.0 and 1.0 / 0.0 differ, though -0.0 ieeeEq 0.0"
    )
    assertEquals(codes("f64 satisfies Substitutive\nfn main() -> () = ()\n"), List(DiagCode.T010), "no eq")
    val mine = "cap MySub extends Substitutive:\n    fn tag -> u8\nf64 satisfies MySub:\n" +
      "    fn eq(other: f64) -> bool = self.ieeeEq(other)\n    fn tag = 0\nfn main() -> () = ()\n"
    assertEquals(codes(mine), List.fill(3)(DiagCode.E112) :+ DiagCode.E109, "one block: E109 in place of W112")

  test("a second StrictPartialOrd of a float, and an eq on an integer, char, String or bool, keep E066"):
    val strict = "f64 satisfies StrictPartialOrd:\n    fn lt(other: f64) -> bool = self.ieeeLt(other)\n"
    assertEquals(codes(strict + "fn main() -> () = ()\n"), List(DiagCode.E066))
    for t <- List("u8", "i64", "char", "String", "bool") do
      val eq = s"$t satisfies Eq:\n    fn eq(other: $t) -> bool = true\nfn main() -> () = ()\n"
      assertEquals(codes(eq), List(DiagCode.E066), t)
    val mine = "cap MyEq extends Eq:\n    fn tag -> u8\nu8 satisfies MyEq:\n    fn tag = 0\n"
    assertEquals(
      codes(mine + "fn main() -> () = ()\n"),
      Nil,
      "u8 has Eq already: a capability that extends it is no W112"
    )
    val restated = mine + "    fn eq(other: u8) -> bool = true\nfn main() -> () = ()\n"
    assertEquals(
      diagnostics(restated),
      List((DiagCode.E066, "u8 already satisfies Eq; add `as X`")),
      "through a capability of its own, a program may not restate u8's eq"
    )
    val unrelated = "cap MyEq extends Eq:\n    fn tag -> u8\n    fn compare(other: Self) -> u8\n" +
      "u8 satisfies MyEq:\n    fn tag = 0\n    fn compare(other: u8) -> u8 = 1\nfn main() -> () = ()\n"
    assertEquals(diagnostics(unrelated), Nil, "a capability's own compare is not Ord's: matched by identity")
    val ord = "cap MyOrd extends Ord:\n    fn tag -> u8\ni64 satisfies MyOrd:\n    fn tag = 0\n"
    for (member, cap) <- List("compare" -> "Ord", "lt" -> "StrictPartialOrd", "le" -> "PartialOrd") do
      val result = if member == "compare" then "Order = Order.Equal" else "bool = true"
      val code = ord + s"    fn $member(other: i64) -> $result\nfn main() -> () = ()\n"
      val unit = compileCode(code)
      assertEquals(unit.diagnostics.map(_.message), List(s"i64 already satisfies $cap; add `as X`"), member)
      assertEquals(unit.props.filter(_.name.startsWith("i64.")), Nil, "an integer owes no law: it has them")
    val both = ord + "    fn lt(other: i64) -> bool = true\n    fn compare(other: i64) -> Order = Order.Equal\n"
    assertEquals(codes(both + "fn main() -> () = ()\n"), List(DiagCode.E066), "one E066 per block")

  test("a data type with a float field derives Eq from the program's; no prop over it is proved from assumed laws"):
    val code = assuming(first, List("reflexive", "symmetric", "transitive")) +
      "data P:\n    P(x: f64)\ncap Q:\n    fn q() -> u8\n    prop r: forall (a: P) -> a == a\n"
    val unit = compileCode(code)
    assertEquals(unit.diagnostics.map(_.code), List(DiagCode.W112))
    assertEquals(
      unit.props.find(_.name == "Q.r").map(_.status),
      Some(PropStatus.Open),
      "a float is outside the prover's fragment: an assumed law of f64 is no premise at P"
    )

  test("a program capability's default eq, lt, le or compare: E066 on an integer or String; on a float its laws"):
    val eq = "cap MyEq extends Eq:\n    fn tag -> u8\n    fn eq(other: Self) -> bool = true\n"
    assertEquals(
      diagnostics(eq + "u8 satisfies MyEq:\n    fn tag = 0\nfn main() -> () = ()\n"),
      List((DiagCode.E066, "u8 already satisfies Eq; the default of `MyEq.eq` would restate its `eq`; add `as X`"))
    )
    assertEquals(
      codes(eq + "String satisfies MyEq:\n    fn tag = 0\nfn main() -> () = ()\n"),
      List(DiagCode.E066),
      "String's == is the compiler's too"
    )
    val written = eq + "u8 satisfies MyEq:\n    fn tag = 0\n    fn eq(other: u8) -> bool = true\nfn main() -> () = ()\n"
    assertEquals(diagnostics(written), List((DiagCode.E066, "u8 already satisfies Eq; add `as X`")), "written wins")
    val ord = "cap MyOrd extends Ord:\n    fn tag -> u8\n"
    for (member, (signature, cap)) <- List(
        "compare" -> ("(other: Self) -> is Ordering = Order.Equal", "Ord"),
        "lt" -> ("(other: Self) -> bool = true", "StrictPartialOrd"),
        "le" -> ("(other: Self) -> bool = true", "PartialOrd")
      )
    do
      val code = ord + s"    fn $member$signature\ni64 satisfies MyOrd:\n    fn tag = 0\nfn main() -> () = ()\n"
      val msg = s"i64 already satisfies $cap; the default of `MyOrd.$member` would restate its `$member`; add `as X`"
      assertEquals(diagnostics(code), List((DiagCode.E066, msg)), member)
    val float = "f64 satisfies MyEq:\n    fn tag = 0\n\n" + eq + "fn main() -> () = ()\n"
    assertEquals(
      codes(float),
      List.fill(3)(DiagCode.E112) :+ DiagCode.W112,
      "the default is f64's eq: its laws are owed"
    )
    val assumed = compileCode(assuming(float, List("reflexive", "symmetric", "transitive")))
    assertEquals(assumed.diagnostics.map(_.code), List(DiagCode.W112))
    assertEquals(backendProblems(assumed), Nil, "the default runs (modes/default_orders)")

  test("a data type's eq by a program capability's default: declared, its laws decided from the default, built"):
    val code = "A satisfies MyEq:\n    fn tag = 0\n\ncap MyEq extends Eq:\n    fn tag -> u8\n" +
      "    fn eq(other: Self) -> bool = true\ndata A:\n    A(n: u8)\nfn main() -> bool = A.A(1) == A.A(2)\n"
    val unit = compileCode(code)
    assertEquals(unit.diagnostics, Nil)
    assertEquals(
      unit.props.filter(_.name.startsWith("A.")).map(v => v.name -> v.status),
      List("reflexive", "symmetric", "transitive").map(l => s"A.Eq.$l" -> PropStatus.Proved),
      "the default `true` is read: an equivalence"
    )
    val refuted = compileCode(code.replace("bool = true", "bool = false")).diagnostics
    assertEquals(refuted.map(_.code), List(DiagCode.E102), "a default `false` is not reflexive")
    assertEquals(backendProblems(unit), Nil, "the default runs (modes/default_orders)")
    val ord = code.replace(
      "fn main() -> bool = A.A(1) == A.A(2)",
      "fn lo(a: N is Ord, b: N) -> bool = a < b\n" +
        "fn main() -> bool = lo(A.A(1), A.A(2))"
    )
    assertEquals(
      compileCode(ord).diagnostics.map(_.code),
      List(DiagCode.T010),
      "A declares its Eq: no derived Ord"
    )
    val elsewhere = code + "A satisfies Eq:\n    fn eq(other: A) -> bool = true\n"
    assertEquals(
      backendProblems(compileCode(elsewhere)),
      Nil,
      "a body written in another block of A replaces the default"
    )
    val wins = code.replace("bool = true", "bool = false") + "A satisfies Eq:\n    fn eq(other: A) -> bool = true\n"
    assertEquals(
      compileCode(wins).props.find(_.name == "A.Eq.reflexive").map(_.status),
      Some(PropStatus.Proved),
      "the prover reads the written `true`, not the default `false`"
    )

  test("a data type's compare by a program capability's default declares its order: laws owed"):
    val code = "A satisfies MyOrd:\n    fn tag = 0\n\ncap MyOrd extends Ord:\n    fn tag -> u8\n" +
      "    fn compare(other: Self) -> is Ordering = Order.Equal\ndata A:\n    A(n: u8)\nfn main() -> () = ()\n"
    assert(compileCode(code).props.exists(_.name == "A.Ord.total"), "A's order laws are owed")

  test("item 11: ==, !=, <=, >= on a float are T010 without a program's Eq or PartialOrd, legal with it"):
    val ops = "fn ab(a: f64, b: f64) -> bool = a == b\nfn ne(a: f64, b: f64) -> bool = a != b\n" +
      "fn le(a: f64, b: f64) -> bool = a <= b\nfn ge(a: f64, b: f64) -> bool = a >= b\n" +
      "fn lits() -> bool = 1.0 == 2.0 || 1.0 != 2.0 || 1.0 <= 2.0 || 1.0 >= 2.0\n" +
      "data H:\n    H(x: f64)\nfn two() -> f64 = 2.0\n" +
      "fn mixed(h: H) -> bool = h.x == two() && two() >= h.x\n" +
      "fn guard(v: f64) -> u8 = match v:\n    w if w == 1.0 => 1\n    _ => 0\n" +
      "fn main() -> bool = 1.0 <= 2.0\n"
    val none = compileCode(ops).diagnostics
    assertEquals(
      none.map(_.message).distinct.sorted,
      List(
        "`!=` on f64: f64 does not satisfy Eq",
        "`<=` on f64: f64 does not satisfy PartialOrd",
        "`==` on f64: f64 does not satisfy Eq",
        "`>=` on f64: f64 does not satisfy PartialOrd"
      ),
      "variables and literals alike"
    )
    assertEquals(none.map(_.code), List.fill(12)(DiagCode.T010))
    assert(none.forall(_.suggestion.exists(_.startsWith("compare a float by name"))), none)
    val eqOnly = compileCode(ops + assuming(eqBlock + "\n", List("reflexive", "symmetric", "transitive"))).diagnostics
    assertEquals(eqOnly.groupMapReduce(_.code)(_ => 1)(_ + _), Map(DiagCode.T010 -> 6))
    assertEquals(eqOnly.filter(_.code == DiagCode.T010).map(_.message.take(4)).distinct.sorted, List("`<=`", "`>=`"))
    val block = assuming(second.split("\nfn atMost")(0) + "\n", partialNames)
    assertEquals(codes(ops + block), List(DiagCode.W112), "above the block, every position")
    assertEquals(codes("fn f(a: f32) -> bool = a == 1.0\n" + block), List(DiagCode.T010), "f64's block is not f32's")

  test("item 11: a prop's comparison of floats is T010 without a program's Eq, and open with one, never proved"):
    val q = "cap Q:\n    fn q() -> u8\n    prop own: forall (a: f64) -> a == a\n    prop lit: 1.0 == 1.0\n" +
      "    prop call: nan() == nan()\n    prop tri: nan() < one() || one() < nan() || nan() == one()\n" +
      "fn nan() -> f64 with Rounding = 0.0 / 0.0\nfn one() -> f64 = 1.0\nfn main() -> () = ()\n"
    assertEquals(codes(q), List.fill(4)(DiagCode.T010))
    val unit = compileCode(assuming(eqBlock + "\n", List("reflexive", "symmetric", "transitive")) + q)
    assertEquals(unit.diagnostics.map(_.code), List(DiagCode.W112))
    val props = unit.props.map(v => v.name -> v.status).toMap
    for p <- List("own", "lit", "call", "tri") do assertEquals(props.get(s"Q.$p"), Some(PropStatus.Open), p)
    val strict =
      "cap S:\n    fn s() -> u8\n    prop neg: !(one() < nan()) && !(nan() < two()) implies !(one() < two())\n" +
        "fn nan() -> f64 with Rounding = 0.0 / 0.0\nfn one() -> f64 = 1.0\nfn two() -> f64 = 2.0\nfn main() -> () = ()\n"
    assertEquals(
      compileCode(strict).props.map(v => v.name -> v.status),
      List("S.neg" -> PropStatus.Open),
      "false at NaN: not integer order"
    )

  test("item 12: a replaced built-in member is W113 at each block; the arithmetic and bounds stay E066"):
    val loud = "cap Loud extends Show:\n    fn show -> String = \"loud\"\n"
    val main = "fn main() -> () = ()\n"
    def diags(code: String) = compileCode(code + main).diagnostics.map(_.code)
    assertEquals(diags(loud + "u8 satisfies Loud\nString satisfies Loud\n"), List(DiagCode.W113, DiagCode.W113))
    val quiet = "cap Quiet extends Show:\n    fn tag -> u8\nu8 satisfies Quiet:\n    fn tag = 0\n"
    assertEquals(diags(quiet + "    fn show -> String = \"x\"\n"), List(DiagCode.W113), "written in the block")
    assertEquals(diags("u8 satisfies Show:\n    fn show -> String = \"x\"\n"), List(DiagCode.E066), "Show again")
    assertEquals(diags(loud + "List satisfies Loud\n"), List(DiagCode.W113), "a prelude data type")
    assertEquals(diags(loud + "data D:\n    D(n: u8)\nD satisfies Loud\n"), Nil, "a program's data type")
    val own = "cap Own:\n    fn show -> String = \"own\"\nu8 satisfies Own\n"
    assertEquals(diags(own), Nil, "a capability's own `show` is another member")
    val plus = "cap Plus extends Numeric:\n    fn add(other: Self) -> Self with Overflow + Rounding = self\n"
    assertEquals(diags(plus + "u8 satisfies Plus\n"), List(DiagCode.E066), "integer arithmetic")
    assertEquals(diags(plus + "f64 satisfies Plus\n"), List(DiagCode.E066), "float arithmetic too")
    val max =
      "cap Big extends Limits:\n    fn tag -> u8\nu16 satisfies Big:\n    fn tag = 0\n    Self.fn max -> u16 = 3\n"
    assertEquals(diags(max), List(DiagCode.E066), "a bound read as a constant")
    val to = "cap To extends ToInteger:\n    fn toU64 -> u64 with Overflow = 0\nu16 satisfies To\n"
    assertEquals(diags(to), List(DiagCode.E066), "a conversion, whose value the prover takes as unchanged")
    val nan = "cap Nan extends Float:\n    fn isNaN -> bool = true\nf64 satisfies Nan\n"
    assertEquals(diags(nan), List(DiagCode.E066), "Ordered's trusted laws read Float's members")
    val no = "cap No extends Boolean:\n    fn fold(onYes: () -> R, onNo: () -> R) -> R = onNo()\nbool satisfies No\n"
    assertEquals(diags(no), List(DiagCode.W113), "a capability the prelude declares bool satisfies")
    assertEquals(diags(quiet), Nil, "a block that reaches Show and gives `show` no body")
    assertEquals(diags("Maybe satisfies Show:\n    fn show -> String = \"m\"\n"), List(DiagCode.W113), "prelude data")
    val same = "cap Same extends Eq:\n    fn eq(other: Self) -> bool = true\nParseError satisfies Same\n"
    assertEquals(diags(same), List(DiagCode.W113), "a prelude data type's eq: replaced, its laws decided")
    val both = "cap PS extends Numeric + Show:\n    fn add(other: Self) -> Self with Overflow + Rounding = self\n" +
      "    fn show -> String = \"s\"\nu8 satisfies PS\n"
    assertEquals(diags(both), List(DiagCode.E066), "E066 alone")
    val dup = "cap Dup extends Clone:\n    fn tag -> u8\nParseError satisfies Dup:\n    fn tag = 0\n" +
      "    fn clone -> ParseError = ParseError.Invalid\n"
    assertEquals(diags(dup), Nil, "ParseError has no Clone of the prelude's: nothing is replaced")
    val parse = "cap P extends Parseable:\n    fn tag -> u8\nu8 satisfies P:\n    fn tag = 0\n" +
      "    Self.fn parse(text: String) -> Parsed of u8 = Parsed.Ok(42)\n"
    assertEquals(diags(parse), List(DiagCode.W113), "a static member, replaced as an instance one")
    val shout = "cap Shout extends Show:\n    fn loud -> u8\ncap Other extends Show:\n    fn quiet -> u8\n" +
      "    fn show -> String = \"default\"\nString satisfies Shout:\n    fn loud = 1\n    fn show = \"written\"\n" +
      "String satisfies Other:\n    fn quiet = 0\n"
    val ds = compileCode(shout + main).diagnostics
    assertEquals(ds.map(d => (d.code, d.span.start)), List((DiagCode.W113, shout.indexOf("String satisfies Shout"))))
    assertEquals(diags(shout.replace("    fn show = \"written\"\n", "")), List(DiagCode.W113), "the default alone runs")
    val yes =
      "cap Yes extends Boolean:\n    fn mark -> u8\n    Self.fn yes -> Self = false\nbool satisfies Yes:\n    fn mark = 2\n"
    assertEquals(diags(yes), List(DiagCode.W113), "a static default")
    val beaten = yes + "cap Mine extends Boolean:\n    fn tag -> u8\nbool satisfies Mine:\n    fn tag = 0\n" +
      "    Self.fn yes -> Self = true\n"
    val at = compileCode(beaten + main).diagnostics.map(d => (d.code, d.span.start))
    assertEquals(
      at,
      List((DiagCode.W113, beaten.indexOf("bool satisfies Mine"))),
      "the losing static default claims nothing"
    )

  test(
    "a written static member builds on a data type, through a bound, on a generic type and with an anonymous result"
  ):
    val mk = "cap Mk:\n    Self.fn make -> Self\n    fn n -> u8\n"
    val d = mk + "data D:\n    D(v: u8)\nD satisfies Mk:\n    Self.fn make -> Self = D.D(5)\n    fn n = self.v\n"
    assertEquals(backendProblems(compileCode(d + "fn main() -> u8 = D.make().n()\n")), Nil)
    val bound = d + "fn f(x: T is Mk) -> u8 = T.make().n()\nfn main() -> u8 = f(D.D(1))\n"
    assertEquals(backendProblems(compileCode(bound)), Nil)
    val generic = "cap Wr of E:\n    Self.fn wrap(e: E) -> Self\n    fn n -> u8\ndata B of A:\n    B(a: A)\n" +
      "B satisfies Wr of A:\n    Self.fn wrap(e: A) -> Self = B.B(e)\n    fn n = 0\nfn main() -> u8 = B.wrap(true).n()\n"
    assertEquals(backendProblems(compileCode(generic)), Nil)
    val anon = "data E:\n    E(v: u8)\nE satisfies Parseable:\n" +
      "    Self.fn parse(text: String) -> is Result of (ParseError, Self) = Parsed.Ok(E.E(3))\n" +
      "fn main() -> u8 = match E.parse(\"a\"):\n    Parsed.Ok(e) => e.v\n    Parsed.Err(_) => 0\n"
    assertEquals(backendProblems(compileCode(anon)), Nil)

  /** The backend's problems of `unit`, each cut at its first colon. */
  private def backendProblems(unit: CompilationUnit): List[String] =
    fixed.backend.Backend.compile(unit).left.toOption.toList.flatten.map(_.message.takeWhile(_ != ':'))

  private def codes(code: String) = compileCode(code).diagnostics.map(_.code)

  /** `code` compiled from a file of a fresh directory under the build's target, with its lock written. */
  private def recorded(name: String, code: String): CompilationUnit =
    val d = Path.of("compiler/target/primitive-laws-test", name)
    if Files.exists(d) then scala.util.Using.resource(Files.list(d))(_.forEach(f => Files.delete(f)))
    val file = Files.createDirectories(d).resolve("prog.fixed")
    val _ = Files.writeString(file, code)
    Compiler.recorded(Compiler.compile(CompilationUnit(SourceFile.fromPath(file.toString))))
