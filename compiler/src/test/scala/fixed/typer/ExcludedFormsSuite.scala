package fixed.typer

import fixed.compileCode
import fixed.diagnostics.DiagCode

/** Forms the rules exclude, each with its own error: a tuple of more than two elements (`T031`), the
  * reserved names `i128` and `u128` (`T032`), an empty list literal of unknown element type (`T029`),
  * a type applied to a number of arguments it does not take (`T006`), an unnamed satisfaction of a
  * pair already satisfied (`E066`); `!` (§5.6), which fits every type but fixes none; and the namer's
  * own codes for program mistakes.
  */
class ExcludedFormsSuite extends munit.FunSuite:

  private def diags(code: String): List[(DiagCode, Int, String)] =
    compileCode(code).diagnostics
      .map(d => (d.code, d.span.start, d.message))

  test("Rule 5.12: a tuple expression, pattern or type of three elements is T031; parameter lists and `of` are not"):
    val lists =
      "cap Three of (A, B, C):\n    fn a -> A\n" +
        "fn f(g: (u64, u64, u64) -> u64) -> u64 = g(1, 2, 3)\n" +
        "fn h(_x: is Three of (u64, u64, u64)) -> u64 = 0\n" +
        "fn p(x: u64) -> (u64, u64) =\n    match (x, x):\n        (a, b) => (a, b)\n" +
        "fn q(_g: () -> cap of (u64, u64, u64)) -> u64 = 0\n"
    assertEquals(diags(lists), Nil)
    val tuples =
      "fn k(_x: (u64, u64, u64)) -> u64 = 0\n" +
        "fn m(x: u64) -> u64 =\n    match x:\n        (a, b, c) => a\n" +
        "fn n() -> u64 =\n    let _t = (1, 2, 3, 4)\n    0\n"
    val t031 = "a tuple has two elements; declare a data type with named fields"
    assertEquals(
      diags(tuples),
      List("(u64, u64, u64)", "(a, b, c)", "(1, 2, 3, 4)").map(at => (DiagCode.T031, tuples.indexOf(at), t031))
    )

  test("Rule 5.12: `(e,)`, `(p,)` and `(T,)` are T031, not a tuple of one; `()` and `(x)` are not"):
    val ones = "fn f(x: u64, _y: (u64,)) -> u64 =\n    let _t = (x,)\n    match (x, x):\n        (a,) => a\n"
    val t031 = "a tuple has exactly two elements; without the comma, `(x)` is `x`"
    assertEquals(diags(ones), List("(u64,)", "(x,)", "(a,)").map(at => (DiagCode.T031, ones.indexOf(at), t031)))
    assertEquals(diags("fn g(x: u64) -> u64 =\n    let _u = ()\n    (x)\n"), Nil)

  test("Rule 5.12: doubled parentheses keep a tuple inside an `of` argument list or a parameter list"):
    val triples = "data Box of A: B(v: A)\nfn k(_x: Box of ((u64, u64, u64))) -> u64 = 0\n" +
      "fn m(_g: ((u64, u64, u64)) -> u64) -> u64 = 0\n"
    val t031 = "a tuple has two elements; declare a data type with named fields"
    assertEquals(
      diags(triples),
      List(triples.indexOf("(u64, u64, u64)"), triples.lastIndexOf("(u64, u64, u64)")).map((DiagCode.T031, _, t031))
    )
    val pairs = "data Box of A: B(v: A)\nfn f(g: ((u64, u64)) -> u64) -> u64 = g((1, 2))\n" +
      "fn h(b: Box of ((u64, u64))) -> (u64, u64) = match b: B(v) => v\n" +
      "fn d(x: ((u64, u64))) -> (u64, u64) = x\nfn u(g: (()) -> u64) -> u64 = g(())\n"
    assertEquals(diags(pairs), Nil)

  test("stdlib §4.9: i128 and u128 are reserved, as a type and as a declared name (T032)"):
    val code =
      "fn a(_x: i128) -> u64 = 0\nfn u128() -> u64 = 0\nfn c(i128: u64) -> u64 = i128\ndata D:\n    D(u128: u64)\n" +
        "fn d() -> u64 with Overflow =\n    let u128 = 3\n    let f = (i128) -> i128 + 1\n    f(u128)\n" +
        "fn e(x: u64) -> u64 with Overflow =\n    fn i128() -> u64 = 1\n    match x:\n        u128 => u128 + i128()\n" +
        "fn g(_y: is u128) -> u64 = 0\nD satisfies Eq:\n    fn eq(i128: D) = true\nu128 satisfies Show:\n    fn show = \"\"\n"

    /** A declared function is reported at its `fn`, a `satisfies` declaration at its type's name. */
    val at = List(
      "i128) -> u64" -> "i128",
      "fn u128" -> "u128",
      "i128: u64" -> "i128",
      "u128: u64" -> "u128",
      "u128 = 3" -> "u128",
      "i128) -> i128" -> "i128",
      "fn i128" -> "i128",
      "u128 =>" -> "u128",
      "u128) -> u64" -> "u128",
      "i128: D" -> "i128",
      "u128 satisfies" -> "u128"
    )
    assertEquals(
      diags(code).sortBy(_._2),
      at.map((s, n) => (DiagCode.T032, code.indexOf(s), s"$n is reserved; the widest integer type is i64")).sortBy(_._2)
    )

  test("Rule 5.10: [] whose element type nothing fixes is T029; a parameter, field, result or element fixes it"):
    val fixedBy =
      "fn n(xs: List of u8) -> u64 = xs.size()\nfn b() -> u64 = n([])\nfn c() -> List of String = []\n" +
        "fn e() -> u64 =\n    let ys = []\n    n(ys)\nfn f(_x: A) -> List of A = []\nfn g() -> bool = [] == [1]\n" +
        "fn m(xs: List of List of u8) -> u64 = xs.size()\nfn i() -> u64 = m([[], [1]])\n" +
        "data Box(xs: List of u8)\nfn j() -> u64 =\n    let _b = Box.Box([])\n    0\n" +
        "fn l() -> List of ! = []\nfn o() -> u64 = l().size()\n"
    assertEquals(diags(fixedBy), Nil)

    val open = "fn a() -> u64 = [].size()\nfn h() -> u64 = [[]].size()\n"
    val t029 = "cannot infer the element type of []; ascribe a type"
    assertEquals(diags(open), List(open.indexOf("[]"), open.indexOf("[[]]") + 1).map((DiagCode.T029, _, t029)))
    val unit = compileCode(open)
    assertEquals(unit.diagnostics.head.suggestion, Some("for example `[] is List of u8`"))

    /** A literal that already has an error gets no second one. */
    val mismatch = "fn k() -> u64 = []\n"
    assertEquals(diags(mismatch).map(_._1), List(DiagCode.T002))

  test(
    "T006: a data type or effect takes the arguments it declares; a capability at most those (Rules 5.3, 5.4.b, 7.3.a)"
  ):
    val decls = "effect Log of A:\n    fn log(a: A) -> ()\ndata V of (n: u64, A):\n    V(a: A)\n" +
      "data D of (A, lo: u64 = 0):\n    D(a: A)\ndata E of (lo: u64 = 0, A):\n    E(a: A)\n" +
      "cap Between(min: N is Ord, max: N) of N:\n    fn lo -> N\n"
    val wrong = List(
      "fn g(_t: Tuple of (u8, u8, u8)) -> u64 = 1\n" -> ("Tuple of (u8, u8, u8)", "Tuple takes 2 argument(s), given 3"),
      "fn g(_t: List of (u8, u8)) -> u64 = 1\n" -> ("List of (u8, u8)", "List takes 1 argument(s), given 2"),
      "fn g(_t: Maybe of List of (u8, u8)) -> u64 = 1\n" -> ("List of (u8, u8)", "List takes 1 argument(s), given 2"),
      "fn g(_t: List) -> u64 = 1\n" -> ("List)", "List takes 1 argument(s), given 0"),
      "fn g(_t: V of u8) -> u64 = 1\n" -> ("V of u8", "V takes 2 argument(s), given 1"),
      "fn g() -> u64 with Log of (u8, u8) = 1\n" -> ("Log of (u8, u8)", "Log takes 1 argument(s), given 2"),
      "fn g(_x: is Sized of (u8, u64, u8)) -> u64 = 1\n" ->
        ("Sized of (u8, u64, u8)", "Sized takes at most 2 argument(s), given 3"),
      "fn g(_x: is Show of (u8, u8)) -> u64 = 1\n" -> ("Show of (u8, u8)", "Show takes at most 1 argument(s), given 2"),
      "fn g(_x: is Between of (u8, u8)) -> u64 = 1\n" ->
        ("Between of (u8, u8)", "Between takes at most 1 argument(s), given 2"),
      "fn g(_x: D) -> u64 = 1\n" -> ("D)", "D takes 1 to 2 argument(s), given 0"),
      "fn g(_x: D of (u8, 1, 2)) -> u64 = 1\n" -> ("D of (u8, 1, 2)", "D takes 1 to 2 argument(s), given 3"),
      "fn g(_x: E of u8) -> u64 = 1\n" -> ("E of u8", "E takes 2 argument(s), given 1"),
      "fn g() -> u64 with Log = 1\n" -> ("Log =", "Log takes 1 argument(s), given 0"),
      "data Num of (A is Numeric):\n    Num(a: A)\nfn g(_x: Num of (String, u8)) -> u64 = 1\n" ->
        ("Num of (String, u8)", "Num takes 1 argument(s), given 2")
    )

    /** Only the `T006`: an effect declared and not performed is also `W081`, a warning. */
    wrong.foreach { case (code, (at, message)) =>
      assertEquals(
        diags(decls + code).filter(_._1 != DiagCode.W081),
        List((DiagCode.T006, (decls + code).indexOf(at), message)),
        code
      )
    }

    /** A trailing value parameter with a default may be left out; a capability takes fewer
      * (`Sized of u8`), one with no `of` its `Part`; an alias distributes, each capability taking
      * what it declares. A variable named only in a parameter's bound (`K`) is not a parameter.
      */
    val right = "fn a(_t: Tuple of (u8, u8), _v: V of (3, u8)) -> u64 = 1\nfn b(_x: is Sized of u8) -> u64 = 1\n" +
      "fn c(_x: is Folding of u64) -> u64 = 1\ntype SS = Sized + Show\nfn d(_x: is SS of (u8, u64, u8)) -> u64 = 1\n" +
      "fn e(_x: D of u8, _y: D of (u8, 1), _z: E of (1, u8), _b: is Between of u8) -> u64 = 1\n" +
      "data W of (A is Map of (u8, K)):\n    W(a: A)\nfn f(_w: W of u8, _p: (Maybe) of u8) -> u64 = 1\n"
    assertEquals(diags(decls + right), Nil)

  test("Rules 7.3.a-c: a value argument is a literal of its parameter's type, and `w.lo` the one the type has"):
    val low = "data Low of (lo: u64 = 1, hi: u64 = 9):\n    Low(i: u64)\n"
    val gen = "data Gen of (N is Numeric, hi: N = 300):\n    Gen(value: N)\n"
    val made = "cap Made:\n    fn least -> u64\n"
    val unknown = "lo is not known here: the type Low of (lo, hi) has no number for it"
    List(
      "fn f(w: Low of (2, 9)) -> Low = w\n" -> ("w", DiagCode.T002, "expected Low of (1, 9), got Low of (2, 9)"),
      "fn f(w: Low of (-1, 9)) -> u64 = w.i\n" ->
        ("Low of (-1, 9)", DiagCode.T002, "Low of (-1, 9): -1 is not a value of lo, a u64"),
      "fn f(w: Low of (u64, 9)) -> u64 = w.i\n" ->
        ("Low of (u64, 9)", DiagCode.T002, "Low of (u64, 9): u64 is not a value of lo, a u64"),
      gen + "fn f(g: Gen of u8) -> u8 = g.value\n" ->
        ("Gen of u8", DiagCode.T002, "Gen of (u8, 300): 300 is not a value of hi, a u8"),
      gen + "fn f(x: u8) -> u8 = Gen.Gen(x).hi\n" ->
        ("Gen.Gen(x).hi", DiagCode.T023, "300 is out of the range of u8 (0 to 255)"),
      "data Bad of (n: u8 = 300):\n    Bad(i: u64)\n" ->
        ("data Bad", DiagCode.T002, "Bad of (300): 300 is not a value of n, a u8"),
      "data Bad of (n: u64 = 1 + 1):\n    Bad(i: u64)\n" ->
        ("1 + 1", DiagCode.T005, "the default of n is not a literal"),
      made + "Low satisfies Made:\n    fn least = self.lo\n" -> ("self.lo", DiagCode.T005, unknown)
    ).foreach { case (code, (at, expected, message)) =>
      assertEquals(diags(low + code), List((expected, (low + code).lastIndexOf(at), message)), code)
    }

    /** A field of the name is the field, also in the prop that proves the division. */
    val same = "data Same of (i: u64 = 5):\n    Same(i: u64)\n\n    prop ok: forall (w: Self) -> w.i > 6 && i < 6\n" +
      "fn f(w: Same) -> u64 = 100 / (w.i - 6)\n"
    assertEquals(diags(same), Nil)

  test("§5.6: a branch, element or other value of type ! decides no type"):
    /** A value of type `!` fits every type and fixes nothing: `x`, `z` and the elements of `ys` are
      * `String`s, which `need` does not take.
      */
    val never =
      "fn need(n: u64) -> u64 = n\nfn p(c: bool) -> u64 with Overflow =\n    let x = if c: unreachable else: \"s\"\n" +
        "    let ys = [unreachable, \"t\"]\n    let z = match c:\n        true => unreachable\n        false => \"u\"\n" +
        "    need(x) + need(z) + ys.fold(0, (acc, y) -> acc + need(y))\n"
    val string = "expected u64, got String"
    assertEquals(diags(never), List("x) +", "z) +", "y))").map(at => (DiagCode.T002, never.indexOf(at), string)))

    /** A `!` that is not written as an argument of a type fixes no variable: not `y`, nor `g`'s parameter through
      * `takes`, which the call `g("t")` then fixes to `u64` by its result.
      */
    val free = "fn need(n: u64) -> u64 = n\nfn takes(_f: ! -> u64) -> u64 = 0\nfn p(c: bool) -> u64 with Overflow =\n" +
      "    let f = (y) -> if c: need(unreachable + y) else: need(y)\n    let g = (y) -> y\n" +
      "    let _a = takes(g)\n    f(\"s\") + need(g(\"t\"))\n"
    assertEquals(diags(free).map(_._1), List(DiagCode.T002, DiagCode.T002))

  test("Rule 8.4.c: a second unnamed satisfaction of a pair in one program is E066, another instantiation is not"):
    val tagged = "data D:\n    D\ncap Tagged of A:\n    fn tag(a: A) -> A\n"
    val body = (a: String) => s"D satisfies Tagged of $a:\n    fn tag(a: $a) = a\n"
    val code = tagged + body("u8") + body("u8")
    assertEquals(
      diags(code),
      List((DiagCode.E066, code.lastIndexOf("D satisfies"), "D already satisfies Tagged; add `as X`"))
    )
    assertEquals(diags(tagged + body("u8") + body("u16")), Nil)

  test("Rule 8.4.c: an unnamed satisfaction of a pair that is built in or declared by the prelude is E066"):
    val code = "u64 satisfies Clone:\n    fn clone = self + 1\nString satisfies Show:\n    fn show = \"s\"\n" +
      "bool satisfies Boolean\ndata Maybe: Nn\nMaybe satisfies Clone\ni64 satisfies Eq:\n    fn eq(other: i64) = true\n" +
      "String satisfies Ord\nList satisfies Folding\n"
    def e066(t: String, c: String) = s"$t already satisfies $c; add `as X`"
    assertEquals(
      diags(code),
      List(
        (DiagCode.E066, code.indexOf("u64 satisfies"), e066("u64", "Clone")),
        (DiagCode.E066, code.indexOf("String satisfies"), e066("String", "Show")),
        (DiagCode.E066, code.indexOf("bool satisfies"), e066("bool", "Boolean")),
        (DiagCode.E066, code.indexOf("i64 satisfies"), e066("i64", "Eq")),
        (DiagCode.E066, code.indexOf("String satisfies Ord"), e066("String", "Ord")),
        (DiagCode.E066, code.indexOf("List satisfies"), e066("List", "Folding")),
        (
          DiagCode.W060,
          code.indexOf("data Maybe"),
          "`Maybe` hides the prelude's data type `std.prelude.Maybe` in this package"
        )
      )
    )
    assertEquals(
      diags("cap Show:\n    fn show -> String\ni64 satisfies Show:\n    fn show = \"mine\"\n").map(_._1),
      List(DiagCode.W060)
    )

  test("§5.6: a body under a written `-> !` must be of type `!`; an erroneous result type or body adds no error"):
    val bad = "fn f() -> ! = \"five\"\nfn g(c: bool) -> ! = if c: unreachable else: 3\n"
    assertEquals(
      diags(bad),
      List(
        (DiagCode.T002, bad.indexOf("\"five\""), "expected !, got String; a `-> !` body must not return"),
        (DiagCode.T002, bad.indexOf("if c"), "expected !, got i64; a `-> !` body must not return")
      )
    )
    val methods = "cap Boom:\n    fn boom -> ! = \"five\"\ncap B2:\n    fn b -> !\nu64 satisfies B2:\n    fn b = 3\n"
    assertEquals(
      diags(methods).map(d => (d._1, d._2)),
      List(DiagCode.T002 -> methods.indexOf("\"five\""), DiagCode.T002 -> methods.indexOf("3"))
    )
    val diverging = "fn h() -> ! = unreachable\nfn k() -> ! = h()\nfn m(c: bool) -> ! = if c: h() else: k()\n" +
      "fn r() -> T = unreachable\nfn s() -> ! = r()\nfn t() -> ! =\n    fn u() -> ! = h()\n    u()\n"
    assertEquals(diags(diverging), Nil)
    val erroneous = "fn n() -> ! = zz\nfn p() -> (u64, u64, u64) = 5\n"
    assertEquals(
      diags(erroneous).map(d => (d._1, d._2)),
      List(DiagCode.T031 -> erroneous.indexOf("(u64, u64, u64)"), DiagCode.T001 -> erroneous.indexOf("zz"))
    )

  test("program mistakes the namer finds have their own codes, not T005 (a limit of the compiler)"):
    val code = "data L of A: N\nfn f(_x: (u64) of u8) -> u64 = 0\nfn g(_x: (L of u8) of u8) -> u64 = 0\n" +
      "fn h() -> () with E of u64 = ()\nfn k(_x: ((u64, u64)) of u64) -> u64 = 0\n"
    assertEquals(
      diags(code).filter(_._1 != DiagCode.W081),
      List(
        (DiagCode.T006, code.indexOf("(u64) of"), "u64 takes no further type arguments"),
        (DiagCode.T006, code.indexOf("(L of"), "L of u8 takes no further type arguments"),
        (DiagCode.T001, code.indexOf("E of"), "not found: effect E (a row variable takes no arguments)"),
        (DiagCode.T006, code.indexOf("((u64, u64)) of"), "(u64, u64) takes no further type arguments")
      )
    )
