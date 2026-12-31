package fixed.typer

import java.nio.file.{Files, Path}

import fixed.backend.{EmitHarness, Mode}
import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.diagnostics.DiagCode.*

/** Refinements whose arguments are parameters, on the parameters of a function type, on results and on data types
  * (`spec/type_system.md` Rule 6.3.3, `spec/effects.md` Rule E3.6.e).
  */
class ParamRefinementSuite extends munit.FunSuite, EmitHarness:
  private val prelude = """fn below(n: N is Ord) -> cap of N =
                          |    prop under: Self < n
                          |
                          |data Side:
                          |    Side(width: u64)
                          |
                          |fn wide(w: u64) -> cap of Side =
                          |    prop same: Self.width == w
                          |
                          |fn like(s: Side) -> cap of Side =
                          |    prop same: Self.width == s.width
                          |
                          |fn column(s: Side) -> cap of u64 =
                          |    prop inside: Self < s.width
                          |
                          |fn pick(n: u64, i: u64 is below(n)) -> u64 = n - i
                          |
                          |fn first(n: u64, f: (u64 is below(n), u64) -> u64) -> u64 = if n == 0: 0 else: f(n - 1, 7)
                          |
                          |fn capped(n: u64) -> u64 is below(n) =
                          |    if n == 0: unreachable("no number is below 0")
                          |    else if n > 5: 5
                          |    else: n - 1
                          |
                          |fn side(w: u64) -> Side is wide(w) = Side.Side(w)
                          |
                          |fn left(s: Side, i: u64 is column(s)) -> u64 = s.width - i
                          |""".stripMargin

  /** The errors of `code` after the declarations above: each code with the text it is reported at. */
  private def errors(code: String): List[(DiagCode, String)] =
    val text = s"$prelude\n$code\nfn main() -> () = ()\n"
    compileCode(text).diagnostics.filter(_.isError).map(d => (d.code, text.substring(d.span.start, d.span.end)))

  private def accepted(codes: String*): Unit = codes.foreach(c => assertEquals(errors(c), Nil, c))

  private def refused(cases: (String, List[(DiagCode, String)])*): Unit =
    cases.foreach((c, es) => assertEquals(errors(c), es, c))

  test("an argument that names an earlier parameter is a premise in the body and proved at a call"):
    accepted(
      "fn g(m: u64) -> u64 = if m > 3: pick(m, 3) else: 0",
      "fn g(m: u64, k: u64 is below(m)) -> u64 = pick(m, k)",
      "fn g(xs: Array of u64) -> Array of u64 = Updating.tabulate(xs.size(), (i) -> pick(xs.size(), i))"
    )
    refused(
      "fn g(m: u64) -> u64 = pick(m, 3)" -> List(E107 -> "3"),
      "fn g(k: u64 is below(m), m: u64) -> u64 = m" -> List(T001 -> "m"),
      "fn g(k: u64 is below(side)) -> u64 = k" -> List(T005 -> "side")
    )

  test("a refinement in a function type is proved where the parameter is called and a premise in a lambda"):
    accepted(
      "fn g(m: u64) -> u64 = first(m, (i, _k) -> m - i)",
      "fn g(m: u64) -> u64 = first(m, (i, _k) -> first(m - i, (j, _l) -> m - i - j))",
      "fn g(m: u64, f: u64 is below(m) -> u64) -> Array of u64 = Updating.tabulate(m, (i) -> f(i))"
    )
    refused(
      "fn g(m: u64, f: u64 is below(m) -> u64) -> u64 = f(m)" -> List(E107 -> "m"),
      "fn g(m: u64, f: u64 is below(m) -> u64 with E) -> (u64) -> u64 with E = f" -> List(E107 -> "f"),
      "fn g(m: u64) -> u64 = first(m, (_i, k) -> m - k)" -> List(E080 -> "(_i, k) -> m - k"),
      "fn g(m: u64, l: u64) -> u64 = first(m, (i, _k) -> l - i)" -> List(E080 -> "(i, _k) -> l - i")
    )

  test("a refinement in a function type may name an earlier parameter of the same type"):
    val rows = "fn rows(n: u64, f: (k: u64 is below(n), i: u64 is below(k)) -> u64) -> u64 ="
    val within = "fn inside(a: Array of u64) -> cap of u64 =\n    prop ok: Self < a.size()\n\n"
    accepted(
      s"$rows if 3 < n: f(3, 2) else: 0\nfn g() -> u64 = rows(9, (k, i) -> 100 / (k - i) + (9 - k) / 9)",
      s"$rows if n > 5: f(n - 1, n - 2) else: 0",
      "fn g(n: u64, f: (n: u64, i: u64 is below(n)) -> u64) -> u64 = f(3, 2)",
      "fn g(f: (k: u64, u64) -> u64, m: u64) -> u64 = f(m, m)",
      s"${within}fn g(a: Array of u64, f: (xs: Array of u64, i: u64 is inside(xs)) -> u64) -> u64 =\n" +
        "    if 1 < a.size(): f(a, 1) else: 0"
    )
    refused(
      s"$rows if 3 < n: f(3, 3) else: 0" -> List(E107 -> "3"),
      s"$rows if 3 < n: f(2, 3) else: 0" -> List(E107 -> "3"),
      "fn g(f: (i: u64 is below(k), k: u64) -> u64) -> u64 = 1" -> List(T001 -> "k"),
      "fn g(f: (k: u64) -> u64, i: u64 is below(k)) -> u64 = 1" -> List(T001 -> "k"),
      s"$rows 0\nfn g() -> u64 = rows(9, (k, i) -> i - k)" -> List(E080 -> "(k, i) -> i - k")
    )

  test("a refinement of a result is proved of each value returned and a premise at a call"):
    accepted(
      "fn g(m: u64) -> u64 = m - capped(m)",
      "fn g(m: u64) -> u64 is below(m) = capped(m)",
      "fn g(xs: Array of u64) -> u64 with OutOfBounds = pick(xs.size(), capped(xs.size()))"
    )
    refused(
      "fn g(m: u64) -> u64 is below(m) = m" -> List(E107 -> "m"),
      "fn g(m: u64) -> u64 is below(m) = if m > 1: 1 else: 0" -> List(E107 -> "0"),
      "fn g(m: u64, k: u64) -> u64 = k - capped(m)" -> List(E080 -> "k - capped(m)")
    )

  test("a `let` that names a value, or a field of one, keeps what is known of it"):
    val pair = "data Two:\n    Two(a: Side, b: Side)\n"
    accepted(
      "fn g(s: Side, i: u64 is column(s)) -> u64 =\n    let t = s\n    left(t, i)",
      "fn g(s: Side, i: u64 is column(s)) -> u64 =\n    let t = s\n    let u = t\n    u.width - i",
      "fn g(s: Side, t: Side is like(s), i: u64 is column(s)) -> u64 =\n    let u = t\n    left(u, i)",
      "fn g(m: u64) -> u64 =\n    let s = side(m)\n    let t = s\n    if m > 2: left(t, 2) else: 0",
      "fn g(m: u64) -> u64 =\n    let (s, k) = (side(m), 2)\n    let (t, l) = (s, k)\n    if m > 2: left(t, l) else: 0",
      "fn g(s: Side) -> u64 =\n    let t = s\n    if s.width > 2: left(t, 2) else: 0",
      "fn g(s: Side) -> Side is like(s) =\n    let t = s\n    t",
      s"${pair}fn g(p: Two) -> u64 =\n    let s = p.a\n    if p.a.width > 2: left(s, 2) else: 0"
    )
    refused(
      "fn g(s: Side, t: Side, i: u64 is column(s)) -> u64 =\n    let u = t\n    left(u, i)" -> List(E107 -> "i"),
      s"${pair}fn g(p: Two) -> u64 =\n    let s = p.b\n    if p.a.width > 2: left(s, 2) else: 0" -> List(E107 -> "2")
    )

  test("a literal of a refinement's prop fits the type of a result and of a function type's parameter"):
    val small = "fn small() -> cap of (N is Numeric + Ord) =\n    prop small: Self < 300\n"
    val fns = List("fn g() -> u8 is small() = 1", "fn g(f: u8 is small() -> u64) -> u64 = f(1)")
    fns.foreach(f => assertEquals(errors(small + f).map(_._1), List(T023), f))
    accepted(fns.map(f => small + f.replace("u8", "u16"))*)

  test("a data value is refined by its fields, through a constructor, a `let` and a call"):
    accepted(
      "fn g(s: Side) -> u64 = if s.width > 2: left(s, 2) else: 0",
      "fn g(m: u64) -> u64 =\n    let s = side(m)\n    if m > 2: left(s, 2) else: 0",
      "fn g(s: Side, t: Side is like(s), i: u64 is column(s)) -> u64 = left(t, i)",
      "fn g(s: Side) -> Side is like(s) = side(s.width)",
      "fn h(_s: Side is wide(3)) -> u64 = 1\nfn g() -> u64 = h(side(3)) + h(Side.Side(3))"
    )
    refused(
      "fn g(m: u64) -> Side is wide(m) = side(3)" -> List(E107 -> "side(3)"),
      "fn g(s: Side, t: Side, i: u64 is column(s)) -> u64 = left(t, i)" -> List(E107 -> "i"),
      "data D:\n    D(s: Side is wide(3))" -> List(E107 -> "Side is wide(3))"),
      "fn odd() -> cap of Side =\n    prop odd: Self.height == 1" -> List(T001 -> "Self.height")
    )

  test("a prop body, where nothing proves a parameter's refinement, takes nothing from it or from the result's"):
    val low = "fn low() -> cap of u64 =\n    prop low: Self < 10\n"
    refused(
      s"${low}fn f(n: u64 is low()) -> u64 = n\nprop p: forall (x: u64) -> 20 - f(x) <= 20" ->
        List(E103 -> "20 - f(x)"),
      s"${low}fn f(_n: u64 is low()) -> u64 is low() = 3 % 10\nprop p: forall (x: u64) -> 2 - f(x) <= 20" ->
        List(E103 -> "2 - f(x)")
    )

  test("a proof may rest on the positions of a `tabulate`, whatever type it builds"):
    val call = "Updating.tabulate(m, (i) -> pick(m, i))"
    accepted(
      s"fn g(m: u64) -> Array of u64 = $call",
      s"fn g(m: u64) -> u64 = ($call is Array of u64).size()",
      s"fn g(m: u64) -> is RandomAccess of (u64, u64) + Updating of (u64, u64) = $call"
    )

  test("a volume whose accessors take refined positions reads without a check"):
    val program = Files.readString(Path.of("compiler/src/test/fixed/modes/param_refinements.fixed"))
    def checks(text: String): Int =
      val fns = ir("volume", text, Mode.Default).split("\n(?=define )").filter(_.linesIterator.next().contains("voxel"))
      assert(fns.nonEmpty)
      fns.map("call [^@]*@(llvm[^(]*with|fx_abort_arith)".r.findAllIn(_).size).sum
    assertEquals(checks(program), 0)
    val open =
      compileCode(program.replace("y: u64 is row(v)", "y: u64")).diagnostics.filter(_.isError).map(_.message).distinct
    assertEquals(open, List("OutOfBounds", "Overflow").map(e => s"effect $e is not declared by voxel"))
