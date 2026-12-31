package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.compileCode
import fixed.diagnostics.DiagCode
import munit.FunSuite

/** What a step of an `unfold` keeps of the integers in its seed (`UnfoldBounds`), and where that induction ends: no
  * checked arithmetic loses its effect where a step may overflow.
  */
class UnfoldBoundsSuite extends FunSuite, TyperTestSupport:

  private def errors(source: String): List[(DiagCode, String)] =
    compileCode(source).diagnostics.filter(_.isError).map(d => d.code -> d.message)

  private val branches =
    "data Branches:\n    Answer(value: u32)\n    Split(left: Branches, right: Branches)\n\n"

  private def treeStep(body: => String) =
    branches + "fn countTrees(n: u32) -> u32 =\n" +
      "    Branches.unfoldN(35, (n, 1 is u32), Branches.Answer(0), (state, build) ->\n" +
      "        let (keys, slots) = state\n" + body +
      "    ).fold((v) -> v, (a, b) -> a.wrappingAdd(b))\n"

  private val bstBody =
    "        if keys == 0: Branches.Answer(1)\n" +
      "        else:\n" +
      "            if slots == 0: Branches.Answer(0)\n" +
      "            else: Branches.Split(build((keys - 1, slots + 1)), build((keys, slots - 1)))\n"

  test("bounded unfoldN: a tuple component slots <= 1 + 1 * 34 proves slots + 1 fits u32"):
    assertEquals(errors(treeStep(bstBody)), Nil)

  test("bounded unfoldN: a large initial component keeps the Overflow of slots + 1"):
    val big = branches + "fn countTrees(n: u32) -> u32 =\n" +
      "    Branches.unfoldN(35, (n, 4294967290 is u32), Branches.Answer(0), (state, build) ->\n" +
      "        let (keys, slots) = state\n" + bstBody +
      "    ).fold((v) -> v, (a, b) -> a.wrappingAdd(b))\n"
    val found = errors(big)
    assert(found.exists((code, msg) => code == DiagCode.E080 && msg.contains("Overflow")), found)

  test("bounded unfoldN: a tuple seed keeps keys <= n and slots <= 35"):
    val s = typedUnit(treeStep(bstBody))
    val shown = s.known.unfoldBounds.values.flatten.map { b =>
      def code(t: Tree) = t match
        case Trees.Ident(n, _)  => n
        case Trees.IntLit(v, _) => v.toString
        case _                  => "?"
      val steps = b.limit.fold("")((t, _) => s" + ${b.rise} * (${code(t)} - 1)")
      s"${b.path} ${b.op} ${b.base.fold(_.toString, (t, _) => code(t))}$steps"
    }.toSet
    assertEquals(
      shown,
      Set(".0 Le n", ".0 Ge n + -1 * (35 - 1)", ".1 Le 1 + 1 * (35 - 1)", ".1 Ge 1 + -1 * (35 - 1)")
    )

  test("bounded unfoldN: a symbolic limit and a non-increasing component keep c <= x0"):
    val src =
      "data Path:\n    End(value: u32)\n    Frame(value: u32, rest: Path)\n\n" +
        "fn bounded(depth: u32) -> u32 =\n" +
        "    Path.unfoldN(depth.toU64() + 1, 12 is u32, Path.End(0), (remaining, build) ->\n" +
        "        if remaining == 0: Path.End(0)\n" +
        "        else:\n" +
        "            let extra = remaining + 100\n" +
        "            Path.Frame(extra, build(remaining - 1))\n" +
        "    ).fold((v) -> v, (a, b) -> a.wrappingAdd(b))\n"
    assertEquals(errors(src), Nil)
  test("bounded unfoldN: a shadowing tuple binding resolves its initialiser in the outer scope"):
    val src = branches + "fn shadow(n: u32) -> u32 =\n" +
      "    Branches.unfoldN(35, (n, 1 is u32), Branches.Answer(0), (state, build) ->\n" +
      "        let (state, extra) = state\n" +
      "        if state == 0: Branches.Answer(1)\n" +
      "        else:\n" +
      "            let next = state - 1\n" +
      "            Branches.Split(build((next, extra)), build((next, extra)))\n" +
      "    ).fold((v) -> v, (a, b) -> a.wrappingAdd(b))\n"
    assertEquals(errors(src), Nil)

  test("bounded unfoldN: a symbolic bounded limit with a positive step proves slots + 1 fits"):
    val src = branches +
      "fn limited(n: u32, k: u32) -> u32 =\n" +
      "    if k <= 10 && n <= 100:\n" +
      "        Branches.unfoldN(n.toU64(), (k, 1 is u32), Branches.Answer(0), (state, build) ->\n" +
      "            let (keys, slots) = state\n" +
      "            if keys == 0: Branches.Answer(1)\n" +
      "            else:\n" +
      "                let next = slots + 1\n" +
      "                Branches.Split(build((keys.wrappingSub(1), next)), build((keys, next)))\n" +
      "        ).fold((v) -> v, (a, b) -> a.wrappingAdd(b))\n" +
      "    else: 0\n"
    assertEquals(errors(src), Nil)

  test("bounded unfoldN: a function that makes the next seed is read with what it is passed"):
    def count(first: String, twice: String) =
      s"""${branches}fn inner(x: u32, keys: u32) -> (u32, u32) = $twice
         |fn made(slots: u32, y: u32) -> (u32, u32) =
         |    let keys = slots
         |    inner(y, keys)
         |fn count(n: u32) -> u32 =
         |    Branches.unfoldN(35, (n, $first is u32), Branches.Answer(0), (state, build) ->
         |        let (keys, slots) = state
         |        if keys == 0: Branches.Answer(0)
         |        else: Branches.Split(build(made(keys, slots + 1)), build(made(keys, slots + 1)))
         |    ).fold((v) -> v, (a, b) -> a.wrappingAdd(b))
         |""".stripMargin
    assertEquals(errors(count("1", "(keys, x)")), Nil)
    assertEquals(errors(count("4294967290", "(keys, 1 is u32)")), Nil)
    List(count("4294967290", "(keys, x)"), count("1", "(x, keys)")).foreach { p =>
      val found = errors(p)
      assert(found.exists((code, msg) => code == DiagCode.E080 && msg.contains("Overflow")), s"$p $found")
    }

  private val chain =
    "data Chain:\n    End(value: u32)\n    Next(value: u32, rest: Chain)\n\n"

  test("bounded unfoldN: a limit at the type maximum does not prove c + 1 fits, so Overflow stays"):
    val src = chain + "fn huge() -> u32 =\n" +
      "    Chain.unfoldN(4294967295, 1 is u32, Chain.End(0), (k, build) ->\n" +
      "        if k == 0: Chain.End(0)\n" +
      "        else: Chain.Next(k + 1, build(k + 1))\n" +
      "    ).fold((v) -> v, (v) -> v, (a, b) -> a.wrappingAdd(b))\n"
    val found = errors(src)
    assert(found.exists((code, msg) => code == DiagCode.E080 && msg.contains("Overflow")), found)

  test("bounded unfoldN: a wrapping transition is not trusted, so a checked + keeps Overflow"):
    val src = chain + "fn wrapped() -> u32 =\n" +
      "    Chain.unfoldN(35, 1 is u32, Chain.End(0), (k, build) ->\n" +
      "        if k == 0: Chain.End(0)\n" +
      "        else:\n" +
      "            let n = k + 1\n" +
      "            Chain.Next(n, build(k.wrappingAdd(1)))\n" +
      "    ).fold((v) -> v, (v) -> v, (a, b) -> a.wrappingAdd(b))\n"
    val found = errors(src)
    assert(found.exists((code, msg) => code == DiagCode.E080 && msg.contains("Overflow")), found)

  test("a seed that stays where it starts is found so in each round, also where one bound would give the other"):
    val src = chain + "fn stays() -> u32 =\n" +
      "    Chain.unfoldN(9, 1 is u32, Chain.End(0), (k, build) ->\n" +
      "        if k == 0: Chain.Next(0, build(k.wrappingAdd(1)))\n" +
      "        else: Chain.Next(100 / k, build(k))\n" +
      "    ).fold((v) -> v, (a, b) -> a.wrappingAdd(b))\n"
    assertEquals(errors(src), Nil)

  private val board =
    "data Board:\n    State(rows: u32, cols: u32, left: u32, right: u32, bit: u32)\n\n" +
      "fn available(s: Board) -> bool with DivideByZero =\n" +
      "    (s.cols / s.bit) % 2 == 0 && (s.left / s.bit) % 2 == 0 && (s.right / s.bit) % 2 == 0\n\n" +
      "fn place(s: Board) -> Board with Overflow =\n" +
      "    Board.State(s.rows - 1, s.cols + s.bit, (s.left + s.bit) * 2, (s.right + s.bit) / 2, 1)\n\n" +
      "fn skip(s: Board) -> Board with Overflow =\n" +
      "    Board.State(s.rows, s.cols, s.left, s.right, s.bit * 2)\n\n" +
      "data Moves:\n    Done(count: u32)\n    Forced(next: Moves)\n    Either(take: Moves, pass: Moves)\n\n"

  private def queens(row: String) =
    board + s"fn queens(rows: u32, cols: u32, left: u32, right: u32) -> u32$row =\n" +
      "    Moves.unfoldN(171, Board.State(rows, cols, left, right, 1), Moves.Done(0), (s, build) ->\n" +
      "        if s.rows == 0: Moves.Done(1)\n" +
      "        else:\n" +
      "            if s.bit == 8192: Moves.Done(0)\n" +
      "            else:\n" +
      "                if available(s): Moves.Either(build(place(s)), build(skip(s)))\n" +
      "                else: Moves.Forced(build(skip(s)))\n" +
      "    ).fold((v) -> v, (v) -> v, (a, b) -> a.wrappingAdd(b))\n"

  test("a seed that the step finds smaller, by a comparison, never passes its start"):
    def walk(next: String, up: String) =
      s"""fn upTo(max: u64) -> cap of u64 =
         |    prop inside: Self <= max
         |data Path:
         |    First(at: u64)
         |    Up(twice: u64, rest: Path)
         |fn walk(i: u64 is upTo(1000), next: u64 -> u64) -> u64 with Diverge =
         |    Path.unfold(i, (c, build) ->
         |        let p = $next
         |        $up
         |    ).fold((a) -> a, (t, r) -> t.wrappingAdd(r))
         |""".stripMargin
    val stays = List(
      walk("next(c)", "if p < c: Path.Up(c * 2, build(p)) else: Path.First(c)"),
      walk("next(c)", "if c <= p: Path.First(c) else: Path.Up(c * 2, build(p))"),
      walk("next(c)", "if p < c && p > 3: Path.Up(c * 2, build(p)) else: Path.First(c)"),
      walk("next(c)", "if p < c: Path.Up(c * 2, build(p)) else: Path.Up(c, build(c))")
    )
    stays.foreach(p => assertEquals(errors(p), Nil, p))
    val mayPass = List(
      walk("next(c)", "if p != c: Path.Up(c * 2, build(p)) else: Path.First(c)"),
      walk("next(c)", "if p > c: Path.Up(c * 2, build(p)) else: Path.First(c)"),
      walk("next(c)", "if p < 5000: Path.Up(c * 2, build(p)) else: Path.First(c)"),
      walk("next(c)", "if p < c: Path.Up(c * 2, build(next(p))) else: Path.First(c)"),
      walk("next(c)", "if p < c: Path.Up(c * 2, build(p)) else: Path.Up(c, build(p))"),
      walk("next(c)", "if p < c || c == 7: Path.Up(c * 2, build(p)) else: Path.First(c)")
    )
    mayPass.foreach(p =>
      assert(errors(p).exists((code, m) => code == DiagCode.E080 && m.contains("Overflow")), s"$p ${errors(p)}")
    )

  private object Folded:
    def walk(step: String, folded: String = "(a) -> a, (t, r) -> r", form: String = "unfold(i, ") =
      s"""fn upTo(max: u64) -> cap of u64 =
         |    prop inside: Self <= max
         |data Path:
         |    First(at: u64)
         |    Up(other: u64, rest: Path)
         |fn walk(i: u64 is upTo(1000), next: u64 -> u64) -> u64 is upTo(1000) with Diverge =
         |    Path.$form(c, build) ->
         |        let p = next(c)
         |        $step
         |    ).fold($folded)
         |""".stripMargin
    val usual = "if p < c: Path.Up(p, build(p)) else: Path.First(c)"
    val bounded = "unfoldN(9, i, Path.First(7), "

  test("the fold of an unfold has a refinement that each leaf and each function of the fold keep"):
    import Folded.*
    val keeps = List(
      walk(usual),
      walk(usual, "(a) -> a, (t, r) -> if t < r: t else: r"),
      walk(usual, "(a) -> a / 2, (t, r) -> 3"),
      walk("if p < c: Path.Up(5000, build(p)) else: Path.First(c)"),
      walk("if p < c: build(p) else: Path.First(c)"),
      walk(usual, form = bounded)
    )
    keeps.foreach(p => assertEquals(errors(p), Nil, p))

  test("the fold of an unfold has no refinement that a leaf or a function of the fold breaks"):
    import Folded.*
    val breaks = List(
      walk("if p < c: Path.Up(p, build(p)) else: Path.First(p)"),
      walk("if p < c: Path.Up(p, build(p)) else if p == 5: Path.First(c) else: Path.First(1001)"),
      walk("if p != c: Path.Up(1, build(p)) else: Path.First(c)"),
      walk("if p < c: Path.Up(5000, build(p)) else: Path.First(c)", "(a) -> a, (t, r) -> t"),
      walk(usual, "(a) -> a, (t, r) -> r.wrappingAdd(1)"),
      walk(usual, "(a) -> 1001, (t, r) -> r"),
      walk("if p < c: Path.Up(p, build(p)) else: other").replace("next: u64 -> u64)", "next: u64 -> u64, other: Path)"),
      walk(usual, form = "unfoldN(9, i, Path.First(1001), ")
    )
    breaks.foreach(p => assertEquals(errors(p).map(_._1).distinct, List(DiagCode.E107), p))

  test("a seed that goes to a remainder stays below the divisor, by the laws of `Integral`"):
    def randoms(ty: String, first: String, next: String) =
      s"""fn randoms(n: u64, start: $ty) -> List of $ty =
         |    List.unfoldN(n, $first is $ty, List.Nil, (x, build) ->
         |        let next = $next
         |        List.Cons(next, build(next)))
         |""".stripMargin
    val fits = List(
      randoms("u32", "17", "(x * 25173 + 13849) % 65521"),
      randoms("i32", "17", "(x * 25173 + 13849) % 65521"),
      randoms("i32", "17", "(x * 25173 - 13849) % 65521")
    )
    fits.foreach(p => assertEquals(errors(p), Nil, p))
    val may = List(
      randoms("u32", "17", "(x * 65600 + 13849) % 65521"),
      randoms("u32", "4000000000", "(x * 25173 + 13849) % 65521"),
      randoms("u32", "start", "(x * 25173 + 13849) % 65521"),
      randoms("u32", "17", "(x * 25173 + 13849) % 65521 + x"),
      randoms("u32", "17", "(x - 1) % 65521")
    )
    may.foreach(p =>
      assert(errors(p).exists((code, m) => code == DiagCode.E080 && m.contains("Overflow")), s"$p ${errors(p)}")
    )

  test("bounded unfoldN: a data seed keeps s.bit >= 1, discharging available's DivideByZero"):
    assertEquals(errors(queens(" with Overflow")), Nil)

  test("bounded unfoldN: real overflow in place is still checked, not unsafely discharged"):
    val found = errors(queens(" with DivideByZero"))
    assert(found.exists((code, msg) => code == DiagCode.E080 && msg.contains("Overflow")), found)
