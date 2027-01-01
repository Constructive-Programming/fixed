package fixed.backend

/** Native runs of the diagnostic sinks and printers (`spec/diagnostics.md` Rules DG3.1–DG3.5):
  * standard error, exits, result preservation, generic values, modes, memory and `fip`.
  */
class DiagnosticsRunSuite extends munit.FunSuite, EmitHarness:

  private def diagnostics(err: String): List[String] =
    err.linesIterator.filterNot(l =>
      l.startsWith("{\"allocs\":") || l.startsWith("{\"counters\":") ||
        l.startsWith("fixed: this binary was built without counters")
    ).toList

  private val exercisedModes: List[Mode] = List(
    Mode.Default,
    Mode.NoSpecialise,
    Mode.Default.copy(fusion = false),
    Mode.Default.copy(scalar = false),
    Mode.Default.copy(ownership = false)
  )

  test("a printer first needed in an abandoned baseline version is built again for the next version"):
    val src =
      """data Pt:
        |    P(a: u64, b: String)
        |fn read(r: R is Result of (ParseError, u64)) -> u64 =
        |    let _s = inspect(Pt.P(1, "a"))
        |    match r:
        |        Parsed.Ok(v) => v
        |        Parsed.Err(_) => 0
        |fn main() -> () =
        |    let _h = read(u64.parse("3"))
        |    ()
        |""".stripMargin
    val (code, _, err) = run("diag_abandoned", src, "", Mode.Default)
    assertEquals((code, diagnostics(err)), (0, List("P(a: 1, b: \"a\")")), err)

  test("inspect, trace and interpolation print to stderr, preserve the result and allocate nothing"):
    val name = "diag_native"
    val src =
      """use std.io.Console
        |
        |data Point(x: i64, y: i64)
        |
        |fn add(a: i64, b: i64) -> i64 = a
        |
        |fn main() -> () with Console =
        |    let p = Point.Point(3, 4)
        |    trace"p = $p, y = ${p.y}, {ok}"
        |    let q = inspect(p)
        |    let s = inspect("hi")
        |    let xs = inspect([1, 2])
        |    let f = add
        |    let g = (x: i64) -> x
        |    inspect(f)
        |    inspect(g)
        |    Console.printLine(add(q.x, 0).show())
        |    ()
        |""".stripMargin
    val lines = src.linesIterator.toList
    val addLine = lines.indexWhere(_.contains("fn add(")) + 1
    val lambdaLine = lines.indexWhere(_.contains("(x: i64) -> x")) + 1
    val expected = List(
      "p = Point(x: 3, y: 4), y = 4, {ok}",
      "Point(x: 3, y: 4)",
      "\"hi\"",
      "Cons(1, Cons(2, Nil))",
      s"<fn add @ $name.fixed:$addLine>",
      s"<fn lambda @ $name.fixed:$lambdaLine>"
    )
    exercisedModes.foreach { mode =>
      val (code, out, err) = run(name, src, "", mode)
      assertEquals(code, 0, s"$mode: $err")
      assertEquals(out, "3\n", s"$mode")
      assertEquals(diagnostics(err), expected, s"$mode")
      val counts = Native.counters(err)
      assertEquals(counts.get("allocs"), counts.get("frees"), s"$mode: leak: $err")
      assertEquals(counts.get("frame_allocs"), counts.get("frame_frees"), s"$mode: frame leak: $err")
    }
    val (plainCode, plainOut, plainErr) = run(name, src, "", Mode.Default, plain = true)
    assertEquals((plainCode, plainOut), (0, "3\n"))
    assertEquals(diagnostics(plainErr), expected)

  test("generic printers print concrete cells through witnesses and unbounded immediates as raw slots"):
    val name = "diag_generic"
    val src =
      """data Point(x: i64, y: i64)
        |data Box of A:
        |    Box(value: A)
        |
        |fn showAny(x: T) -> T = inspect(x)
        |fn idList(xs: List of T) -> List of T = inspect(xs)
        |fn idBox(b: Box of T) -> Box of T = inspect(b)
        |
        |fn main() -> () =
        |    let p = Point.Point(1, 2)
        |    let a = showAny(p)
        |    let b = showAny("hi")
        |    let c = showAny(7)
        |    let l1 = idList([1, 2])
        |    let l2 = idList([p])
        |    let b1 = idBox(Box.Box(p))
        |    let b2 = idBox(Box.Box(7))
        |    ()
        |""".stripMargin
    val (codeN, _, errN) = run(s"${name}_ns", src, "", Mode.NoSpecialise, plain = true)
    assertEquals(codeN, 0, errN)
    assertEquals(
      diagnostics(errN),
      List(
        "Point(x: 1, y: 2)",
        "\"hi\"",
        "0x7",
        "Cons(0x1, Cons(0x2, Nil))",
        "Cons(Point(x: 1, y: 2), Nil)",
        "Box(value: Point(x: 1, y: 2))",
        "Box(value: 0x7)"
      )
    )
    val (codeD, _, errD) = run(s"${name}_d", src, "", Mode.Default, plain = true)
    assertEquals(codeD, 0, errD)
    assertEquals(
      diagnostics(errD),
      List(
        "Point(x: 1, y: 2)",
        "\"hi\"",
        "0x7",
        "Cons(1, Cons(2, Nil))",
        "Cons(Point(x: 1, y: 2), Nil)",
        "Box(value: Point(x: 1, y: 2))",
        "Box(value: 7)"
      )
    )

  test("a cell on a frame is printed whole where the runtime prints it, through its witness"):
    val src =
      """data V:
        |    V0
        |    V1(a: u64, b: u64)
        |
        |data P of A:
        |    P(x: A, y: A)
        |
        |fn mk(i: u64) -> V with Overflow = if i % 2 == 0: V.V0 else: V.V1(i, i + 1)
        |
        |fn first(v: V) -> u64 =
        |    match v:
        |        V.V0 => 1
        |        V.V1(a, _) => a
        |
        |rec fn walk(x: A, y: C, n: u64) -> u64 with Diverge + Overflow =
        |    trace"$x"
        |    if n == 0: 0 else: walk(x, P.P(y, y), n - 1) + 1
        |
        |fn main() -> () with Diverge + Overflow =
        |    let (v, w) = (mk(3), V.V1(8, 9))
        |    let n = walk(v, 0, 2) + first(v) + walk(w, 0, 2) + first(w)
        |    if n == 15: () else: unreachable
        |""".stripMargin
    assert(
      ir("diag_frame", src, Mode.Default.copy(flat = false)).contains("@fx_frame_alloc(ptr @fx_frame_a"),
      "`w` is not on the frame"
    )
    (exercisedModes ++ exercisedModes.map(_.copy(flat = false))).foreach { mode =>
      val (code, _, err) = run("diag_frame", src, "", mode)
      assertEquals(code, 0, s"$mode: $err")
      assertEquals(diagnostics(err), List.fill(3)("V1(3, 4)") ++ List.fill(3)("V1(8, 9)"), s"$mode")
    }

  test("unreachable keeps bare and custom messages, and interpolates them, exiting 101 in every mode"):
    val name = "diag_panic"
    val bare =
      """fn main() -> () =
        |    unreachable
        |""".stripMargin
    val custom =
      """fn main() -> () =
        |    unreachable("custom marker")
        |""".stripMargin
    val interpolated =
      """fn main() -> () =
        |    let a = 42
        |    unreachable"a = $a"
        |""".stripMargin
    val panicModes = List(Mode.Default, Mode.NoSpecialise, Mode.Default.copy(fusion = false), cellDefault)
    panicModes.foreach { mode =>
      val (c1, o1, e1) = run(name, bare, "", mode, plain = true)
      assertEquals((c1, o1), (101, ""), s"$mode")
      assert(e1.startsWith(s"fixed: panic: unreachable at $name.fixed:2:5"), e1)
      val (c2, o2, e2) = run(name, custom, "", mode, plain = true)
      assertEquals((c2, o2, e2), (101, "", "fixed: panic: custom marker\n"), s"$mode")
      val (c3, o3, e3) = run(name, interpolated, "", mode, plain = true)
      assertEquals((c3, o3, e3), (101, "", "fixed: panic: a = 42\n"), s"$mode")
    }

  test("inspect and trace build no counted cell of their own"):
    val name = "diag_memory"
    val common =
      """use std.io.Console
        |data L:
        |    E
        |    C(h: u64, t: L)
        |
        |fn first(xs: L) -> u64 =
        |    match xs:
        |        L.C(h, _) => h
        |        L.E => 0
        |
        |""".stripMargin
    val base = common +
      "fn main() -> () with Console =\n    let l = L.C(1, L.E)\n    Console.printLine(first(l).show())\n    ()\n"
    val withSinks = common +
      "fn main() -> () with Console =\n    let l = L.C(1, L.E)\n    trace\"l = $l\"\n" +
      "    Console.printLine(first(inspect(l)).show())\n    ()\n"
    List(Mode.Default, Mode.NoSpecialise).foreach { mode =>
      val (bc, bo, be) = run(s"${name}_base", base, "", mode)
      val (dc, dout, de) = run(s"${name}_sinks", withSinks, "", mode)
      assertEquals((bc, bo), (0, "1\n"), be)
      assertEquals((dc, dout), (0, "1\n"), de)
      assertEquals(diagnostics(de), List("l = C(1, E)", "C(1, E)"), s"$mode")
      val (bcounts, dcounts) = (Native.counters(be), Native.counters(de))
      assertEquals(dcounts("allocs"), bcounts("allocs"), s"$mode")
      assertEquals(dcounts("frees"), bcounts("frees"), s"$mode")
    }

  test("a fip function containing trace and inspect is checked as if they were absent, leak-free in every mode"):
    val name = "diag_fip"
    val src =
      """use std.io.Console
        |data L:
        |    E
        |    C(h: u64, t: L)
        |
        |data Wrap(value: L)
        |
        |fip fn idl(xs: L) -> L =
        |    trace"xs = $xs"
        |    inspect(xs)
        |
        |fip fn idw(w: Wrap) -> Wrap =
        |    trace"w = ${w.value}"
        |    w
        |
        |fn first(xs: L) -> u64 =
        |    match xs:
        |        L.C(h, _) => h
        |        L.E => 0
        |
        |fn main() -> () with Console =
        |    let xs = L.C(3, L.E)
        |    let ys = idl(xs)
        |    let ws = idw(Wrap.Wrap(L.C(4, L.E)))
        |    trace"ys = $ys, w = ${ws.value}"
        |    Console.printLine(first(ys).show())
        |    ()
        |""".stripMargin
    val _ = check(name, src, "3\n")
    val (code, out, err) = run(s"${name}_plain", src, "", Mode.Default, plain = true)
    assertEquals((code, out), (0, "3\n"))
    assertEquals(
      diagnostics(err),
      List("xs = C(3, E)", "C(3, E)", "w = C(4, E)", "ys = C(3, E), w = C(4, E)")
    )

  test("a printed number is written by Fixed code: a fip function may print one"):
    val name = "diag_numbers"
    val src =
      """data Wave(re: f64, im: f32, n: i64)
        |
        |fip fn seen(w: Wave) -> Wave =
        |    trace"${w.re} ${w.im} ${w.n}"
        |    inspect(w)
        |
        |fn same(x: u64) -> u64 = inspect(x)
        |
        |fn main() -> () =
        |    let _a = seen(Wave.Wave(0.1, 0.5, -9223372036854775808))
        |    let _b = seen(Wave.Wave(-1.5, 1.0, 0))
        |    let _c = inspect(123456789012345678.0)
        |    let _d = same(18446744073709551615)
        |    ()
        |""".stripMargin
    exercisedModes.foreach { mode =>
      val (code, _, err) = run(name, src, "", mode)
      assertEquals(
        (code, diagnostics(err)),
        (
          0,
          List(
            "0.1 0.5 -9223372036854775808",
            "Wave(re: 0.1, im: 0.5, n: -9223372036854775808)",
            "-1.5 1.0 0",
            "Wave(re: -1.5, im: 1.0, n: 0)",
            "1.2345678901234568e+17",
            "18446744073709551615"
          )
        ),
        s"$mode"
      )
      val counts = Native.counters(err)
      assertEquals(counts("allocs"), counts("frees"), s"$mode")
    }

  test("the runtimes and the GPU launcher use no format or number parser of C"):
    val banned = "\\b(\\w*printf|\\w*scanf|strto\\w+|atof)\\s*\\(".r
    val sources = List("fixed_rt.c", "fixed_rt_gpu.cpp", "fixed_rt_shared.h").map(Backend.runtimeText) :+
      Gpu.hostSource(Array.emptyByteArray)
    assertEquals(sources.flatMap(banned.findAllIn(_).toList), Nil)

  test("a program's own inspect and trace are ordinary functions and write nothing to stderr"):
    val name = "diag_shadow"
    val src =
      """use std.io.Console
        |fn inspect(x: i64) -> i64 = x
        |fn trace(s: String) -> i64 = 7
        |fn main() -> () with Console =
        |    let y = inspect(4)
        |    let z = trace("literal {missing}")
        |    Console.printLine(y.show())
        |    ()
        |""".stripMargin
    val (code, out, err) = run(name, src, "", Mode.Default, plain = true)
    assertEquals((code, out), (0, "4\n"))
    assertEquals(diagnostics(err), Nil)
