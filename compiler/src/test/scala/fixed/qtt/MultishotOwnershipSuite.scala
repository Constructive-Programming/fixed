package fixed.qtt

import fixed.compileCode
import fixed.diagnostics.DiagCode
import fixed.driver.CompilationUnit

/** Ownership safety across multi-shot effect operations (`docs/plans/resource-ownership.md`). */
class MultishotOwnershipSuite extends munit.FunSuite:

  private val prelude =
    "use std.io.Console\n" +
      "multishot effect Choice:\n    fn choose() -> bool\n" +
      "multishot effect Pulse:\n    fn pulse() -> ()\n" +
      "effect Search:\n" +
      "    linear fn visited() -> ()\n" +
      "    affine fn hint() -> u64\n" +
      "    multishot fn choose() -> bool\n" +
      "    fn defaultAffine() -> u64\n" +
      "    fn prune() -> !\n" +
      "data Handle:\n    Handle(n: u64)\n" +
      "Handle satisfies Resource of Console:\n    fn release = ()\n" +
      "data Token:\n    Token(n: u64)\n" +
      "Token satisfies AffineResource\n"

  private def compile(code: String): CompilationUnit = compileCode(prelude + code)

  private def errors(u: CompilationUnit): List[DiagCode] = u.diagnostics.filter(_.isError).map(_.code)

  test("an owned Resource live across a multi-shot operation is E072"):
    val u = compile(
      "fn f() -> () with Console + Choice =\n    let h = Handle.Handle(1)\n" +
        "    let _ = Choice.choose()\n    h.release()\n"
    )
    assertEquals(errors(u), List(DiagCode.E072))

  test("an owned AffineResource live across a multi-shot operation is E072"):
    val u = compile(
      "fn f() -> Token with Choice =\n    let t = Token.Token(1)\n" +
        "    let _ = Choice.choose()\n    t\n"
    )
    assertEquals(errors(u), List(DiagCode.E072))

  test("an owned Resource live across a helper call with a multi-shot effect row is E072"):
    val u = compile(
      "fn helper() -> () with Choice = let _ = Choice.choose()\n" +
        "fn f() -> () with Console + Choice =\n    let h = Handle.Handle(1)\n    helper()\n    h.release()\n"
    )
    assertEquals(errors(u), List(DiagCode.E072))

  test("a live Resource across a linear or affine operation of a mixed effect stays allowed"):
    val linear = compile(
      "fn f() -> () with Console + Search =\n    let h = Handle.Handle(1)\n" +
        "    Search.visited()\n    h.release()\n"
    )
    assertEquals(errors(linear), Nil)
    val affine = compile(
      "fn f() -> u64 with Console + Search =\n    let h = Handle.Handle(1)\n" +
        "    let n = Search.hint()\n    h.release()\n    n\n"
    )
    assertEquals(errors(affine), Nil)

  test("a live Resource across a multi-shot operation of a mixed effect is E072"):
    val u = compile(
      "fn f() -> () with Console + Search =\n    let h = Handle.Handle(1)\n" +
        "    let _ = Search.choose()\n    h.release()\n"
    )
    assertEquals(errors(u), List(DiagCode.E072))

  test("a live Resource across a helper with the mixed Search effect row is E072"):
    val u = compile(
      "fn helper() -> () with Search = Search.visited()\n" +
        "fn f() -> () with Console + Search =\n    let h = Handle.Handle(1)\n    helper()\n    h.release()\n"
    )
    assertEquals(errors(u), List(DiagCode.E072))

  test("a polymorphic function holding an owner across a multi-shot operation rejects resource instantiation"):
    val hold = "fn hold(x: T) -> T with Choice =\n    let _ = Choice.choose()\n    x\n"
    val bad = compile(hold + "fn bad(h: Handle) -> Handle with Choice = hold(h)\n")
    assertEquals(errors(bad), List(DiagCode.E072))
    val ok = compile(hold + "fn ok() -> u64 with Choice = hold(4)\n")
    assertEquals(errors(ok), Nil)
    assertEquals(
      OwnershipTable.of(ok).summaryOf(ok.symbols.scope("hold")).map(_.params.map(_.mode)),
      Some(List(ParamMode.Duplicate))
    )

  test("resources acquired and released before or after a multi-shot operation stay allowed"):
    val before = compile(
      "fn before() -> () with Console + Choice =\n    let h = Handle.Handle(1)\n" +
        "    h.release()\n    let _ = Choice.choose()\n"
    )
    assertEquals(errors(before), Nil)
    val after = compile(
      "fn after(c: bool) -> () with Console + Choice =\n    let _ = Choice.choose()\n" +
        "    if c:\n        let h = Handle.Handle(1)\n        h.release()\n    else:\n        ()\n"
    )
    assertEquals(errors(after), Nil)

  test("a borrowed resource parameter read across a multi-shot operation stays allowed"):
    val u = compile(
      "fn borrow(h: Handle) -> u64 with Choice =\n    let _ = Choice.choose()\n    h.n\n"
    )
    assertEquals(errors(u), Nil)

  test("a borrowed resource captured by an escaping closure is still E085"):
    val u = compile("fn escape(h: Handle) -> () -> u64 = () -> h.n\n")
    assertEquals(errors(u), List(DiagCode.E085))

  test("a borrowed resource captured in an escaping continuation is E085"):
    val u = compile(
      "fn apply(g: () -> bool) -> bool = g()\n" +
        "fn step() -> bool with Choice =\n    let _ = Choice.choose()\n    true\n" +
        "fn f(h: Handle) -> bool =\n    handle (step() && h.n == 0):\n" +
        "        Choice.choose() =>\n            let k = () -> resume(true)\n            apply(k)\n"
    )
    assertEquals(errors(u), List(DiagCode.E085))

  test("an owned value that waits for a later operand is live across the multi-shot operation in it"):
    val two =
      "data Two of A:\n    Two(a: A, b: A)\nfn look(h: Handle) -> bool with Choice = Choice.choose() || h.n == 0\n"
    val held = List(
      "fn f() -> Two of Handle with Choice = Two.Two(Handle.Handle(1), Handle.Handle(if Choice.choose(): 1 else: 2))",
      "fn f() -> Two of Handle with Choice =\n    let x = Handle.Handle(1)\n    Two.Two(x, Handle.Handle(if Choice.choose(): 1 else: 2))",
      "fn f() -> bool with Choice + Console = look(Handle.Handle(1))"
    )
    for src <- held do assertEquals(errors(compile(two + src + "\n")), List(DiagCode.E072), src)
    val plain = "fn f() -> Two of u64 with Choice = Two.Two(1, if Choice.choose(): 1 else: 2)\n"
    assertEquals(errors(compile(two + plain)), Nil)

  test("a generic function refuses a multi-shot effect only where the value it holds is an owner"):
    val gen = "data Two of A:\n    Two(a: A, b: A)\nfn gen(f: () -> B) -> Two of B = Two.Two(f(), f())\n" +
      "fn pick(f: () -> B) -> Two of B with Choice = Two.Two(f(), if Choice.choose(): f() else: f())\n" +
      "fn via(f: () -> B) -> Two of B = gen(f)\n"
    def use(call: String, of: String) = errors(compile(gen + s"fn f() -> Two of $of with Choice + Console = $call\n"))
    val number = "() -> if Choice.choose(): 1 else: 2"
    val handle = "() -> Handle.Handle(if Choice.choose(): 1 else: 2)"
    for f <- List("gen", "via") do
      assertEquals(use(s"$f($number)", "u64"), Nil, f)
      assertEquals(use(s"$f($handle)", "Handle"), List(DiagCode.E072), f)
    assertEquals(use("pick(() -> 1)", "u64"), Nil)
    assertEquals(use("pick(() -> Handle.Handle(1))", "Handle"), List(DiagCode.E085))

  test("resource behavior across an ordinary effect stays unchanged"):
    val u = compile(
      "effect Ask:\n    fn ask() -> u64\n" +
        "fn f() -> () with Console + Ask =\n    let h = Handle.Handle(1)\n" +
        "    let _ = Ask.ask()\n    h.release()\n"
    )
    assertEquals(errors(u), Nil)

  test("an owned resource held across a row-variable callback rejects multishot instantiation"):
    val hold = "fn hold(consume h: Handle, g: () -> ()) -> Handle with Console =\n    g()\n    h\n"
    val bad = compile(
      hold + "fn bad() -> () with Console + Pulse =\n" +
        "    let h = hold(Handle.Handle(1), () -> Pulse.pulse())\n    h.release()\n"
    )
    assertEquals(errors(bad), List(DiagCode.E072), bad.diagnostics.toString)
    val msg = bad.diagnostics.find(_.code == DiagCode.E072).map(_.message).getOrElse("")
    assert(msg.contains("an unnamed row variable"), msg)
    assert(!msg.contains("``"), msg)
    val ok = compile(
      hold + "fn ok() -> () with Console =\n" +
        "    let h = hold(Handle.Handle(1), () -> Console.printLine(\"hi\"))\n    h.release()\n"
    )
    assertEquals(errors(ok), Nil, ok.diagnostics.toString)

  test("an explicit row variable keeps the non-multishot requirement"):
    val hold =
      "fn hold(consume h: Handle, g: () -> () with E) -> Handle with Console + E =\n    g()\n    h\n"
    val bad = compile(
      hold + "fn bad() -> () with Console + Pulse =\n" +
        "    let h = hold(Handle.Handle(1), () -> Pulse.pulse())\n    h.release()\n"
    )
    assertEquals(errors(bad), List(DiagCode.E072), bad.diagnostics.toString)
    val ok = compile(
      hold + "fn ok() -> () with Console =\n" +
        "    let h = hold(Handle.Handle(1), () -> Console.printLine(\"hi\"))\n    h.release()\n"
    )
    assertEquals(errors(ok), Nil, ok.diagnostics.toString)

  test("a function with a row variable still declares concrete resource cleanup effects"):
    val u = compile(
      "fn badCleanup(consume h: Handle, g: () -> () with E) -> () with E =\n    g()\n    ()\n"
    )
    assertEquals(errors(u), List(DiagCode.E080), u.diagnostics.toString)

  test("the non-multishot row variable requirement propagates through forwarding functions"):
    val wrap =
      "fn hold(consume h: Handle, g: () -> ()) -> Handle with Console =\n    g()\n    h\n" +
        "fn wrap(g: () -> ()) -> Handle with Console = hold(Handle.Handle(1), g)\n"
    val bad = compile(
      wrap + "fn bad() -> () with Console + Pulse =\n" +
        "    let h = wrap(() -> Pulse.pulse())\n    h.release()\n"
    )
    assertEquals(errors(bad), List(DiagCode.E072), bad.diagnostics.toString)
    val ok = compile(
      wrap + "fn ok() -> () with Console =\n" +
        "    let h = wrap(() -> Console.printLine(\"hi\"))\n    h.release()\n"
    )
    assertEquals(errors(ok), Nil, ok.diagnostics.toString)

  test("a resource owned outside a local handle and only borrowed inside it stays allowed"):
    val u = compile(
      "fn readUnder(h: Handle) -> bool with Choice =\n    let _ = Choice.choose()\n    h.n == 0\n" +
        "fn ok() -> u64 with Console =\n    let h = Handle.Handle(1)\n" +
        "    let r = handle readUnder(h):\n        Choice.choose() => resume(true) && resume(false)\n" +
        "    h.release()\n    if r: 1 else: 0\n"
    )
    assertEquals(errors(u), Nil)

  test("a resource owned outside a local handle and moved inside its subject is E072"):
    val u = compile(
      "fn bad() -> bool with Console + Choice =\n    let h = Handle.Handle(1)\n" +
        "    let r = handle (if Choice.choose():\n        h.release()\n        true\n    else:\n        h.release()\n        false):\n" +
        "        Choice.choose() => resume(true)\n    r\n"
    )
    assertEquals(errors(u), List(DiagCode.E072), u.diagnostics.toString)

  test("a resource owned outside an escaping handle and only borrowed inside it is E085"):
    val u = compile(
      "fn apply(g: () -> bool) -> bool = g()\n" +
        "fn f() -> bool with Console + Choice =\n    let h = Handle.Handle(1)\n" +
        "    let r = handle (Choice.choose() && h.n == 0):\n" +
        "        Choice.choose() =>\n            let k = () -> resume(true)\n            apply(k)\n" +
        "    h.release()\n    r\n"
    )
    assertEquals(errors(u), List(DiagCode.E085))

  test("nested/container owned resources live across a multi-shot operation are E072"):
    val box = "data Box:\n    Box(h: Handle)\n"
    val genericBox = "data Box of T:\n    Box(v: T)\n"
    def across(decl: String, value: String): CompilationUnit =
      compile(
        decl + s"fn f() -> () with Console + Choice =\n    let x = $value\n" +
          "    let _ = Choice.choose()\n    ()\n"
      )
    for (decl, tpe, value) <- List(
        ("", "List of Handle", "List.Cons(Handle.Handle(1), List.Nil)"),
        (box, "Box", "Box.Box(Handle.Handle(1))"),
        ("", "(u64, Handle)", "(1, Handle.Handle(1))"),
        (genericBox, "Box of Handle", "Box.Box(Handle.Handle(1))")
      )
    do
      val u = across(decl, value)
      assertEquals(errors(u), List(DiagCode.E072), s"$tpe: ${u.diagnostics}")
    val ok = compile(
      genericBox + "fn mk() -> Box of u64 = Box.Box(7)\n" +
        "fn f() -> () with Choice =\n    let x = mk()\n    let _ = Choice.choose()\n    ()\n"
    )
    assertEquals(errors(ok), Nil, ok.diagnostics.toString)

  test("nested/container owned resources held across a row-variable callback reject multishot instantiation"):
    val box = "data Box:\n    Box(h: Handle)\n"
    val genericBox = "data Box of T:\n    Box(v: T)\n"
    def held(decl: String, tpe: String, value: String): CompilationUnit =
      compile(
        decl +
          s"fn hold(consume x: $tpe, g: () -> ()) -> $tpe with Console =\n    g()\n    x\n" +
          s"fn bad() -> () with Console + Pulse =\n    let x = hold($value, () -> Pulse.pulse())\n    ()\n"
      )
    for (decl, tpe, value) <- List(
        ("", "List of Handle", "List.Cons(Handle.Handle(1), List.Nil)"),
        (box, "Box", "Box.Box(Handle.Handle(1))"),
        ("", "(u64, Handle)", "(1, Handle.Handle(1))"),
        (genericBox, "Box of Handle", "Box.Box(Handle.Handle(1))")
      )
    do
      val u = held(decl, tpe, value)
      assertEquals(errors(u), List(DiagCode.E072), s"$tpe: ${u.diagnostics}")
      assert(!u.diagnostics.exists(_.message.contains("``")), u.diagnostics.toString)
    val ok = compile(
      genericBox +
        "fn hold(consume x: Box of u64, g: () -> ()) -> Box of u64 =\n    g()\n    x\n" +
        "fn ok() -> () with Pulse =\n    let x = hold(Box.Box(7), () -> Pulse.pulse())\n    ()\n"
    )
    assertEquals(errors(ok), Nil, ok.diagnostics.toString)
