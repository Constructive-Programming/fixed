package fixed.backend

import fixed.cli.{CliParser, Command, Commands}

/** Positive, negative, IR and differential tests for bounded recursive inlining and dominating pure-call sharing
  * ([[RecursiveInline]], `--no-recursive-inline`).
  */
class RecursiveInlineSuite extends munit.FunSuite, EmitHarness:

  private val noInline: Mode = Mode.Default.copy(recursiveInline = false)
  private val diffModes: List[Mode] =
    List(Mode.Default, noInline, Mode.Default.copy(parallel = false), noInline.copy(parallel = false))

  private def analysed(src: String, mode: Mode): Analysed =
    Backend.analyse(
      Native.compiled("<unit>", src),
      budget = mode.budget,
      ownership = mode.ownership,
      fusion = mode.fusion,
      scalar = mode.scalar,
      steps = mode.steps,
      flat = mode.flat,
      recursiveInline = mode.recursiveInline
    ).fold(ds => fail(s"lowering failed: $ds"), identity)

  private def assertWellFormed(a: Analysed): Unit =
    a.fns.foreach { f =>
      val binders = f.params.map(_.name) ++ Core.lets(f.body).map(_._1.name)
      assertEquals(binders.distinct.size, binders.size, s"duplicate binder in `${f.name}`")
      assert(
        f.body.freeVars.subsetOf(f.params.toSet),
        s"unbound vars in `${f.name}`: ${f.body.freeVars -- f.params.toSet}"
      )
      assert(Core.returnsAs(f.body, f.ret), s"mismatched return shape in `${f.name}`")
    }

  private def selfCalls(f: Fn): Int =
    Core.lets(f.body).count { case (_, Rhs.Call(g, _, false)) => g == f.name; case _ => false }

  private def fnByPrefix(a: Analysed, prefix: String): Fn =
    a.fns.find(f => f.name == prefix || f.name.startsWith(prefix)).getOrElse(
      fail(s"missing function `$prefix` in ${a.fns.map(_.name)}")
    )

  test("CLI parser accepts --no-recursive-inline and rejects values on it"):
    CliParser.parse(List("compile", "a.fixed", "-o", "a.ll", "--no-recursive-inline")) match
      case Right(Command.Compile(_, _, opts)) => assertEquals(opts.mode.recursiveInline, false)
      case other                              => fail(s"unexpected: $other")
    CliParser.parse(List("ship", "a.fixed", "-o", "a", "--no-recursive-inline")) match
      case Right(Command.Ship(_, _, _, _, opts)) => assertEquals(opts.mode.recursiveInline, false)
      case other                                 => fail(s"unexpected: $other")
    assert(CliParser.parse(List("compile", "a.fixed", "-o", "a.ll", "--no-recursive-inline=true")).isLeft)

  List[(String, Mode => Boolean)](
    "--no-loans" -> (_.loans),
    "--no-frame-reuse" -> (_.frameReuse),
    "--no-local-clauses" -> (_.localClauses)
  ).foreach { (flag, on) =>
    test(s"$flag turns off one setting of the build mode, and takes no value"):
      def mode(flags: String*) = CliParser.parse(List("ship", "a.fixed", "-o", "a") ++ flags).map {
        case Command.Ship(_, _, _, _, opts) => opts.mode
        case other                          => fail(s"unexpected: $other")
      }
      assertEquals(mode().map(on), Right(true))
      assertEquals(mode(flag).map(on), Right(false))
      assertEquals(Commands.modeOf(List(flag))._1, mode(flag).fold(e => fail(s"$e"), identity))
      assert(mode(s"$flag=true").isLeft)
  }

  test(
    "positive: ordinary binary recursion (fib) expands within budget, shares calls, preserves parallel fork and output"
  ):
    val src = header +
      """rec fn fib(n: u32) -> u32 =
        |    if n < 2: n
        |    else: fib(n - 1).wrappingAdd(fib(n - 2))
        |
        |fn main() -> () with Console =
        |    Console.printLine(fib(0).show())
        |    Console.printLine(fib(1).show())
        |    Console.printLine(fib(2).show())
        |    Console.printLine(fib(3).show())
        |    Console.printLine(fib(4).show())
        |    Console.printLine(fib(10).show())
        |    Console.printLine(fib(20).show())
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    val off = analysed(src, noInline)
    assertWellFormed(on)
    val fibOn = fnByPrefix(on, "fib")
    val fibOff = fnByPrefix(off, "fib")
    assert(Core.lets(fibOn.body).size > Core.lets(fibOff.body).size, "expected fib to expand")
    assert(Core.lets(fibOn.body).size <= RecursiveInline.maxExpandedLets, "exceeded code-growth cap")
    assert(Forks.hasSelfFork(fibOn), "expected parallel fork site to remain recognizable")
    val llvm = ir("ri_fib", src, Mode.Default)
    assert(llvm.contains("call i64 @fx_fork("), "expected parallel fork in LLVM IR")
    val _ = check("ri_fib", src, "0\n1\n1\n2\n3\n55\n6765\n", in = diffModes)

  test("positive: checked-overflow binary recursion (trees) expands, shares (k-1, s), and matches Catalan numbers"):
    val src = header +
      """rec fn trees(keys: u32, slots: u32) -> u32 with Overflow =
        |    if keys == 0: 1
        |    else:
        |        if slots == 0: 0
        |        else: trees(keys - 1, slots + 1) + trees(keys, slots - 1)
        |
        |fn main() -> () with Console + Overflow =
        |    Console.printLine(trees(0, 1).show())
        |    Console.printLine(trees(1, 1).show())
        |    Console.printLine(trees(2, 1).show())
        |    Console.printLine(trees(3, 1).show())
        |    Console.printLine(trees(4, 1).show())
        |    Console.printLine(trees(8, 1).show())
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    val off = analysed(src, noInline)
    assertWellFormed(on)
    val tOn = fnByPrefix(on, "trees")
    val tOff = fnByPrefix(off, "trees")
    assert(Core.lets(tOn.body).size > Core.lets(tOff.body).size, "expected trees to expand")
    assert(Core.lets(tOn.body).size <= RecursiveInline.maxExpandedLets)
    assert(Forks.hasSelfFork(tOn), "expected trees fork site preserved")
    val llvm = ir("ri_trees", src, Mode.Default)
    assert(llvm.contains("@llvm.uadd.with.overflow.i32"), "checked overflow must be preserved")
    val _ = check("ri_trees", src, "1\n1\n2\n5\n14\n1430\n", in = diffModes)

  test("positive: fold/unfold fused recursion (fib and bounded BST) expands with invariant boxed end and Imm seed"):
    val src = header +
      """data Branches:
        |    Answer(value: u32)
        |    Split(left: Branches, right: Branches)
        |
        |fn fib(n: u32) -> u32 =
        |    Branches.unfoldN(n.toU64() + 1, n, Branches.Answer(0), (k, build) ->
        |        if k < 2: Branches.Answer(k)
        |        else: Branches.Split(build(k - 1), build(k - 2))
        |    ).fold((v) -> v, (a, b) -> a.wrappingAdd(b))
        |
        |fn countTrees(n: u32) -> u32 with Overflow =
        |    Branches.unfoldN(20, (n, 1 is u32), Branches.Answer(0), (state, build) ->
        |        let (keys, slots) = state
        |        if keys == 0: Branches.Answer(1)
        |        else:
        |            if slots == 0 || slots > 19: Branches.Answer(0)
        |            else: Branches.Split(build((keys - 1, slots + 1)), build((keys, slots - 1)))
        |    ).fold((v) -> v, (a, b) -> a + b)
        |
        |fn main() -> () with Console + Overflow =
        |    Console.printLine(fib(15).show())
        |    Console.printLine(countTrees(7).show())
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    val off = analysed(src, noInline)
    assertWellFormed(on)
    val fusedOn = on.fns.filter(f => f.name.startsWith("fused.") && !f.name.endsWith(".end"))
    val fusedOff = off.fns.filter(f => f.name.startsWith("fused.") && !f.name.endsWith(".end"))
    assertEquals(fusedOn.size, 2, s"expected two fused functions, got ${fusedOn.map(_.name)}")
    fusedOn.zip(fusedOff).foreach { (a, b) =>
      assert(Core.lets(a.body).size > Core.lets(b.body).size, s"expected `${a.name}` to expand")
      assert(Core.lets(a.body).size <= RecursiveInline.maxExpandedLets)
    }
    val _ = check("ri_fused", src, "610\n429\n", in = diffModes)

  test("positive: generic specialized clone expands while generic baseline (--no-specialise) is skipped"):
    val src = header +
      """rec fn pairSum(n: u32, x: A) -> u32 =
        |    if n < 2: n
        |    else: pairSum(n - 1, x).wrappingAdd(pairSum(n - 2, x))
        |
        |fn main() -> () with Console =
        |    Console.printLine(pairSum(10, 42 is u32).show())
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    val off = analysed(src, noInline)
    val sharedOn = analysed(src, Mode.NoSpecialise)
    val sharedOff = analysed(src, Mode.NoSpecialise.copy(recursiveInline = false))
    assertWellFormed(on)
    assertWellFormed(sharedOn)
    val cloneOn = fnByPrefix(on, "pairSum[")
    val cloneOff = fnByPrefix(off, "pairSum[")
    assert(Core.lets(cloneOn.body).size > Core.lets(cloneOff.body).size, "specialized clone should expand")
    val baseOn = fnByPrefix(sharedOn, "pairSum")
    val baseOff = fnByPrefix(sharedOff, "pairSum")
    assertEquals(baseOn.body, baseOff.body, "baseline with Slot/Witness must not expand")
    val _ = check("ri_generic", src, "55\n", in = diffModes :+ Mode.NoSpecialise)

  test("negative: pure tail recursion is not expanded and preserves constant-stack loop"):
    val src = header +
      """rec fn sumTail(n: u64, acc: u64) -> u64 =
        |    if n == 0: acc
        |    else: sumTail(n - 1, acc.wrappingAdd(n))
        |
        |fn main() -> () with Console =
        |    Console.printLine(sumTail(100000, 0).show())
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    val off = analysed(src, noInline)
    assertEquals(fnByPrefix(on, "sumTail").body, fnByPrefix(off, "sumTail").body)
    val llvm = ir("ri_tail", src, Mode.Default)
    assert(llvm.contains("br label %loop"), "tail recursion must remain a loop jump")
    val _ = check("ri_tail", src, "5000050000\n", in = List(Mode.Default, noInline))

  test("positive/negative: mixed tail and non-tail self-calls only inline non-tail sites"):
    val src = header +
      """rec fn mix(n: u32, acc: u32) -> u32 =
        |    if n < 2: acc.wrappingAdd(n)
        |    else:
        |        if n % 2 == 0: mix(n - 1, acc.wrappingAdd(1))
        |        else: mix(n - 1, acc).wrappingAdd(mix(n - 2, 0))
        |
        |fn main() -> () with Console =
        |    Console.printLine(mix(12, 0).show())
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    val off = analysed(src, noInline)
    assertWellFormed(on)
    val mOn = fnByPrefix(on, "mix")
    val mOff = fnByPrefix(off, "mix")
    assert(Core.lets(mOn.body).size > Core.lets(mOff.body).size)
    val llvm = ir("ri_mix", src, Mode.Default)
    assert(llvm.contains("br label %loop"), "tail self-call branch must stay a loop jump")
    val resOn = run("ri_mix_on", src, "", Mode.Default)
    val resOff = run("ri_mix_off", src, "", noInline)
    assertEquals(resOn._1, 0)
    assertEquals(resOn._2, resOff._2)

  test("semantics: checked overflow under handle preserves exact abort behavior and ordering"):
    val src = header +
      """rec fn boom(k: u8, s: u8) -> u8 with Overflow =
        |    if k == 0: 1
        |    else:
        |        if s == 0: 0
        |        else: boom(k - 1, s + 1) + boom(k, s - 1)
        |
        |fn runCase(k: u8, s: u8) -> String =
        |    handle boom(k, s).show():
        |        Overflow.overflow() => "overflow"
        |        return(v) => v
        |
        |fn main() -> () with Console =
        |    Console.printLine(runCase(4, 1))
        |    Console.printLine(runCase(5, 1))
        |    Console.printLine(runCase(6, 1))
        |    Console.printLine(runCase(2, 255))
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    assertWellFormed(on)
    assert(Core.lets(fnByPrefix(on, "boom").body).size >
      Core.lets(fnByPrefix(analysed(src, noInline), "boom").body).size)
    val _ = check("ri_overflow", src, "14\n42\n132\noverflow\n", in = diffModes)

  test("semantics: saturating arithmetic never falsely aliases (MAX +_sat 1) -_sat 1 with MAX"):
    val src = header +
      """rec fn satRec(k: u8, s: u8) -> u32 =
        |    if k == 0: s.toU32()
        |    else:
        |        let a = satRec(k - 1, s.saturatingAdd(1))
        |        let b = satRec(k - 1, s.saturatingSub(1))
        |        a.wrappingAdd(b)
        |
        |fn main() -> () with Console =
        |    Console.printLine(satRec(3, 255).show())
        |    Console.printLine(satRec(3, 0).show())
        |""".stripMargin
    val resOff = run("ri_sat_off", src, "", noInline)
    assertEquals(resOff._1, 0)
    val _ = check("ri_sat", src, resOff._2, in = diffModes)

  test("semantics: IEEE-754 NaN and signed zero are not mis-folded or conflated"):
    val src = header +
      """rec fn nanRec(n: u32, x: f64) -> u32 with Rounding =
        |    if n == 0: (if x.ieeeEq(x): 1 else: 7)
        |    else: nanRec(n - 1, x).wrappingAdd(nanRec(n - 1, 0.0 - x))
        |
        |fn main() -> () with Console + Rounding =
        |    let zero = 0.0
        |    let nan = zero / zero
        |    Console.printLine(nanRec(2, nan).show())
        |    Console.printLine(nanRec(2, 1.0).show())
        |""".stripMargin
    val _ = check("ri_float", src, "28\n4\n", in = diffModes)

  test("negative: effectful recursion (Console, abortive Fail, handler prompt, and unknown closure) is skipped"):
    val src = header +
      """linear effect Tick:
        |    fn tick(v: u32) -> u32
        |
        |rec fn noisy(n: u32) -> u32 with Console =
        |    if n < 2:
        |        Console.printLine(n.show())
        |        n
        |    else:
        |        noisy(n - 1).wrappingAdd(noisy(n - 2))
        |
        |rec fn ticked(n: u32) -> u32 with Tick =
        |    if n < 2: Tick.tick(n)
        |    else: ticked(n - 1).wrappingAdd(ticked(n - 2))
        |
        |rec fn failing(n: u32) -> u32 with Fail of u32 =
        |    if n == 1: Fail.fail(99)
        |    else:
        |        if n == 0: 0
        |        else: failing(n - 1).wrappingAdd(failing(n - 2))
        |
        |rec fn prompted(n: u32) -> u32 =
        |    if n < 2: n
        |    else:
        |        let a = handle failing(n):
        |            Fail.fail(_) => 1
        |            return(v) => v
        |        a.wrappingAdd(prompted(n - 1)).wrappingAdd(prompted(n - 2))
        |
        |fn main() -> () with Console =
        |    Console.printLine(noisy(3).show())
        |    let tPure = handle ticked(6):
        |        Tick.tick(v) => resume(v.wrappingAdd(1))
        |    Console.printLine(tPure.show())
        |    let f = handle failing(4):
        |        Fail.fail(e) => e
        |        return(v) => v
        |    Console.printLine(f.show())
        |    Console.printLine(prompted(4).show())
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    val off = analysed(src, noInline)
    assertWellFormed(on)
    assertEquals(fnByPrefix(on, "noisy").body, fnByPrefix(off, "noisy").body)
    assertEquals(fnByPrefix(on, "failing").body, fnByPrefix(off, "failing").body)
    assertEquals(fnByPrefix(on, "prompted").body, fnByPrefix(off, "prompted").body)
    val resOff = run("ri_fx_off", src, "", noInline)
    assertEquals(resOff._1, 0)
    val _ = check("ri_fx", src, resOff._2, in = List(Mode.Default, noInline))

  test(
    "negative: linear and affine resources (including single-word flattened resources) are never shared or expanded"
  ):
    val src = header +
      """data Tok:
        |    Tok(id: u32)
        |
        |Tok satisfies AffineResource
        |
        |data Res:
        |    Res(id: u32)
        |
        |Res satisfies Resource of Console:
        |    fn release = Console.printLine("rel:".concat(self.id.show()))
        |
        |fn makeTok(n: u32) -> Tok = Tok.Tok(n)
        |
        |rec fn useTok(n: u32, consume t: Tok) -> u32 =
        |    if n == 0: t.id
        |    else:
        |        let x = useTok(n - 1, t)
        |        x.wrappingAdd(useTok(n - 1, makeTok(n)))
        |
        |rec fn useRes(n: u32) -> u32 with Console =
        |    let r = Res.Res(n)
        |    if n == 0: r.id
        |    else: useRes(n - 1).wrappingAdd(useRes(n - 1))
        |
        |fn main() -> () with Console =
        |    Console.printLine(useTok(2, makeTok(7)).show())
        |    Console.printLine(useRes(2).show())
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    val off = analysed(src, noInline)
    assertEquals(fnByPrefix(on, "useTok").body, fnByPrefix(off, "useTok").body, "AffineResource fn must not rewrite")
    assertEquals(fnByPrefix(on, "useRes").body, fnByPrefix(off, "useRes").body, "Resource fn must not rewrite")
    val resOff = run("ri_res_off", src, "", noInline)
    assertEquals(resOff._1, 0)
    val _ = check("ri_res", src, resOff._2, in = List(Mode.Default, noInline))

  test("negative: boxed structural recursion and fip fn are skipped"):
    val src = header +
      """data Tree:
        |    Leaf
        |    Node(l: Tree, v: u32, r: Tree)
        |
        |rec fn sumTree(t: Tree) -> u32 =
        |    match t:
        |        Tree.Leaf => 0
        |        Tree.Node(l, v, r) => sumTree(l).wrappingAdd(v).wrappingAdd(sumTree(r))
        |
        |fip rec fn fipFib(n: u32) -> u32 =
        |    if n < 2: n
        |    else: fipFib(n - 1).wrappingAdd(fipFib(n - 2))
        |
        |fn main() -> () with Console =
        |    let t = Tree.Node(Tree.Node(Tree.Leaf, 2, Tree.Leaf), 3, Tree.Leaf)
        |    Console.printLine(sumTree(t).show())
        |    Console.printLine(fipFib(10).show())
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    val off = analysed(src, noInline)
    assertEquals(fnByPrefix(on, "sumTree").body, fnByPrefix(off, "sumTree").body)
    assertEquals(fnByPrefix(on, "fipFib").body, fnByPrefix(off, "fipFib").body)
    val _ = check("ri_boxed_fip", src, "5\n55\n", in = List(Mode.Default, noInline))

  test("positive: a closure that calls itself through others expands, and a leaf is no call"):
    val src = header +
      """fn ways(weights: List of u64, load: u64) -> u64 with Overflow =
        |    let count = weights.foldRight((left: u64) -> if left == 0: 1 is u64 else: 0, (w, rest) ->
        |        (left: u64) -> if w > left: rest(left) else: rest(left - w) + rest(left))
        |    count(load)
        |
        |fn steep(weights: List of u8, load: u8) -> u8 with Overflow =
        |    let count = weights.foldRight((left: u8) -> if left == 0: 200 is u8 else: 1, (w, rest) ->
        |        (left: u8) -> if w > left: rest(left) else: rest(left - w) + rest(left))
        |    count(load)
        |
        |fn main() -> () with Console =
        |    handle Console.printLine(ways([1, 2, 3, 4, 5, 6, 7], 14).show()):
        |        Overflow.overflow() => Console.printLine("overflow")
        |    handle Console.printLine(steep([1, 2], 1).show()):
        |        Overflow.overflow() => Console.printLine("overflow")
        |    handle Console.printLine(steep([1, 2, 3], 3).show()):
        |        Overflow.overflow() => Console.printLine("overflow")
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    assertWellFormed(on)
    assert(on.fns.exists(f => Dispatch.calls(f.name) && selfCalls(f) > 2), on.fns.map(_.name))
    val _ = check("ri_closure", src, "8\n201\noverflow\n", in = diffModes)

  test("positive: what follows an operation is joined with the copy that it is of"):
    val src = header +
      """multishot effect Choice:
        |    fn choose -> bool
        |
        |effect Stuck:
        |    fn stuck -> !
        |
        |fn fill(weights: List of u64, load: u64) -> u64 with Choice + Stuck =
        |    let left = weights.fold(load, (left, w) ->
        |        if Choice.choose():
        |            if w > left: Stuck.stuck() else: left - w
        |        else: left)
        |    if left == 0: 1 else: Stuck.stuck()
        |
        |fn ways(weights: List of u64, load: u64) -> u64 with Overflow =
        |    handle fill(weights, load):
        |        Choice.choose() => resume(true) + resume(false)
        |        Stuck.stuck() => 0
        |
        |fn main() -> () with Console + Overflow =
        |    Console.printLine(ways([1, 2, 3, 4, 5, 6, 7], 14).show())
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    assertWellFormed(on)
    assert(on.fns.exists(f => f.name.contains("@answer:") && selfCalls(f) > 2), on.fns.map(_.name))
    val _ = check("ri_answer", src, "8\n", in = diffModes)

  test("negative: high-fanout recursion exceeds self-call limit and stays untouched"):
    val src = header +
      """rec fn wide(n: u32) -> u32 =
        |    if n == 0: 1
        |    else:
        |        let a = wide(n - 1)
        |        let b = wide(n - 1)
        |        let c = wide(n - 1)
        |        let d = wide(n - 1)
        |        let e = wide(n - 1)
        |        a.wrappingAdd(b).wrappingAdd(c).wrappingAdd(d).wrappingAdd(e)
        |
        |fn main() -> () with Console =
        |    Console.printLine(wide(3).show())
        |""".stripMargin
    val on = analysed(src, Mode.Default)
    val off = analysed(src, noInline)
    assertEquals(selfCalls(fnByPrefix(on, "wide")), 5)
    assertEquals(fnByPrefix(on, "wide").body, fnByPrefix(off, "wide").body)
    val _ = check("ri_wide", src, "125\n", in = List(Mode.Default, noInline))

  test("semantics: once-only argument evaluation at call site outside recursive body"):
    val src = header +
      """rec fn fib(n: u32) -> u32 =
        |    if n < 2: n
        |    else: fib(n - 1).wrappingAdd(fib(n - 2))
        |
        |fn arg(v: u32) -> u32 with Console =
        |    Console.printLine("arg:".concat(v.show()))
        |    v
        |
        |fn main() -> () with Console =
        |    Console.printLine(fib(arg(6)).show())
        |""".stripMargin
    val _ = check("ri_once", src, "arg:6\n8\n", in = List(Mode.Default, noInline))
