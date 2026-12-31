package fixed.backend

/** Multi-shot and capturing handlers through the whole backend slice: yield-bubbling lowering,
  * single- and multi-shot continuations, nested handlers, escaping continuations, and the
  * zero-overhead guarantee for programs without capturing clauses.
  */
class MultishotRunSuite extends munit.FunSuite, EmitHarness:

  private val builds = List(
    Mode.Default,
    Mode.NoSpecialise,
    Mode.Default.copy(fusion = false),
    Mode.Default.copy(scalar = false),
    Mode.Default.copy(ownership = false)
  )

  private val choice =
    """multishot effect Choose:
      |    fn flip() -> bool
      |""".stripMargin

  test("basic multi-shot backtracking: two shots and four leaves"):
    val src = header + choice +
      """rec fn count(d: u64) -> u64 with Choose =
        |    if d == 0: 1 else:
        |        let _ = Choose.flip()
        |        count(d.wrappingSub(1))
        |
        |fn twice() -> u64 with Choose =
        |    if Choose.flip(): 10 else: 20
        |
        |fn main() -> () with Console =
        |    let a = handle twice():
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(a.show())
        |    let b = handle count(2):
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(b.show())
        |""".stripMargin
    check("multishot_basic", src, "30\n4\n", in = builds)

  test("a tree's unfold whose step captures builds each node after its children"):
    val src = header + choice +
      """data Branches:
        |    Answer(value: u64)
        |    Split(left: Branches, right: Branches)
        |
        |fn low(n: u64) -> u64 with Choose + Overflow =
        |    Branches.unfoldN(17, n, Branches.Answer(0), (s, build) ->
        |        if s == 0: Branches.Answer(1)
        |        else: if Choose.flip(): build(s - 1) else: Branches.Split(build(s - 1), build(s - 1))
        |    ).fold((v) -> v, (a, b) -> a + b)
        |
        |fn main() -> () with Console + Overflow =
        |    let r = handle low(2):
        |        Choose.flip() => resume(true) + resume(false)
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_tree", src, "15\n", in = builds)

  test("bounded search prunes with an abortive operation and sums the solutions"):
    val src = header + choice +
      """effect Stop:
        |    fn stop() -> !
        |
        |rec fn bits(k: u64, n: u64) -> u64 with Choose =
        |    if k == 0: n else:
        |        let b = Choose.flip()
        |        bits(k.wrappingSub(1), n.wrappingMul(2).wrappingAdd(if b: 1 else: 0))
        |
        |fn triple() -> u64 with Choose + Stop =
        |    let a = bits(3, 0)
        |    let b = bits(3, 0)
        |    let c = bits(3, 0)
        |    if a > 0 && b > 0 && c > 0 && a.wrappingMul(a).wrappingAdd(b.wrappingMul(b)) == c.wrappingMul(c):
        |        a.wrappingMul(100).wrappingAdd(b.wrappingMul(10)).wrappingAdd(c)
        |    else: Stop.stop()
        |
        |fn main() -> () with Console =
        |    let r = handle triple():
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |        Stop.stop() => 0
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_search", src, "780\n", in = builds)

  test("mixed plain effect: linear, multishot, affine and abortive operations in one handle"):
    val src = header +
      """effect Search:
        |    linear fn visited(node: u64) -> u64
        |    multishot fn choose() -> bool
        |    affine fn hint() -> u64
        |    fn prune() -> !
        |
        |fn mix() -> u64 with Search =
        |    let a = Search.visited(1)
        |    let b = if Search.choose(): 10 else: 20
        |    let h = Search.hint()
        |    if a > 100: Search.prune() else: a.wrappingAdd(b).wrappingAdd(h)
        |
        |fn main() -> () with Console =
        |    let r = handle mix():
        |        Search.visited(n) => resume(n.wrappingAdd(5))
        |        Search.choose() => resume(true).wrappingAdd(resume(false))
        |        Search.hint() =>
        |            let x = resume(7)
        |            x.wrappingAdd(100)
        |        Search.prune() => 999
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_mixed", src, "256\n", in = builds)

  test("single-shot affine handler: non-tail resume, nesting, and a zero-shot clause"):
    val src = header +
      """affine effect Step:
        |    fn step(x: u64) -> u64
        |
        |fn runStep() -> u64 with Step =
        |    let a = Step.step(3)
        |    let b = Step.step(4)
        |    a.wrappingAdd(b)
        |
        |fn early() -> u64 with Step = Step.step(0).wrappingAdd(1)
        |
        |fn main() -> () with Console =
        |    let r = handle runStep():
        |        Step.step(x) =>
        |            Console.printLine("before ".concat(x.show()))
        |            let v = resume(x.wrappingMul(10))
        |            Console.printLine("after ".concat(v.show()))
        |            v.wrappingAdd(1)
        |    Console.printLine(r.show())
        |    let e = handle early():
        |        Step.step(x) => if x == 0: 77 else: resume(x)
        |    Console.printLine(e.show())
        |""".stripMargin
    check("multishot_affine", src, "before 3\nbefore 4\nafter 70\nafter 71\n72\n77\n", in = builds)

  test("outer multishot yields through an inner linear handler"):
    val src = header + choice +
      """linear effect Tick:
        |    fn tick() -> u64
        |
        |fn inner() -> u64 with Choose + Tick =
        |    let t = Tick.tick()
        |    let b = Choose.flip()
        |    if b: t.wrappingAdd(1) else: t.wrappingAdd(2)
        |
        |fn main() -> () with Console =
        |    let r = handle (handle inner():
        |                      Tick.tick() => resume(10)):
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_nested_linear", src, "23\n", in = builds)

  test("outer multishot yields through an inner abortive handler whose return clause runs per shot"):
    val src = header + choice +
      """effect Stop:
        |    fn stop() -> !
        |
        |fn inner(flag: u64) -> u64 with Choose + Stop =
        |    let b = Choose.flip()
        |    if b: Stop.stop() else: flag
        |
        |fn main() -> () with Console =
        |    let r = handle (handle inner(7):
        |                      Stop.stop() => 100
        |                      return(v) => v.wrappingAdd(1000)):
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_nested_abortive", src, "1107\n", in = builds)

  test("nested multishot handlers enumerate their Cartesian product"):
    val src = header +
      """multishot effect A:
        |    fn a() -> bool
        |
        |multishot effect B:
        |    fn b() -> bool
        |
        |fn both() -> u64 with A + B =
        |    let x = A.a()
        |    let y = B.b()
        |    (if x: 10 else: 0).wrappingAdd(if y: 1 else: 0)
        |
        |fn main() -> () with Console =
        |    let r = handle (handle both():
        |                      B.b() => resume(true).wrappingAdd(resume(false))):
        |        A.a() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_nested_multishot", src, "22\n", in = builds)

  test("two nested handles of the same multishot effect have distinct prompt ids"):
    val src = header + choice +
      """fn inner() -> u64 with Choose = if Choose.flip(): 100 else: 200
        |
        |fn outer() -> u64 with Choose =
        |    let b0 = Choose.flip()
        |    let a = handle inner():
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    let b1 = Choose.flip()
        |    let base = if b0: 1 else: 2
        |    let tail = if b1: 10 else: 20
        |    base.wrappingMul(1000).wrappingAdd(a).wrappingAdd(tail)
        |
        |fn main() -> () with Console =
        |    let r = handle outer():
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_distinct_prompts", src, "7260\n", in = builds)

  test("an escaping multi-shot continuation closure can be invoked again after the handle returns"):
    val src = header +
      """data Saved:
        |    Saved(step: () -> u64 with Console)
        |
        |multishot effect Choose:
        |    fn flip() -> bool
        |
        |fn body() -> u64 with Choose + Console =
        |    let b = Choose.flip()
        |    Console.printLine(if b: "yes" else: "no")
        |    if b: 10 else: 20
        |
        |fn make() -> Saved with Console =
        |    handle body():
        |        Choose.flip() =>
        |            let k = () ->
        |                let _ = resume(true)
        |                5
        |            Saved.Saved(k)
        |        return(v) => Saved.Saved(() -> v)
        |
        |fn main() -> () with Console =
        |    match make():
        |        Saved.Saved(k) =>
        |            Console.printLine(k().wrappingAdd(k()).show())
        |""".stripMargin
    check("multishot_escaping", src, "yes\nyes\n10\n", in = builds)

  test("an owned list live across a multi-shot yield is rebuilt with no corruption or leak"):
    val src = header + choice +
      """fn work() -> u64 with Choose =
        |    let xs = [1, 2, 3]
        |    let b = Choose.flip()
        |    let ys = match xs:
        |        List.Cons(h, t) => List.Cons(h.wrappingAdd(if b: 10 else: 20), t)
        |        List.Nil => List.Nil
        |    ys.fold(0, (a, x) -> a.wrappingAdd(x))
        |
        |fn main() -> () with Console =
        |    let r = handle work():
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_list_live", src, "42\n", in = builds :+ cellDefault)

  test("boxed operation results with zero, one and two resumptions leak nothing"):
    val src = header +
      """multishot effect Pick:
        |    fn pick() -> String
        |
        |fn usePick() -> String with Pick =
        |    let a = Pick.pick()
        |    a.concat("!")
        |
        |fn main() -> () with Console =
        |    let z = handle usePick():
        |        Pick.pick() => "zero"
        |    Console.printLine(z)
        |    let o = handle usePick():
        |        Pick.pick() => resume("one")
        |    Console.printLine(o)
        |    let t = handle usePick():
        |        Pick.pick() => resume("a").concat(resume("b"))
        |    Console.printLine(t)
        |""".stripMargin
    check("multishot_boxed_ret", src, "zero\none!\na!b!\n", in = builds)

  test("a multi-word flat value live across a yield and a flat handle result"):
    val src = header +
      """data Big:
        |    Big(a: u64, b: u64, c: u64)
        |
        |multishot effect Choose:
        |    fn flip() -> bool
        |
        |fn chooseBig() -> Big with Choose =
        |    let base = Big.Big(1, 2, 3)
        |    if Choose.flip(): base else: Big.Big(base.a.wrappingAdd(10), base.b, base.c)
        |
        |fn main() -> () with Console =
        |    let r = handle chooseBig():
        |        Choose.flip() =>
        |            let x = resume(true)
        |            let y = resume(false)
        |            Big.Big(x.a.wrappingAdd(y.a), x.b.wrappingAdd(y.b), x.c.wrappingAdd(y.c))
        |    Console.printLine(r.a.show().concat(" ").concat(r.b.show()).concat(" ").concat(r.c.show()))
        |""".stripMargin
    check("multishot_flat_live", src, "12 4 6\n", in = builds)

  test("a function value with a resumable effect sees restored handlers across a yield"):
    val src = header +
      """multishot effect Choose:
        |    fn flip() -> bool
        |
        |effect Ask:
        |    fn ask() -> u64
        |
        |fn apply(g: () -> u64) -> u64 = g()
        |
        |fn work() -> u64 with Ask + Choose =
        |    apply(() -> Ask.ask().wrappingAdd(if Choose.flip(): 1 else: 2))
        |
        |fn main() -> () with Console =
        |    let r = handle (
        |        handle work():
        |            Ask.ask() => resume(5).wrappingAdd(100)
        |      ):
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_ev_snapshot", src, "213\n", in = builds)

  test("resources released once per shot of a multishot handler, and an outer one once after it"):
    val src = header +
      """data Res:
        |    Res(n: u64)
        |
        |Res satisfies Resource of Console:
        |    fn release = Console.printLine("rel ".concat(self.n.show()))
        |
        |multishot effect Choose:
        |    fn flip() -> bool
        |
        |fn work2() -> u64 with Choose + Console =
        |    let b = Choose.flip()
        |    let r = Res.Res(if b: 1 else: 2)
        |    if b: r.n.wrappingAdd(10) else: r.n.wrappingAdd(20)
        |
        |fn main() -> () with Console =
        |    let outer = Res.Res(9)
        |    let v = handle work2():
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(v.wrappingAdd(outer.n).show())
        |    Console.printLine("end")
        |""".stripMargin
    check("multishot_resources", src, "rel 1\nrel 2\n42\nend\nrel 9\n", in = builds)

  test("programs without capturing clauses emit no yield or resume calls"):
    val pure = header +
      """effect Ask:
        |    fn ask() -> u64
        |
        |fn main() -> () with Console =
        |    let r = handle Ask.ask():
        |        Ask.ask() => resume(7)
        |    Console.printLine(r.show())
        |""".stripMargin
    val mixed = header +
      """linear effect Tick:
        |    fn tick() -> ()
        |
        |effect Stop:
        |    fn stop() -> !
        |
        |fn body(c: bool) -> () with Tick + Stop =
        |    Tick.tick()
        |    if c: Stop.stop() else: ()
        |
        |fn main() -> () with Console =
        |    handle body(false):
        |        Tick.tick() => resume(())
        |        Stop.stop() => ()
        |    Console.printLine("ok")
        |""".stripMargin
    for (name, src) <- List("multishot_zero_pure" -> pure, "multishot_zero_mixed" -> mixed) do
      val ll = ir(name, src, Mode.Default)
      assert(
        !ll.linesIterator.exists(l =>
          l.trim.startsWith("call") && (l.contains("fx_yield") || l.contains("fx_prompt_next"))
        ),
        ll
      )
      assert(!ll.contains("fx_u_fx.resume"), ll)

  test("a derived map with a capturing callback runs without holes and leaks nothing"):
    val src = header + choice +
      """fn append(a: List of u64, b: List of u64) -> List of u64 =
        |    a.foldRight(b, (x, rest) -> List.Cons(x, rest))
        |
        |fn run() -> List of u64 with Choose + Diverge =
        |    List.unfold(0, (i, build) ->
        |        if i >= 3: List.Nil else: List.Cons(i.wrappingAdd(1), build(i.wrappingAdd(1)))
        |    ).map((x) -> if Choose.flip(): x else: x.wrappingAdd(10))
        |
        |fn main() -> () with Console + Diverge =
        |    let r = handle run():
        |        Choose.flip() => append(resume(true), resume(false))
        |    Console.printLine(r.fold(0, (a, x) -> a.wrappingAdd(x)).show())
        |""".stripMargin
    check("multishot_map", src, "168\n", in = builds)

  test("a list built in order beside a closure that captures: its callback cannot yield"):
    val src = header + choice +
      """data Tree:
        |    Leaf(value: u32)
        |    Node(left: Tree, right: Tree)
        |
        |data Board: Board(rows: u32, free: u32, kept: u32, more: u32, last: u32)
        |
        |fn paths(full: u32, rows: u32) -> u32 with Choose + Overflow =
        |    Tree.unfoldN(20, Board.Board(rows, 1, 0, 0, 0), Tree.Leaf(0), (board, next) ->
        |        if board.rows == 0: Tree.Leaf(board.free.or(full))
        |        else if Choose.flip(): next(Board.Board(board.rows.wrappingSub(1), board.free.wrappingMul(2), board.kept, board.more, board.last))
        |        else: next(Board.Board(board.rows.wrappingSub(1), board.free, board.kept, board.more, board.last))
        |    ).fold((value) -> value, (left, right) -> left + right)
        |
        |fn total(rows: u32) -> u32 with Overflow =
        |    handle paths(7, rows):
        |        Choose.flip() => resume(true) + resume(false)
        |
        |fn indices(n: u64) -> List of u64 =
        |    List.unfold(0, (i, next) -> if i >= n: List.Nil else: List.Cons(i, next(i + 1)))
        |
        |fn main() -> () with Console + Overflow =
        |    Console.printLine(indices(4).fold(0 is u32, (sum, i) -> sum + total(i.toU32())).show())
        |""".stripMargin
    check("multishot_beside_list", src, "113\n", in = builds)

  test("a frame with more than thirty live variables chunks them without corrupting or leaking"):
    val binds = (1 to 35).map(i => s"    let v$i = $i").mkString("\n")
    val sum = (1 to 35).map(i => s"v$i").reduce((a, b) => s"$a.wrappingAdd($b)")
    val src = header + choice +
      s"""fn many() -> u64 with Choose =
        |$binds
        |    let b = Choose.flip()
        |    if b: $sum else: $sum.wrappingAdd(1)
        |
        |fn main() -> () with Console =
        |    let r = handle many():
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_many_live", src, "1261\n", in = builds)

  test("slot_min: a generic identity returning a multi-word flat slot resumes without corruption"):
    val src = header +
      """multishot effect Choose:
        |    fn flip() -> bool
        |
        |data Big:
        |    Big(a: u64, b: u64, c: u64)
        |
        |fn id(x: T) -> T with Choose =
        |    let _ = Choose.flip()
        |    x
        |
        |fn main() -> () with Console =
        |    let r = handle id(Big.Big(1, 2, 3)):
        |        Choose.flip() =>
        |            let y = resume(true)
        |            if true: y else: y
        |    Console.printLine(r.a.show().concat(" ").concat(r.b.show()).concat(" ").concat(r.c.show()))
        |""".stripMargin
    check("multishot_slot_min", src, "1 2 3\n", in = builds :+ Mode.Default.copy(flat = false))

  test("slot_handle_inside: a generic handle over a slot subject resumes a flat value"):
    val src = header +
      """multishot effect Choose:
        |    fn flip() -> bool
        |
        |data Big:
        |    Big(a: u64, b: u64, c: u64)
        |
        |fn body(x: T) -> T with Choose =
        |    let _ = Choose.flip()
        |    x
        |
        |fn run(x: T) -> T =
        |    handle body(x):
        |        Choose.flip() => resume(true)
        |
        |fn main() -> () with Console =
        |    let r = run(Big.Big(1, 2, 3))
        |    Console.printLine(r.a.show().concat(" ").concat(r.b.show()).concat(" ").concat(r.c.show()))
        |""".stripMargin
    check("multishot_slot_handle_inside", src, "1 2 3\n", in = builds :+ Mode.Default.copy(flat = false))

  test("rose_ms: a derived fold over Rose with children List of Rose handles a capturing callback"):
    val src = header +
      """multishot effect Choose:
        |    fn flip() -> bool
        |
        |data Rose:
        |    Rose(a: u64, children: List of Rose)
        |
        |fn leaves() -> Rose =
        |    let leaf = Rose.Rose(1, List.Nil)
        |    Rose.Rose(1, [leaf, leaf, leaf, leaf, leaf, leaf, leaf])
        |
        |fn score(r: Rose) -> u64 with Choose =
        |    r.fold((a, children) ->
        |        let s = children.fold(0, (x, y) -> x.wrappingAdd(y))
        |        if Choose.flip(): s.wrappingSub(s).wrappingAdd(1) else: s.wrappingSub(s).wrappingAdd(1))
        |
        |fn main() -> () with Console =
        |    let r = handle score(leaves()):
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_rose", src, "256\n", in = builds :+ Mode.Default.copy(flat = false))

  test("generic Slot(w) witness and generic operation result live across a capture"):
    val src = header +
      """multishot effect Pick of A:
        |    fn pick(x: A) -> A
        |
        |multishot effect Choose:
        |    fn flip() -> bool
        |
        |data Big:
        |    Big(a: u64, b: u64, c: u64)
        |
        |fn pass(x: T) -> T with Pick of T + Choose =
        |    let y = Pick.pick(x)
        |    let b = Choose.flip()
        |    if b: y else: x
        |
        |fn main() -> () with Console =
        |    let r = handle pass(Big.Big(1, 2, 3)):
        |        Pick.pick(v) => resume(v)
        |        Choose.flip() => resume(true)
        |    Console.printLine(r.a.show().concat(" ").concat(r.b.show()).concat(" ").concat(r.c.show()))
        |""".stripMargin
    check("multishot_slot_witness", src, "1 2 3\n", in = builds :+ Mode.Default.copy(flat = false))

  test("multi-word flat operation argument and result through a capturing clause"):
    val src = header +
      """multishot effect Exchange:
        |    fn swap(x: Big) -> Big
        |
        |data Big:
        |    Big(a: u64, b: u64, c: u64)
        |
        |fn run() -> Big with Exchange =
        |    Exchange.swap(Big.Big(1, 2, 3))
        |
        |fn main() -> () with Console =
        |    let r = handle run():
        |        Exchange.swap(v) => resume(Big.Big(v.a.wrappingAdd(10), v.b, v.c))
        |    Console.printLine(r.a.show().concat(" ").concat(r.b.show()).concat(" ").concat(r.c.show()))
        |""".stripMargin
    check("multishot_flat_op", src, "11 2 3\n", in = builds :+ Mode.Default.copy(flat = false))

  test("an inner Fail with owned payload and return clause crossed by an outer multishot yield"):
    val src = header +
      """multishot effect Choose:
        |    fn flip() -> bool
        |
        |fn work() -> u64 with Choose + Fail of String =
        |    let b = Choose.flip()
        |    if b: Fail.fail("owned") else: 7
        |
        |fn main() -> () with Console =
        |    let r = handle (
        |        handle work():
        |            Fail.fail(e) => if e == "owned": 4 else: 0
        |            return(v) => v.wrappingAdd(10)
        |      ):
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_fail_return", src, "21\n", in = builds)

  test("an inner linear return clause crossed by an outer multishot yield"):
    val src = header + choice +
      """linear effect Tick:
        |    fn tick() -> u64
        |
        |fn inner() -> u64 with Choose + Tick =
        |    let t = Tick.tick()
        |    let b = Choose.flip()
        |    if b: t else: t.wrappingAdd(1)
        |
        |fn main() -> () with Console =
        |    let r = handle (handle inner():
        |        Tick.tick() => resume(10)
        |        return(v) => v.wrappingAdd(100)
        |      ):
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_linear_return", src, "221\n", in = builds)

  test("shot 1 aborts with owned Fail payload and shot 2 succeeds with balanced counts"):
    val src = header +
      """multishot effect Choose:
        |    fn flip() -> bool
        |
        |fn work() -> u64 with Choose + Fail of String =
        |    let b = Choose.flip()
        |    if b: Fail.fail("boom".concat("!")) else: 42
        |
        |fn main() -> () with Console =
        |    let r = handle (
        |        handle work():
        |            Fail.fail(e) => if e == "boom!": 5 else: 0
        |      ):
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_fail_abort", src, "47\n", in = builds)

  test("shot 1 aborts with checked Overflow and shot 2 succeeds with balanced counts"):
    val src = header + choice +
      """fn add8(a: u8, b: u8) -> u8 with Overflow = a + b
        |
        |fn work() -> u64 with Choose + Overflow =
        |    let b = Choose.flip()
        |    if b: add8(200, 100).toU64()
        |    else: 42
        |
        |fn main() -> () with Console =
        |    let r = handle (
        |        handle work():
        |            Overflow.overflow() => 5
        |      ):
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_overflow_abort", src, "47\n", in = builds)

  test("capturing handlers drop evidence plumbing when no function value installs handlers"):
    val src = header +
      """multishot effect Choose:
        |    fn flip() -> bool
        |
        |effect Ask:
        |    fn ask() -> u64
        |
        |fn unused(_g: () -> u64 with Ask) -> u64 = 0
        |
        |fn work() -> u64 with Choose = if Choose.flip(): 1 else: 2
        |
        |fn main() -> () with Console =
        |    let r = handle work():
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("multishot_evidence_strip", src, "3\n", in = List(Mode.Default, Mode.NoSpecialise))
    val text = ir("multishot_evidence_strip", src, Mode.Default)
    assert(!text.contains("fx_ev_"), text)

  test("the clauses that code of a level reaches by name are not a cell of the frame, which ends before the level"):
    val src = header +
      """multishot effect Word:
        |    fn word(s: String) -> String
        |    fn tell(s: String, n: u64) -> ()
        |
        |multishot effect Many:
        |    fn many(a: Array of String) -> Array of String
        |
        |rec fn times(n: u64, z: Y, f: Y -> Y) -> Y = if n == 0: z else: times(n - 1, z, f)
        |
        |fn main() -> () with Console =
        |    let v = handle 1:
        |        Many.many(_a) =>
        |            let none = List.Nil
        |            let all = none
        |            let start = Maybe.Nothing
        |            all.fold(start, (_r: Maybe of String, x: Array of String) ->
        |                let y = resume(x)
        |                y)
        |        Word.word(_s) =>
        |            let y = Maybe.Nothing
        |            y
        |        Word.tell(_s, _n) => resume()
        |        return(_r) => Maybe.Nothing
        |    Console.printLine("a")
        |""".stripMargin
    check("multishot_level_names", src, "a\n")
    val calls = "@\"fx_u_handle\\.named[^\"]*\"\\((.*)\\)$".r.unanchored
    val named = ir("multishot_level_names", src, Mode.Default).linesIterator.filter(_.contains("= call")).collect {
      case calls(args) => args
    }.toList
    assertEquals(named, List(""))

  test("an outer abort escaping a local multishot clause resets fx_kframe on every iteration"):
    val src = header +
      """multishot effect Choose:
        |    fn flip() -> bool
        |
        |rec fn work(n: u64) -> u64 with Choose + Fail of String =
        |    if n == 0:
        |        let b = Choose.flip()
        |        if b: Fail.fail("boom") else: 42
        |    else:
        |        work(n.wrappingSub(1)).wrappingAdd(n)
        |
        |rec fn loop(n: u64, acc: u64) -> u64 with Console =
        |    if n == 0: acc
        |    else:
        |        let r = handle (
        |            handle work(4):
        |                Choose.flip() => resume(true).wrappingAdd(resume(false))
        |          ):
        |            Fail.fail(e) => if e == "boom": 99 else: 0
        |        loop(n.wrappingSub(1), acc.wrappingAdd(r))
        |
        |fn main() -> () with Console =
        |    Console.printLine(loop(100, 0).show())
        |""".stripMargin
    val counts = check("multishot_kframe_abort", src, "9900\n", in = builds)
    val tested = counts(Mode.Default)
    assert(tested("frame_allocs") > 0, s"the local handler must use fx_kframe: $tested")
    assertEquals(tested("frame_allocs"), tested("frame_frees"), s"checked kframe leak: $tested")
    val statsExe = Backend
      .ship(
        ir("multishot_kframe_abort", src, Mode.Default),
        dir.resolve("multishot_kframe_abort-stats"),
        checks = false,
        stats = true
      )
      .fold(d => fail(d.message), identity)
    val (status, out, err) = Native.run(statsExe)
    assertEquals((status, out), (0, "9900\n"), err)
    val stats = Native.counters(err)
    assert(stats("frame_allocs") > 0, s"the stats build must use fx_kframe: $stats")
    assertEquals(stats("frame_allocs"), stats("frame_frees"), s"unchecked kframe leak: $stats")

  test("a fip function that reaches a capturing operation is rejected with E110"):
    val src = header + choice +
      """fip fn f() -> u64 with Choose =
        |    let b = Choose.flip()
        |    if b: 1 else: 0
        |
        |fn main() -> () with Console =
        |    let r = handle f():
        |        Choose.flip() => resume(true).wrappingAdd(resume(false))
        |    Console.printLine(r.show())
        |""".stripMargin
    val u = Native.compiled("multishot_fip", src)
    Backend.linkages(u, Mode.Default, Mode.Default) match
      case Left(ds) => assert(ds.nonEmpty && ds.forall(_.code == fixed.diagnostics.DiagCode.E110), ds)
      case Right(_) => fail("expected E110 for a fip function reaching a capturing operation")
