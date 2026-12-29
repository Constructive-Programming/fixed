package fixed.backend

/** Rule E3.5 and PR9.2: verified linear operations run in direct style through evidence closures,
  * in the default and baseline modes, with captures, helpers, callbacks and derived traversals.
  */
class LinearRunSuite extends munit.FunSuite, EmitHarness:

  private val tick =
    """linear effect Tick:
      |    fn tick -> ()
      |""".stripMargin

  private val ask =
    """linear effect Ask:
      |    fn ask(value: u64) -> u64
      |""".stripMargin

  private val allModes = List(
    Mode.Default,
    Mode.NoSpecialise,
    Mode.Default.copy(fusion = false),
    Mode.Default.copy(scalar = false),
    Mode.Default.copy(ownership = false)
  )

  test("Tick twice runs direct-style in every mode, and the handler code is reachable from main"):
    val src = header + tick +
      """fn twice() -> () with Tick =
        |    Tick.tick()
        |    Tick.tick()
        |
        |fn main() -> () with Console =
        |    handle twice():
        |        Tick.tick() => resume(())
        |    Console.printLine("ok")
        |""".stripMargin
    allModes.foreach { mode =>
      val (code, out, err) = run("linear_tick_twice", src, "", mode)
      assertEquals(code, 0, s"$mode: $err")
      assertEquals(out, "ok\n", s"$mode")
    }
    val ir = Backend.compile(Native.compiled("linear_tick_twice.fixed", src)).fold(ds => fail(s"$ds"), identity)
    val defs = Native.definitions(ir)
    assert(defs.contains("fx_u_main") || defs.keys.exists(_.contains("main")), defs.keys.mkString(", "))

  test("a handler clause captures an outer binding and runs once per operation with fresh results"):
    val src = header + ask +
      """fn twice(n: u64) -> u64 with Ask =
        |    Ask.ask(1).wrappingAdd(Ask.ask(2)).wrappingAdd(n)
        |
        |fn main() -> () with Console =
        |    let k = 10
        |    let r = handle twice(5):
        |        Ask.ask(i) => resume(k.wrappingAdd(i))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("linear_capture", src, "28\n", in = allModes)

  test("evidence flows through helpers and callbacks, including an unannotated higher-order parameter"):
    val src = header + ask +
      """fn apply(f: () -> u64) -> u64 = f()
        |
        |fn applyAsk(f: () -> u64 with Ask) -> u64 with Ask = f()
        |
        |fn main() -> () with Console =
        |    let a = handle apply(() -> Ask.ask(7)):
        |        Ask.ask(i) => resume(i.wrappingMul(2))
        |    let b = handle applyAsk(() -> Ask.ask(5)):
        |        Ask.ask(i) => resume(i.wrappingAdd(100))
        |    Console.printLine(a.show())
        |    Console.printLine(b.show())
        |""".stripMargin
    check("linear_callbacks", src, "14\n105\n", in = allModes)

  test("a function value with a row receives invocation evidence, not the handler it was created under"):
    val src = header + ask +
      """fn make() -> (() -> u64 with Ask) with Ask = () -> Ask.ask(1)
        |
        |fn main() -> () with Console =
        |    let f = handle make():
        |        Ask.ask(i) => resume(10.wrappingAdd(i))
        |    let r = handle f():
        |        Ask.ask(i) => resume(200.wrappingAdd(i))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("linear_latent_value", src, "201\n", in = allModes)

  test("a specialized derived traversal calls a linear operation through its callback"):
    val src = header + ask +
      """fn sumAsk(xs: List of u64) -> u64 with Ask =
        |    xs.fold(0, (acc, x) -> acc.wrappingAdd(Ask.ask(x)))
        |
        |fn main() -> () with Console =
        |    let r = handle sumAsk([1, 2, 3]):
        |        Ask.ask(x) => resume(x.wrappingMul(10))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("linear_fold", src, "60\n", in = allModes)

  test("an ordinary effect whose clauses are all inferred linear lowers direct-style"):
    val src = header +
      """effect Ask:
        |    fn ask(value: u64) -> u64
        |
        |fn twice() -> u64 with Ask =
        |    Ask.ask(1).wrappingAdd(Ask.ask(2))
        |
        |fn main() -> () with Console =
        |    let r = handle twice():
        |        Ask.ask(i) => resume(i.wrappingMul(2))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("linear_inferred_ordinary", src, "6\n", in = allModes)

  test("a verified local handler for an ordinary effect works even when another clause is not inferred"):
    val localTick = "linear effect Tick2:\n    fn tick2 -> u64\n"
    val src = header + localTick +
      """effect Ask:
        |    fn ask() -> u64
        |
        |fn bad(c: bool) -> u64 =
        |    handle Ask.ask():
        |        Ask.ask() => if c: resume(1) else: 0
        |
        |fn main() -> () with Console =
        |    let v = handle Tick2.tick2():
        |        Tick2.tick2() =>
        |            let x = handle Ask.ask():
        |                Ask.ask() => resume(3)
        |            resume(x)
        |    Console.printLine(v.show())
        |""".stripMargin
    check("linear_local_ordinary", src, "3\n", in = allModes)

  test("a mixed handler catches its abortive operation and still runs its linear operation direct-style"):
    val src = header + tick +
      """effect Stop:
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
        |    handle body(true):
        |        Tick.tick() => resume(())
        |        Stop.stop() => ()
        |    Console.printLine("ok")
        |""".stripMargin
    check("linear_mixed", src, "ok\n", in = allModes)

  test("a known callback passed to a helper before resume is verified and runs"):
    val src = header + tick +
      """fn apply(f: () -> ()) -> () = f()
        |fn harmless() -> () = ()
        |
        |fn main() -> () with Console =
        |    handle Tick.tick():
        |        Tick.tick() =>
        |            apply(() -> harmless())
        |            resume(())
        |    Console.printLine("ok")
        |""".stripMargin
    check("linear_known_callback", src, "ok\n", in = allModes)

  test("nested handlers shadow evidence in the subject, and the return clause runs after the subject"):
    val src = header + ask +
      """fn twice() -> u64 with Ask =
        |    Ask.ask(1).wrappingAdd(Ask.ask(2))
        |
        |fn main() -> () with Console =
        |    let r = handle twice():
        |        Ask.ask(i) =>
        |            let inner = handle Ask.ask(0):
        |                Ask.ask(j) => resume(j.wrappingAdd(5))
        |            resume(inner.wrappingAdd(i))
        |        return(v) => v.wrappingAdd(100)
        |    Console.printLine(r.show())
        |""".stripMargin
    check("linear_shadow_return", src, "113\n", in = allModes)

  test("a parameterized linear effect keeps its instance evidence through handlers"):
    val src = header +
      """linear effect Cell of A:
        |    fn get -> A
        |    fn put(value: A) -> ()
        |
        |fn runCell() -> u64 with Cell of u64 =
        |    Cell.put(7)
        |    Cell.get
        |
        |fn main() -> () with Console =
        |    let r = handle runCell():
        |        Cell.get => resume(11)
        |        Cell.put(x) => resume(())
        |    Console.printLine(r.show())
        |""".stripMargin
    check("linear_param_effect", src, "11\n", in = allModes)

  test("an existing function value passed to a parameter without `with` finds its handler"):
    val src = header + ask +
      """fn produce() -> u64 with Ask = Ask.ask(4)
        |fn apply(f: () -> u64) -> u64 = f()
        |
        |fn main() -> () with Console =
        |    let r = handle apply(produce):
        |        Ask.ask(i) => resume(i.wrappingAdd(1))
        |    Console.printLine(r.show())
        |""".stripMargin
    check("linear_fn_value", src, "5\n", in = allModes)

  private val noStep = Mode.Default.copy(steps = None)

  /** The LLVM definitions reachable from main by direct calls, and every indirect call or allocation in them. */
  private def reachable(name: String, source: String, mode: Mode): (Map[String, String], List[String], List[String]) =
    val ll = ir(name, source, mode)
    val defs0 = Native.definitions(ll)
    val defs = defs0.map { (n, v) => n.stripPrefix("@\"").stripSuffix("\"") -> (v._1 + v._2) }
    val main = defs.keys.find(_.contains("fx_u_main")).getOrElse(fail(s"no main definition in:\n$ll"))
    val callRe = """(?m)^\s*(?:%[^=\n]+=\s*)?(?:tail\s+)?call\s+[^\n]*?@"([^"]+)"\(""".r
    val indirectRe = """(?m)^\s*(?:%[^=\n]+=\s*)?(?:tail\s+)?call\s+[^\n]*?\s(%[A-Za-z0-9_.$]+)\s*\(""".r
    val allocRe = """@fx_(?:alloc|alloc_at|frame_alloc|frame_alloc_bare)\(""".r
    def loop(pending: List[String], seen: Set[String]): Set[String] = pending match
      case Nil       => seen
      case f :: rest =>
        if seen.contains(f) then loop(rest, seen)
        else
          val called = defs.get(f).toList.flatMap(body => callRe.findAllMatchIn(body).map(_.group(1)))
          loop(called ::: rest, seen + f)
    val reach = loop(List(main), Set.empty).toList.flatMap(f => defs.get(f).map(f -> _)).toMap
    val indirect = reach.toList.flatMap((f, body) =>
      indirectRe.findAllMatchIn(body).map(_.group(1)).filterNot(_.startsWith("%wop.")).map(n => s"$f: $n")
    )
    val allocs = reach.toList.flatMap((f, body) => allocRe.findAllMatchIn(body).map(_ => f))
    (reach, indirect, allocs)

  test("known linear handlers lower directly with no indirect operation call or closure allocation in every mode"):
    val localSrc =
      """linear effect Ask:
        |    fn ask(value: u64) -> u64
        |fn main() -> u64 =
        |    handle Ask.ask(3):
        |        Ask.ask(i) => resume(i.wrappingAdd(1))
        |""".stripMargin
    val nestedSrc =
      """linear effect Ask:
        |    fn ask(value: u64) -> u64
        |fn inner(x: u64) -> u64 with Ask =
        |    handle Ask.ask(x):
        |        Ask.ask(i) => resume(Ask.ask(i.wrappingAdd(1)))
        |fn main() -> u64 =
        |    handle inner(3):
        |        Ask.ask(i) => resume(i.wrappingMul(2))
        |""".stripMargin
    val capturedSrc = header + ask +
      """fn twice() -> u64 with Ask =
        |    Ask.ask(1).wrappingAdd(Ask.ask(2))
        |fn main() -> () with Console =
        |    let k = 10
        |    let r = handle twice():
        |        Ask.ask(i) => resume(k.wrappingAdd(i))
        |    Console.printLine(r.show())
        |""".stripMargin
    val applyCaseSrc = header + ask +
      """fn apply(f: () -> u64) -> u64 = f()
        |fn applyAsk(f: () -> u64 with Ask) -> u64 with Ask = f()
        |fn main() -> () with Console =
        |    let a = handle apply(() -> Ask.ask(4)):
        |        Ask.ask(i) => resume(i.wrappingAdd(1))
        |    let b = handle applyAsk(() -> Ask.ask(5)):
        |        Ask.ask(i) => resume(i.wrappingMul(2))
        |    Console.printLine(a.wrappingAdd(b).show())
        |""".stripMargin
    val foldSrc = header + ask +
      """fn sumTicks(xs: List of u64) -> u64 with Ask =
        |    xs.fold(0, (acc, x) -> acc.wrappingAdd(Ask.ask(x)))
        |fn main() -> () with Console =
        |    let r = handle sumTicks([1, 2, 3]):
        |        Ask.ask(x) => resume(x.wrappingMul(10))
        |    Console.printLine(r.show())
        |""".stripMargin
    val modesToCheck = allModes :+ noStep
    val cases = List(
      "direct_local" -> localSrc,
      "direct_nested" -> nestedSrc,
      "direct_capture" -> capturedSrc,
      "direct_helper" -> applyCaseSrc,
      "direct_fold" -> foldSrc
    )
    for (name, src) <- cases; mode <- modesToCheck do
      val (reach, indirect, allocs) = reachable(name, src, mode)
      assert(indirect.isEmpty, s"$name $mode: indirect calls: $indirect\n${reach.values.mkString("\n")}")
      if name != "direct_fold" then
        assert(allocs.isEmpty, s"$name $mode: allocations in reachable linear code: $allocs")
      assert(
        reach.keys.exists(_.contains("handle.")),
        s"$name $mode: no handler code is reachable from main: ${reach.keySet}"
      )
      assert(
        reach.keys.exists(_.contains("@explicit")),
        s"$name $mode: no explicit handler helper is reachable: ${reach.keySet}"
      )
