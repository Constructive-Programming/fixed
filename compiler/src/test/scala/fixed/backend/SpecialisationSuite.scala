package fixed.backend

/** Mandatory specialisation of known callbacks on derived folds, unfolds and unfoldNs (Rules
  * 7.4.b.2 and CM5.5), with emitted LLVM checked by following the functions actually called from
  * `main`, native output and runtime memory checks in every build mode. The LLVM is that of a package
  * ([[Native.packaged]]), where a call of an unknown closure goes to a function that the link writes; the programs run
  * are built as programs are.
  */
class SpecialisationSuite extends munit.FunSuite, EmitHarness:

  private val mandatoryModes = List(
    Mode.Default,
    Mode.NoSpecialise,
    Mode.NoSpecialise.copy(fusion = false),
    Mode.Default.copy(fusion = false),
    Mode.Default.copy(steps = None),
    Mode.Default.copy(steps = Some(0)),
    Mode.Default.copy(fusion = false, steps = None)
  )

  private val allocation =
    """(?:\bfx_alloc|\bfx_frame_alloc|\bfx_frame_alloc_bare|\bfx_alloc_at)\([^\n]*@"fx\.tag\.""".r

  /** What a call of an unknown closure names. */
  private val unknown = "@\"fx.fn."

  /** The definitions of `ir` reachable from `fx_u_main` by direct calls and function references, but for the prelude's
    * own helpers (`$natural` of a `show`) and what they call.
    */
  private def calledFromMain(ir: String): Map[String, String] =
    val defs = Native.definitions(ir)
    val refs = """@"fx_u_[^"$][^"]*"""".r
    def go(queue: List[String], seen: Map[String, String]): Map[String, String] =
      queue match
        case Nil                                 => seen
        case name :: rest if seen.contains(name) => go(rest, seen)
        case name :: rest                        =>
          defs.get(name) match
            case None            => go(rest, seen)
            case Some((_, body)) =>
              val next = refs.findAllMatchIn(body).map(_.matched).filter(defs.contains).toList
              go(next ++ rest, seen.updated(name, body))
    val start = defs.keys.filter(_.contains("\"fx_u_main\"")).toList
    go(start, Map.empty)

  /** No closure allocation and no indirect callback call in any function `main` calls. */
  private def assertNoCallbackClosure(ir: String, what: String): Map[String, String] =
    val reachable = calledFromMain(ir)
    val indirect = reachable.collect { case (name, body) if body.contains(unknown) => name }.toList.sorted
    assertEquals(indirect, Nil, s"$what: indirect callback in $indirect")
    val allocated =
      reachable.collect { case (name, body) if allocation.findFirstIn(body).isDefined => name }.toList.sorted
    assertEquals(allocated, Nil, s"$what: callback closure allocated in $allocated")
    reachable

  private val tree = "data Tree:\n    Leaf\n    Node(left: Tree, right: Tree)\n\n"

  test("issue 12: the derived Tree fold with two capturing lambdas allocates no closure and calls no unknown one"):
    val repro = header + tree +
      "fn size(t: Tree, n: u64) -> u64 with Overflow =\n" +
      "    t.fold(() -> n, (l, r) -> l + r + n)\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(size(Tree.Node(Tree.Leaf, Tree.Leaf), 3).show())\n"
    val _ = check("steps_repro", repro, "9\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val reachable = assertNoCallbackClosure(packaged("steps_repro", repro, m), s"$m")
      assert(reachable.keys.exists(_.contains("@explicit")), s"$m: no explicit helper called: ${reachable.keys}")
    }

  test("named functions passed as derived callbacks are called directly, with no wrapper closure"):
    val src = header + tree +
      "fn zero() -> u64 = 0\n" +
      "fn add(l: u64, r: u64) -> u64 with Overflow = l + r\n" +
      "fn first(x: A, y: A) -> A = x\n" +
      "fn size(t: Tree) -> u64 with Overflow = t.fold(zero, add)\n" +
      "fn root(t: Tree) -> u64 with Overflow = t.fold(zero, first)\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(size(Tree.Node(Tree.Leaf, Tree.Leaf)).show())\n" +
      "    Console.printLine(root(Tree.Node(Tree.Leaf, Tree.Leaf)).show())\n"
    val _ = check("named_callbacks", src, "0\n0\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val reachable = assertNoCallbackClosure(packaged("named_callbacks", src, m), s"$m")
      assert(
        !reachable.keys.exists(_.startsWith("@\"fx_u_fnvalue")),
        s"$m: a named wrapper survived: ${reachable.keys}"
      )
      assert(
        reachable.keys.exists(_.contains("fx_u_add")) && reachable.keys.exists(_.contains("fx_u_zero")) &&
          reachable.keys.exists(_.contains("fx_u_first")),
        s"$m"
      )
    }

  test("captured references in known callbacks are passed explicitly and released exactly once"):
    val src = header + tree +
      "fn render(t: Tree, tag: String) -> String =\n" +
      "    t.fold(() -> tag, (l, r) -> l.concat(r).concat(tag))\n\n" +
      "fn count(t: Tree, tag: String) -> u64 with Overflow =\n" +
      "    t.fold(() -> (if tag == \"abcd\": 1 else: 2), (l, r) -> l + r + (if tag == \"x\": 1 else: 2))\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    let t = Tree.Node(Tree.Node(Tree.Leaf, Tree.Leaf), Tree.Node(Tree.Leaf, Tree.Leaf))\n" +
      "    Console.printLine(render(t, \"ab\"))\n" +
      "    Console.printLine(count(t, \"abcd\").show())\n"
    val _ = check("captured_callbacks", src, "ababababababab\n10\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val _ = assertNoCallbackClosure(packaged("captured_callbacks", src, m), s"$m")
    }

  test("a known callback forwarded to a derived fold is specialised in every mode"):
    val src = header + tree +
      "fn via(t: Tree, g: (u64, u64) -> u64) -> u64 with Overflow =\n" +
      "    t.fold(() -> 1, g)\n\n" +
      "fn add(l: u64, r: u64) -> u64 with Overflow = l + r\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(via(Tree.Node(Tree.Leaf, Tree.Leaf), add).show())\n"
    val _ = check("forwarded_callback", src, "2\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val reachable = assertNoCallbackClosure(packaged("forwarded_callback", src, m), s"$m")
      assert(reachable.keys.exists(_.contains("via@")), s"$m: no specialised forwarder: ${reachable.keys}")
    }

  test("a known callback reaches a derived fold through a non-escaping wrapper lambda in every mode"):
    val src = header + tree +
      "fn via(t: Tree, g: (u64, u64) -> u64) -> u64 with Overflow =\n" +
      "    t.fold(() -> 1, (l, r) -> g(l, r))\n\n" +
      "fn add(l: u64, r: u64) -> u64 with Overflow = l + r\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(via(Tree.Node(Tree.Leaf, Tree.Leaf), add).show())\n"
    val _ = check("wrapped_callback", src, "2\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val reachable = assertNoCallbackClosure(packaged("wrapped_callback", src, m), s"$m")
      assert(reachable.keys.exists(_.contains("via@")), s"$m: no specialised forwarder: ${reachable.keys}")
      assert(
        reachable.keys.exists(_.contains("@explicit({")),
        s"$m: no helper specialised for the wrapper's captured closure: ${reachable.keys}"
      )
    }

  test("wrapper propagation carries captures of known closures and nontrivial bodies in every mode"):
    val src = header + tree +
      "fn via(t: Tree, g: (u64, u64) -> u64) -> u64 with Overflow =\n" +
      "    t.fold(() -> 1, (l, r) -> g(l, r) + 2)\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    let k = 5\n" +
      "    let tag = \"abcd\"\n" +
      "    let inner = (l: u64, r: u64) -> l + r + (if tag == \"abcd\": k else: 0)\n" +
      "    let outer = (l: u64, r: u64) -> inner(l, r) * 2\n" +
      "    Console.printLine(via(Tree.Node(Tree.Node(Tree.Leaf, Tree.Leaf), Tree.Leaf), outer).show())\n"
    val _ = check("wrapped_captures", src, "46\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val reachable = assertNoCallbackClosure(packaged("wrapped_captures", src, m), s"$m")
      assert(
        reachable.keys.exists(_.contains("@explicit({")),
        s"$m: no nested explicit helper: ${reachable.keys}"
      )
    }

  test("an escaping wrapper lambda stays a closure and dispatches dynamically"):
    val src = header +
      "fn wrap(g: (u64, u64) -> u64 with Overflow) -> ((u64, u64) -> u64 with Overflow) =\n" +
      "    (l, r) -> g(l, r) + 1\n\n" +
      "fn add(l: u64, r: u64) -> u64 with Overflow = l + r\n\n" +
      "fn callAll(fs: List of ((u64, u64) -> u64 with Overflow)) -> u64 with Overflow =\n" +
      "    fs.fold(0, (a, f) -> a + f(2, 3))\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    let fs = List.Cons(wrap(add), List.Nil)\n" +
      "    Console.printLine(callAll(fs).show())\n"
    val _ = check("escaping_wrapper", src, "6\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val reachable = calledFromMain(packaged("escaping_wrapper", src, m))
      val allocated = reachable.collect { case (name, body) if allocation.findFirstIn(body).isDefined => name }.toList
      assert(allocated.nonEmpty, s"$m: the escaping wrapper closure was removed")
      assert(reachable.values.exists(_.contains(unknown)), s"$m: the escaping wrapper's dynamic call was removed")
    }

  test("recursive wrapping of a known closure terminates with a bounded number of copies"):
    val depth = Steps.maxCaptureDepth + 4
    val src = header + tree +
      "rec fn loop(t: Tree, g: (u64, u64) -> u64, n: u64) -> u64 with Diverge + Overflow =\n" +
      "    if n == 0:\n" +
      "        t.fold(() -> 1, g)\n" +
      "    else:\n" +
      "        loop(t, (l, r) -> g(l, r), n - 1)\n\n" +
      "fn add(l: u64, r: u64) -> u64 with Overflow = l + r\n\n" +
      "fn main() -> () with Console + Diverge + Overflow =\n" +
      s"    Console.printLine(loop(Tree.Node(Tree.Leaf, Tree.Leaf), add, $depth).show())\n"
    val _ = check("recursive_wrapper", src, "2\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val reachable = calledFromMain(packaged("recursive_wrapper", src, m))
      val loops = reachable.keys.count(_.contains("fx_u_loop@"))
      assert(loops > 0, s"$m: no specialised loop copy: ${reachable.keys}")
      assert(
        loops <= Steps.maxCaptureDepth + 2,
        s"$m: $loops loop copies for depth $depth (bound ${Steps.maxCaptureDepth})"
      )
      assert(
        reachable.values.exists(_.contains(unknown)),
        s"$m: the recursive wrapper should fall back to a dynamic call at the bound"
      )
    }

  test("a known callback is specialised beside an unknown one, which still dispatches dynamically"):
    val src = header + tree +
      "fn mix(t: Tree, g: (u64, u64) -> u64) -> u64 with Overflow =\n    t.fold(() -> 1, g)\n\n" +
      "fn pick(fs: List of ((u64, u64) -> u64), t: Tree) -> u64 with Overflow =\n" +
      "    match fs:\n        List.Cons(f, _) => mix(t, f)\n        List.Nil => 0\n\n" +
      "fn add(l: u64, r: u64) -> u64 with Overflow = l + r\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    let fs = List.Cons(add, List.Nil)\n" +
      "    Console.printLine(pick(fs, Tree.Node(Tree.Leaf, Tree.Leaf)).show())\n"
    val _ = check("mixed_callbacks", src, "2\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val reachable = calledFromMain(packaged("mixed_callbacks", src, m))
      assert(reachable.keys.exists(_.contains("@explicit")), s"$m: the known callback was not inlined")
      assert(reachable.values.exists(_.contains(unknown)), s"$m: the unknown callback stopped dispatching dynamically")
      val allocated = reachable.collect { case (name, body) if allocation.findFirstIn(body).isDefined => name }.toList
      assertEquals(allocated, Nil, s"$m: a callback closure allocated in $allocated")
    }

  test("a large derived fold with more than the default step-size lets is still specialised"):
    val variants = (0 until 20).map(i => s"    V$i(x: u64)").mkString("\n") + "\n"
    val calls = (0 until 20).map(i => s"(x) -> x + k + $i").mkString(", ")
    val src = header + s"data Big:\n$variants\n" +
      s"fn total(b: Big, k: u64) -> u64 with Overflow =\n    b.fold($calls)\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(total(Big.V19(1), 2).show())\n"
    val unit = Native.compiled("large_fold.fixed", src)
    val lower = Lower(unit, fusion = false, scalar = false)
    val fns = lower.program.fold(ds => fail(s"$ds"), identity)
    val fold = fns.find(_.name.contains(".fold[")).getOrElse(fail(s"no generated fold: ${fns.map(_.name)}"))
    assert(Core.lets(fold.body).size > Steps.defaultSize, s"${fold.name} has ${Core.lets(fold.body).size} lets")
    val _ = check("large_fold", src, "22\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val _ = assertNoCallbackClosure(packaged("large_fold", src, m), s"$m")
    }

  test("a concrete clone forwarding its callback to a derived fold is specialised in every mode"):
    val src = header +
      "fn sumWith(xs: List of A, init: B, f: (B, A) -> B) -> B = xs.fold(init, f)\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(sumWith([1, 2, 3], 0, (a, x) -> a + x).show())\n"
    val _ = check("concrete_clone_callback", src, "6\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val reachable = calledFromMain(packaged("concrete_clone_callback", src, m))
      assert(reachable.keys.exists(_.contains("sumWith")), s"$m: ${reachable.keys}")
      val indirect = reachable.collect { case (name, body) if body.contains(unknown) => name }.toList.sorted
      assertEquals(indirect, Nil, s"$m: indirect callback in $indirect")
    }

  test("linear derived unfold, unfoldN and fold loops keep bounded stack and avoid callback closures in every mode"):
    val src = header +
      "data Chain:\n    End\n    Link(v: u64, next: Chain)\n\n" +
      "fn build(n: u64) -> Chain with Overflow =\n" +
      "    Chain.unfold(0, (i, build) -> if i >= n: Chain.End else: Chain.Link(i, build(i + 1)))\n\n" +
      "fn bound(n: u64) -> Chain with Overflow =\n" +
      "    Chain.unfoldN(n, 0, Chain.End, (i, build) -> Chain.Link(i, build(i + 1)))\n\n" +
      "fn total(xs: Chain) -> u64 with Overflow =\n    xs.fold(() -> 0, (v, acc) -> v + acc)\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(total(build(100000)).show())\n" +
      "    Console.printLine(total(bound(100000)).show())\n"
    val modes =
      List(Mode.Default, Mode.NoSpecialise, Mode.Default.copy(steps = None), Mode.Default.copy(fusion = false))
    val _ = check("linear_loops", src, "4999950000\n4999950000\n", in = modes)
    modes.foreach { m =>
      val _ = assertNoCallbackClosure(packaged("linear_loops", src, m), s"$m")
    }

  test("a non-linear tree unfoldN with a capturing step avoids closures and indirect calls"):
    val src = header + tree +
      "fn leafCount(t: Tree) -> u64 with Overflow = t.fold(() -> 1, (l, r) -> l + r)\n\n" +
      "fn build(n: u64) -> Tree with Overflow =\n" +
      "    Tree.unfoldN(3, 0, Tree.Leaf, (i, build) -> Tree.Node(build(i + n), build(i + n)))\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(leafCount(build(2)).show())\n"
    val _ = check("tree_unfold_n", src, "8\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val _ = assertNoCallbackClosure(packaged("tree_unfold_n", src, m), s"$m")
    }

  test("escaping closures and callbacks loaded from data remain allocated and dispatch dynamically"):
    val src = header +
      "fn mk(n: u64) -> () -> u64 = () -> n\n\n" +
      "fn run(f: () -> u64) -> u64 = f()\n\n" +
      "fn keep(n: u64) -> List of (() -> u64) = List.Cons(() -> n, List.Nil)\n\n" +
      "fn callAll(fs: List of (() -> u64)) -> u64 with Overflow =\n" +
      "    fs.fold(0, (a, f) -> a + f())\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(callAll(keep(3)).show())\n" +
      "    Console.printLine(run(mk(4)).show())\n"
    val modes =
      List(Mode.Default, Mode.NoSpecialise, Mode.Default.copy(steps = None), Mode.Default.copy(fusion = false))
    val _ = check("escaping_callbacks", src, "3\n4\n", in = modes)
    modes.foreach { m =>
      val reachable = calledFromMain(packaged("escaping_callbacks", src, m))
      val allocated = reachable.collect { case (name, body) if allocation.findFirstIn(body).isDefined => name }.toList
      assert(allocated.nonEmpty, s"$m: the escaping closure was removed")
      assert(reachable.values.exists(_.contains(unknown)), s"$m: the dynamic callback call was removed")
    }

  test("optional copies of other higher-order calls stay under --no-step-copies and the size cap"):
    val src = header +
      "fn bump(xs: List of u64) -> List of u64 with Overflow = xs.map((x) -> x + 1)\n\n" +
      "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(bump([1, 2]).fold(0, (a, x) -> a + x).show())\n"
    val optional = List(Mode.Default, Mode.NoSpecialise, Mode.Default.copy(fusion = false))
    val off = List(Mode.Default.copy(steps = None), Mode.Default.copy(steps = Some(0)))
    val _ = check("optional_copies", src, "5\n", in = optional ++ off)
    optional.foreach { m =>
      val reachable = calledFromMain(packaged("optional_copies", src, m))
      val indirect = reachable.collect { case (name, body) if body.contains(unknown) => name }.toList.sorted
      assertEquals(indirect, Nil, s"$m: $indirect")
    }
    off.foreach { m =>
      val reachable = calledFromMain(packaged("optional_copies", src, m))
      assert(reachable.values.exists(_.contains(unknown)), s"$m: the optional map copy was not turned off")
    }

  private val keys = "data Set:\n    E\n    N(l: Set, k: u64, r: Set)\n" +
    (1 to 14).map(i => s"    V$i(l: Set, k: u64, r: Set)\n").mkString + "\n"

  /** A search in `keys`: `step` is the callback of `N`, whose function of the left field is `l`. */
  private def search(step: String, more: String = ""): String =
    val others = (1 to 14).map(_ => ", (_, _, _, _, _) -> false").mkString
    header + keys + s"fn has(t: Set, x: u64$more) -> bool =\n    t.para(() -> false, $step$others)\n\n"

  /** A callback above the size limit of the optional copies ([[Steps.defaultSize]]). */
  private val path =
    s"(_, l, k, _, r) -> if k${".wrappingMul(3).wrappingAdd(x)" * 20} == 5: false else: if x < k: l() else: if x > k: r() else: true"
  private val small = "Set.N(Set.N(Set.E, 1, Set.E), 2, Set.E)"

  test("Rule 7.4.g: a search with `para` builds no function and changes no count, whatever the number of variants"):
    val src = search(path) + "fn main() -> () with Console =\n" +
      s"    let t = $small\n    Console.printLine(has(t, 1).show().concat(has(t, 3).show()))\n"
    val _ = check("para_search", src, "truefalse\n", in = mandatoryModes)
    mandatoryModes.foreach { m =>
      val run = assertNoCallbackClosure(packaged("para_search", src, m), s"$m")
      val counting =
        run.filter((n, b) => (n.contains("Set.para") || n.contains("lambda")) && b.contains("call void @fx_d"))
      assertEquals(counting.keys.toList, Nil, s"$m")
    }

  test("§19: the memory report lists each `para` that builds functions, with the reason"):
    val reason = """form: one function for each recursive field\s+reason: (.*)""".r
    def paras(src: String): List[String] =
      val unit = fixed.compileCode(src)
      val report = MemoryReport.text(unit, Backend.analyse(unit).fold(ds => fail(s"lowering failed: $ds"), identity))
      reason.findAllMatchIn(report).map(_.group(1)).toList
    def called(as: String) =
      s"fn main() -> () with Console =\n    Console.printLine(has($small, 1$as).show())\n"
    assertEquals(paras(search(path) + called("")), Nil)
    val kept = "(_, l, k, _, r) -> [l, r].fold(x == k, (b, g) -> if x < k: l() else: if x > k: r() else: b)"
    assertEquals(
      paras(search(kept) + called("")),
      List("a callback does more with the function of a field than call it")
    )
    val passed = search("step", ", step: (Set, () -> bool, u64, Set, () -> bool) -> bool")
    val pick =
      s"fn main() -> () with Console =\n    let t = $small\n    let x = [1, 2].fold(0, (a, b) -> a.wrappingAdd(b))\n" +
        "    let one = (_: Set, l: () -> bool, k: u64, _: Set, r: () -> bool) -> k == x || l() || r()\n" +
        "    let two = (_: Set, l: () -> bool, k: u64, _: Set, r: () -> bool) -> k > x && l() && r()\n" +
        "    Console.printLine(has(t, 1, if x == 3: one else: two).show())\n"
    assertEquals(paras(passed + pick), List("the callback for `N` is not known where `para` is called"))
