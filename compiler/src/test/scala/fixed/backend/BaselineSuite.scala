package fixed.backend

import java.nio.file.{Files, Path}

import fixed.diagnostics.DiagCode
import fixed.driver.CompilationUnit

/** Baseline versions (`spec/compilation_model.md` Rule CM3.1) in the Core lowered with no clone
  * chosen (`--no-specialise`, and round 0 of the default mode): one version per polymorphic
  * function or generated member, whatever the number of instantiations, with its values of
  * parameter type in slots (Rule CM3.3). Each test would fail on a monomorphising backend. Where
  * noted, a test reads the default mode's Core instead.
  */
class BaselineSuite extends munit.FunSuite:

  /** A program under test: its `source`, compiled under `name`. */
  final private case class Program(name: String, source: String):
    lazy val unit: CompilationUnit = Native.compiled(s"$name.fixed", source)

    /** Lowered with no clone (`--no-specialise`), with the lowering's bookkeeping. */
    def lowered(fusion: Boolean = true): (Lower, List[Fn]) =
      val lower = Lower(unit, fusion = fusion, scalar = false)
      (lower, lower.program.fold(ds => fail(s"$name: ${ds.map(_.message)}"), identity))

    /** The functions the default mode builds, with every cell built ([[ScalarReplace]] off). */
    def specialised(fusion: Boolean = true): List[Fn] =
      Backend.analyse(unit, fusion = fusion, scalar = false).fold(ds => fail(s"$name: ${ds.map(_.message)}"), _.fns)

  private def file(path: String): String = Files.readString(Path.of(s"$path.fixed"))

  extension (fns: List[Fn])
    private def named(name: String): Fn = fns.find(_.name == name).getOrElse(fail(s"no $name in ${fns.map(_.name)}"))

    /** `f` and the code of every closure it builds, transitively. */
    private def withClosures(f: String): List[Fn] =
      val fn = fns.named(f)
      fn :: Core.lets(fn.body).collect { case (_, Rhs.Closure(code, _, _)) => code }.flatMap(fns.withClosures)

  /** The baseline versions `main` reaches. */
  private def reached(lower: Lower, fns: List[Fn]): Set[String] =
    Core.reach(Set("main"), fns.map(f => f.name -> f).toMap) & lower.baselines.toSet

  /** For each example and benchmark: how many baseline versions `--no-specialise` reaches. None of
    * them lowers a function per instance any more. A change in either is a change in what is
    * measured. A fused site ([[Fusion]]) calls none of its `unfold`, `map` and `fold`: `01_basics`
    * reaches `fibIter` and its `Nat` pair, not fused because its step's `k - 1` on `N` performs
    * `Overflow` (`spec/effects.md` Rule E3.6.c; Rule 7.4.b.1, condition 4), and `arithmeticOrNone`, which the
    * `checked…` entries of its table of `Numeric` call (`spec/stdlib.md` §4.9); `printFibs`' pair is fused. `04_json` does not reach the `Nat` pair of the prelude's `repeatStr`; `nat_loop` and
    * `list_pipeline` reach no `Nat` pair.
    * With specialisation off, `records` and `fail_chain` reach their generic consumers and list
    * operations as well, and the `$combined` of a list's `foldMap`. The producer and consumer do not fuse across
    * those baseline calls.
    * `bintrees` keeps its tree (two
    * folds read it) and reaches `Tree`'s `fold`; its `unfold`'s step is inlined into a function of
    * its own ([[Fusion]]), so `Tree`'s `unfold` is not reached. Every benchmark reaches `Parsed`'s
    * `fold`, through which `readSize` reads its sizes, and the two generic helpers of the prelude's integer `parse`. What shows a
    * number reaches none more: the bytes of its digits are an `Array of u8`.
    * `03_option_result` also reaches the prelude's `show` of `ParseError`, the error of its `parse`.
    */
  private val programs = List(
    "examples/01_basics" -> 4,
    "examples/03_option_result" -> 4,
    /** `04_json` declares its own `Json`; the prelude's `satisfies` bodies fill its list tables. A list's `find` is
      * the default of `Folding`, which folds the `Maybe` it has found so far, and its `foldMap` calls the prelude's
      * `$combined`. The `show` of a number is the prelude's.
      */
    "examples/04_json" -> 13,
    "examples/05_phantom_types" -> 14,
    "bench/programs/placement/bintrees" -> 4,
    "bench/programs/fusion/nat_loop" -> 3,
    "bench/programs/fusion/list_pipeline" -> 3,
    "bench/programs/fusion/records" -> 9,
    "bench/programs/recursion/fail_chain" -> 8
  )

  test("every example and benchmark: the baseline versions reached, and no function lowered per instance"):
    programs.foreach { (path, baselines) =>
      val (lower, fns) = Program(path, file(path)).lowered()
      assertEquals(reached(lower, fns).size, baselines, s"$path: ${reached(lower, fns)}")
      assertEquals(lower.instances.toMap, Map.empty[String, String], path)
    }

  test("records folds a List of Order through the baseline foldLeft, its accumulator a slot"):
    val records = Program("records", file("bench/programs/fusion/records"))
    val folds = (fns: List[Fn]) => fns.map(f => Steps.origin(f.name)).filter(_.contains(".foldLeft[")).distinct

    /** Unfused, since [[Fusion]] inlines `total` and fuses it: the baseline and the clones at
      * `List of Order` (`total`) and at `List of u64` (`main`'s fold of `indices(100)`), each called
      * through its copy for its step (`@`, [[Steps]]).
      */
    assertEquals(
      folds(records.specialised(fusion = false)).sorted,
      List("List of A.foldLeft[R]", "List of Order.foldLeft[f64]", "List of u64.foldLeft[f64]")
    )
    val (_, fns) = records.lowered(fusion = false)
    assertEquals(folds(fns), List("List of A.foldLeft[R]"))
    val f = fns.named("List of A.foldLeft[R]")
    assertEquals(f.params.map(_.ctype).take(2), List(CType.Witness, CType.Witness))
    assertEquals(f.params.map(_.ctype).drop(2), List(CType.Boxed, CType.Slot("w.R"), CType.Boxed))
    assertEquals(f.ret, CType.Slot("w.R"))

  test("a generic function called at String and at i8 has one version; every value of parameter type is a slot"):
    val (lower, fns) = Program("generic", BaselineSuite.generic).lowered()
    assertEquals(lower.instances.toMap, Map.empty[String, String])
    List("pair", "last", "swap").foreach { f =>
      assert(lower.baselines(f), lower.baselines)
      assertEquals(fns.count(g => g.name == f || g.name.startsWith(s"$f[")), 1, fns.map(_.name))
    }
    val last = fns.named("last")
    val w = last.params.head
    assertEquals(w.ctype, CType.Witness)
    assertEquals(last.params.tail.map(_.ctype), List(CType.Boxed, CType.Slot(w.name)))
    assertEquals(last.ret, CType.Slot(w.name))

    /** The variables that hold values of the program (lowering types them), not the sizes and
      * offsets of the tuple's layout, which its witnesses give ([[Accessors]]).
      */
    val variables = Core.lets(fns.named("swap").body).map(_._1).filter(v => lower.types.contains(v.name)).map(_.ctype)
    assert(variables.count(_.slot) >= 2, variables)
    assert(!variables.exists { case _: CType.Int | _: CType.Float | CType.Bool => true; case _ => false }, variables)

  test("fibIter has one version, its N a slot; its arithmetic, literals and == are table calls"):
    val basics = Program("01_basics", file("examples/01_basics"))
    val u = basics.unit
    val (lower, fns) = basics.lowered()
    assert(lower.baselines("fibIter"), lower.baselines)
    assertEquals(fns.map(_.name).filter(_.startsWith("fibIter")), List("fibIter"))
    val fib = fns.named("fibIter")
    val (w, t, te) = (fib.params(0), fib.params(1), fib.params(2))
    assertEquals(fib.params.map(_.ctype), List(CType.Witness, CType.Table, CType.Table, CType.Slot(w.name)))
    assertEquals(fib.ret, CType.Slot(w.name))

    /** The `Nat` step of `fibIter` performs `Overflow` on `N` (`spec/effects.md` Rule E3.6.c), so
      * its site is not fused (Rule 7.4.b.1, condition 4): its closures' arithmetic on `N` goes
      * through the table.
      */
    val loops = Core.reach(Set("fibIter"), fns.map(f => f.name -> f).toMap).filter(_.startsWith("fused."))
    assert(loops.isEmpty, fns.map(_.name))
    val rhss = fns.withClosures("fibIter").flatMap(f => Core.lets(f.body).map(_._2))
    assert(!rhss.exists { case Rhs.Prim(_, as) => as.exists(_.tpe.slot); case _ => false }, rhss)
    val entries = Tables.members(u.symbols, u.symbols.scope("Numeric"))
    val called = rhss.collect { case Rhs.CallTable(`t`, i, _, _) => entries(i) }
    assertEquals(called.toSet, Set("fromI64", "sub", "add"))
    val eqs = Tables.members(u.symbols, u.symbols.scope("Eq"))
    val compared = rhss.collect { case Rhs.CallTable(`te`, i, _, _) => eqs(i) }
    assertEquals(compared.toSet, Set("eq"), "`==` through the table of `Eq`, `Numeric + Eq` (spec/stdlib.md §4.9)")
    assertEquals(
      basics.specialised().map(_.name).filter(_.startsWith("fibIter")).sorted,
      List("fibIter", "fibIter[u64]")
    )

  test("`String` has a full table of `Ord`: calls at `String` and at a number share the baseline"):
    val (lower, fns) = Program("same_at_two", BaselineSuite.sameAtTwo).lowered()
    assert(lower.baselines("same"), lower.baselines)
    assertEquals(lower.instances.toMap, Map.empty[String, String])
    assertEquals(fns.map(_.name).filter(_.startsWith("same")), List("same"))

  test("a failed baseline attempt keeps none of what it built: the function is an instance, its callee a baseline"):
    val (lower, fns) = Program("failed_attempt", BaselineSuite.failedAttempt).lowered()
    assertEquals(lower.instances.keySet.toSet, Set("half[f64,Parsed of f64]"))
    assert(lower.instances("half[f64,Parsed of f64]").contains("a variant pattern"), lower.instances)
    assertEquals(lower.baselines.toSet.filterNot(_.startsWith("$")), Set("ident"))
    assertEquals(
      fns.map(_.name).filter(n => n.startsWith("half") || n.startsWith("ident")).sorted,
      List("half[f64,Parsed of f64]", "ident")
    )

  test("join has one version: its parts a slot of an implicit type parameter, folded through its Folding table"):
    val (lower, fns) = Program("04_json", file("examples/04_json")).lowered()
    assertEquals(fns.map(_.name).filter(_.startsWith("join")), List("join"))
    val join = fns.named("join")
    val (w, t) = (join.params(0), join.params(1))
    assertEquals(join.params.map(_.ctype), List(CType.Witness, CType.Table, CType.Slot(w.name), CType.Boxed))
    val body = Core.lets(join.body).map(_._2)
    assert(body.exists { case Rhs.CallTable(`t`, 0, _, _) => true; case _ => false }, body)
    assert(!Core.callees(join.body).exists(_.contains("foldLeft")), Core.callees(join.body))
    assert(lower.baselines("mapOptional"), lower.baselines)

    /** The callee's `Maybe of B`, laid out by `B`'s witness ([[Accessors]]), not the caller's choice `w.is.<n>`. */
    assert(
      fns.named("mapOptional").ret match { case CType.Slot(w) => w.startsWith("w.of."); case _ => false },
      s"`Optional.none` is typed apart: the callee chooses: ${fns.named("mapOptional").ret}"
    )

  test("count and sum over `is Folding of ...` have one version each, called at three list types"):
    val (lower, fns) = Program("anonymous", BaselineSuite.anonymous).lowered()
    assertEquals(lower.instances.toMap, Map.empty[String, String])
    List("count", "sum").foreach(f => assertEquals(fns.map(_.name).filter(_.startsWith(f)), List(f)))
    val hidden = fns.named("sum").params.take(4)
    assertEquals(hidden.map(_.ctype), List(CType.Witness, CType.Table, CType.Witness, CType.Table))
    assert(hidden(0).name.startsWith("w.N.") && hidden(2).name.startsWith("w.isFolding"), hidden)

  test("two parameters with one anonymous bound are two type parameters: one baseline serves both calls"):
    val (lower, fns) = Program("unshared", BaselineSuite.unshared).lowered()
    assert(lower.instances.isEmpty, lower.instances)
    assert(lower.baselines("two"), lower.baselines)
    assertEquals(
      fns.named("two").params.map(_.ctype).take(4),
      List(CType.Witness, CType.Table, CType.Witness, CType.Table)
    )

  test("`compare` on `String` has a table entry: a call through `Ord` at `String` is the baseline's"):
    val src = "fn less(a: T is Ord, b: T) -> bool = a.compare(b).fold(() -> true, () -> false, () -> false)\n\n" +
      "fn main() -> () =\n    let _n = less(\"a\".concat(\"b\"), \"c\")\n    ()\n"
    val (lower, fns) = Program("less", src).lowered()
    assert(lower.baselines("less") && lower.instances.isEmpty, lower.instances)
    assert(fns.exists(_.name == "String.compare"), fns.map(_.name))

  test("a table entry with no generated member runs the prelude's satisfies body: List's foldRight"):
    val src = "fn right(xs: is Folding of u8) -> u64 with Overflow = xs.foldRight(0, (x, n) -> n + 1)\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Overflow =\n    let _n = right([byte(1), byte(2)])\n    ()\n"
    val (lower, fns) = Program("right", src).lowered()
    assert(lower.baselines("right"), lower.baselines)
    assert(fns.exists(_.name == "List of A satisfies Folding: foldRight[R]"), fns.map(_.name))

  test("polymorphic recursion: a clone calls the baseline version at a deeper key (default mode)"):
    val fns = Program("poly", file("compiler/src/test/fixed/modes/poly_recursion")).specialised()
    val leaves = fns.map(_.name).filter(_.startsWith("leaves")).sorted
    assertEquals(leaves, List("leaves", "leaves[i64]"))
    assert(Core.callees(fns.named("leaves[i64]").body)("leaves"), "the clone calls the baseline version")

  test("a generic nested function as a value is B005, its calls are not"):
    val src = "fn outer(v: u8) -> String =\n    fn inner(z: R is Show) -> String = z.show()\n" +
      "    let g = inner\n    inner(v).concat(g(v))\n\nfn main() -> () =\n    let s = outer(1)\n    ()\n"
    val ds = Lower(Program("nested", src).unit).program.fold(identity, fns => fail(s"lowered: ${fns.map(_.name)}"))
    assertEquals(ds.map(d => (d.code, d.span.start)), List((DiagCode.B005, src.indexOf("inner\n"))))

  test("polymorphic recursion with no baseline version is B005, not an endless instance chain"):
    val read = "match r:\n            Parsed.Ok(v) => v\n            Parsed.Err(_) => 0\n"
    val src = "data N of A:\n    Leaf(a: A)\n    Deep(n: N of List of A)\n\n" +
      "rec fn half(n: N of A, r: R is Result of (ParseError, u64)) -> u64 =\n    match n:\n        N.Leaf(_) => " +
      read.replace("\n    ", "\n        ") + "        N.Deep(m) => half(m, r)\n\n" +
      "fn main() -> () =\n    let h = half(N.Leaf(1), u64.parse(\"3\"))\n    ()\n"
    val ds = Lower(Program("half", src).unit).program.fold(identity, fns => fail(s"lowered: ${fns.map(_.name)}"))
    assert(ds.exists(d => d.code == DiagCode.B005 && d.message.contains("polymorphic recursion of `half`")), ds)
    val finite = List(
      src.replace("half(m, r)", "half(N.Leaf([1]), r)").replace("-> u64 =", "-> u64 with Diverge =")
        .replace("-> () =", "-> () with Diverge ="),
      "rec fn f(a: A, r: R is Result of (ParseError, u64), n: u64) -> u64 with Diverge + Overflow =\n" +
        s"    if n == 0:\n        $read    else: g(7, r, n - 1)\n\n" +
        "rec fn g(b: B, r: R is Result of (ParseError, u64), n: u64) -> u64 with Diverge + Overflow =\n" +
        "    if n == 0: 1 else: f([b], r, n - 1)\n\n" +
        "fn main() -> () with Diverge + Overflow =\n    let h = f(1, u64.parse(\"1\"), 3)\n    ()\n"
    )
    finite.foreach(p => assert(Lower(Program("finite", p).unit).program.isRight, s"a finite chain of instances:\n$p"))

  test("05: a phantom type parameter gets no witness; a result built by a constructor requirement is the caller's"):
    val phantom = Program("05_phantom_types", file("examples/05_phantom_types"))
    val (_, fns) = phantom.lowered()
    List("inspect", "showQuantity").foreach { f =>
      val fn = fns.named(f)
      assertEquals(fn.params.map(_.ctype).take(3), List(CType.Witness, CType.Table, CType.Slot(fn.params.head.name)), f)
      assert(!fn.params.exists(_.name.startsWith("w.S.")) && !fn.params.exists(_.name.startsWith("w.U.")), fn.params)
    }
    val add = fns.named("add")
    assertEquals(add.params.map(_.ctype).take(4), List(CType.Witness, CType.Table, CType.Witness, CType.Table))
    assert(!add.params.exists(_.name.startsWith("w.U.")), add.params)
    val unlock = fns.named("unlock")
    val List(wIn, tIn, wOut, tOut, door) = unlock.params: @unchecked
    assertEquals(List(wIn, tIn, wOut, tOut).map(_.ctype), List(CType.Witness, CType.Table, CType.Witness, CType.Table))
    assertEquals((door.ctype, unlock.ret), (CType.Slot(wIn.name), CType.Slot(wOut.name)))
    val calls = Core.lets(unlock.body).collect { case (_, Rhs.CallTable(t, i, _, _)) => (t, i) }
    assertEquals(
      calls.toSet,
      Set[(Atom, Int)]((tIn, 1), (tOut, 0)),
      "`name` on the argument table, `new` on the result one"
    )
    val plain = phantom.specialised()
    assertEquals(plain.named("inspect[Door of Locked]").params.map(_.ctype), List(CType.Boxed))

  test("with the reference budget, the default mode adds a clone per requested key to the baseline version"):
    val fns = Program("generic", BaselineSuite.generic).specialised()
    assertEquals(fns.map(_.name).filter(_.startsWith("last")).sorted, List("last", "last[String]", "last[i8]"))

  /** LLVM accepts a call whose argument or result types differ from the callee's, with undefined
    * behaviour, so `EmitLLVM.direct` refuses one: a slot passed to an `f32` parameter (what a
    * missing move in `Steps.call` would emit), and an `f32` result taken as a slot.
    */
  test("a direct call whose argument or result type differs from the callee's is refused"):
    val (f32, slot) = (CType.Float(32), CType.Slot("w"))
    val x: Atom.Var = Atom.Var("x", f32)
    val half = Fn("half", List(x), f32, Expr.Ret(x))
    def caller(arg: CType, res: CType) =
      val a: Atom.Var = Atom.Var("a", arg)
      val r: Atom.Var = Atom.Var("r", res)
      Fn("main", List(a), res, Expr.Let(r, Rhs.Call("half", List(a), runtime = false), Expr.Ret(r)))
    def emit(f: Fn) = EmitLLVM(Frames.none(Nil), internal = true).program(List(half, f))
    assert(emit(caller(f32, f32)).contains("call float"))
    assert(intercept[IllegalArgumentException](emit(caller(slot, f32))).getMessage.contains("half's parameter 0"))
    assert(intercept[IllegalArgumentException](emit(caller(f32, slot))).getMessage.contains("half returns"))

  test("a derived unfold is named by its seed's type, not by the seed's representation"):
    val seeds = Program("seeds", file("compiler/src/test/fixed/modes/unfold_seeds"))
    val names = seeds.specialised().map(f => Steps.origin(f.name)).filter(_.startsWith("List of u64.unfold[")).distinct
    assertEquals(names.sorted, List("List of u64.unfold[Box of i64]", "List of u64.unfold[String]"))

  /** A library root (Rule CM3.2) that builds an instance of a generic type whose layout its type parameters decide
    * (Rule CM3.7) is its baseline version, taking their witnesses; one that does not still takes none.
    */
  test("a generic root that builds `Two of (B, A)` takes the witnesses of A and B"):
    val src = "pub data Two of (A, B):\n  Two(first: A, second: B)\n" +
      "pub fn exchange(a: A, b: B) -> Two of (B, A) = Two.Two(b, a)\npub fn identity(x: T) -> T = x\n"
    val unit = Native.compiled("exchange.fixed", src)
    val fns =
      Backend.analyse(unit, roots = List("exchange", "identity")).fold(ds => fail(ds.map(_.message).toString), _.fns)
    val params = fns.map(f => f.name -> f.params).toMap
    assertEquals(params("exchange").map(_.ctype).take(2), List(CType.Witness, CType.Witness))
    assertEquals(params("exchange").size, 4)
    assertEquals(params("identity").size, 1)

object BaselineSuite:

  /** A generic function at a reference type and at a narrow signed scalar. */
  val generic = "use std.io.Console\n\n" +
    "fn pair(x: A, y: A) -> List of A = [x, y]\n\n" +
    "fn last(xs: List of A, d: A) -> A = xs.fold(d, (acc, x) -> x)\n\n" +
    "fn swap(p: (A, B)) -> (B, A) =\n    let (a, b) = p\n    (b, a)\n\n" +
    "fn byte(x: i8) -> i8 = x\n\n" +
    "fn main() -> () with Console =\n" +
    "    Console.printLine(last(pair(\"a\".concat(\"b\"), \"c\".concat(\"d\")), \"none\"))\n" +
    "    Console.printLine(last(pair(byte(-3), byte(-100)), byte(0)).show())\n" +
    "    let p = swap((byte(-7), \"x\".concat(\"y\")))\n" +
    "    Console.printLine(p.first.concat(p.second.show()))\n"

  /** `same` at `i64` and at `String`, which both have an `Ord` table. */
  val sameAtTwo = "use std.io.Console\n\nfn same(a: N is Ord, b: N) -> bool = a == b\n\n" +
    "fn main() -> () with Console =\n    Console.printLine(same(\"x\", \"x\").show())\n" +
    "    Console.printLine(same(\"x\", \"y\").show())\n" +
    "    Console.printLine(same(3, 4).show())\n"

  /** `half`'s baseline attempt calls `ident`, then fails on the pattern of a bounded value: `half` is an instance. */
  val failedAttempt = "use std.io.Console\n\nfn ident(x: A) -> A = x\n\n" +
    "fn half(x: N is Numeric, r: R is Result of (ParseError, N)) -> N with Arithmetic =\n    let y = ident(x)\n" +
    "    match r:\n        Parsed.Ok(v) => y * v\n        Parsed.Err(_) => y\n\n" +
    "fn main() -> () with Console + Arithmetic =\n    Console.printLine(half(3.0, f64.parse(\"0.5\")).show())\n"

  /** Functions over an anonymous `Folding` bound, at `List of String`, `List of u8` and `List of i64`. */
  val anonymous =
    "use std.io.Console\n\nfn count(xs: is Folding of A) -> u64 with Overflow = xs.fold(0, (n, x) -> n + 1)\n\n" +
      "fn sum(zero: N is Numeric, xs: is Folding of N) -> N with Arithmetic = xs.fold(zero, (a, x) -> a + x)\n\n" +
      "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Console + Arithmetic =\n" +
      "    Console.printLine(count([\"a\".concat(\"b\"), \"c\".concat(\"d\")]).show())\n" +
      "    Console.printLine(count([byte(1), byte(2), byte(3)]).show())\n" +
      "    Console.printLine(sum(byte(0), [byte(200), byte(50)]).show())\n" +
      "    Console.printLine(sum(0, [200, 100]).show())\n" +
      "    Console.printLine(join([\"x\".concat(\"y\"), \"z\"], \", \"))\n"

  /** `two` at one type for both parameters and at two: each anonymous bound is a type parameter of
    * its own (`spec/type_system.md` §5.1), so one baseline version serves both calls.
    */
  val unshared = "use std.io.Console\n\nfn two(a: is Show, b: is Show) -> String = a.show().concat(b.show())\n\n" +
    "fn byte(x: u8) -> u8 = x\n\nfn main() -> () with Console =\n" +
    "    Console.printLine(two(byte(7), \"x\".concat(\"y\")))\n" +
    "    Console.printLine(two(byte(1), byte(2)))\n"
