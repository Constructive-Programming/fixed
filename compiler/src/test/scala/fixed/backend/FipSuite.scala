package fixed.backend

import java.nio.file.{Files, Path}

import fixed.CompilationUnit
import fixed.ast.Trees
import fixed.backend.Native.bump
import fixed.util.DiagCode

/** The `fip` contract and the memory report (`docs/plans/phase-3.4-qtt.md` 3.4.M5,
  * `spec/memory_management.md` §18–§19).
  */
class FipSuite extends munit.FunSuite:

  private val list = Native.listData + "data P:\n    P(a: u64, b: u64)\n\n" + Native.first

  private def unit(src: String): CompilationUnit = Native.compiled("<unit>", src)

  /** The `fip` violations of `code` whose `main` prints `body`, as their rule items. */
  private def violations(code: String, body: String, effects: String = "Console + Overflow"): List[String] =
    val u = unit(code + s"fn main() -> () with $effects =\n    Console.printLine(($body).show())\n")
    Backend.compile(u) match
      case Right(_) => Nil
      case Left(ds) =>
        assert(ds.forall(_.code == DiagCode.E110), ds)
        ds.map(d => "Rule MM18\\.[0-9]\\([0-9]\\)".r.findFirstIn(d.message).getOrElse(d.message))

  test("fip and fip(strict) parse as contracts on fn declarations"):
    val u =
      unit(list + "fip fn a(x: u64) -> u64 = x\n\nfip(strict) fn b(x: u64) -> u64 = x\n\nfn c(x: u64) -> u64 = x\n")
    val fips = Trees.subtrees(u.tree.get).collect { case f: Trees.FnDecl => f.name -> f.fip }.toMap
    assertEquals(fips("a"), Some(Trees.Fip.Plain))
    assertEquals(fips("b"), Some(Trees.Fip.Strict))
    assertEquals(fips("c"), None)

  test("a function that reuses its exclusive input meets fip and fip(strict)"):
    assertEquals(violations(list + "fip " + bump, "first(bump(L.C(1, L.E)))"), Nil)
    assertEquals(violations(list + "fip(strict) " + bump, "first(bump(L.C(1, L.E)))"), Nil)

  test("an allocation kept by an unknown closure breaks fip (heap, RC)"):
    val code = list + "fip fn bad(f: (P) -> u64, x: u64) -> u64 = f(P.P(x, x))\n\n"
    assertEquals(violations(code, "bad((p) -> p.a, 1)", "Console").toSet, Set("Rule MM18.1(1)", "Rule MM18.1(2)"))

  test("fip(strict) rejects an allocation that reuses nothing"):
    val code = list + "fip(strict) fn mk(x: u64) -> P = P.P(x, x)\n\nfn get(p: P) -> u64 = p.a\n\n"
    assertEquals(violations(code, "get(mk(1))", "Console"), List("Rule MM18.2(1)"))

  /** A violation names what the program wrote, never a variable the compiler made (`cell.51`).
    * A generic rebuild in a baseline version (`--no-specialise`) reads its fields through
    * witnesses, which the contract counts; it reuses its argument's cell, so nothing more is reported.
    */
  test("fip violations name constructors and types, not compiler variables"):
    val messages = (src: String, mode: Mode) =>
      Backend.compile(unit(src), mode).left.toOption.toList.flatten.map(_.message)
    val mk = list + "fip(strict) fn mk(x: u64) -> P = P.P(x, x)\n\nfn get(p: P) -> u64 = p.a\n\n" +
      "fn main() -> () with Console =\n    Console.printLine(get(mk(1)).show())\n"
    assert(messages(mk, Mode.Default).exists(_.contains("the constructor `P.P` in `mk` reuses no consumed cell")))
    val pair = "use std.io.Console\n\ndata Pair of (A, B):\n    Q(a: A, b: B)\n\n" +
      "fip(strict) fn swap(p: Pair of (A, B)) -> Pair of (B, A) =\n    match p:\n        Pair.Q(x, y) => Pair.Q(y, x)\n\n" +
      "fn main() -> () with Console =\n    match swap(Pair.Q(\"a\".concat(\"b\"), 7)):\n" +
      "        Pair.Q(n, s) => Console.printLine(s.concat(n.show()))\n"
    val generic = messages(pair, Mode.NoSpecialise)
    assertEquals(
      generic.map(_.replaceAll(".*: ", "")),
      List("`swap` duplicates or drops a value of type `A`", "`swap` duplicates or drops a value of type `B`")
    )
    (generic ++ messages(mk, Mode.Default)).foreach(m =>
      assert("\\b[a-z_][A-Za-z0-9_]*\\.[0-9]+\\b".r.findFirstIn(m).isEmpty, m)
    )

  /** Pins a shortfall: at a type parameter a `dup` or `drop` goes through a witness and counts (Rule CM4.7), and since
    * `Rc` does not borrow, a rebuild's field reads are `E110` with or without a guard, though Rule CM4.7 lets a `fip fn`
    * move them. A guard adds the scrutinee, duplicated before the guard and dropped in it.
    */
  test("a guard in a fip function at a type parameter is E110, with one more reason than without it"):
    val two = "use std.io.Console\n\ndata Two of A:\n    T(a: A, b: A)\n\n"
    val guarded = "fip fn turn(p: Two of A, c: bool) -> Two of A =\n    match p:\n" +
      "        Two.T(x, y) if c => Two.T(y, x)\n        Two.T(x, y) => Two.T(x, y)\n\n"
    val plain = "fip fn turn(p: Two of A, c: bool) -> Two of A =\n    match p:\n" +
      "        Two.T(x, y) => if c: Two.T(y, x) else: Two.T(x, y)\n\n"
    val main = "fn main() -> () with Console =\n    match turn(Two.T(\"a\".concat(\"b\"), \"c\"), true):\n" +
      "        Two.T(s, t) => Console.printLine(s.concat(t))\n"
    val whys = (fn: String) =>
      Backend.compile(unit(two + fn + main)).left.toOption.toList.flatten.map(_.message.replaceAll(".*: ", "")).distinct
    assertEquals(whys(plain), List("`turn` duplicates or drops a value of type `A`"))
    assertEquals(
      whys(guarded),
      List("`turn` duplicates or drops a value of type `Two of A`", "`turn` duplicates or drops a value of type `A`")
    )

  test("a recursive function that allocates scratch on every call breaks fip; one that does not recurse meets it"):
    val walk = "fn walk(xs: L) -> u64 with Overflow =\n    match xs:\n" +
      "        L.C(h, t) =>\n            let p = P.P(h, h)\n            p.a + walk(t)\n        L.E => 0\n\n"
    assertEquals(violations(list + "fip " + walk, "walk(L.C(1, L.E))"), List("Rule MM18.1(5)"))
    val once = "fn once(h: u64) -> u64 with Overflow =\n    let p = P.P(h, h)\n    p.a + p.b\n\n"
    assertEquals(violations(list + "fip " + once, "once(1)"), Nil)

  test("a tree fold meets fip but not fip(strict)"):
    val tree = "data T:\n    Lf\n    Nd(l: T, v: u64, r: T)\n\n"
    val total = "fn total(t: T) -> u64 with Overflow = t.fold(() -> 0, (l, v, r) -> l + v + r)\n\n"
    val body = "total(T.Nd(T.Lf, 1, T.Lf))"
    assertEquals(violations(list + tree + "fip " + total, body), Nil)
    assertEquals(violations(list + tree + "fip(strict) " + total, body), List("Rule MM18.2(2)"))

  test("a caller holding a shared value calls the fip function's copying shared entry; a fip caller may not"):
    val twice = "fn twice(xs: L) -> u64 with Overflow = first(bump(xs)) + first(xs)\n\n"
    val fns = Backend.analyse(unit(list + "fip " + bump + twice + "fn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(twice(L.C(1, L.E)).show())\n")).fold(ds => fail(s"$ds"), _.fns)
    val callees = (f: String) => fns.find(_.name == f).fold(Set.empty[String])(g => Core.callees(g.body))
    assertEquals(callees("twice").filter(_.startsWith("bump")), Set("bump#shared"))
    assert(callees("bump#shared").exists(_.contains(".copy[")), callees("bump#shared"))
    assert(callees("bump#shared").contains("bump"), callees("bump#shared"))
    assertEquals(fns.map(_.name).filter(_.startsWith("bump")).sorted, List("bump", "bump#shared"))
    assertEquals(violations(list + "fip " + bump + "fip " + twice, "twice(L.C(1, L.E))"), List("Rule MM18.1(3)"))

  test("example 01's memory report matches its golden file (regenerate with FIXED_REGEN=1); keys are unique"):
    val path = Path.of("examples", "golden", "01_basics.memory.json")
    val u = unit(Files.readString(Path.of("examples", "01_basics.fixed")))
    val analysed = Backend.analyse(u).fold(ds => fail(s"$ds"), identity)
    analysed.candidates.foreach((f, cs) => assertEquals(cs.map(_.key).distinct, cs.map(_.key), f))
    assert(analysed.candidates.values.flatten.exists(_.key.startsWith("@direct ")), analysed.candidates)
    val report = MemoryReport.json(u, analysed) + "\n"
    if sys.env.contains("FIXED_REGEN") then
      val _ = Files.writeString(path, report)
    assertEquals(report, Files.readString(path))
