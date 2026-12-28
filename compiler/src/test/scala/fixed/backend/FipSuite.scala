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

  /** The clones test compiles a body of 300 `let`s four times: 3.5 s alone, and 43 s once on CI when it took 6. */
  override val munitTimeout = scala.concurrent.duration.Duration(120, "s")

  private val list = Native.listData + "data P:\n    P(a: u64, b: u64)\n\n" + Native.first

  private def unit(src: String): CompilationUnit = Native.compiled("<unit>", src)

  /** [[Backend.build]] with every record a cell, and the check on those: these tests are about the cells. What it says
    * of flat values: [[FlatValuesSuite]].
    */
  private def checked(u: CompilationUnit, mode: Mode) =
    Backend.linkages(u, mode.copy(flat = false), Mode.Default.copy(flat = false)).map((ws, ir) =>
      ws -> ir(mode.internal)
    )

  private def compiled(u: CompilationUnit, mode: Mode = Mode.Default) = checked(u, mode).map(_._2)

  /** The `fip` violations of `code` whose `main` prints `body`, as their rule items. */
  private def violations(
      code: String,
      body: String,
      effects: String = "Console + Overflow",
      as: CompilationUnit => CompilationUnit = identity
  ): List[String] =
    val u = unit(code + s"fn main() -> () with $effects =\n    Console.printLine(($body).show())\n")
    compiled(as(u)) match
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

  test(
    "a call of a closure breaks fip, whichever closures the program has; in a package its argument is on the heap too"
  ):
    val code = list + "fip fn bad(f: (P) -> u64, x: u64) -> u64 = f(P.P(x, x))\n\n"
    assertEquals(violations(code, "bad((p) -> p.a, 1)", "Console"), List("Rule MM18.1(2)"))
    val packaged = violations(code, "bad((p) -> p.a, 1)", "Console", Native.packaged)
    assertEquals(packaged.toSet, Set("Rule MM18.1(1)", "Rule MM18.1(2)"))

  test("a cell filled into a hole of a caller's cell is a heap allocation"):
    val src = "use std.io.Console\n\nfip fn upto(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i + 1)))\n\n" +
      "fn main() -> () with Console =\n    Console.printLine(upto(3).length().show())\n"
    val messages = compiled(unit(src)).left.toOption.toList.flatten.map(_.message)
    val filled = messages.filter(_.contains("a hole of a caller's cell"))
    assert(filled.nonEmpty && filled.forall(_.contains("heap allocation (Rule MM18.1(1))")), messages)

  test("fip(strict) rejects an allocation that reuses nothing"):
    val code = list + "fip(strict) fn mk(x: u64) -> P = P.P(x, x)\n\nfn get(p: P) -> u64 = p.a\n\n"
    assertEquals(violations(code, "get(mk(1))", "Console"), List("Rule MM18.2(1)"))

  /** A violation names what the program wrote, never a variable the compiler made (`cell.51`).
    * A generic rebuild in its baseline version, which every mode builds and the check reads, reads its fields through
    * witnesses, which the contract counts; it reuses its argument's cell, so nothing more is reported.
    */
  test("fip violations name constructors and types, not compiler variables"):
    val messages = (src: String, mode: Mode) =>
      compiled(unit(src), mode).left.toOption.toList.flatten.map(_.message)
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
    * a rebuild's field reads outside a branch are owned, they are `E110` with or without a guard, though Rule CM4.7 lets a `fip fn`
    * move them. A guard adds nothing: it borrows the scrutinee and the fields it reads.
    */
  test("a guard in a fip function at a type parameter is E110 for the same reason as without it"):
    val two = "use std.io.Console\n\ndata Two of A:\n    T(a: A, b: A)\n\n"
    val guarded = "fip fn turn(p: Two of A, c: bool) -> Two of A =\n    match p:\n" +
      "        Two.T(x, y) if c => Two.T(y, x)\n        Two.T(x, y) => Two.T(x, y)\n\n"
    val plain = "fip fn turn(p: Two of A, c: bool) -> Two of A =\n    match p:\n" +
      "        Two.T(x, y) => if c: Two.T(y, x) else: Two.T(x, y)\n\n"
    val main = "fn main() -> () with Console =\n    match turn(Two.T(\"a\".concat(\"b\"), \"c\"), true):\n" +
      "        Two.T(s, t) => Console.printLine(s.concat(t))\n"
    val whys = (fn: String) =>
      compiled(unit(two + fn + main)).left.toOption.toList.flatten.map(_.message.replaceAll(".*: ", "")).distinct
    assertEquals(whys(plain), List("`turn` duplicates or drops a value of type `A`"))
    assertEquals(whys(guarded), whys(plain))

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

  /** The owner's ruling on question 70-1 (item 71): a `fip fn` has no shared entry; a call that cannot give it the
    * value it reuses exclusively is refused at the call, and a copy the program makes itself passes.
    */
  test("a caller that cannot give a fip fn the value it reuses alone is refused; its own copy passes (Rule MM18.3)"):
    val twice = "fn twice(xs: L) -> u64 with Overflow = first(bump(xs)) + first(xs)\n\n"
    assertEquals(
      built(list + "fip " + bump + twice, "twice(L.C(1, L.E)).show()")._1.map(_._2),
      List(
        "fip contract of `bump` violated: shared value at a call (Rule MM18.3): `twice` still holds `xs`, a value of " +
          "type `L`, after it gives it to `bump`, which reuses it in place; a `fip fn` takes no copy: give it a value " +
          "nothing else holds"
      )
    )
    val cp = "fn cp(xs: L) -> L =\n    match xs:\n        L.E => L.E\n        L.C(h, t) => L.C(h, cp(t))\n\n"
    val copied = "fn twice(xs: L) -> u64 with Overflow = first(bump(cp(xs))) + first(xs)\n\n"
    val (warnings, ir) = built(list + "fip " + bump + cp + copied, "twice(L.C(1, L.E)).show()")
    assertEquals(warnings, Nil)
    assert(code(ir, "twice").contains("@\"fx_u_bump\"(") && !ir.contains("#shared"), ir)

  /** The coordinator's queue, item 72: a refusal names a value by its type, once per call; 72b: a field of a value held
    * alone reaches a `fip fn`, and the same call on a value kept, or below a recursion that does not give the part, is
    * refused.
    */
  test("refusals read by type, once per call; a field of a value held alone reaches a fip fn"):
    val tl = "fn tl(xs: L) -> L with Overflow =\n    match xs:\n        L.C(_, t) => bump(t)\n        L.E => L.E\n\n"
    val inc =
      "fn inc(xs: L) -> L with Overflow =\n    match xs:\n        L.E => L.E\n        L.C(h, t) => L.C(h + 1, inc(t))\n\n"
    assertEquals(built(list + "fip " + bump + tl + inc, "first(tl(inc(L.C(1, L.C(5, L.E))))).show()")._1, Nil)
    val kept = "fn kept(l: L) -> u64 with Overflow = first(tl(l)) + first(l)\n\n"
    val notAlone = (f: String, v: String) =>
      s"fip contract of `bump` violated: shared value at a call (Rule MM18.3): `$f` gives `$v`, a value of type `L`, " +
        "to `bump`, which reuses it in place, but does not hold it alone; a `fip fn` takes no copy: give it a value " +
        "nothing else holds"
    assertEquals(
      built(list + "fip " + bump + tl + inc + kept, "kept(inc(L.C(1, L.E))).show()")._1.map(_._2),
      List(notAlone("tl", "t"))
    )
    val tl2 = "fn tl2(xs: L) -> L with Overflow = tl(xs)\n\nfn tl3(xs: L) -> L with Overflow = tl2(xs)\n\n"
    assertEquals(built(list + "fip " + bump + tl + inc + tl2, "first(tl3(inc(L.C(1, L.C(5, L.E))))).show()")._1, Nil)
    val kept2 = "fn kept2(l: L) -> u64 with Overflow = first(tl2(l)) + first(l)\n\n"
    assertEquals(
      built(list + "fip " + bump + tl + inc + tl2 + kept2, "kept2(inc(L.C(1, L.E))).show()")._1.map(_._2),
      List(notAlone("tl", "t"))
    )
    val shared = "fn sec(xs: L) -> u64 =\n    match xs:\n        L.C(_, t) => first(t)\n        L.E => 0\n\n" +
      "fn sh(n: u64) -> u64 with Overflow =\n    let t = inc(L.C(n, L.E))\n    let a = L.C(1, t)\n" +
      "    let b = L.C(2, t)\n    first(tl2(a)) + sec(b)\n\n"
    assertEquals(
      built(list + "fip " + bump + tl + inc + tl2 + shared, "sh(5).show()")._1.map(_._2),
      List(notAlone("tl", "t")),
      "a tail a second list holds"
    )
    val walk = "data P2:\n    N\n    B(l: L, r: P2)\n\nfn walk(p: P2) -> u64 with Overflow =\n    match p:\n" +
      "        P2.N => 0\n        P2.B(l, r) => first(bump(l)) + walk(r)\n\n"
    assertEquals(
      built(list + "fip " + bump + inc + walk, "walk(P2.B(inc(L.C(1, L.E)), P2.N)).show()")._1.map(_._2),
      List(notAlone("walk", "l")),
      "the recursion does not give `r`'s part: refused, never a version that reuses what it does not own"
    )
    val bl = "data B:\n    Z\n    B(n: u64, m: L)\n\ndata BL:\n    E\n    C(h: B, t: BL)\n\n" +
      "fip fn g(xs: BL) -> BL with Overflow =\n    match xs:\n        BL.C(b, t) => match b:\n" +
      "            B.B(n, m) => BL.C(B.B(n + 1, m), t)\n            B.Z => BL.C(B.Z, t)\n        BL.E => BL.E\n\n" +
      "fn tb(xs: BL) -> BL with Overflow =\n    match xs:\n        BL.C(_, t) => g(t)\n        BL.E => BL.E\n\n" +
      "fn two(n: u64) -> u64 with Overflow =\n    let b = B.B(n, L.E)\n    let xs = BL.C(B.Z, BL.C(b, BL.E))\n" +
      "    match tb(xs):\n        BL.E => 0\n        BL.C(_, _) => match b:\n            B.B(k, _) => k\n            B.Z => 0\n\n"
    assertEquals(
      built(list + "fip " + bump + bl, "two(5).show()")._1.size,
      1,
      "`g` reuses the `B` cells of the tail, which `two` still holds: not given with the tail, so refused"
    )
    val keep = "fn keep(n: u64) -> u64 with Overflow =\n    let l = L.C(n, L.E)\n    first(bump(l)) + first(l)\n\n"
    assertEquals(
      built(list + "fip " + bump + keep, "keep(1).show()")._1.map(_._2),
      List(
        "fip contract of `bump` violated: shared value at a call (Rule MM18.3): `keep` still holds `l`, a value of type " +
          "`L`, after it gives it to `bump`, which reuses it in place; a `fip fn` takes no copy: give it a value nothing " +
          "else holds"
      )
    )
    val closure = "fn app(f: L -> L, x: L) -> L = f(x)\n\nfn twiceC(l: L) -> u64 with Overflow =\n" +
      "    let k = (x: L) -> bump(x)\n    first(app(k, l)) + first(app(k, l))\n\n"
    assertEquals(
      built(list + "fip " + bump + closure, "twiceC(L.C(1, L.E)).show()")._1.size,
      1,
      "once, by the source name"
    )

  /** Item 62, S3: the build runs a nested `fip fn`'s one body, so one used as a value, called where its arguments may
    * be shared, is refused; called by its name it is checked at each call.
    */
  test("a nested fip fn that reuses an argument is called by its name, not used as a value (Rule MM18.3)"):
    val app = "fn app(f: (L) -> L, xs: L) -> u64 with Overflow =\n    let ys = f(xs)\n    first(ys) + first(xs)\n\n"
    val outer = (use: String) =>
      "fn outer(n: u64) -> u64 with Overflow =\n    fip fn bm(ys: L) -> L with Overflow =\n        match ys:\n" +
        s"            L.C(h, t) => L.C(h + 1, t)\n            L.E => L.E\n    $use\n\n"
    assertEquals(
      built(list + app + outer("app(bm, L.C(n, L.E))"), "outer(1).show()")._1.map(_._2),
      List("fip contract of `bm` violated: a value at a call (Rule MM18.3): `outer` uses `bm` as a value, and a call " +
        "through it cannot give it its arguments alone; call it by its name")
    )
    assertEquals(built(list + outer("first(bm(L.C(n, L.E)))"), "outer(1).show()")._1, Nil)

  /** The messages of the `E110`s of `code`, whose `main` prints `body`, after the rule. */
  private def counted(code: String, body: String, mode: Mode = Mode.Default): List[String] =
    val u = unit(code + s"fn main() -> () with Console + Overflow =\n    Console.printLine(($body).show())\n")
    compiled(u, mode).left.toOption.toList.flatten.map(_.message.replaceAll(".*MM18\\.1\\(2\\)\\): ", ""))

  private val q = "data Q:\n    Q(a: L, b: L)\n\n"

  /** Rule MM18.1(2) at a concrete type, the owner's decision "E17. A": a `dup` or `drop` of a counted value, or a
    * counted field the end of a cell a `match` took apart releases, is `E110`; the free of that cell is not.
    */
  test("fip refuses a value used twice, a field or an argument let go, at a concrete type"):
    assertEquals(
      counted(list + q + "fip fn twin(xs: L) -> Q = Q.Q(xs, xs)\n\n", "first(twin(L.C(1, L.E)).a)"),
      List("`twin` duplicates `xs`, a value of type `L`: it is used more than once")
    )
    assertEquals(
      counted(
        list + "fip fn head(xs: L) -> u64 =\n    match xs:\n        L.C(h, _) => h\n        L.E => 0\n\n",
        "head(L.E)"
      ),
      List("`head` drops the field `t` of `xs`, a value of type `L`, which it took apart without using it")
    )
    assertEquals(
      counted(
        list + "fip fn head(xs: L) -> u64 =\n    match xs:\n        L.C(h, rest) => h\n        L.E => 0\n\n",
        "head(L.E)"
      ),
      List("`head` drops the field `t` of `xs`, a value of type `L`, which it took apart without using it"),
      "a field bound and not used reads as one not bound (Rule MM18.4)"
    )
    assertEquals(
      counted(list + "fip fn forget(xs: L) -> u64 = 0\n\n", "forget(L.E)"),
      List("`forget` drops `xs`, a value of type `L`: it is not used")
    )
    val ignored = "fn zero(ys: L) -> u64 = 0\n\nfip fn pass(xs: L) -> u64 = zero(xs)\n\n"
    assertEquals(counted(list + ignored, "pass(L.E)"), List("`pass` drops `xs`, a value of type `L`: it is not used"))
    val head = "fip fn head(xs: L) -> u64 =\n    match xs:\n        L.C(h, _) => h\n        L.E => 0\n\n"
    val lent = "fn keep(l: L) -> u64 with Overflow =\n    let a = head(l)\n    a + first(l)\n\n"
    assertEquals(
      counted(list + head + lent, "keep(L.C(1, L.E))"),
      List("`head` drops the field `t` of `xs`, a value of type `L`, which it took apart without using it"),
      "`keep` keeps `l`: it calls the borrowing copy of `head`, which counts nothing"
    )
    val ignore = "fip fn ignore(xs: L) -> L =\n    match xs:\n        L.C(_, _) => L.E\n        L.E => L.E\n\n"
    assertEquals(
      counted(list + ignore, "first(ignore(L.E))"),
      List("`ignore` drops the field `t` of `xs`, a value of type `L`, which it took apart without using it")
    )

  test("fip lets a match free the cell it took apart, and checks what it reaches with the path"):
    val tail = "fip fn tail(xs: L) -> L =\n    match xs:\n        L.C(_, t) => t\n        L.E => L.E\n\n"
    val sumP = "fip fn sumP(p: P) -> u64 with Overflow =\n    match p:\n        P.P(a, b) => a + b\n\n"
    assertEquals(counted(list + tail + sumP, "first(tail(L.E)) + sumP(P.P(1, 2))"), Nil)
    val chain = "fn pass(xs: L) -> Q = Q.Q(xs, xs)\n\nfip fn outer(xs: L) -> Q = pass(xs)\n\n"
    assertEquals(
      counted(list + q + chain, "first(outer(L.E).a)"),
      List(
        "fip contract of `outer` violated: heap allocation (Rule MM18.1(1)): `outer` calls `pass`, which builds the " +
          "constructor `Q.Q` on the heap for it: the call writes into a frame only where `outer` keeps the result there",
        "`outer` reaches `pass`, which duplicates `xs`, a value of type `L`: it is used more than once"
      )
    )

  private val sz =
    "fn sz(xs: L) -> u64 with Overflow =\n    match xs:\n        L.E => 0\n        L.C(h, t) => h + sz(t)\n\n"

  /** The code of function `f` in `ir`. */
  private def code(ir: String, f: String): String =
    ir.split("\ndefine ").find(_.takeWhile(_ != '(').endsWith(s"@\"fx_u_$f\"")).getOrElse(fail(s"no $f in $ir"))

  /** The owner's ruling on item 62-2 (item 70): a `fip fn` owns its parameters, and no caller duplicates a value for
    * it; where one would, the program is refused at the call.
    */
  test("a caller that keeps a value calls the fip fn's borrowing copy; one that it cannot is refused (Rule MM18.3)"):
    val g = "fip fn g(xs: L) -> u64 with Overflow = sz(xs)\n\n"
    val twice = "fn twice(l: L) -> u64 with Overflow = g(l) + g(l)\n\n"
    val (warns, lent) = built(Native.listData + sz + g + twice, "twice(L.C(1, L.E)).show()")
    assertEquals(warns, Nil)
    assert(code(lent, "twice").contains("@\"fx_u_g#lend\"(") && !code(lent, "twice").contains("fx_dup"), lent)
    assert(!code(lent, "g#lend").contains("fx_drop(") && !code(lent, "g#lend").contains("fx_dup"), lent)
    val two = "fip fn two(a: L, b: L) -> u64 with Overflow = sz(a) + g(b)\n\n"
    val keep2 = "fn keep2(l: L) -> u64 with Overflow = two(l, l) + 0\n\n"
    assert(
      built(Native.listData + sz + g + two + keep2, "keep2(L.C(1, L.E)).show()")._1.nonEmpty,
      "`two` gives `b` to the owning `g`: its borrowing copy would duplicate, so there is none, and the call is refused"
    )
    val dup = "duplication at a call (Rule MM18.3): "
    val tail = "; a `fip fn` takes no duplicate: give it a value used here for the last time"
    val tl2 = "fip fn tl2(xs: L) -> L =\n    match xs:\n        L.E => L.E\n        L.C(_, t) => t\n\n"
    val h = "fn h(l: L) -> u64 with Overflow = sz(tl2(l))\n\n"
    assertEquals(built(Native.listData + sz + tl2 + h, "h(L.C(1, L.E)).show()")._1, Nil, "a last use")
    val inc =
      "fn inc(xs: L) -> L with Overflow =\n    match xs:\n        L.E => L.E\n        L.C(n, t) => L.C(n + 1, inc(t))\n\n"
    val hh = "fn hh(l: L) -> u64 with Overflow = h(l) + h(l)\n\n"
    assertEquals(
      built(Native.listData + sz + tl2 + h + inc + hh, "hh(inc(L.C(1, L.E))).show()")._1.map(_._2),
      List(
        "fip contract of `tl2` violated: " + dup +
          "`h` only borrows `l`, a value of type `L` (a caller of `h` keeps it), " +
          "so it cannot give it to `tl2`, which owns it" + tail
      ),
      "`tl2` returns a part of its argument: its borrowing copy would duplicate it, so it has none"
    )
    val local = "fn loc(n: u64) -> u64 with Overflow =\n    let l = inc(L.C(n, L.E))\n    sz(tl2(l)) + sz(l)\n\n"
    assertEquals(
      built(Native.listData + sz + tl2 + inc + local, "loc(1).show()")._1.map(_._2),
      List(
        "fip contract of `tl2` violated: " + dup + "`loc` still holds `l`, a value of type `L`, after it gives it to " +
          "`tl2`, which owns it" + tail
      ),
      "a name a `let` gave a value lowering made"
    )
    val once = "fn once(l: L) -> u64 with Overflow = g(l)\n\n"
    val (warnings, ir) = built(Native.listData + sz + g + once, "once(L.C(1, L.E)).show()")
    assertEquals(warnings, Nil)
    assert(!code(ir, "g").contains("fx_dup") && !code(ir, "once").contains("fx_dup"), ir)

  /** The owner's decision "compositional fip: A" (item 62): what a `fip fn` reaches is compiled for it alone. */
  test("a fip fn's verdict is its region's: no caller of a helper outside it changes it (Rule MM18.1.b)"):
    val g = "fip fn g(xs: L) -> u64 with Overflow = sz(xs)\n\n"
    val h = "fn h(l: L) -> u64 with Overflow = sz(l) + sz(l)\n\n"
    val reached = built(Native.listData + sz + g + h, "(g(L.C(2, L.E)) + h(L.C(3, L.E))).show()")
    assertEquals(reached._1, Nil, "`h` makes `sz` borrow; `g` calls its own owning copy")
    assert(code(reached._2, "sz#b[]").nonEmpty && !code(reached._2, "g").contains("fx_drop("), reached._2)
    val g2 = "fip fn g2(xs: L) -> L with Overflow =\n    let n = sz(xs)\n    match xs:\n        L.E => L.E\n" +
      "        L.C(k, t) => L.C(k + n, t)\n\n"
    assertEquals(built(Native.listData + sz + g + g2, "(g(L.C(2, L.E)) + sz(g2(L.C(2, L.E)))).show()")._1, Nil)
    val f = "fip fn f(xs: L) -> u64 with Overflow = sz(xs)\n\n"
    val nest = "fip fn n(xs: L) -> u64 with Overflow =\n    let k = sz(xs)\n    k + f(xs)\n\n"
    assertEquals(built(Native.listData + sz + f + nest, "n(L.C(2, L.E)).show()")._1, Nil, "`f` runs its own code")
    val nested =
      "fn outer(ys: L) -> u64 with Overflow =\n    fip fn gn(xs: L) -> u64 with Overflow = sz(xs)\n    gn(ys)\n\n"
    assertEquals(
      built(Native.listData + sz + nested + h, "(outer(L.C(2, L.E)) + h(L.C(3, L.E))).show()")._1,
      Nil,
      "a nested fip fn's code is a root too"
    )
    val alone = built(Native.listData + sz + g, "g(L.C(2, L.E)).show()")._2
    assert(!alone.contains("#b["), "a copy equal to its original is merged into it")

    /** `other` gives `wrap` a cell of the heap, which `w` never does. */
    val wrap = "data W:\n    W(p: P, q: P)\n\nfn wrap(p: P) -> W = W.W(p, P.P(1, 2))\n\n" +
      "fip fn w(n: u64) -> u64 with Overflow = wrap(P.P(n, 1)).p.a\n\n"
    val other = "data Ps:\n    PN\n    PC(p: P, t: Ps)\n\nfn other(ps: Ps) -> u64 with Overflow =\n    match ps:\n" +
      "        Ps.PN => 0\n        Ps.PC(p, t) => wrap(p).p.a + other(t)\n\n"
    val verdict = built(list + wrap, "w(3).show()")._1.map(_._2)
    assert(verdict.exists(_.contains("builds the constructor `W.W` on the heap for it")), verdict)
    assertEquals(built(list + wrap + other, "(w(3) + other(Ps.PC(P.P(2, 3), Ps.PN))).show()")._1.map(_._2), verdict)

  /** No function a `fip fn` reaches calls a copy for a kept source ([[Kept]]), so a refusal names no copy and gives the
    * reason the source shows; elsewhere the memory report lists the copy, and what it borrows as read.
    */
  test("a source kept in a fip fn has no borrowing copy (Rule PR8.2.a); elsewhere the report lists it"):
    val inc = "fn inc(xs: L) -> L =\n    match xs:\n        L.C(h, t) => L.C(h / 2, inc(t))\n        L.E => L.E\n\n"
    val both = "fn both(xs: L) -> u64 with Overflow = first(inc(xs)) + first(xs)\n\n"
    val refused = counted(list + inc + "fip " + both, "both(L.C(4, L.E))")
    assert(refused.exists(_.contains("`both` calls `inc`, which reuses only after a count test")), refused)
    assert(!refused.exists(_.contains("#kept")), refused)
    val u = unit(list + inc + both +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(both(L.C(4, L.E)).show())\n")
    val report = MemoryReport.text(u, Backend.analyse(u).fold(ds => fail(s"$ds"), identity))
    assert(report.contains("version: inc#kept[0]\n"), report)
    val (_, copy) = report.splitAt(report.indexOf("function: inc#kept[0]"))
    assert(copy.startsWith("function: inc#kept[0]") && copy.take(300).contains("demand: read"), copy.take(300))
    assert(copy.takeWhile(_ != '}').contains("placed: Dest(result): the area the caller gives"), copy)
    assert(report.contains("call: inc#kept[0]\n"), "and `both` says that the copy builds on its frame")

  /** `f` takes the first cell of each of its lists apart in turn, so a call that keeps some of them would have a copy
    * for each choice.
    */
  test("a version of a function has at most three copies for kept sources, and none without ownership clones"):
    val lists = (0 to 4).toList
    val body = lists.foldRight("L.E")((i, rest) =>
      val pad = "    " * (2 * i + 1)
      val next = lists.map(j => if j == i then s"t$i" else if j == (i + 1) % 5 then "L.E" else s"x$j").mkString(", ")
      s"\n${pad}match x$i:\n$pad    L.C(h$i, t$i) => L.C(h$i / 2, f($next))\n$pad    L.E => $rest"
    )
    val u = unit(list + s"fn f(${lists.map(i => s"x$i: L").mkString(", ")}) -> L with Diverge =$body\n\n" +
      "fn main() -> () with Console + Diverge =\n    let y = L.C(4, L.E)\n" +
      s"    Console.printLine((first(f(${lists.map(_ => "y").mkString(", ")})) / 2 + first(y) / 2).show())\n")
    def copies(ownership: Boolean) = Backend.analyse(u, ownership = ownership).fold(ds => fail(s"$ds"), _.fns)
      .map(_.name).filter(_.contains("#kept["))
    assertEquals(copies(true).filter(_.startsWith("f#kept[")), List("f#kept[0,1]", "f#kept[0]", "f#kept[1]"))
    assertEquals(copies(false), Nil)

  /** `main`'s call goes to the copy that borrows `ys` alone, as `turns` only reads `xs`; in it, the first call passes two
    * parts of `ys`, which a copy that borrows both parameters would take.
    */
  test("a copy for a kept source calls itself in tail position, not another copy (Rules PR7.3.a and PR8.2.a)"):
    val turns = "fn turns(xs: L, ys: L, acc: L) -> L with Diverge =\n    match xs:\n        L.E =>\n" +
      "            match ys:\n                L.E => acc\n                L.C(h, t) => turns(t, t, L.C(h, acc))\n" +
      "        L.C(_, t) => turns(t, ys, acc)\n\n"
    val u = unit(list + turns + "fn main() -> () with Console + Diverge =\n    let y = L.C(4, L.E)\n" +
      "    Console.printLine((first(turns(y, y, L.E)) / 2 + first(y) / 2).show())\n")
    val copies = Backend.analyse(u).fold(ds => fail(s"$ds"), _.fns).filter(_.name.startsWith("turns#kept["))
    assertEquals(copies.map(_.name), List("turns#kept[1]"))
    copies.foreach(f => assertEquals(Regions.direct(f.body).toSet, Set(f.name)))

  test("the clones a function a fip fn reaches needs are mandatory: calls from outside do not take them (Rule CM5.5)"):
    val pad = (1 to 300).map(i => s"            let n$i = n${i - 1} + 1").mkString("\n")
    val ch = "data Ch of A:\n    End\n    Link(v: A, rest: Ch of A)\n\n"
    val bump = "fn bump(xs: Ch of A, n0: u64) -> Ch of A with Overflow =\n    match xs:\n        Ch.End => Ch.End\n" +
      s"        Ch.Link(v, r) =>\n$pad\n            Ch.Link(v, bump(r, n300 % 7))\n\n"
    val g = "fn mid(xs: Ch of u64) -> Ch of u64 with Overflow = bump(xs, 0)\n\n" +
      "fip fn g(xs: Ch of u64) -> Ch of u64 with Overflow = mid(xs)\n\n" +
      "fn n(xs: Ch of A) -> u64 =\n    match xs:\n        Ch.End => 0\n        Ch.Link(_, _) => 1\n\n"
    val outside = (1 to 3).map(i => s"n(bump(Ch.Link(true, Ch.End), $i))").mkString(" + ")
    assertEquals(built(Native.listData + ch + bump + g, "n(g(Ch.Link(5, Ch.End))).show()")._1, Nil)
    assertEquals(built(Native.listData + ch + bump + g, s"(n(g(Ch.Link(5, Ch.End))) + $outside).show()")._1, Nil)

  test("what the way out of an abort releases is not counted: a handler elsewhere does not change the verdict"):
    val inc = "fip fn inc(xs: L) -> L with Overflow =\n    match xs:\n        L.E => L.E\n" +
      "        L.C(h, t) => L.C(h + 1, inc(t))\n\n"
    val safe = "fn safe(n: u64) -> u64 =\n    handle n + 1:\n        Overflow.overflow() => 0\n\n"
    val thrower = "fn thrower(xs: L) -> u64 with Fail of L = Fail.fail(xs)\n\n" +
      "fn caught(n: u64) -> u64 =\n    handle thrower(L.C(n, L.E)):\n        Fail.fail(_) => 0\n        return(v) => v\n\n"
    val body = "first(inc(L.C(5, L.E)))"
    assertEquals(counted(list + inc, body), Nil)
    assertEquals(counted(list + inc + safe, s"$body + safe(3)"), Nil)
    assertEquals(counted(list + inc + thrower, s"$body + caught(3)"), Nil)

  /** The coordinator's queue, item 63: the heap half reads the placed code. */
  test(
    "a cell a fip fn gets on the heap is E110: a callee's result not written into its frame, a cell of which a part leaves"
  ):
    val heap = "fip contract of `g` violated: heap allocation (Rule MM18.1(1)): "
    val mk = "fn mk(x: u64) -> P = P.P(x, x)\n\nfn sumP(p: P) -> u64 with Overflow =\n    match p:\n" +
      "        P.P(a, b) => a + b\n\n"
    val swap = "fn swap(p: P) -> P =\n    match p:\n        P.P(a, b) => P.P(b, a)\n\n"
    val built = (src: String) => this.built(list + mk + swap + src, "g(3).show()")._1.map(_._2)
    assertEquals(built("fip fn g(x: u64) -> u64 with Overflow = sumP(mk(x))\n\n"), Nil, "into its frame")
    val viaMk = "`g` calls `mk`, which builds the constructor `P.P` on the heap for it: the call writes into a frame " +
      "only where `g` keeps the result there"
    assertEquals(built("fip fn g(x: u64) -> u64 with Overflow = sumP(swap(mk(x)))\n\n"), List(heap + viaMk))
    val six =
      "fn six(x: u64, a: u64, b: u64, c: u64, d: u64, e: u64) -> P with Overflow = P.P(x + a + b, c + d + e)\n\n"
    assertEquals(
      built(six + "fip fn g(x: u64) -> u64 with Overflow = sumP(six(x, x, x, x, x, x))\n\n").headOption,
      Some(heap + viaMk.replace("mk", "six") + ", and `six` has fewer than six parameters, floats apart")
    )
    val via = "fn via(x: u64) -> P = mk(x)\n\nfip fn g(x: u64) -> u64 with Overflow = sumP(via(x))\n\n"
    assertEquals(built(via), List(heap + viaMk.replace("`g` calls", "`via` calls").replace("where `g`", "where `via`")))
    val one = "data P1:\n    P1(n: u64, l: L)\n\nfip fn g(xs: L) -> L =\n    match P1.P1(3, xs):\n" +
      "        P1.P1(_, l) => l\n\n"
    assertEquals(
      this.built(list + one, "first(g(L.E)).show()")._1.map(_._2),
      List(heap + "the constructor `P1.P1` in `g` is Dest(result); `g` does not return it itself, so it is a fresh " +
        "heap cell, not its caller's destination")
    )
    val mk2 = "fip fn mk2(x: u64) -> P = P.P(x, x)\n\nfip fn g(x: u64) -> u64 with Overflow = sumP(mk2(x))\n\n"
    assertEquals(built(mk2), Nil, "the cell of `mk2` is its caller's destination, and `g` keeps it on its frame")
    val fields =
      "fn both(p: P) -> u64 with Overflow = p.a + p.b\n\nfip fn g(x: u64) -> u64 with Overflow = both(mk(x))\n\n"
    assertEquals(built(fields), Nil, "`both` owns no count of a cell on its caller's frame, so it drops none")

  /** The coordinator's queue, item 68: what the runtime builds or drops counts against `fip`. */
  test(
    "a string `show` builds is a heap allocation, said once at the call; a string given to `==` or `printLine` is dropped"
  ):
    val show = "fip fn g(x: u64) -> bool = x.show() == \"3\"\n\n"
    assertEquals(
      built(Native.listData + show, "if g(3): \"y\" else: \"n\"")._1.map(_._2),
      List(
        "fip contract of `g` violated: `g` calls the prelude's `show`, which allocates or counts references (Rule MM18.1)",
        "fip contract of `g` violated: reference-count operation (Rule MM18.1(2)): `g` drops a value of type `String` " +
          "after `==` on strings, its last use"
      )
    )
    val pass = "fip fn idS(s: String) -> String = s\n\n"
    assertEquals(built(Native.listData + pass, "idS(\"x\")")._1, Nil, "a string passed on takes nothing")
    val lit = "data C:\n    A\n    B\n\nfip fn lit(c: bool) -> bool = (if c: \"a\" else: \"b\") == \"a\"\n\n" +
      "fip fn sh(c: C) -> bool = c.show() == \"A\"\n\n"
    assertEquals(
      built(Native.listData + lit, "if lit(true) && sh(C.A): \"y\" else: \"n\"")._1,
      Nil,
      "literals are static"
    )
    val name = "fip fn name(x: u64) -> String = x.show()\n\n"
    assertEquals(
      built(Native.listData + name, "name(3)")._1.map(_._2),
      List(
        "fip contract of `name` violated: `name` calls the prelude's `show`, which allocates or counts references " +
          "(Rule MM18.1)"
      ),
      "never written into a caller's destination"
    )
    val branch = "fip fn name(x: u64) -> String = if x > 3: x.show() else: \"b\"\n\n"
    assertEquals(built(Native.listData + branch, "name(3)")._1.size, 1, "said once in a branch too")

  test("every function the runtime exports is classified for the fip check (RuntimeCalls)"):
    val data =
      Set("fx_frame_a", "fx_frame_b", "fx_forked", "fx_marks") ++
        List("imm1", "imm2", "imm4", "imm8", "ref", "unit", "bool", "char").map("fx_w_" + _)
    val exported = Gpu.exports(Backend.runtimeText("fixed_rt.c")) -- data
    assertEquals(exported -- RuntimeCalls.table.keySet, Set.empty[String])
    assertEquals(
      RuntimeCalls.table.keySet -- exported,
      Set(Accessors.openGet, FlatValues.join, FlatValues.word) ++ Variants.operations ++ EmitArrays.accesses.keySet,
      "only the accessor, the words of a value, its mark and the accesses of an array are emitted inline"
    )

  /** The coordinator's queue, item 67: a `handle` inside a `fip fn`. */
  test("a handle in a fip fn drops nothing of a subject that aborted; a clause's own drops are E110, named"):
    val pick = "fip fn pick(xs: L, ys: L) -> L with Fail of L =\n    match xs:\n        L.E => Fail.fail(ys)\n" +
      "        L.C(h, t) => L.C(h, pick(t, ys))\n\n"
    val keep = "fn keep(a: L, b: L) -> L =\n    match a:\n        L.E => b\n        L.C(h, t) => L.C(h, keep(t, b))\n\n"
    val c = (arg: String, caught: String, ret: String) =>
      s"fip fn c(xs: L, ys: L) -> L =\n    handle pick(xs, $arg):\n        Fail.fail(p) => $caught\n" +
        s"        return(v) => $ret\n\n"
    val run = (src: String) => counted(list + pick + keep + src, "first(c(L.C(1, L.E), L.C(2, L.E)))")
    val drops = (v: String) => s"`c` drops `$v`, a value of type `L`: it is not used"
    assertEquals(run(c("ys", "p", "v")), Nil)
    assertEquals(run(c("L.E", "p", "keep(v, ys)")), List(drops("ys")))
    assertEquals(run(c("ys", "L.E", "v")), List(drops("p")))
    assertEquals(run(c("ys", "p", "L.E")), List(drops("v")))
    val sub = "data Q2:\n    Q2(a: L, b: L)\n\nfip(strict) fn sub(q: Q2) -> Q2 with Fail of L =\n    match q:\n" +
      "        Q2.Q2(a, b) =>\n            match a:\n                L.E => Fail.fail(b)\n" +
      "                L.C(h, t) => Q2.Q2(L.C(h, t), b)\n\n"
    val strict = "fip(strict) fn s(q: Q2) -> Q2 =\n    handle sub(q):\n        Fail.fail(p) => Q2.Q2(p, L.E)\n" +
      "        return(v) => v\n\n"
    assertEquals(
      violations(list + sub + strict, "match s(Q2.Q2(L.E, L.E)):\n        Q2.Q2(a, _) => first(a)"),
      List("Rule MM18.2(1)"),
      "the cell of a subject that aborted is null: nothing reuses it"
    )

  test("the fip verdict is the source's: a build that keeps every cell on the heap does not change it"):
    val once = "fip fn once(h: u64) -> u64 with Overflow =\n    let p = P.P(h, h)\n    p.a + p.b\n\n"
    assertEquals(counted(list + once, "once(1)", Mode.Default.copy(frames = false)), Nil)

  /** A guard borrows the scrutinee and the fields it reads; each case then takes the cell apart as an unguarded
    * case does. A guard whose call consumes a field duplicates it: that `dup` is the program's.
    */
  test("a guarded match in a fip fn counts nothing of its own; a guard that consumes a field is E110"):
    val empty = "fn isEmpty(xs: L) -> bool =\n    match xs:\n        L.E => true\n        L.C(_, _) => false\n\n"
    val guarded = "fip fn big(xs: L) -> L with Overflow =\n    match xs:\n" +
      "        L.C(h, t) if h > 10 => L.C(h + 1, big(t))\n        L.C(h, t) if isEmpty(t) => L.C(h, t)\n" +
      "        L.C(h, L.C(k, t)) if k < h => L.C(k, L.C(h, t))\n        L.C(h, t) => L.C(h, big(t))\n        L.E => L.E\n\n"
    assertEquals(counted(list + empty + guarded, "first(big(L.C(1, L.E)))"), Nil)
    val unused = "fip fn push(xs: L) -> L =\n    match xs:\n        L.C(h, t) => L.C(h, xs)\n        L.E => L.E\n\n"
    assertEquals(counted(list + unused, "first(push(L.C(1, L.E)))"), Nil, "a field that is named and not used")
    val eats = "fn id(xs: L) -> L = xs\n\nfip fn eats(xs: L) -> L =\n    match xs:\n" +
      "        L.C(h, t) if isEmpty(id(t)) => L.C(h, t)\n        L.C(h, t) => L.C(h, t)\n        L.E => L.E\n\n"
    assert(counted(
      list + empty + eats,
      "first(eats(L.E))"
    ).contains("`eats` duplicates a value of type `L`: it is used more than once"))

  /** A cell built in the memory of a consumed one allocates nothing (Rule MM18.1(1)), even when a tail call carries
    * it; an accumulator that builds a second cell per step allocates; a reuse of a cell the function itself shares
    * is refused for the `dup` that shares it.
    */
  test("fip accepts an accumulator built in reused cells and refuses one that allocates"):
    val rev =
      "fn rev(xs: L, acc: L) -> L =\n    match xs:\n        L.C(h, t) => rev(t, L.C(h, acc))\n        L.E => acc\n\n"
    assertEquals(violations(list + "fip " + rev, "first(rev(L.C(1, L.E), L.E))"), Nil)
    assertEquals(violations(list + "fip(strict) " + rev, "first(rev(L.C(1, L.E), L.E))"), Nil)
    val two = "fip fn two(xs: L, acc: L) -> L =\n    match xs:\n" +
      "        L.C(h, t) => two(t, L.C(h, L.C(h, acc)))\n        L.E => acc\n\n"
    assertEquals(violations(list + two, "first(two(L.C(1, L.E), L.E))"), List("Rule MM18.1(1)"))
    val shared =
      "fip fn shared(xs: L) -> Q =\n    match xs:\n        L.C(h, t) => Q.Q(L.C(h, t), xs)\n        L.E => Q.Q(xs, xs)\n\n"
    assert(violations(list + q + shared, "first(shared(L.E).a)").contains("Rule MM18.1(2)"))

  test("the fip verdict does not change with the flags that shape the analysis"):
    val tree = "data T:\n    Lf\n    Nd(l: T, v: u64, r: T)\n\n"
    val total = "fip fn total(t: T) -> u64 with Overflow = t.fold(() -> 0, (l, v, r) -> l + v + r)\n\n"
    val body = "total(T.Nd(T.Lf, 1, T.Lf))"
    List(Mode.Default.copy(steps = None), Mode.Default.copy(steps = Some(1)), Mode.NoSpecialise).foreach(m =>
      assertEquals(counted(list + tree + total, body, m), Nil, m)
    )

  /** The build of `code` with a `main` that prints `body`: its diagnostics, as code and message, or its IR. */
  private def built(code: String, body: String = "\"x\"", mode: Mode = Mode.Default) =
    val u = unit(code + s"fn main() -> () with Console + Overflow =\n    Console.printLine($body)\n")
    checked(u, mode) match
      case Left(ds)        => (ds.map(d => (d.code, d.message)), "")
      case Right((ws, ir)) => (ws.map(d => (d.code, d.message)), ir)

  private val twin = "fn pick(a: L, b: L) -> L =\n    match b:\n        L.E => a\n        _ => b\n\n" +
    "fip fn twin(xs: L) -> L =\n    match xs:\n        L.E => L.E\n        L.C(h, t) => L.C(h, pick(xs, t))\n\n"
  private val forget = "fip fn forget(xs: L) -> u64 = 7\n\n"

  /** The owner's decision of 2026-12-16 ("point 1: A"): every `fip fn` is checked, reached or not. */
  test("an unreached fip fn is refused with the message a reached one gets, under every build flag"):
    val reachedTwin =
      built(Native.listData + twin, "match twin(L.E):\n        L.E => \"e\"\n        L.C(_, _) => \"c\"")
    assertEquals(reachedTwin._1.map(_._1), List(DiagCode.E110, DiagCode.E110))
    List(Mode.Default, Mode.NoSpecialise, Mode.Default.copy(frames = false), Mode.Default.copy(fusion = false))
      .foreach(m => assertEquals(built(Native.listData + twin, mode = m)._1, reachedTwin._1, m))
    val reachedForget = built(Native.listData + forget, "forget(L.E).show()")._1
    assertEquals(reachedForget.map(_._1), List(DiagCode.E110))
    assertEquals(built(Native.listData + forget)._1, reachedForget)

  test("an unreached fip fn that meets the contract is accepted and adds nothing to the program built"):
    val rev = "fip fn rev(xs: L, acc: L) -> L =\n    match xs:\n" +
      "        L.C(h, t) => rev(t, L.C(h, acc))\n        L.E => acc\n\n"
    val (warnings, ir) = built(Native.listData + rev)
    assertEquals(warnings, Nil)
    assert(!ir.contains("rev"), ir)
    assertEquals(ir, built(Native.listData)._2)

  test("a generic fip fn with no instance is W114; one whose lowering fails is W114 with the reason, and B005 reached"):
    val generic = "fip fn same(x: A) -> A = x\n\nfip fn ident(x: F is Float) -> F = x\n\n"
    val noInstance = "is `fip` and was not checked: the program has no instance of it"
    assertEquals(
      built(Native.listData + generic)._1,
      List(DiagCode.W114 -> s"`same` $noInstance", DiagCode.W114 -> s"`ident` $noInstance")
    )
    val unsupported =
      "fn h(x: N is Numeric) -> N with Overflow = x + 2.5\nfip fn f(x: u64) -> u64 with Overflow = h(x)\n\n"
    val ws = built(Native.listData + unsupported + forget)._1
    assertEquals(ws.map(_._1), List(DiagCode.E110, DiagCode.W114), "the other unreached fip fn is still checked")
    assert(ws(1)._2.contains("a float literal at a type other than"), ws)
    val alone = built(Native.listData + unsupported)
    assertEquals(alone._1.map(_._1), List(DiagCode.W114))
    assert(alone._2.nonEmpty)
    val reached = built(Native.listData + unsupported, "f(1).show()")
    assertEquals(reached._1.map(_._1).distinct, List(DiagCode.B005), reached)

  test("Ordered float patterns are checked in both reached and unreached fip functions"):
    val code = Native.listData +
      "fip fn f(o: Ordered of f64) -> u64 = match o:\n    Ordered.Ordered(0.5) => 1\n    _ => 2\n\n"
    assertEquals(built(code)._1, Nil)
    assertEquals(built(code, "0.5.ordered().fold((o) -> f(o), () -> 3).show()")._1, Nil)

  /** The owner's decision of 2026-12-16 ("1b: A"): a nested `fip fn` is checked when its enclosing function is lowered. */
  test("a nested fip fn is checked like a top-level one; a capture reads as one; unchecked ones are W114"):
    def outer(nested: String, call: String) = s"fn outer(ys: L) -> u64 with Overflow =\n    $nested\n    $call\n\n"
    val main = "outer(L.E).show()"
    assertEquals(
      built(Native.listData + outer(forget.trim, "forget(L.E)"), main)._1,
      built(Native.listData + forget, "forget(L.E).show()")._1
    )
    val q = "data Q:\n    Q(a: L, b: L)\n\n"
    val two = outer("fip fn two(u: u64) -> Q = Q.Q(ys, ys)", "match two(1):\n        Q.Q(_, _) => 1")
    assertEquals(
      built(Native.listData + q + two, main)._1.map(_._2),
      List(
        "drops its closure, which holds what it captures",
        "duplicates `ys`, a value of type `L`, captured from its enclosing function: it is used more than once"
      ).map(what => s"fip contract of `two` violated: reference-count operation (Rule MM18.1(2)): `two` $what")
    )
    val once = outer("fip fn once(u: u64) -> L = ys", "match once(1):\n        L.C(h, _) => h\n        L.E => 0")
    val whole = unit(s"${Native.listData}${once}fn main() -> () with Console + Overflow = Console.printLine($main)\n")
    List(whole, Native.packaged(whole)).foreach(u =>
      assertEquals(
        compiled(u).left.toOption.toList.flatten.map(_.message),
        List("fip contract of `once` violated: reference-count operation (Rule MM18.1(2)): `once` drops its closure, " +
          "which holds what it captures"),
        "`outer` may call it again"
      )
    )
    val inc = (by: String) =>
      outer(s"fip fn inc(x: u64) -> u64 with Overflow = x + $by", "[1, 2].map(inc).fold(0, (a, b) -> a + b)")
    assertEquals(built(Native.listData + inc("1"), main)._1, Nil, "passed to `map`, it captures nothing")
    val capturing = "fn add(n: u64) -> u64 with Overflow =\n    fip fn inc(x: u64) -> u64 with Overflow = x + n\n" +
      "    [1, 2].map(inc).fold(0, (a, b) -> a + b)\n\n"
    assertEquals(
      built(Native.listData + capturing, "add(1).show()")._1.map(_._2),
      List("fip contract of `inc` violated: reference-count operation (Rule MM18.1(2)): `inc` drops its closure, " +
        "which holds what it captures")
    )
    val unreached = "fn g(n: u64) -> u64 =\n    fip fn keep(xs: L) -> u64 = 7\n    n\n\n"
    assertEquals(
      built(Native.listData + unreached)._1,
      List(DiagCode.W114 -> "`keep` is `fip` and was not checked: nothing calls `g`")
    )
    assertEquals(
      built(Native.listData + outer("fip fn same(x: A) -> A = x", "same(1)"), main)._1,
      List(DiagCode.W114 -> "`same` is `fip` and was not checked: a generic nested function has no instance of its own")
    )

  test("a nested fip fn's direct copy owns its parameters; one in a generic function's baseline version is W114"):
    val swap = "fn main() -> () with Console + Overflow =\n    fip fn swap(p: Q) -> Q =\n        match p:\n" +
      "            Q.Q(a, b) => Q.Q(b, a)\n    let p = Q.Q(L.C(1, L.E), L.E)\n    let r = swap(p)\n" +
      "    Console.printLine((first(p.a) * 10 + first(r.a)).show())\n"
    val ir = (src: String) => compiled(unit(list + q + src)).fold(ds => fail(s"$ds"), identity)
    val direct = (src: String) => ir(src).split("\ndefine ").filter(_.takeWhile(_ != '(').contains("@direct\""))
    assertEquals(direct(swap.replace("fip fn", "fn")).map(_.contains("fx_dup")).toList, List(true), "it borrows `p`")
    assertEquals(
      compiled(unit(list + q + swap)).left.toOption.toList.flatten.map(_.message.takeWhile(_ != ':')),
      List("fip contract of `swap` violated"),
      "`main` keeps `p`: refused at the call (Rule MM18.3)"
    )
    val last = swap.replace("first(p.a) * 10 + first(r.a)", "first(r.a)")
    assertEquals(direct(last).map(_.contains("fx_dup")).toList, List(false), "the copy moves the fields of the cell")
    val generic = "fn outer(x: A) -> A =\n    fip fn id(y: A) -> A = y\n    id(x)\n\n"
    assertEquals(
      built(Native.listData + generic, "outer(3).show()")._1,
      List(DiagCode.W114 -> "`id` is `fip` and was not checked: `outer` is lowered only at its type parameters")
    )

  /** The owner's decision of 2026-12-16 ("1c: A"): a nested function calls itself directly. */
  test("a self-recursive nested fip fn gets its top-level twin's verdict, in every build mode"):
    val go = (step: String) =>
      "fn reverse(ys: L) -> L =\n    fip fn go(xs: L, acc: L) -> L =\n        match xs:\n" +
        s"            L.E => acc\n            L.C(h, t) => go(t, $step)\n    go(ys, L.E)\n\n"
    val body = "first(reverse(L.C(1, L.C(2, L.E)))).show()"
    List(Mode.Default, Mode.NoSpecialise, Mode.Default.copy(frames = false), Mode.Default.copy(steps = None))
      .foreach(m => assertEquals(built(list + go("L.C(h, acc)"), body, m)._1, Nil, m))
    val twice = built(list + go("L.C(h, L.C(h, acc))"), body)._1
    assertEquals(twice.map(_._1).distinct, List(DiagCode.E110))
    assert(twice.forall(_._2.startsWith("fip contract of `go` violated: heap allocation (Rule MM18.1(1))")), twice)

  /** The owner's decision of 2026-12-16 ("point 5: A"): the field check fails closed. */
  test("a cell ended in fip code with no type recorded is an internal error, not a pass"):
    val x: Atom.Var = Atom.Var("x.1", CType.Boxed)
    val end = Rhs.Call("fx_drop_moved", List(x, Atom.IntC(0, CType.Int(32, signed = false))), runtime = true)
    val f = Fn("f", List(x), CType.Unit, Expr.Let(Atom.Var("u.2", CType.Unit), end, Expr.Ret(Atom.UnitC)))
    val fns = List(f, Fn("main", Nil, CType.Unit, Expr.Ret(Atom.UnitC)))
    val lower = Lower(unit(Native.listData + "fn main() -> () = ()\n"))
    assertEquals(lower.countedFields("x.1", None), Left("no type recorded"))
    val a = Backend.analyseCore(fns, Map("f" -> Trees.Fip.Plain)).copy(fields = lower.countedFields)
    val thrown = intercept[RuntimeException](FipCheck.counts(a, fns))
    assertEquals(thrown.getMessage, "internal: fip check: no type recorded for the cell `x.1` that `f` ends")
    val moves = Files.readString(Path.of("compiler", "src", "test", "fixed", "modes", "fip_moves.fixed"))
    assert(compiled(unit(moves)).isRight, "every fip fn of fip_moves passes")

  /** The cells of a nested function that is not `fip` have a recorded type too: before, the check stopped the build
    * with its internal error ("no type recorded for the cell `ys` that `lambda.N` ends") for any `fip fn` with a
    * recursive helper nested in it. In a package the helper's closure is an entry for unknown callers, so it rebuilds in
    * the cell it takes apart after a count test, which a `fip fn` may not reach.
    */
  test("a fip fn with a nested recursive helper that is not fip is checked, not a compiler fault"):
    val nrec = "use std.io.Console\n\ndata L:\n    E\n    C(h: u64, t: L)\n\n" +
      "fip fn g(xs: L) -> L with Overflow =\n    fn go(ys: L) -> L with Overflow =\n        match ys:\n" +
      "            L.E => L.E\n            L.C(h, t) => L.C(h + 1, go(t))\n    go(xs)\n\n" +
      "fn first(xs: L) -> u64 =\n    match xs:\n        L.E => 0\n        L.C(h, _) => h\n\n" +
      "fn main() -> () with Console + Overflow =\n    Console.printLine(first(g(L.C(1, L.E))).show())\n"
    val refused = (u: CompilationUnit) => compiled(u).left.toOption.toList.flatten.map(_.message)
    assertEquals(
      refused(unit(nrec)),
      Nil,
      "nothing calls `go` through its closure, so each call gives it its list alone"
    )
    assertEquals(
      refused(Native.packaged(unit(nrec))),
      List("fip contract of `g` violated: reference-count operation (Rule MM18.1(2)): `go` calls `go`, which reuses " +
        "only after a count test"),
      "typed in the code built, `go` rebuilds in the cell it takes apart, after a count test: one verdict, named `go`"
    )

  /** Item 57b: the end of a product capability's auto-flat struct releases its counted fields as a data cell's does. */
  test("a product capability's cell is checked like a data cell's: a field let go is E110, both moved pass"):
    val two = "cap Two:\n    Self.fn two(a: L, b: L) -> Self\n    fn a -> L\n    fn b -> L\n\n"
    val dropped = "drops the field `b` of the constructor `%s`, which it took apart without using it"
    val fresh = (f: String, c: String) =>
      s"fip contract of `$f` violated: heap allocation (Rule MM18.1(1)): the constructor `$c` in `$f` is " +
        s"Dest(result); `$f` does not return it itself, so it is a fresh heap cell, not its caller's destination"
    val first = "fip fn firstOf(a: L, b: L) -> L = Two.two(a, b).a()\n\n"
    assertEquals(
      counted(list + two + first, "first(firstOf(L.E, L.E))"),
      List(fresh("firstOf", "Two.two"), s"`firstOf` ${dropped.format("Two.two")}")
    )
    val pair = "data PL:\n    PL(a: L, b: L)\n\nfip fn firstOf(a: L, b: L) -> L = PL.PL(a, b).a\n\n"
    assertEquals(
      counted(list + pair, "first(firstOf(L.E, L.E))"),
      List(fresh("firstOf", "PL.PL"), s"`firstOf` ${dropped.format("PL.PL")}")
    )
    val bound = "cap Lst:\n    fn len -> u64\n\ndata D:\n    D(l: L)\n\nD satisfies Lst:\n    fn len -> u64 = 0\n\n" +
      "cap Two:\n    Self.fn two(a: L, b: Lst) -> Self\n    fn a -> L\n    fn b -> Lst\n\n" +
      "fip fn ta(x: L, y: D) -> L = Two.two(x, y).a()\n\n"
    assertEquals(
      counted(list + bound, "first(ta(L.E, D.D(L.E)))"),
      List(fresh("ta", "Two.two"), s"`ta` ${dropped.format("Two.two")}")
    )
    val swap = "fip fn sw(p: Two) -> Two = Two.two(p.b(), p.a())\n\n"
    assertEquals(counted(list + two + swap, "first(sw(Two.two(L.E, L.E)).a())"), Nil)

  /** Item 64: the arms a nested pattern's test excludes, and the fall-through of an exhaustive match, hold no code. */
  test("a nested variant pattern counts nothing in the arms its test excludes; a field it lets go is still E110"):
    val bx = "data Bx:\n    Bx(r: is Result of (ParseError, i8), l: L)\n\n"
    val call = "first(inside(Bx.Bx(i8.parse(\"3\"), L.E)))"
    val nested =
      "fip fn inside(b: Bx) -> L = match b:\n    Bx.Bx(Parsed.Ok(_), l) => l\n    Bx.Bx(Parsed.Err(_), l) => l\n\n"
    val split = "fip fn inside(b: Bx) -> L = match b:\n    Bx.Bx(r, l) => match r:\n        Parsed.Ok(_) => l\n" +
      "        Parsed.Err(_) => l\n\n"
    val wild = "fip fn inside(b: Bx) -> L = match b:\n    Bx.Bx(_, l) => l\n\n"
    List(nested, split, wild).foreach(f => assertEquals(counted(list + bx + f, call), Nil, f))
    val lost =
      "fip fn inside(b: Bx) -> L = match b:\n    Bx.Bx(Parsed.Ok(_), _) => L.E\n    Bx.Bx(Parsed.Err(_), l) => l\n\n"
    assertEquals(
      counted(list + bx + lost, call),
      List("`inside` drops the field `l` of `b`, a value of type `L`: it is not used")
    )
    val plain = Native.compiled(
      "inside",
      list + bx + nested.stripPrefix("fip ") +
        s"fn main() -> () with Console + Overflow =\n    Console.printLine(($call).show())\n"
    )
    val ir = compiled(plain, Mode.Default.copy(scalar = false)).fold(ds => fail(s"$ds"), identity)
    val (_, body) = Native.definitions(ir)("@\"fx_u_inside\"")
    assert(!body.contains("fx_unreachable"), "the decision tree has no excluded arm (item 66)")
    assert(!"fx_drop_moved\\(ptr %b\\.[0-9]+, i32 0\\)".r.findFirstIn(body).isDefined, body)

  /** Item 66: a nested pattern binds while it tests; the lowering takes no count operation the source does not have. */
  test("a nested variant pattern takes each cell apart once: moved fields, no dup to read a tag, guards borrow"):
    val types = "data Inner:\n    A(x: u64)\n    B(y: u64)\n\ndata Bx:\n    Bx(r: Inner, l: L)\n\n"
    val good = "fip fn inside(b: Bx) -> L =\n    match b:\n        Bx.Bx(Inner.A(x), l) => L.C(x, l)\n" +
      "        Bx.Bx(Inner.B(y), l) => L.C(y, l)\n\n"
    val call = "first(inside(Bx.Bx(Inner.A(1), L.E)))"
    List(Mode.Default, Mode.NoSpecialise, Mode.Default.copy(frames = false), Mode.Default.copy(scalar = false))
      .foreach(m => assertEquals(counted(list + types + good, call, m), Nil, m))
    val guard =
      "fip fn inside(b: Bx) -> L with Overflow =\n    match b:\n        Bx.Bx(Inner.A(x), l) if x > 3 => L.C(x, l)\n" +
        "        Bx.Bx(Inner.A(x), l) => L.C(x + 1, l)\n        Bx.Bx(Inner.B(y), l) => L.C(y, l)\n\n"
    assertEquals(counted(list + types + guard, call), Nil, "a guard that reads its binders")
    val or =
      "fip fn inside(b: Bx) -> L =\n    match b:\n        Bx.Bx(Inner.A(x), l) | Bx.Bx(Inner.B(x), l) if x > 3 => L.C(x, l)\n" +
        "        Bx.Bx(Inner.A(x), l) => L.C(x, l)\n        Bx.Bx(Inner.B(y), l) => L.C(y, l)\n\n"
    assertEquals(counted(list + types + or, call), Nil, "a guarded or-pattern")
    val lost = "fip fn inside(b: Bx) -> L =\n    match b:\n        Bx.Bx(Inner.A(x), _) => L.C(x, L.E)\n" +
      "        Bx.Bx(Inner.B(y), l) => L.C(y, l)\n\n"
    assertEquals(
      counted(list + types + lost, call),
      List("`inside` drops the field `l` of `b`, a value of type `L`: it is not used")
    )
    val twice = "data Q2:\n    Q2(a: L, b: L)\n\nfip fn inside(b: Bx) -> Q2 =\n    match b:\n" +
      "        Bx.Bx(Inner.A(_), l) => Q2.Q2(l, l)\n        Bx.Bx(Inner.B(_), l) => Q2.Q2(l, L.E)\n\n"
    assert(counted(
      list + types + twice,
      "first(inside(Bx.Bx(Inner.A(1), L.E)).a)"
    ).exists(_.contains("used more than once")))
    val plain = Native.compiled(
      "good",
      list + types + good.stripPrefix("fip ") +
        s"fn main() -> () with Console + Overflow =\n    Console.printLine(($call).show())\n"
    )
    val ir = compiled(plain, Mode.Default.copy(scalar = false)).fold(ds => fail(s"$ds"), identity)
    val (_, body) = Native.definitions(ir)("@\"fx_u_inside\"")
    assert(!body.contains("fx_dup"), body)
    assert(!body.contains("fx_unreachable"), body)

  /** Item 66's follow-up: a field the tree loads keeps a position, the case's `_` where it leaves the field unused. */
  test("a nested pattern's messages keep their positions; a matched inner cell with no counted field is freed"):
    val types =
      "use std.io.Console\n\ndata L:\n    E\n    C(h: u64, t: L)\n\ndata Inner:\n    A(x: u64)\n    B(y: u64)\n\n" +
        "data Bx:\n    Bx(r: Inner, l: L)\n\ndata Q2:\n    Q2(a: L, b: L)\n\n"
    val bodies = "fip fn unused(b: Bx) -> L =\n    match b:\n        Bx.Bx(Inner.A(_), l) => l\n" +
      "        Bx.Bx(Inner.B(_), _) => L.E\n\nfip fn twice(b: Bx) -> Q2 =\n    match b:\n" +
      "        Bx.Bx(Inner.A(_), l) => Q2.Q2(l, l)\n        Bx.Bx(Inner.B(_), l) => Q2.Q2(l, L.E)\n\n" +
      "fip fn freed(b: Bx) -> L =\n    match b:\n        Bx.Bx(Inner.A(_), l) => l\n        Bx.Bx(Inner.B(_), l) => l\n\n"
    val src = types + bodies + "fn main() -> () = ()\n"
    val ds = compiled(unit(src)).left.toOption.toList.flatten
    val at = ds.map(d =>
      (fixed.util.SourceFile.fromString("t", src).lineColumn(d.span.start), d.message.replaceAll(".*: `", "`"))
    )
    assertEquals(
      at.sortBy(_._1),
      List(
        (20, 27) -> "`unused` drops the field `l` of `b`, a value of type `L`: it is not used",
        (24, 27) -> "`twice` duplicates a value of type `L`: it is used more than once"
      ).map((p, m) => p -> m).sortBy(_._1)
    )

  /** The owner's ruling 62-5: B: the memory report lists the copies the build made for `fip` code. */
  test("the memory report lists a function's region and borrowing copies, with what they borrow and who runs them"):
    val src = Native.listData + sz + "fip fn g(xs: L) -> u64 with Overflow = sz(xs)\n\n" +
      "fn twice(l: L) -> u64 with Overflow = g(l) + g(l)\n\nfn main() -> () with Console + Overflow =\n" +
      "    Console.printLine(twice(L.C(1, L.E)).show())\n"
    val u = unit(src)
    val report = MemoryReport.json(u, Backend.analyse(u, checking = true).fold(ds => fail(s"$ds"), identity))
    assert(report.contains("\"version\":\"g#lend\",\"borrows\":[0],\"regions\":[\"g#lend\"]"), report)
    assert(report.contains("\"version\":\"sz#b[0]\",\"borrows\":[0],\"regions\":[\"g#lend\"]"), report)

  test("example 01's memory report matches its golden file (regenerate with FIXED_REGEN=1); keys are unique"):
    val path = Path.of("examples", "golden", "01_basics.memory.json")
    val u = unit(Files.readString(Path.of("examples", "01_basics.fixed")))
    val List(analysed, cells) =
      List(true, false).map(flat => Backend.analyse(u, flat = flat).fold(ds => fail(s"$ds"), identity)): @unchecked
    List(
      analysed,
      cells
    ).foreach(_.candidates.foreach((f, cs) => assertEquals(cs.map(_.key).distinct, cs.map(_.key), f)))
    assert(
      cells.candidates.values.flatten.exists(c => c.key.startsWith("@direct ") || c.key.startsWith("@explicit ")),
      cells.candidates
    )
    val report = MemoryReport.json(u, analysed) + "\n"
    if sys.env.contains("FIXED_REGEN") then
      val _ = Files.writeString(path, report)
    assertEquals(report, Files.readString(path))
