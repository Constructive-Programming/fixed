package fixed.backend

import fixed.diagnostics.DiagCode

/** A cell a constructor reuses ends before it, under every name, and after what holds it (Rule MM11.5.a). The test
  * build's `FX_CHECK_EXCL` verifies `rc` is 1 at each reuse taken without a test. Each program here stopped the
  * compiler or gave memory still in use to a new value.
  */
class ReuseEndSuite extends munit.FunSuite, EmitHarness:

  private val data = "use std.io.Console\n\ndata B:\n    B(a: u64, b: u64, c: u64)\n\n" +
    "data H:\n    N\n    H(f: B, g: B)\n\ndata W:\n    W(x: H, y: H, n: u64)\n\ndata P:\n    P(x: B, y: B)\n\n" +
    "fn sB(b: B) -> u64 with Overflow = b.a + b.b * 10 + b.c * 100\n\n" +
    "fn sH(h: H) -> u64 with Overflow =\n    match h:\n        H.N => 1\n" +
    "        H.H(f, g) => sB(f) * 1000 + sB(g)\n\n" +
    "rec fn mkB(n: u64, k: u64) -> B with Diverge = if n == 0: B.B(k, 2, 3) else: mkB(n - 1, k)\n\n" +
    "fn mkH(n: u64) -> H with Diverge = if n == 9: H.N else: H.H(mkB(n, 1), mkB(n, 4))\n\n"

  private def run(name: String, code: String, expected: String): Unit =
    val _ = check(
      name,
      data + code + "fn main() -> () with Console + Diverge + Overflow =\n    Console.printLine(run(3).show())\n",
      expected,
      in = modes ++ cellModes
    )

  test("a cell read out of a value that lives on is reused only once that value ended"):
    run(
      "reuse_after_holder",
      "fn run(n: u64) -> u64 with Diverge + Overflow =\n    let v = mkH(n)\n    match v:\n        H.N => 0\n" +
        "        H.H(f, g) =>\n            let a = sB(f)\n            let s = sH(v)\n" +
        "            let w = H.H(B.B(n + 7, 7, 7), g)\n            sH(w) * 1000000 + s + a\n",
      "780324321645\n"
    )

  test("a cell is not reused for a value that holds what the cell was read out of"):
    run(
      "reuse_in_field",
      "fn wrap(n: u64) -> W with Diverge + Overflow =\n    let v = H.H(mkB(n, 1), mkB(n, 4))\n    match v:\n" +
        "        H.N => W.W(H.N, H.N, 0)\n        H.H(_, g) => W.W(v, H.N, sB(g))\n\n" +
        "fn run(n: u64) -> u64 with Diverge + Overflow =\n    match wrap(n):\n" +
        "        W.W(x, y, k) => (sH(x) + sH(y)) * 1000 + k\n",
      "321325324\n"
    )

  test("a cell read twice is reused once"):
    run(
      "reuse_two_names",
      "fn two(n: u64) -> P with Diverge + Overflow =\n    let v = mkH(n)\n    match v:\n" +
        "        H.N => P.P(mkB(n, 5), mkB(n, 6))\n        H.H(f, _) =>\n            let a = sB(f)\n" +
        "            match v:\n                H.N => P.P(mkB(n, 5), mkB(n, 6))\n" +
        "                H.H(g, _) =>\n                    let s = sB(g)\n" +
        "                    P.P(B.B(s, 7, 7), B.B(a, 8, 8))\n\n" +
        "fn run(n: u64) -> u64 with Diverge + Overflow =\n    match two(n):\n        P.P(x, y) => sB(x) * 10000 + sB(y)\n",
      "10911201\n"
    )

  private val open = "data O of A:\n    E\n    O(x: A)\n\n" +
    "fn firstOf(w: O of A, d: A) -> A =\n    match w:\n        O.E => d\n        O.O(x) => x\n\n"

  test("a part a function of a type parameter returns is not reused, nor given away as the caller's own"):
    run(
      "reuse_open_part",
      open + "fn run(n: u64) -> u64 with Diverge + Overflow =\n    let w = O.O(mkB(n, 1))\n" +
        "    let y = firstOf(w, mkB(n, 9))\n    match w:\n        O.E => 0\n        O.O(x) =>\n" +
        "            let s = sB(x)\n            let b = H.H(B.B(s, 7, 7), mkB(n, 2))\n" +
        "            sH(b) * 1000000 + sB(y)\n",
      "1091322000321\n"
    )

  test("without scalar replacement, a fip fn does not reuse what a cell the check saw removed still holds"):
    run(
      "reuse_fip_unscalar",
      "data X:\n    X(n: u64, h: H)\n\nfip fn up(h: H) -> H with Overflow =\n    match h:\n        H.N => H.N\n" +
        "        H.H(f, g) => H.H(g, B.B(f.a + 1, 7, f.c))\n\n" +
        "fn run(n: u64) -> u64 with Diverge + Overflow =\n    let l = mkH(n)\n    let w = X.X(n, l)\n" +
        "    let u = up(l)\n    sH(u) + w.n\n",
      "324375\n"
    )

  /** `S` is neither a list, built by a loop, nor a branching tree, whose step is inlined ([[Fusion]]): each layer the step
    * returns is a cell, and holds the one `b`.
    */
  test("a cell each step of an unfold puts into its layer is not owned by the values built"):
    run(
      "reuse_unfold_capture",
      "data S of A:\n    E\n    S(init: S of A, last: A)\n\nrec fn sum(x: S of B) -> u64 with Overflow =\n    match x:\n" +
        "        S.E => 1\n        S.S(r, v) => (sB(v) + sum(r) * 7) % 1000\n\n" +
        "rec fn up(x: S of B) -> S of B with Overflow =\n    match x:\n        S.E => S.E\n" +
        "        S.S(r, v) => S.S(up(r), B.B(v.c, v.a, v.b + v.a))\n\n" +
        "fn rep(b: B, n: u64) -> S of B with Diverge + Overflow =\n" +
        "    S.unfold(0, (i, build) -> if i >= n: S.E else: S.S(build(i + 1), b))\n\n" +
        "fn run(n: u64) -> u64 with Diverge + Overflow = sum(up(rep(mkB(n, 1), n)))\n",
      "184\n"
    )

  /** `K`'s two cells hold values of different types at slot 1, so `r`'s type has no name where it is read. */
  test("a cell held at a slot whose type depends on the variant is not owned by a nested match"):
    run(
      "reuse_nested_variant",
      "data K:\n    N\n    H(f: B, g: B)\n    K(f: B, r: K)\n\n" +
        "fn up(b: B) -> B with Overflow = B.B(b.c, b.a, b.b + b.a)\n\n" +
        "fn mkK(b: B, n: u64) -> K with Diverge =\n" +
        "    if n == 9: K.N else: K.K(mkB(n, 5), K.H(b, mkB(n, 6)))\n\n" +
        "fn two(b: B, n: u64) -> P with Diverge + Overflow =\n    match mkK(b, n):\n" +
        "        K.N => P.P(mkB(n, 1), b)\n        K.H(f, g) => P.P(f, g)\n        K.K(_, r) => match r:\n" +
        "            K.H(x, _) => P.P(up(x), b)\n            _ => P.P(mkB(n, 1), b)\n\n" +
        "fn run(n: u64) -> u64 with Diverge + Overflow =\n    let b = mkB(n, 1)\n    match two(b, n):\n" +
        "        P.P(x, y) => (sB(x) * 1000 + sB(y)) * 1000 + sB(b)\n\n",
      "313321321\n"
    )

  test("a value returned at a type with a wider effect row keeps what is shared in it"):
    val wide = "V of (u64 -> u64 with Overflow)"
    run(
      "reuse_wider_row",
      "data V of A:\n    F(f: A)\n    V(b: B)\n\n" +
        "fn turn(b: B) -> B with Overflow = B.B(b.c, b.a, b.b + b.a)\n\n" +
        "rec fn mk(b: B, n: u64) -> V of (u64 -> u64) with Diverge = if n == 0: V.V(b) else: mk(b, n - 1)\n\n" +
        s"fn widen(b: B, n: u64) -> $wide with Diverge = mk(b, n)\n\n" +
        s"rec fn up(v: $wide, n: u64) -> $wide with Overflow + Diverge =\n    if n == 0:\n        match v:\n" +
        "            V.V(x) => V.V(turn(x))\n            V.F(f) => V.F(f)\n    else: up(v, n - 1)\n\n" +
        s"fn sV(v: $wide) -> u64 with Overflow =\n    match v:\n        V.V(x) => sB(x)\n        V.F(f) => f(1)\n\n" +
        "fn run(n: u64) -> u64 with Diverge + Overflow =\n    let b = mkB(n, 1)\n" +
        "    sV(up(widen(b, n), n)) * 1000 + sB(b)\n\n",
      "313321\n"
    )

  private val loop = "data Q:\n    Q(a: u64, b: u64)\n\n" +
    "rec fn mk(n: u64, x: u64) -> Q with Diverge = if n == 0: Q.Q(x, x) else: mk(n - 1, x)\n\n" +
    "rec fn s(q: Q, n: u64) -> u64 with Diverge + Overflow =\n    if n == 0: q.a + q.b else: s(mk(n, n), n - 1)\n\n"

  private val reusesRead = "fn run(n: u64) -> u64 with Diverge + Overflow =\n" +
    "    let p = mk(n, n)\n    let q = Q.Q(s(p, n), n)\n    s(q, n) + s(q, 0)\n\n"

  test("a cell a call read is reused after it, where the callee owns the parameter it read"):
    run("reuse_after_call", loop + reusesRead, "7\n")

  test("a cell a branch read is reused after it, where only a call that ignores the cell comes between"):
    run(
      "reuse_after_branch",
      loop + "fn skip(_q: Q, n: u64) -> u64 with Overflow = n + 1\n\n" +
        "fn run(n: u64) -> u64 with Diverge + Overflow =\n    let p = mk(n, n)\n" +
        "    let x = if n > 2: p.a + p.b else: 5\n    let q = Q.Q(skip(p, x), x)\n    s(q, n) + s(q, 0)\n\n",
      "15\n"
    )

  test("the zero an aborted call returns is no cell to reuse"):
    run(
      "reuse_after_abort",
      "rec fn fails(n: u64, k: u64) -> B with Diverge + Fail of u64 =\n" +
        "    if n == 7: Fail.fail(n) else: if n == 0: B.B(k, 2, 3) else: fails(n - 1, k)\n\n" +
        "fn made(n: u64) -> B with Diverge + Fail of u64 =\n    let _a = fails(n, 1)\n    B.B(n, 5, 6)\n\n" +
        "fn caught(n: u64) -> u64 with Diverge + Overflow =\n    handle made(n):\n        Fail.fail(e) => e\n" +
        "        return(b) => sB(b)\n\n" +
        "fn run(n: u64) -> u64 with Diverge + Overflow = caught(n) * 1000 + caught(n + 9)\n\n",
      "653007\n"
    )

  test("a fip fn that reuses a cell a call read is checked, not an internal error"):
    val main = "fn main() -> () with Console + Diverge + Overflow =\n    Console.printLine(run(3).show())\n"
    Backend.compile(Native.compiled("<fip_reuse>", data + loop + "fip " + reusesRead + main)) match
      case Right(_) => ()
      case Left(ds) => assert(ds.nonEmpty && ds.forall(_.code == DiagCode.E110), ds)
