package fixed.backend

import fixed.util.DiagCode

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
    "fn mkB(n: u64, k: u64) -> B with Diverge = if n == 0: B.B(k, 2, 3) else: mkB(n - 1, k)\n\n" +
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

  private val loop = "data Q:\n    Q(a: u64, b: u64)\n\n" +
    "fn mk(n: u64, x: u64) -> Q with Diverge = if n == 0: Q.Q(x, x) else: mk(n - 1, x)\n\n" +
    "fn s(q: Q, n: u64) -> u64 with Diverge + Overflow =\n    if n == 0: q.a + q.b else: s(mk(n, n), n - 1)\n\n"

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
      "fn fails(n: u64, k: u64) -> B with Diverge + Fail of u64 =\n" +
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
