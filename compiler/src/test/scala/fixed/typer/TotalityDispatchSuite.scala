package fixed.typer

import fixed.diagnostics.DiagCode

/** Rule 7.4.h: concrete instantiations of generic data and capability bodies, constructors, nested functions and
  * indirect dispatch are followed to a fixpoint; an unresolved receiver reaches every body of its member.
  */
class TotalityDispatchSuite extends munit.FunSuite:
  import TotalitySuite.{accepted, rejected}

  private val box =
    "data Box of (A is Sz):\n    Box(a: A)\n\nBox satisfies Sz:\n    rec fn sz = match self:\n        Box.Box(a) => a.sz()\n\n"

  private val sz = "cap Sz:\n    fn sz -> u64\n\ndata W:\n    W(n: u64)\n\nfn size(x: T is Sz) -> u64 = x.sz()\n\n"

  test("Rule 7.4.h: type-aware totality propagates data and capability parameters across direct and indirect dispatch"):
    val kDecl = "data K:\n    K(n: u64)\n\nK satisfies Sz:\n    fn sz = self.n\n\n"
    val evalCap = "cap Eval of (A is Sz):\n    fn run(x: A) -> u64 = x.sz()\n\ndata Runner:\n    R\n\n"
    val appCap =
      "cap Apply:\n    fn apply(x: T is Sz) -> u64\n\ndata App:\n    A\n\nApp satisfies Apply:\n    fn apply(x: T is Sz) -> u64 = x.sz()\n\n"
    accepted(sz + box + kDecl + "W satisfies Sz:\n    fn sz = Box.Box(K.K(self.n)).sz()\n")
    accepted(sz + box.replace("a.sz()", "size(a)") + kDecl +
      "W satisfies Sz:\n    fn sz = size(Box.Box(K.K(self.n)))\n")
    accepted(sz + evalCap + kDecl +
      "Runner satisfies Eval of K\n\nW satisfies Sz:\n    fn sz = Runner.R.run(K.K(self.n))\n")
    accepted(sz + appCap + kDecl + "W satisfies Sz:\n    fn sz = App.A.apply(K.K(self.n))\n")
    accepted(
      "cap SzD:\n    fn sz -> u64 with Diverge\n\ndata W:\n    W(n: u64)\n\ndata Box of (A is SzD):\n    Box(a: A)\n\n" +
        "Box satisfies SzD:\n    fn sz -> u64 with Diverge = match self:\n        Box.Box(a) => a.sz()\n\n" +
        "W satisfies SzD:\n    fn sz -> u64 with Diverge = Box.Box(self).sz()\n"
    )
    accepted(
      sz +
        "data Box2 of (A is Sz):\n    Empty\n    Hold(a: A, rest: Box2 of A)\n\nBox2 satisfies Sz:\n    rec fn sz = match self:\n" +
        "        Box2.Empty => 0\n        Box2.Hold(a, r) => a.sz().wrappingAdd(r.sz())\n\n" +
        "W satisfies Sz:\n    fn sz = self.n\n\nfn useBox(b: Box2 of W) -> u64 = b.sz()\n"
    )
    accepted(
      sz + box + "data Nest of (A is Sz):\n    Done\n    Wrap(inner: Nest of (Box of A))\n\n" +
        "Nest satisfies Sz:\n    rec fn sz = match self:\n        Nest.Done => 0\n        Nest.Wrap(inner) => inner.sz()\n\n" +
        "W satisfies Sz:\n    fn sz = self.n\n\nfn useNest(n: Nest of W) -> u64 = n.sz()\n"
    )
    val badCases = List(
      "nestedBox" -> (sz + box + "W satisfies Sz:\n    fn sz = Box.Box(Box.Box(self)).sz()\n"),
      "growingBox" ->
        (sz + "data Grow of (A is Sz):\n    Grow(a: A)\n\nGrow satisfies Sz:\n    fn sz = Grow.Grow(self).sz()\n"),
      "mutualBox" ->
        (sz + "data P of (A is Sz):\n    P(a: A)\n\ndata Q of (A is Sz):\n    Q(a: A)\n\n" +
          "P satisfies Sz:\n    rec fn sz = match self:\n        P.P(a) => Q.Q(a).sz()\n\n" +
          "Q satisfies Sz:\n    rec fn sz = match self:\n        Q.Q(a) => P.P(a).sz()\n\nW satisfies Sz:\n    fn sz = P.P(self).sz()\n"),
      "capParamLoop" ->
        (sz + evalCap +
          "Runner satisfies Eval of W:\n    fn run(x: W) -> u64 = x.sz()\n\nW satisfies Sz:\n    fn sz = Runner.R.run(self)\n"),
      "capParamGeneric" ->
        (sz + evalCap + "Runner satisfies Eval of W:\n    fn run(x: W) -> u64 = x.sz()\n\n" +
          "fn callEval(e: E is Eval of (T is Sz), x: T) -> u64 = e.run(x)\n\nW satisfies Sz:\n    fn sz = callEval(Runner.R, self)\n"),
      "capParamDefault" ->
        (sz + evalCap + "Runner satisfies Eval of W\n\nW satisfies Sz:\n    fn sz = Runner.R.run(self)\n"),
      "methodParamLoop" -> (sz + appCap + "W satisfies Sz:\n    fn sz = App.A.apply(self)\n"),
      "polyRecLoop" ->
        (sz + box + "data Nest of (A is Sz):\n    Wrap(a: A)\n\nNest satisfies Sz:\n    rec fn sz = match self:\n" +
          "        Nest.Wrap(a) => Nest.Wrap(Box.Box(a)).sz()\n\nW satisfies Sz:\n    fn sz = self.n\n\nfn useNest(n: Nest of W) -> u64 = n.sz()\n"),
      "nestedIndirect" ->
        (sz + box.replace("a.sz()", "via(a)") +
          "fn via(x: U is Sz) -> u64 = size(x)\n\nW satisfies Sz:\n    fn sz = via(Box.Box(self))\n")
    )
    badCases.foreach((label, src) => assertEquals(rejected(src).map(_.code), List(DiagCode.T027), label))

  test("Rule 7.4.h: concrete instantiations behind anonymous capability results and indirect dispatch are edges"):
    val cross = "cap Sz:\n    fn sz -> u64\n\ncap Read:\n    fn read -> u64\n\n" +
      "data W:\n    W(n: u64)\n\n" +
      "data Box of (A is Sz):\n    Box(a: A)\n\n" +
      "Box satisfies Read:\n    fn read = match self:\n        Box.Box(a) => a.sz()\n\n" +
      "fn hide(w: W) -> is Read = Box.Box(w)\n\n"
    assertEquals(
      rejected(cross + "W satisfies Sz:\n    fn sz = hide(self).read()\n").map(_.message),
      List("`Box.read` and `W.sz` call each other")
    )
    val forward = "fn forward(r: is Read) -> is Read = r\n\n"
    assertEquals(
      rejected(cross + forward + "W satisfies Sz:\n    fn sz = forward(hide(self)).read()\n").map(_.message),
      List("`Box.read` and `W.sz` call each other"),
      "forwarding an anonymous result"
    )
    val make = "fn make(x: T is Sz) -> is Read = Box.Box(x)\n\n"
    assertEquals(
      rejected(cross + make + "W satisfies Sz:\n    fn sz = make(self).read()\n").map(_.message),
      List("`Box.read` and `W.sz` call each other"),
      "a generic wrapper returning an anonymous capability"
    )
    val run = "fn run(r: is Read) -> u64 = r.read()\n\n"
    assertEquals(
      rejected(cross + run + "W satisfies Sz:\n    fn sz = run(hide(self))\n").map(_.message),
      List("`Box.read`, `run` and `W.sz` call each other"),
      "indirect dispatch through a forwarded anonymous bound"
    )
    assertEquals(
      rejected(cross + "W satisfies Sz:\n    fn sz =\n        let r = hide(self)\n        r.read()\n").map(_.message),
      List("`Box.read` and `W.sz` call each other"),
      "a local binding of an anonymous result"
    )

    accepted(cross + "W satisfies Sz:\n    fn sz = self.n\n\nfn lookup(w: W) -> u64 = hide(w).read()\n")
    accepted(cross + forward +
      "W satisfies Sz:\n    fn sz = self.n\n\nfn lookup(w: W) -> u64 = forward(hide(w)).read()\n")
    accepted(cross + make + "W satisfies Sz:\n    fn sz = self.n\n\nfn lookup(w: W) -> u64 = make(w).read()\n")
    accepted(cross + run + "W satisfies Sz:\n    fn sz = self.n\n\nfn lookup(w: W) -> u64 = run(hide(w))\n")
    accepted(
      cross.replace("a.sz()", "0") + "W satisfies Sz:\n    fn sz = hide(self).read()\n"
    )
    accepted(cross + "W satisfies Sz:\n    fn sz = self.n\n")
    accepted(
      sz + box + "W satisfies Sz:\n    fn sz = self.n\n" +
        "fn deep(w: W) -> u64 = Box.Box(Box.Box(Box.Box(Box.Box(w)))).sz()\n"
    )

    /** A generic data member reached through a field at swapped positions decreases the finite field value. */
    val pair = "data P of (A is Ord):\n    P(a: A)\n\nP satisfies Ord:\n" +
      "    fn compare(other: P of A) = other.a.compare(self.a)\n" +
      "    assume prop irreflexive\n    assume prop transitive\n    assume prop nonStrict\n" +
      "    assume prop congruent\n    assume prop congruentRight\n    assume prop total\n\n" +
      "rec fn grow(x: T is Ord, n: u64) -> bool with Diverge =\n" +
      "    if n == 0: x < x\n    else: grow(P.P(x), n - 1)\n"
    accepted(pair)

    val nestedHide = cross.replace("fn hide(w: W) -> is Read = Box.Box(w)\n\n", "") +
      "W satisfies Sz:\n    fn sz =\n        fn hide(w: W) -> is Read = Box.Box(w)\n        hide(self).read()\n"
    assertEquals(
      rejected(nestedHide).map(_.message),
      List("`Box.read` and `W.sz` call each other"),
      "a hide nested in W.sz"
    )

    val chain = (1 to 20).map { i =>
      if i == 1 then "fn wrap1(w: W) -> is Read = hide(w)\n"
      else s"fn wrap$i(w: W) -> is Read = wrap${i - 1}(w)\n"
    }.mkString
    assertEquals(
      rejected(cross + chain + "W satisfies Sz:\n    fn sz = wrap20(self).read()\n").map(_.message),
      List("`Box.read` and `W.sz` call each other"),
      "20 forwarding calls beyond the inference depth"
    )

  test("Rule 7.4.h: a copied default reads its capability's parameters as the satisfaction's arguments"):
    val k = "cap K of (A is Eq) extends Eq:\n    fn k -> A\n    fn eq(other: Self) -> bool = self.k() == other.k()\n\n"
    val t = "data T:\n    T(n: u8)\n\n"

    /** The T027 messages of `src`; the prover's E112 on these `eq` bodies is beside the point. */
    def cycles(src: String) = fixed.compileCode(src).diagnostics.filter(_.code == DiagCode.T027).map(_.message)
    assertEquals(cycles(k + t + "T satisfies K of u8:\n    fn k = self.n\n"), Nil)
    val k2 = "cap K2 of (B is Eq) extends K of B:\n    fn z -> u8\n\n"
    assertEquals(
      cycles(k + t + k2 + "T satisfies K2 of u8:\n    fn k = self.n\n    fn z = 0\n"),
      Nil,
      "through extends"
    )
    val uv = "data U:\n    U(n: u8)\n\ndata V:\n    V(n: u8)\n\nU satisfies K of V:\n    fn k = V.V(self.n)\n\n"
    assertEquals(cycles(k + uv + "V satisfies K of u8:\n    fn k = self.n\n"), Nil)
    assertEquals(cycles(k + t + "T satisfies K of T:\n    fn k = self\n"), List("`T.eq` calls itself"))
    assertEquals(
      cycles(k + uv + "V satisfies K of U:\n    fn k = U.U(self.n)\n"),
      List("`U.eq` and `V.eq` call each other")
    )
