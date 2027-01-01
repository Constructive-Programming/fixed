package fixed.typer

import fixed.compileCode
import fixed.diagnostics.{DiagCode, Diagnostic}

/** Rule 7.4.h: a named function that can reach itself in the static call graph of named functions
  * is accepted when its recursion is structural (every call passes, in one position, a strict
  * sub-value of that parameter bound by a pattern) or when its row has `Diverge`; otherwise it is
  * T027, at the first call of the cycle in its first function, with the ways out, the fitting one
  * first; a cycle through the table of `Self` in a capability's default bodies is T028 (Rule 7.4.j),
  * and a cycle too large for the check of structural recursion is T005 (a limit of the compiler).
  */
class TotalitySuite extends munit.FunSuite:
  import TotalitySuite.*

  private val list = "data L:\n    E\n    C(h: u64, t: L)\n\n"

  private def at(src: String, call: String): Int = src.indexOf(call)

  /** The hint for `fn` that names `with Diverge` first. */
  private def divergeFirst(fn: String): String =
    s"`$fn` does not recurse on a part of a parameter: declare `with Diverge`"

  /** The hint for `fn` where a call passes an integer. */
  private def notBelow(fn: String): String =
    s"`$fn` does not recurse on a part of a parameter, and the prover does not show that an integer it passes is at " +
      "least 0 and below the parameter in that position"

  /** The first way out the hint names. */
  private def first(d: Diagnostic): String = d.suggestion.getOrElse("").split(". Other ways out").head

  test("structural recursion is accepted: on a field, through a nested match, at other type arguments"):
    accepted(list +
      "rec fn total(xs: L) -> u64 with Overflow =\n    match xs:\n        L.C(h, t) => h + total(t)\n        L.E => 0\n")
    accepted(list +
      "rec fn pairs(xs: L) -> u64 with Overflow =\n    match xs:\n        L.C(h, t) =>\n            match t:\n" +
      "                L.C(_, u) => h + pairs(u)\n                L.E => h\n        L.E => 0\n")
    accepted(
      "data M of (A, B):\n    Leaf(a: A, b: B)\n    Flip(r: M of (B, A))\n\n" +
        "rec fn size(m: M of (A, B)) -> u64 with Overflow =\n    match m:\n        M.Leaf(a, b) => 1\n        M.Flip(r) => 1 + size(r)\n"
    )
    accepted("rec fn deep(p: T is Show, n: Nat) -> String =\n    match n:\n        Nat.Zero => p.show()\n" +
      "        Nat.Succ(k) => deep(Tuple.Tuple(p, p), k)\n")

  test("Rule 5.11: an ascribed argument or callee descends as the plain one does"):
    val total =
      "rec fn total(xs: L) -> u64 with Overflow =\n    match xs:\n        L.C(h, t) => h + total(t)\n        L.E => 0\n"
    accepted(list + total.replace("total(t)", "total(t is L)"))
    accepted(list + total.replace("total(t)", "(total is L -> u64)(t)"))
    val whole = list + total.replace("total(t)", "(total is L -> u64)(xs)")
    assertEquals(rejected(whole).map(_.code), List(DiagCode.T027), "an ascribed callee on the whole value")
    accepted(list + total.replace("match xs:", "match xs is L:"))
    accepted(list + "rec fn f(xs: L) -> u64 with Overflow = g(xs is L)\n" +
      total.replace("total", "g").replace("g(t)", "f(t)"))

  test("a structural cycle, and a satisfies body that recurses on a field of self, are accepted"):
    accepted(
      "data A:\n    End\n    A1(x: u64, b: B)\n\ndata B:\n    B1(y: u64, a: A)\n\n" +
        "rec fn suma(a: A) -> u64 with Overflow =\n    match a:\n        A.A1(x, b) => x + sumb(b)\n        A.End => 0\n\n" +
        "rec fn sumb(b: B) -> u64 with Overflow =\n    match b:\n        B.B1(y, a) => y + suma(a)\n"
    )
    accepted("data T:\n    Leaf\n    N(l: T, v: u64)\n\nT satisfies Show:\n    rec fn show() = match self:\n" +
      "        T.N(l, v) => l.show().concat(v.show())\n        T.Leaf => \"\"\n")

  test("a cycle of functions with many parameters is read along each line, with no limit of their number"):
    def cycle(last: String) =
      val ps = (1 to 40).map(i => s"p$i: u64").mkString(", ")
      val as = (1 to 40).map(i => s"p$i").mkString(", ")
      List("fa" -> "fb", "fb" -> "fc", "fc" -> "fd", "fd" -> "fa").map((me, other) =>
        s"rec fn $me($ps, xs: L) -> u64 with Overflow =\n    match xs:\n        L.C(h, t) => h + $other($as, $last)\n" +
          "        L.E => 0\n"
      ).mkString(list, "\n", "")
    accepted(cycle("t"))
    assertEquals(rejected(cycle("xs")).map(_.message), List("`fa`, `fb`, `fc` and `fd` call each other"))

  test("a count up a u64 is T027 with a test and `with Diverge` first; the Diverge, u64 and Nat twins pass"):
    val src = "rec fn sum(n: u64, acc: u64) -> u64 with Overflow = if n == 9: acc else: sum(n + 1, acc + n)\n"
    val List(d) = rejected(src): @unchecked
    assertEquals((d.message, d.span.start), ("`sum` calls itself", at(src, "sum(n + 1")))
    assert(first(d).startsWith(notBelow("sum")), d)
    accepted(src.replace("n == 9", "n == 0").replace("n + 1", "n - 1"))
    accepted(src.replace("with Overflow =", "with Diverge + Overflow ="))
    accepted(
      "rec fn sum(n: Nat, acc: u64) -> u64 with Overflow =\n    match n:\n        Nat.Zero => acc\n        Nat.Succ(k) => sum(k, acc + 1)\n"
    )

  test("Diverge propagates: a caller without it is E080, `main` may declare it"):
    val src = "rec fn spin(n: u64) -> u64 with Diverge + Overflow = spin(n + 1)\n"
    val ds = compileCode(src + "fn user() -> u64 with Overflow = spin(0)\n").diagnostics.filter(_.isError)
    assertEquals(ds.map(_.code), List(DiagCode.E080))
    accepted(src + "fn main() -> () with Diverge + Overflow =\n    let _x = spin(0)\n    ()\n")

  test("a `-> !` function that calls itself needs Diverge"):
    val src = "rec fn spin(n: u64) -> ! with Overflow = spin(n + 1)\n"
    val List(d) = rejected(src): @unchecked
    assert(first(d).startsWith(notBelow("spin")), d)
    accepted(src.replace("with Overflow =", "with Diverge + Overflow ="))

  test("a call on the whole parameter is not structural"):
    val src = list +
      "rec fn loop(xs: L) -> u64 with Overflow =\n    match xs:\n        L.C(h, t) => h + loop(xs)\n        L.E => 0\n"
    val List(d) = rejected(src): @unchecked
    assertEquals(d.span.start, at(src, "loop(xs)"))
    assert(first(d).startsWith(divergeFirst("loop")), d)

  test("Rule 7.4.h: a cycle descends when every way round has a smaller call and no unknown one, along one line"):
    val tr = "data Tr:\n    Leaf\n    Node(l: Tr, r: Tr)\n\ncap Leftmost:\n    fn left -> u64\n\n"
    val via = "rec fn via(t: Tr) -> u64 = match t:\n    Tr.Leaf => 7\n    Tr.Node(l, _r) => l.left()\n"
    accepted(tr + via + "Tr satisfies Leftmost:\n    rec fn left = via(self)\n")
    val nested = "Tr satisfies Leftmost:\n    rec fn left =\n        " + via.replace("\n", "\n        ") + "via(self)\n"
    accepted(tr + nested)
    val whole = tr + via.replace("l.left()", "t.left()") + "Tr satisfies Leftmost:\n    rec fn left = via(self)\n"
    assertEquals(rejected(whole).map(_.code), List(DiagCode.T027), "equal calls all the way round")
    val unknown = tr + via + "Tr satisfies Leftmost:\n    rec fn left = via(Tr.Node(self, self))\n"
    assertEquals(rejected(unknown).map(_.code), List(DiagCode.T027), "an unknown call on the way round")
    val inner =
      "rec fn f(xs: L) -> u64 = g(xs)\nrec fn g(xs: L) -> u64 = match xs:\n    L.C(_, t) => if f(t) == 0: h(xs) else: 1\n" +
        "    L.E => 0\nfn h(xs: L) -> u64 = g(xs)\n"
    assertEquals(rejected(list + inner).map(_.code), List(DiagCode.T027), "a way round of equal calls alone")
    val lines = "fn p(a: L, b: L) -> u64 = match a:\n    L.C(_, t) => q(b, t)\n    L.E => 0\n" +
      "fn q(a: L, b: L) -> u64 = match a:\n    L.C(_, t) => p(t, b)\n    L.E => 0\n"
    assertEquals(rejected(list + lines).map(_.code), List(DiagCode.T027), "sizes that swap lines are not one line")

  private val box =
    "data Box of (A is Sz):\n    Box(a: A)\n\nBox satisfies Sz:\n    rec fn sz = match self:\n        Box.Box(a) => a.sz()\n\n"

  private val sz = "cap Sz:\n    fn sz -> u64\n\ndata W:\n    W(n: u64)\n\nfn size(x: T is Sz) -> u64 = x.sz()\n\n"

  test(
    "Rule 7.4.h: a call through a bound is an edge to the bodies of the types the callers pass, through generic ones"
  ):
    val messages = (b: String) => rejected(sz + b).map(_.message)
    assertEquals(messages("W satisfies Sz:\n    fn sz = size(self)\n"), List("`size` and `W.sz` call each other"))
    val generic = "fn outer(y: U is Sz) -> u64 = size(y)\n\nW satisfies Sz:\n    fn sz = outer(self)\n"
    assertEquals(messages(generic), List("`size`, `outer` and `W.sz` call each other"))
    val anonymous = generic.replace("y: U is Sz", "y: is Sz")
    assertEquals(messages(anonymous), List("`size`, `outer` and `W.sz` call each other"))
    val v = "data V:\n    V(w: W)\n\nV satisfies Sz:\n    fn sz = "
    val w = "W satisfies Sz:\n    fn sz = self.n\n\n"
    accepted(sz + w + v + "size(self.w)\n")
    accepted(sz + w + "fn outer(y: is Sz) -> u64 = size(y)\n\n" + v + "outer(self.w)\n")

    /** Accepted by the types the calls pass, not by descent: `W.W(1)` is no sub-value. */
    accepted(sz + w + "fn outer(y: is Sz) -> u64 = size(y)\n\n" + v + "outer(W.W(1))\n")
    val bag =
      "data Bag of A:\n    Bag(a: A)\n\nfn inner(b: Bag of T is Sz) -> u64 = match b:\n    Bag.Bag(a) => a.sz()\n\n"
    accepted(sz + w + bag + v + "inner(Bag.Bag(self.w))\n")
    val union =
      "W satisfies Sz:\n    fn sz = size(self)\n\ndata K:\n    K(n: u64)\n\nK satisfies Sz:\n    fn sz = self.n\n\n" +
        "fn main() -> u64 = size(K.K(1))\n"
    assertEquals(messages(union), List("`size` and `W.sz` call each other"), "the types of every call, together")
    val shown = "data T:\n    Leaf\n    N(l: T)\n\nT satisfies Show:\n    fn show() = shown(self)\n\n" +
      "fn shown(x: X is Show) -> String = x.show()\n"

    /** Accepted before: `T.show` calls `shown(self)`, whose `x.show()` is `T.show` again on the same value. */
    assertEquals(rejected(shown).map(_.message), List("`T.show` and `shown` call each other"), "a member types derive")

  test("Rule 7.4.h: a generic function is a node per instantiation; a field read of a parameter is a sub-value"):
    val bracket = "fn bracket(x: T is Show) -> String = \"[\".concat(x.show()).concat(\"]\")\n\n"
    val doc = "data Para:\n    Para(text: String)\n\ndata Section:\n    Section(title: String, body: Para)\n\n" +
      "data Doc:\n    Doc(name: String, first: Section)\n\n" + bracket +
      "Para satisfies Show:\n    fn show = self.text\n\n" +
      "Section satisfies Show:\n    fn show = self.title.concat(bracket(self.body))\n\n" +
      "Doc satisfies Show:\n    fn show = self.name.concat(bracket(self.first))\n"
    accepted(doc)
    val kwv = "data K:\n    K(n: u64)\n\ndata X:\n    X(k: K)\n\ndata Y:\n    Y(x: X)\n\n" +
      "K satisfies Sz:\n    fn sz = self.n\n\nX satisfies Sz:\n    fn sz = size(self.k)\n\n" +
      "Y satisfies Sz:\n    fn sz = size(self.x)\n"
    accepted(sz + kwv)

    /** Fresh values, no field read: only the node per instantiation tells `bracket` at `B` from `bracket` at `C`. */
    val fresh = "data A:\n    A(n: u64)\n\ndata B:\n    B(n: u64)\n\ndata C:\n    C(n: u64)\n\n" + bracket +
      "A satisfies Show:\n    fn show = bracket(B.B(1))\n\nB satisfies Show:\n    fn show = bracket(C.C(2))\n\n" +
      "C satisfies Show:\n    fn show = \"c\"\n"
    accepted(fresh)
    val rec = "data N:\n    N(v: u64, next: Maybe of N)\n\nN satisfies Sz:\n    fn sz = match self.next:\n" +
      "        Maybe.Just(n) => size(n)\n        Maybe.Nothing => self.v\n"
    accepted(sz + rec)
    val both = "fn outer(y: Q is Sz) -> u64 = size(y)\n\ndata U:\n    U(n: u64)\n\n" +
      "W satisfies Sz:\n    fn sz = size(self)\n\nU satisfies Sz:\n    fn sz = outer(self)\n"
    assertEquals(
      rejected(sz + both).map(_.message),
      List("`size` and `W.sz` call each other", "`size`, `outer` and `U.sz` call each other")
    )
    val rebuilt = "W satisfies Sz:\n    fn sz = size(W.W(self.n))\n"
    assertEquals(rejected(sz + rebuilt).map(_.message), List("`size` and `W.sz` call each other"), "no descent")

    /** A nested generic function's parameter takes the types its enclosing instantiation passes. */
    val nested = "data L:\n    L(n: u64)\n\nfn outer(v: T is Show) -> String =\n" +
      "    fn inner(u: U is Show) -> String = u.show()\n    inner(v)\n\nL satisfies Show:\n    fn show = outer(self)\n"
    assertEquals(rejected(nested).map(_.message), List("`outer`, `L.show` and `inner` call each other"))

    /** A derived call in an instantiation reads its parts at the instantiation's types: `a` reaches `Nat.show`. */
    val parts = "data Nat:\n    Z\n    S(n: Nat)\n\nfn wrap(a: T is Show, m: Nat) -> String = match m:\n" +
      "    Nat.Z => \"z\"\n    Nat.S(k) => (a, k).show()\n\nNat satisfies Show:\n    fn show = match self:\n" +
      "        Nat.Z => \"z\"\n        Nat.S(m) => wrap(self, m)\n"
    assertEquals(rejected(parts).map(_.message), List("`wrap` and `Nat.show` call each other"))

  test("Rule 7.4.h: where the type at a bound is not known, a call through it reaches every body of the member"):
    val apply = "fn apply(f: W -> u64, w: W) -> u64 = f(w)\n\nW satisfies Sz:\n    fn sz = apply(size, self)\n"
    assertEquals(
      rejected(sz + apply).map(_.message),
      List("`size` and `W.sz` call each other"),
      "a function as a value"
    )
    accepted(sz + box + "W satisfies Sz:\n    fn sz = self.n\n")

    /** Issue 06 / Rule 7.4.h: concrete data type arguments flow into `Box.sz`, so `W.sz` -> `Box.sz` -> `W.sz`
      * is caught directly and through `size(a)`.
      */
    assertEquals(
      rejected(sz + box + "W satisfies Sz:\n    fn sz = Box.Box(self).sz()\n").map(_.message),
      List("`Box.sz` and `W.sz` call each other"),
      "W.sz -> Box.sz -> W.sz"
    )
    val passed = box.replace("a.sz()", "size(a)")
    assertEquals(
      rejected(sz + passed + "W satisfies Sz:\n    fn sz = size(Box.Box(self))\n").map(_.message),
      List("`size`, `Box.sz` and `W.sz` call each other"),
      "W.sz -> size -> Box.sz -> size -> W.sz"
    )
    val (piped, bound) = ("fn sz = self |> size\n", "fn sz =\n        let g = size\n        g(self)\n")
    List(piped, bound).foreach(b =>
      assertEquals(
        rejected(sz + "W satisfies Sz:\n    " + b).map(_.message),
        List("`size` and `W.sz` call each other"),
        b
      )
    )
    val mk = "cap Mk:\n    Self.fn mk -> u64\n\ndata W:\n    W(n: u64)\n\nfn make(x: T is Mk) -> u64 = T.mk()\n\n" +
      "W satisfies Mk:\n    Self.fn mk -> u64 = make(W.W(0))\n"
    assertEquals(rejected(mk).map(_.message), List("`make` and `W.mk` call each other"), "a static member on `T`")

  /** A program type's `Numeric`, every member returning `self`. */
  private val numeric =
    val binary = List("add", "sub", "mul", "div", "rem").flatMap(m =>
      List(m, s"wrapping${m.capitalize}") ++ Option.when(m != "rem")(s"saturating${m.capitalize}")
    )
    val members = binary.map(m => s"fn $m(other: M) -> M = self") ++
      List("negate", "wrappingNegate", "saturatingNegate").map(m => s"fn $m -> M = self") ++
      List("Add", "Sub", "Mul", "Div", "Rem").map(m => s"fn checked$m(other: M) -> Maybe of M = Maybe.Just(self)") :+
      "fn checkedNegate -> Maybe of M = Maybe.Just(self)"
    "data M:\n    M(n: u8)\n\nM satisfies Numeric:\n    Self.fn fromI64(n: i64) -> Self = M.M(0)\n" +
      members.map("    " + _ + "\n").mkString + "\n"

  test("Rule 7.4.h: an arithmetic operator on a value of a bound is a call of `Numeric`'s member, an edge"):
    val use = (e: String) => s"fn sum(a: is Numeric) -> u8 with Arithmetic =\n    let _b = $e\n    1\n"
    val negating = use("-a").replace("Arithmetic", "Overflow")
    accepted(numeric + use("a + a"))
    val loop = numeric.replace("fn add(other: M) -> M = self", "fn add(other: M) -> M with Arithmetic = M.M(sum(self))")
    assertEquals(rejected(loop + use("a + a")).map(_.message), List("`M.add` and `sum` call each other"))
    List("sub" -> "-", "mul" -> "*", "div" -> "/", "rem" -> "%").foreach { (m, op) =>
      val back =
        numeric.replace(s"fn $m(other: M) -> M = self", s"fn $m(other: M) -> M with Arithmetic = M.M(sum(self))")
      assertEquals(rejected(back + use(s"a $op a")).map(_.message), List(s"`M.$m` and `sum` call each other"), op)
    }
    val negated = numeric.replace("fn negate -> M = self", "fn negate -> M with Overflow = M.M(sum(self))")
    assertEquals(rejected(negated + negating).map(_.message), List("`M.negate` and `sum` call each other"))

    /** `-1` is a literal, no negation; arithmetic on a primitive reaches no program body. */
    accepted(numeric + use("a + -1"))
    accepted(loop + use("2 + 3"))

  test("Rule 7.4.h: on a program's `Numeric` type, a named bound's node is per instantiation, a literal `fromI64`"):
    val twice = "fn twice(a: T is Numeric) -> T with Arithmetic = a + a\n"
    val add = "fn add(other: M) -> M = self"
    val sub = numeric.replace("fn sub(other: M) -> M = self", "fn sub(other: M) -> M with Arithmetic = twice(self)")

    /** `7 is u8` is no part of `self` (`self.n` would pass by descent): only the node at `u8` accepts it. */
    accepted(sub.replace(add, "fn add(other: M) -> M with Arithmetic = M.M(twice(7 is u8))") + twice)
    val loop = numeric.replace(add, "fn add(other: M) -> M with Arithmetic = twice(self)") + twice
    assertEquals(rejected(loop).map(_.message), List("`M.add` and `twice` call each other"))
    val lit = "fn lit(a: T is Numeric) -> T with Arithmetic = a + 1\n"
    val from = (body: String) =>
      numeric.replace(
        "Self.fn fromI64(n: i64) -> Self = M.M(0)",
        s"Self.fn fromI64(n: i64) -> Self with Arithmetic = $body"
      )
    assertEquals(rejected(from("lit(M.M(0))") + lit).map(_.message), List("`M.fromI64` and `lit` call each other"))
    accepted(from("M.M(lit(0 is u8))") + lit)

  /** A generic data type's `fromI64` passes its own type parameter to a helper whose parameter only the result
    * names; a default body the type runs calls its members through `Self` without making that parameter unknown.
    */
  test("Rule 7.4.h: a generic Numeric type's fromI64 and a result-only type parameter do not form a cycle"):
    val binary = List("add", "sub", "mul").map(m => s"fn $m(other: M) -> M with Overflow = M.M(self.n.$m(other.n))") ++
      List("div", "rem").map(m => s"fn $m(other: M) -> M with Arithmetic = M.M(self.n.$m(other.n))") ++
      List("Add", "Sub", "Mul").flatMap(m =>
        List("wrapping", "saturating").map(k => s"fn $k$m(other: M) -> M = M.M(self.n.$k$m(other.n))")
      ) ++ List("wrappingDiv", "wrappingRem", "saturatingDiv")
        .map(m => s"fn $m(other: M) -> M with DivideByZero = M.M(self.n.$m(other.n))")
    val unary = List("negate -> M with Overflow", "wrappingNegate -> M", "saturatingNegate -> M")
      .map(m => s"fn $m = M.M(self.n.${m.takeWhile(_ != ' ')}())")
    val numeric =
      "M satisfies Numeric:\n    Self.fn fromI64(n: i64) -> M with Overflow = M.M(n)\n" +
        (binary ++ unary).map("    " + _ + "\n").mkString + "\n"
    val generic = numeric.replace("M satisfies", "W satisfies").replace("other: M", "other: Self")
      .replace("-> M", "-> Self").replace(
        "M.M(n)",
        "W.W(lift(n))"
      ).replace("M.M(", "W.W(").replace("self.n.", "self.a.").replace("other.n)", "other.a)")
    val use = "fn twice(a: T is Numeric) -> T with Arithmetic = a + a * 2\n\n"
    val w = "data W of (A is Numeric):\n    W(a: A)\n\n" + generic + use +
      "fn lift(n: i64) -> T is Numeric with Arithmetic = T.fromI64(n)\n\n" +
      "fn main() -> () with Overflow + Arithmetic =\n    let x = W.W(5 is i32)\n" +
      "    let _ = twice(x)\n    let _ = -x / W.W(3) % x\n    let u = (7 is W of u8) + 1\n" +
      "    let _ = u.checkedMul(W.W(200))\n    ()\n"
    accepted(w)

  test("Rule 7.4.h: an anonymous bound is a type parameter (Rule 5.1.1), its node per instantiation as a named one's"):
    val use = "fn sum(a: is Numeric) -> u8 with Arithmetic =\n    let _b = a + a\n    1\n"
    val add = "fn add(other: M) -> M = self"

    /** `7 is u8` is no part of `self`: only the node at `u8` accepts it, where `+` is `u8`'s. */
    accepted(numeric.replace(add, "fn add(other: M) -> M with Arithmetic = M.M(sum(7 is u8))") + use)
    val loop = numeric.replace(add, "fn add(other: M) -> M with Arithmetic = M.M(sum(self))") + use
    assertEquals(rejected(loop).map(_.message), List("`M.add` and `sum` call each other"))
    val returned = "fn twice(a: is Numeric) -> u8 with Arithmetic =\n    let _b = a * a\n    1\n"
    val mul =
      numeric.replace("fn mul(other: M) -> M = self", "fn mul(other: M) -> M with Arithmetic = M.M(twice(7 is u8))")
    accepted(mul + returned + "fn main() -> u8 with Arithmetic = twice(M.M(2))\n")

  test("Rule 7.4.h: a nested function with a bound is a node per instantiation, as a top-level one"):
    val add = "fn add(other: M) -> M = self"
    val nested = (bound: String, arg: String) =>
      numeric.replace(
        add,
        s"fn add(other: M) -> M with Arithmetic =\n        fn h(a: $bound) -> u8 with Arithmetic =\n" +
          s"            let _b = a + a\n            1\n        M.M(h($arg))"
      )
    accepted(nested("is Numeric", "7 is u8"))
    accepted(nested("T is Numeric", "7 is u8"))
    assertEquals(rejected(nested("is Numeric", "self")).map(_.message), List("`M.add` and `h` call each other"))
    assertEquals(rejected(nested("T is Numeric", "self")).map(_.message), List("`M.add` and `h` call each other"))

    /** As a value, its type at the call is not known: every body of the member, as for a top-level function. */
    val value = nested("is Numeric", "7 is u8").replace("M.M(h(7 is u8))", "let g = h\n        M.M(g(7 is u8))")
    assertEquals(rejected(value).map(_.message), List("`M.add` and `h` call each other"))

    /** In a default a type runs, the nested function runs at that type: a loop no copy of a default alone shows. */
    val default = "cap C:\n    fn foo -> u8 =\n        fn h(a: is C) -> u8 = a.foo()\n        h(M.M(0))\n" +
      "    fn bar -> u8 = 0\n\ndata M:\n    M(n: u8)\n\nM satisfies C:\n    fn bar -> u8 = 1\n"
    assertEquals(rejected(default).map(_.message), List("`M.foo` and `h` call each other"))

  test("Rule 7.4.h: the types at a bound are followed through calls that wrap them or pass them round, and end"):
    val deep = list + "rec fn deep(x: T is Sz, n: L) -> u64 = match n:\n    L.C(_, t) => deep(Box.Box(x), t)\n" +
      "    L.E => x.sz()\n\nfn main() -> u64 = deep(W.W(1), L.C(0, L.E))\n"
    accepted(sz + box + "W satisfies Sz:\n    fn sz = self.n\n" + deep)
    val round = list + "rec fn f(x: T is Sz, n: L) -> u64 = match n:\n    L.C(_, t) => g(x, t)\n    L.E => x.sz()\n\n" +
      "rec fn g(y: U is Sz, n: L) -> u64 = f(y, n)\n\n"
    accepted(sz + round + "W satisfies Sz:\n    fn sz = self.n\n\nfn main() -> u64 = g(W.W(1), L.E)\n")
    assertEquals(
      rejected(sz + round + "W satisfies Sz:\n    fn sz = g(self, L.E)\n").map(_.message),
      List("`f`, `g` and `W.sz` call each other")
    )

  test("Rule 7.4.h: `T.n(a)(b)` and `b |> T.n(a)` call `T.n(a)`; a nested fn called on a sub-value descends"):
    val walk = "cap Walk:\n    Self.fn m(x: L) -> u64\n    Self.fn n(z: L) -> L -> u64\n\ndata D:\n    D\n\n" +
      "D satisfies Walk:\n    Self.fn m(x: L) -> u64 = D.n(L.C(0, x))(x)\n" +
      "    Self.fn n(z: L) -> L -> u64 = (_w) -> match z:\n        L.C(_, t) => D.m(t)\n        L.E => 0\n"
    assertEquals(rejected(list + walk).map(_.code), List(DiagCode.T027), "m(x) calls n(C(0, x)), which calls m(x)")
    val piped = walk.replace("D.n(L.C(0, x))(x)", "x |> D.n(L.C(0, x))")
    assertEquals(rejected(list + piped).map(_.code), List(DiagCode.T027), "the pipe's left side is the result's")
    val inner = "rec fn f(xs: L) -> u64 = match xs:\n    L.C(_, t) =>\n        rec fn go(ys: L) -> u64 = f(ys)\n" +
      "        go(t)\n    L.E => 0\n"
    accepted(list + inner)
    assertEquals(rejected(list + inner.replace("go(t)", "go(xs)")).map(_.code), List(DiagCode.T027))

  test("Rule 7.4.h: sub-values in different positions descend where no call sets one back"):
    val src = list +
      "rec fn zip(a: L, b: L) -> u64 with Overflow =\n    match a:\n        L.C(h, t) =>\n            match b:\n" +
      "                L.C(k, u) => zip(t, b) + zip(a, u)\n                L.E => h\n        L.E => 0\n"
    accepted(src)
    accepted(src.replace("zip(t, b)", "zip(t, L.C(k, b))"))
    val List(d) = rejected(src.replace("zip(t, b) + zip(a, u)", "zip(t, L.C(k, b)) + zip(L.C(h, a), u)")): @unchecked
    assertEquals(d.message, "`zip` calls itself")

  test("a cycle with no smaller call on some way round is T027, naming the functions"):
    val src = list +
      "rec fn f(xs: L) -> u64 = g(xs)\n\nrec fn g(xs: L) -> u64 =\n    match xs:\n        L.C(_, t) => f(xs)\n        L.E => 0\n"
    val List(d) = rejected(src): @unchecked
    assertEquals((d.message, d.span.start), ("`f` and `g` call each other", at(src, "g(xs)")))
    accepted(src.replace("f(xs)", "f(t)"))
    val three = "rec fn f(n: u64) -> u64 = if n == 0: 0 else: g(n)\n" +
      "rec fn g(n: u64) -> u64 = h(n)\nrec fn h(n: u64) -> u64 = f(n)\nfn k(n: u64) -> u64 = f(n)\n"
    assertEquals(rejected(three).map(_.message), List("`f`, `g` and `h` call each other"))
    accepted(three.replace("else: g(n)", "else: g(n - 1)"))

  test("Rule 7.4.h: a call is smaller where the prover shows its integer at least 0 and below the parameter"):
    List(
      "rec fn gcd(a: u64, b: u64) -> u64 = if b == 0: a else: gcd(b, a % b)\n",
      "rec fn aborts(n: u64) -> u64 with Overflow = aborts(n - 1)\n",
      "rec fn halves(n: u64) -> u64 = if n < 2: 0 else: halves(n / 2)\n",
      "rec fn half(n: u64) -> u64 with Overflow = if n < 2: 0 else: half((n + 1) / 2)\n",
      "rec fn signed(n: i64) -> i64 = if n <= 0: 0 else: signed(n - 1)\n",
      "rec fn arm(n: u64) -> u64 =\n    match n:\n        0 => 0\n        k => arm(k - 1)\n",
      "rec fn named(n: u64) -> u64 =\n    let m = n / 3\n    if m == 0: n else: named(m)\n",
      "rec fn hop(n: u64) -> u64 = step(n)\nrec fn step(n: u64) -> u64 = if n < 3: n else: hop(n - 3)\n",
      "rec fn deep(p: T is Show, n: u64) -> String = if n == 0: p.show() else: deep((p, p), n - 1)\n",
      "rec fn each(n: u64) -> u64 with Overflow = if n == 0: 1 else: [1, 2].fold(0, (s, _) -> s + each(n - 1))\n",
      "rec fn root(p: RandomAccess of (u64, u64), i: u64 is within(p)) -> u64 with OutOfBounds =\n" +
        "    let q = p.at(i)\n    if q < i: root(p, q) else: i\n"
    ).foreach(accepted)

  test("Rule 7.4.h: a call whose integer is not shown to be from 0 up to the parameter is T027"):
    List(
      "rec fn f(n: i64) -> i64 with Overflow = if n == 0: 0 else: f(n - 1)\n",
      "rec fn f(n: u64) -> u64 = if n == 0: 0 else: f(n)\n",
      "rec fn f(a: u64, b: u64) -> u64 = if a == 0: b else: f(b, a - 1)\n",
      "rec fn f(n: u64) -> u64 =\n    let k = n\n    let n = 10\n    if n == 0: k else: f(n - 1)\n",
      "rec fn f(n: u64) -> u64 = f(n.wrappingSub(1))\n",
      "rec fn f(n: u64) -> u64 with Overflow = if n == 0: 0 else: f((n + 1) / 2)\n",
      "fn f(n: u64) -> u64 with Overflow = if n == 0: 0 else: [n - 1].map(f).fold(0, (a, b) -> a + b)\n"
    ).foreach(src => assertEquals(rejected(src).map(_.message), List("`f` calls itself"), src))
    val round = "fn p(n: u64) -> u64 with Overflow = if n == 0: 0 else: q(n - 1)\n" +
      "fn q(n: u64) -> u64 with Overflow = p(n + 1)\n"
    assertEquals(rejected(round).map(_.message), List("`p` and `q` call each other"))

  /** A container of the program, whose `fold` may give its callback anything. */
  private val seq = "data Seq of A:\n    E\n    C(x: A, rest: Seq of A)\n\nSeq satisfies Folding\n\n"

  test("a member of a list gives its callback the parts of the list, and nothing else counts as one"):
    def size(over: String, on: String) =
      "data Rose of A:\n    R(v: A, kids: List of Rose of A)\n\nrec fn size(r: Rose of A) -> u64 = match r:\n" +
        s"    Rose.R(_, ks) => $over.fold(1, (n, k) -> n.wrappingAdd(size($on)))\n"
    accepted(size("ks", "k"))
    accepted(size("ks", "k").replace(".fold(1, (n, k) ->", ".foldRight(1, (k, n) ->"))
    List(
      size("ks", "r"),
      size("[r]", "k"),
      size("ks", "k").replace("(n, k)", "(k, n)").replace("n.wrap", "k.wrap")
        .replace("size(k)", "size(r)")
    ).foreach(src => assertEquals(rejected(src).size, 1, src))

  test("recursion through a lambda over a field: `fold` first, and its twin"):
    val rose = seq + "data Rose of A:\n    R(v: A, kids: Seq of Rose of A)\n\nRose satisfies Functor\n\n"
    val src = rose +
      "rec fn sum(r: Rose of u64) -> u64 with Overflow =\n    match r:\n        Rose.R(v, ks) => ks.fold(v, (n, k) -> n + sum(k))\n"
    val List(d) = rejected(src): @unchecked
    assertEquals(d.span.start, at(src, "sum(k)"))
    assert(first(d).contains("with `fold`") && d.suggestion.exists(_.contains("r.fold((v, ks) -> …)")), d)
    accepted(rose + "fn sum(r: Rose of u64) -> u64 with Overflow = r.fold((v, ks) -> ks.fold(v, (n, k) -> n + k))\n")

  test("a field used as it is beside the call through a lambda: `para` first"):
    val rose = seq + "data Rose:\n    R(v: u64, kids: Seq of Rose)\n\n"
    val src = rose +
      "rec fn f(r: Rose) -> u64 with Overflow =\n    match r:\n        Rose.R(v, ks) => ks.fold(v, (n, k) -> n + f(k)) + ks.fold(0, (n, _) -> n + 1)\n"
    val List(d) = rejected(src): @unchecked
    assert(first(d).contains("with `para`"), d)
    accepted(
      rose +
        "fn f(r: Rose) -> u64 with Overflow = r.para((v, ks, sums) -> sums().fold(v, (n, s) -> n + s) + ks.fold(0, (n, _) -> n + 1))\n"
    )

  test("a call on a member of the parameter: a `match` on the parameter first"):
    val src =
      "rec fn len(xs: List of u64) -> u64 with Overflow =\n    match xs:\n        List.Cons(_, _) => 1 + len(xs.tail())\n" +
        "        List.Nil => 0\n"
    val List(d) = rejected(src): @unchecked
    assert(first(d).contains("match on the parameter"), d)
    accepted(src.replace("List.Cons(_, _) => 1 + len(xs.tail())", "List.Cons(_, t) => 1 + len(t)"))

  test("a function that builds data from a seed: `unfold` first"):
    val src = list + "rec fn upto(i: u64, n: u64) -> L with Overflow = if i == n: L.E else: L.C(i, upto(i + 1, n))\n"
    val List(d) = rejected(src): @unchecked
    assertEquals(d.span.start, at(src, "upto(i + 1"))
    assert(first(d).contains("with `unfold`"), d)
    accepted(list +
      "fn upto(i: u64, n: u64) -> L = L.unfold(i, (k, build) -> if k >= n: L.E else: L.C(k, build(k + 1)))\n")

  test("a nested fn, a lambda, a value use, a satisfies body and a default body are all edges"):
    val nested = "fn f(n: u64) -> u64 =\n    fn go(i: u64) -> u64 = if i == 0: 0 else: go(i)\n    go(n)\n"
    assertEquals(rejected(nested).map(_.message), List("`go` calls itself"))
    val outer = "rec fn f(n: u64) -> u64 =\n    fn go(i: u64) -> u64 = if i == 0: 0 else: f(i)\n    go(n)\n"
    val List(o) = rejected(outer): @unchecked
    assertEquals((o.message, o.span.start), ("`f` and `go` call each other", at(outer, "go(n)")))
    val lambda = "rec fn f(n: u64) -> u64 =\n    let g = (i: u64) -> if i == 0: 0 else: f(i)\n    g(n)\n"
    assertEquals(rejected(lambda).map(_.message), List("`f` calls itself"))
    val value = "fn apply(g: u64 -> u64, n: u64) -> u64 = g(n)\nfn f(n: u64) -> u64 = apply(f, n)\n"
    val List(v) = rejected(value): @unchecked
    assertEquals((v.message, v.span.start), ("`f` calls itself", at(value, "f, n)")))
    val tree = "data T:\n    Leaf\n    N(l: T, v: u64)\n\n"
    val show = tree +
      "T satisfies Show:\n    rec fn show() = match self:\n        T.N(l, v) => self.show()\n        T.Leaf => \"\"\n"
    val List(d) = rejected(show): @unchecked
    assertEquals((d.message, d.span.start), ("`T.show` calls itself", at(show, "self.show()")))
    val eq = tree + "T satisfies Eq:\n    fn eq(other: T) = self == other\n"
    assertEquals(rejected(eq).map(_.message), List("`T.eq` calls itself"))
    val default = "cap Sz:\n    fn sz() -> u64 = count(Box.B(0))\n\ndata Box:\n    B(v: u64)\n\n" +
      "Box satisfies Sz\n\nfn count(b: Box) -> u64 = b.sz()\n"
    assertEquals(rejected(default).map(_.message), List("`Sz.sz` and `count` call each other"))

  test("a closure received, or a local of the same name, is no edge"):
    accepted("rec fn twice(twice: u64 -> u64, x: u64) -> u64 = twice(twice(x))\n")
    accepted("rec fn f(n: u64) -> u64 with Overflow =\n    let f = (i: u64) -> i + 1\n    f(n)\n")

  test("a pipe passes its left side first; an or-pattern binds a sub-value only if both sides do"):
    accepted(
      list +
        "rec fn total(xs: L) -> u64 with Overflow =\n    match xs:\n        L.C(h, t) => h + (t |> total)\n        L.E => 0\n"
    )
    val swapped = list +
      "rec fn f(a: L, b: L) -> u64 =\n    match a:\n        L.C(h, t) => L.C(1, b) |> f(t)\n        L.E => 0\n"
    assertEquals(rejected(swapped).map(_.message), List("`f` calls itself"))
    val or = list + "rec fn f(a: L) -> u64 =\n    match a:\n        L.C(_, t) | t => f(t)\n"
    assertEquals(rejected(or).map(_.message), List("`f` calls itself"))
    accepted(
      "data A:\n    X(t: A)\n    Y(t: A)\n    Z\n\nrec fn f(a: A) -> u64 =\n    match a:\n        A.X(t) | A.Y(t) => f(t)\n        A.Z => 0\n"
    )

  test("a static satisfies body that calls itself is an edge"):
    val src = "cap Mk:\n    Self.fn mk(n: u64) -> Self\n\ndata D:\n    D(n: u64)\n\n" +
      "D satisfies Mk:\n    Self.fn mk(n: u64) -> D = D.mk(n / 2)\n"
    val List(d) = rejected(src): @unchecked
    assertEquals((d.message, d.span.start), ("`D.mk` calls itself", at(src, "D.mk(n / 2)")))

  test("a call inside a callback of the parameter's own fold: a `match` on the parameter first"):
    val src = "data K:\n    Leaf\n    Wrap(p: Tuple of (K, u64))\n\n" +
      "rec fn total(k: K) -> u64 with Overflow =\n    k.fold(\n        () -> 1,\n        (p) -> match p:\n" +
      "            Tuple.Tuple(inner, n) => total(inner) * n\n    )\n"
    val List(d) = rejected(src): @unchecked
    assert(first(d).contains("match on the parameter"), d)
    accepted(src.replace("with Overflow =", "with Diverge + Overflow ="))

  test("`>` compares its right side with its left: a call on `self` is not structural"):
    val tree = "data T:\n    Leaf\n    N(l: T)\n\nT satisfies Ord:\n    rec fn compare(other: T) = match self:\n"
    val loop = tree + "        T.N(l) => if l > self: Order.Less else: Order.Greater\n        T.Leaf => Order.Equal\n"
    assertEquals(rejected(loop).map(_.message), List("`T.compare` calls itself"))
    val structural = compileCode(loop.replace("l > self", "self > l")).diagnostics.filter(_.isError)
    assertEquals(
      structural.map(_.message).headOption,
      Some("prop failed: T.PartialOrd.nonStrict; counterexample: a = Leaf, b = N(Leaf)"),
      "the call is structural; the order breaks a law (Rule S4.8.a)"
    )
    assert(!structural.exists(d => d.code == DiagCode.T027 || d.code == DiagCode.T028), structural)

  test("swapped sub-values do not suggest `fold`"):
    val src = list + "fn f(a: L, b: L) -> u64 =\n    match a:\n        L.C(h, t) =>\n            match b:\n" +
      "                L.C(k, u) => f(u, t)\n                L.E => h\n        L.E => 0\n"
    val List(d) = rejected(src): @unchecked
    assert(first(d).contains("in other positions"), d)

  /** Rule 7.4.j: the T028 diagnostics of `source`, which has no other error. */
  private def throughSelf(source: String): List[Diagnostic] =
    val ds = compileCode(source).diagnostics.filter(_.isError)
    assert(ds.nonEmpty && ds.forall(_.code == DiagCode.T028), ds)
    ds

  private def leaveWithout(d: Diagnostic, member: String): Unit =
    assert(d.suggestion.exists(h => h.contains(s"leave `$member`") && h.contains("without a default body")), d)

  test("a default body that calls its own member on `self` is T028, with Diverge and without"):
    val src = "cap Sz:\n    fn sz() -> u64 = self.sz()\n"
    val List(d) = throughSelf(src): @unchecked
    assertEquals((d.message, d.span.start), ("`Sz.sz` calls itself through `self`", at(src, "self.sz()")))
    leaveWithout(d, "Sz.sz")
    assertEquals(throughSelf(src.replace("-> u64 =", "-> u64 with Diverge =")).map(_.code), List(DiagCode.T028))
    accepted("cap Sz:\n    fn sz() -> u64\n    fn twice() -> u64 with Overflow = self.sz() + self.sz()\n")

  test("two default bodies that call each other on `self` or on a value of type `Self` are T028"):
    val src = "cap Two:\n    fn a() -> u64 = self.b()\n    fn b() -> u64 = self.a()\n"
    val List(d) = throughSelf(src): @unchecked
    assertEquals((d.message, d.span.start), ("`Two.a` and `Two.b` call each other through `self`", at(src, "self.b()")))
    val other = "cap Two:\n    fn a(o: Self) -> u64 = o.b(self)\n    fn b(o: Self) -> u64 = self.a(o)\n"
    assertEquals(throughSelf(other).map(_.message), List("`Two.a` and `Two.b` call each other through `self`"))
    accepted(
      "cap Two:\n    fn a() -> u64 with Overflow = self.b() + self.c()\n    fn b() -> u64 = self.c()\n    fn c() -> u64\n"
    )

  test("two static default bodies that call each other through `Self` are T028; a body that calls itself is T027"):
    val src = "cap C:\n    Self.fn a -> Self = Self.b()\n    Self.fn b -> Self = Self.a()\n"
    assertEquals(throughSelf(src).map(_.message), List("`C.a` and `C.b` call each other through `self`"))
    val body =
      "cap C:\n    Self.fn a -> Self\ndata K:\n    K(n: u8)\nK satisfies C:\n    Self.fn a -> Self = Self.a()\n"
    assertEquals(rejected(body).map(_.message), List("`K.a` calls itself"))
    accepted("cap C:\n    Self.fn a -> Self\n    Self.fn b -> Self = Self.a()\n")

  test("a static body that calls the same-named static of a primitive type calls the primitive's, not itself"):
    val data = "data Px:\n    Px(v: u64)\n"
    accepted(
      data + "Px satisfies Parseable:\n    Self.fn parse(text: String) -> is Result of (ParseError, Px) =\n" +
        "        match u64.parse(text):\n            Parsed.Ok(n) => Parsed.Ok(Px.Px(n))\n            Parsed.Err(e) => Parsed.Err(e)\n"
    )
    val replaced =
      "cap MyParse extends Parseable\nu8 satisfies MyParse:\n" +
        "    Self.fn parse(text: String) -> is Result of (ParseError, u8) = u8.parse(text)\n"
    assertEquals(
      rejected(replaced).map(_.message),
      List("`u8.parse` calls itself"),
      "a replacement is the type's own member"
    )

  test("a written body and a default it runs at its type that call each other are the type's cycle, T027"):
    val data = "data K:\n    K(n: u8)\n"
    val statics = "cap C:\n    Self.fn a -> Self\n    Self.fn b -> Self = Self.a()\n" + data +
      "K satisfies C:\n    Self.fn a -> Self = Self.b()\n"
    assertEquals(
      rejected(statics).map(d => (d.code, d.message)),
      List((DiagCode.T027, "`K.a` and `K.b` call each other"))
    )
    val instance = "cap C:\n    fn a -> u8\n    fn b -> u8 = self.a()\n" + data +
      "K satisfies C:\n    fn a = self.b()\n"
    assertEquals(
      rejected(instance).map(d => (d.code, d.message)),
      List((DiagCode.T027, "`K.a` and `K.b` call each other"))
    )
    accepted("cap C:\n    fn a -> u8\n    fn b -> u8 = self.a()\n" + data + "K satisfies C:\n    fn a = self.n\n")
    val byName = statics.replace("= Self.a()", "= C.a()")
    assertEquals(rejected(byName).map(_.message), List("`K.a` and `K.b` call each other"))
    val two = instance + "data J:\n    J(n: u8)\nJ satisfies C:\n    fn a = self.b()\n"
    assertEquals(
      rejected(two).map(_.message),
      List("`K.a` and `K.b` call each other", "`J.a` and `J.b` call each other")
    )
    accepted("cap C:\n    fn a -> u8\n    fn b -> u8 = self.a()\n" + data +
      "K satisfies C:\n    fn a = self.b()\n    fn b = self.n\n")

  test("a function nested in a default a type runs is the type's: a cycle through it is T027"):
    val cap = "cap C:\n    fn a -> u8\n    fn b -> u8 =\n        fn g() -> u8 = self.a()\n        g()\n"
    val data = "data L:\n    L(n: u8)\n"
    assertEquals(
      rejected(cap + data + "L satisfies C:\n    fn a = self.b()\n").map(d => (d.code, d.message)),
      List((DiagCode.T027, "`L.a`, `L.b` and `g` call each other"))
    )
    accepted(cap + data + "L satisfies C:\n    fn a = self.n\n")
    val two = cap + data +
      "L satisfies C:\n    fn a = self.b()\ndata J:\n    J(n: u8)\nJ satisfies C:\n    fn a = self.n\n"
    assertEquals(rejected(two).map(_.message), List("`L.a`, `L.b` and `g` call each other"))
    val written = "cap C:\n    fn a -> u8\n    fn b -> u8 = self.a()\n" + data +
      "L satisfies C:\n    fn a =\n        fn h() -> u8 = self.b()\n        h()\n"
    assertEquals(rejected(written).map(_.message), List("`L.a`, `L.b` and `h` call each other"))
    val deeper =
      cap.replace("fn g() -> u8 = self.a()", "fn g() -> u8 =\n            fn k() -> u8 = self.a()\n            k()")
    assertEquals(rejected(deeper + data + "L satisfies C:\n    fn a = self.b()\n").size, 1)

  test("the defaults a type runs add no report of their own: a default's cycle is reported once, as the default's"):
    val data = "data K:\n    K(n: u8)\nK satisfies C\ndata J:\n    J(n: u8)\nJ satisfies C\n"
    val concrete = "cap C:\n    fn a -> u8 = Box.B(0).a()\ndata Box:\n    B(v: u8)\nBox satisfies C\n"
    assertEquals(rejected(concrete).map(_.message), List("`C.a` calls itself"))
    val nested = "cap C:\n    fn b -> u8 =\n        fn g(n: u8) -> u8 = g(n)\n        g(0)\n" + data
    assertEquals(rejected(nested).map(_.message), List("`g` calls itself"))
    val table = "cap C:\n    fn a() -> u64 = self.b()\n    fn b() -> u64 = self.a()\n" + data
    assertEquals(
      throughSelf(table).map(d => (d.code, d.message)),
      List((DiagCode.T028, "`C.a` and `C.b` call each other through `self`"))
    )

  test("a cycle through the default body of an extended capability is T028"):
    val src = "cap Base:\n    fn a() -> u64\n    fn c() -> u64 = self.a()\n\n" +
      "cap Sz extends Base:\n    fn a() -> u64 = self.c()\n"
    val List(d) = throughSelf(src): @unchecked
    assertEquals((d.message, d.span.start), ("`Base.c` and `Sz.a` call each other through `self`", at(src, "self.a()")))
    accepted("cap Base:\n    fn a() -> u64\n    fn c() -> u64 = self.a()\n\n" +
      "cap Sz extends Base:\n    fn a() -> u64 = 1\n    fn s() -> u64 = self.c()\n")

  test("a structurally smaller argument does not admit a cycle through `self`"):
    val src = "cap Sz:\n    rec fn sz(n: Nat) -> u64 =\n        match n:\n            Nat.Succ(k) => self.sz(k)\n" +
      "            Nat.Zero => 0\n"
    val List(d) = throughSelf(src): @unchecked
    assertEquals(d.span.start, at(src, "self.sz(k)"))
    leaveWithout(d, "Sz.sz")
    accepted(
      "rec fn sz(n: Nat) -> u64 =\n    match n:\n        Nat.Succ(k) => sz(k)\n        Nat.Zero => 0\n"
    )

  test("an operator on `Self` in a default body is a call through the table"):
    val src = "cap E2 extends Eq:\n    fn eq(o: Self) -> bool = self == o\n"
    val List(d) = throughSelf(src): @unchecked
    assertEquals((d.message, d.span.start), ("`E2.eq` calls itself through `self`", at(src, "self == o")))
    accepted("cap E2 extends Eq:\n    fn same(o: Self) -> bool = self == o\n")
    accepted("cap E2 extends Eq:\n    fn eq(o: Self) -> bool = self.g(1)\n    fn g(n: u64) -> bool = n == 2\n")

  test("a static member called by the capability's own name is a call through the table"):
    val src = "cap Mk:\n    Self.fn mk() -> Self = Mk.mk()\n"
    val List(d) = throughSelf(src): @unchecked
    assertEquals((d.message, d.span.start), ("`Mk.mk` calls itself through `self`", at(src, "Mk.mk()")))
    accepted("cap Mk:\n    Self.fn mk() -> Self\n    Self.fn mk2() -> Self = Mk.mk()\n")
    val restated = "cap Base:\n    Self.fn w() -> Self\n    Self.fn z() -> Self = Base.w()\n\n" +
      "cap Sz extends Base:\n    Self.fn w() -> Self = Sz.z()\n"
    assertEquals(throughSelf(restated).map(_.code), List(DiagCode.T028))

  test("a nested fn or lambda in a default body that calls back through `self` is T028"):
    val nested = "cap Sz:\n    fn sz() -> u64 =\n        fn go() -> u64 = self.sz()\n        go()\n"
    assertEquals(throughSelf(nested).map(_.code), List(DiagCode.T028))
    val lambda =
      "cap Sz:\n    fn sz() -> u64 with Overflow =\n        let g = (i: u64) -> self.sz() + i\n        g(1)\n"
    assertEquals(throughSelf(lambda).map(_.code), List(DiagCode.T028))

  test("a satisfaction that overrides the member does not break a cycle of the capability"):
    val src = "cap Sz:\n    fn sz() -> u64 = self.sz()\n\ndata B:\n    B(v: u64)\n\n" +
      "B satisfies Sz:\n    fn sz() -> u64 = 0\n"
    assertEquals(throughSelf(src).map(_.message), List("`Sz.sz` calls itself through `self`"))

  test("a call on another value bounded by the capability is not through `self`: it reaches every body, T027"):
    accepted("cap Sz:\n    fn sz() -> u64\n    fn plus(x: T is Sz) -> u64 with Overflow = x.sz() + self.sz()\n")

    /** Accepted before: `x.plus(x)` runs `plus` again with `x` as `self` and as `x`, the same value, without end. */
    List("x: T is Sz", "x: is Sz").foreach(x =>
      assertEquals(
        rejected(s"cap Sz:\n    fn sz() -> u64 = 1\n    fn plus($x) -> u64 = x.plus(x)\n").map(_.message),
        List("`Sz.plus` calls itself"),
        x
      )
    )

  test("a satisfies body calling its own member on a `Self` value is T027 (data, generic data, scalars)"):
    val q = "cap Q:\n    fn q(o: Self) -> u64\n\n"
    val plain = q + "data V:\n    V(n: u64)\n\nV satisfies Q:\n    fn q(o: Self) -> u64 = self.q(o)\n"
    assertEquals(rejected(plain).map(_.message), List("`V.q` calls itself"))
    val data = q + "data W of A:\n    W(a: A)\n\nW satisfies Q:\n    fn q(o: Self) -> u64 = o.q(self)\n"
    assertEquals(rejected(data).map(_.message), List("`W.q` calls itself"))
    val scalar = q + "i64 satisfies Q:\n    fn q(o: Self) -> u64 = self.q(o)\n"
    assertEquals(rejected(scalar).map(_.message), List("`i64.q` calls itself"))

  test("a call of a type's own member through a derived member of a type around it is the cycle a direct call is"):
    val t = "data T:\n    T(n: u64)\n\n"
    val w = "data W:\n    W(t: T)\n\n"
    val ord =
      "T satisfies Ord:\n    fn compare(other: T) -> is Ordering = if W.W(self) < W.W(other): Order.Less else: Order.Greater\n"
    assertEquals(rejected(w + t + ord).map(_.message), List("`T.compare` calls itself"))
    val generic = "data W of A:\n    W(a: A)\n\n" + t
    assertEquals(rejected(generic + ord).map(_.message), List("`T.compare` calls itself"))
    assertEquals(rejected(w + t + ord.replace(" < ", " <= ")).map(_.message), List("`T.compare` calls itself"))
    val eq = "T satisfies Eq:\n    fn eq(other: T) -> bool = W.W(self) == W.W(other)\n"
    assertEquals(rejected(w + t + eq).map(_.message), List("`T.eq` calls itself"))
    val show = "T satisfies Show:\n    fn show -> String = W.W(self).show()\n"
    assertEquals(rejected(w + t + show).map(_.message), List("`T.show` calls itself"))
    val mine = "cap Mine extends Ord:\n    fn tag -> u64\n\n"
    val block = ord.replace("Ord:", "Mine:\n    fn tag = 0")
    assertEquals(rejected(mine + w + t + block).map(_.message), List("`T.compare` calls itself"))
    val default = "cap Mine extends Ord:\n    fn tag -> u64\n" +
      "    fn compare(other: Self) -> is Ordering = if W.W(self) < W.W(other): Order.Less else: Order.Greater\n\n"
    assertEquals(
      throughSelf(generic + default + "T satisfies Mine:\n    fn tag = 0\n").map(_.message),
      List("`Mine.compare` calls itself through `self`")
    )
    accepted(generic + "T satisfies Show:\n    fn show -> String = W.W(self.n).show()\n")

  test(
    "the walk through derived members: tuples, nested and recursive wrappers, `!=` and `>`; a written body stops it"
  ):
    val t = "data T:\n    T(n: u64)\n\n"
    val generic = "data W of A:\n    W(a: A)\n\n" + t
    val list = t + "data L:\n    Nil\n    Cons(h: T, t: L)\n\n"
    val eq = "T satisfies Eq:\n    fn eq(other: T) -> bool = "
    List(
      t -> "(self, 1) == (other, 1)",
      generic -> "W.W(W.W(self)) == W.W(W.W(other))",
      generic -> "!(W.W(self) != W.W(other))",
      list -> "L.Cons(self, L.Nil) == L.Cons(other, L.Nil)"
    ).foreach((decls, body) => assertEquals(rejected(decls + eq + body).map(_.message), List("`T.eq` calls itself")))
    val gt =
      "T satisfies Ord:\n    fn compare(other: T) -> is Ordering = if W.W(self) > W.W(other): Order.Less else: Order.Greater\n"
    assertEquals(rejected(generic + gt).map(_.message), List("`T.compare` calls itself"))
    val w = "data W:\n    W(t: T)\n\n" + t
    List(
      w + "W satisfies Eq:\n    fn eq(other: W) -> bool = true\n\n" + eq + "W.W(self) == W.W(other)",
      w + "W satisfies Ord:\n    fn compare(other: W) -> is Ordering = Order.Equal\n\n" +
        "T satisfies StrictPartialOrd:\n    fn lt(other: T) -> bool = W.W(self) < W.W(other)"
    ).foreach(src => assert(!compileCode(src + "\n").diagnostics.exists(_.code == DiagCode.T027), src))

  test("a derived call on a constructor or a tuple of strict sub-values descends; a mix is the cycle"):
    val list = "data W of A:\n    W(a: A)\n\ndata L:\n    Nil\n    Cons(h: u8, t: L)\n\n" +
      "L satisfies Show:\n    rec fn show -> String = match self:\n        L.Nil => \"n\"\n        L.Cons(h, t) => "
    List("W.W(t).show()", "(t, t).show()", "W.W(W.W(t)).show()", "(W.W(t), h).show()").foreach(b =>
      accepted(list + b + "\n")
    )
    List("(t, self).show()", "W.W(L.Cons(h, t)).show()", "L.Cons(h, t).show()", "W.W(self).show()").foreach(b =>
      assertEquals(rejected(list + b + "\n").map(_.message), List("`L.show` calls itself"), b)
    )
    val ord = "data W of A:\n    W(a: A)\n\ndata L:\n    Nil\n    Cons(h: u8, t: L)\n\n" +
      "L satisfies Ord:\n    rec fn compare(other: L) -> is Ordering = match self:\n        L.Nil => Order.Less\n" +
      "        L.Cons(h, t) => match other:\n            L.Nil => Order.Greater\n            L.Cons(h2, t2) => if "
    def typeErrors(cond: String) =
      compileCode(ord + cond + ": Order.Less else: Order.Greater\n").diagnostics.filter(_.isError).map(_.code)
        .filter(_.toString.startsWith("T"))
    List("W.W(t) < W.W(t2)", "W.W(other) < W.W(t2)", "W.W(t2) > W.W(self)").foreach(c =>
      assertEquals(typeErrors(c), Nil, c)
    )
    List("(t, t2) < (t2, t)", "W.W(self) > W.W(t2)").foreach(c => assertEquals(typeErrors(c), List(DiagCode.T027), c))

  test("a derived call on a struct literal, which the typer leaves untyped, is read as on a constructor"):
    val list = "data W of A:\n    W(a: A)\n\ndata L:\n    Nil\n    Cons(h: u8, t: L)\n\n" +
      "L satisfies Show:\n    rec fn show -> String = match self:\n        L.Nil => \"n\"\n        L.Cons(h, t) => "
    List("W { a: t }.show()", "W { a: W { a: t } }.show()", "(W { a: t }, h).show()", "W.W(W { a: t }).show()")
      .foreach(b => accepted(list + b + "\n"))
    List(
      "W { a: self }.show()",
      "L { h: h, t: t }.show()",
      "(W { a: self }, h).show()",
      "W.W(W { a: self }).show()",
      "W { a: self.show() }.a",
      "\n            let w = W { a: self }\n            (t, w).show()"
    ).foreach(b => assertEquals(rejected(list + b + "\n").map(_.message), List("`L.show` calls itself"), b))
    val mutual = "data M:\n    M(l: L)\n\nM satisfies Show:\n    fn show -> String = self.l.show()\n\n" + list
    assertEquals(
      rejected(mutual + "M { l: self }.show()\n").map(_.message),
      List("`M.show` and `L.show` call each other")
    )
    val ord = "data W of A:\n    W(a: A)\n\ndata L:\n    Nil\n    Cons(h: u8, t: L)\n\n" +
      "L satisfies Ord:\n    rec fn compare(other: L) -> is Ordering = match self:\n        L.Nil => Order.Less\n" +
      "        L.Cons(h, t) => match other:\n            L.Nil => Order.Greater\n            L.Cons(h2, t2) => if "
    val t027 = (cond: String) =>
      compileCode(ord + cond + ": Order.Less else: Order.Greater\n").diagnostics.count(_.code == DiagCode.T027)
    assertEquals(List("W { a: t } < W { a: t2 }", "W { a: t } <= W { a: t2 }").map(t027), List(0, 0))
    assertEquals(List("W { a: self } > W { a: t2 }", "W { a: self } >= W { a: t2 }").map(t027), List(1, 1))
    val eq = "data W of A:\n    W(a: A)\n\ndata L:\n    Nil\n    Cons(h: u8, t: L)\n\n" +
      "L satisfies Eq:\n    fn eq(other: L) -> bool = match self:\n        L.Nil => true\n        L.Cons(h, t) => "
    val eqT027 = (b: String) => compileCode(eq + b + "\n").diagnostics.filter(_.code == DiagCode.T027).map(_.message)
    assertEquals(eqT027("W { a: t } == W { a: t }"), Nil)
    assertEquals(eqT027("W { a: self } == W { a: t }"), List("`L.eq` calls itself"))

  test("Rule 7.4.h: a type parameter only the result names is the type the call's context expects"):
    val lift = "fn lift(n: i64) -> T is Numeric with Arithmetic = T.fromI64(n)\n\n"
    val own = numeric.replace(
      "Self.fn fromI64(n: i64) -> Self = M.M(0)",
      "Self.fn fromI64(n: i64) -> Self with Overflow + Rounding = lift(n)"
    )
    assertEquals(rejected(lift + own).map(_.message), List("`lift` and `M.fromI64` call each other"))
    val through = lift + "fn via(n: i64) -> U is Numeric with Arithmetic = lift(n)\n\n" +
      own.replace("= lift(n)", "= via(n)")
    assertEquals(rejected(through).size, 1, "through a generic caller that passes its own result's parameter")
    val generic = numeric
      .replace("data M:\n    M(n: u8)", "data M of (A is Numeric):\n    M(a: A)")
      .replace(
        "Self.fn fromI64(n: i64) -> Self = M.M(0)",
        "Self.fn fromI64(n: i64) -> Self with Overflow + Rounding = M.M(lift(n))"
      )
      .replace(
        "Maybe of M",
        "Maybe of Self"
      ).replace("(other: M)", "(other: Self)").replace("-> M = self", "-> Self = self")
    accepted(lift + generic + "fn main() -> () with Arithmetic =\n    let _m = 7 is M of u8\n    ()\n")

  test("Rule 7.4.h: a static member called by its capability's name runs the body of the data type the call builds"):
    def boxed(tabulate: String) =
      "data Boxed:\n    Boxed(cells: Array of u64)\n\nBoxed satisfies Updating of (u64, u64):\n" +
        "    fn size = self.cells.size()\n    fn get(i: u64) = self.cells.get(i)\n" +
        "    fn set(i: u64, v: u64) = Boxed.Boxed(self.cells.set(i, v))\n    assume prop validIndex\n" +
        s"    Self.fn tabulate(n: u64, f: u64 -> u64) = $tabulate\n"
    accepted(boxed("Boxed.Boxed(Updating.tabulate(n, f))"))
    val own = compileCode(boxed("Updating.tabulate(n, f)") + "\nfn main() -> () = ()\n").diagnostics
    assert(own.exists(d => d.code == DiagCode.T027 && d.message.contains("`Boxed.tabulate` calls itself")), own)

  test("Rule 7.4.i: an unproved derived unfold requires Diverge, while counter and structural shapes do not"):
    val forever = "fn forever() -> List of u64 = List.unfold(0, (i, build) -> List.Cons(i, build(i)))\n"
    val err = compileCode(forever).diagnostics.filter(_.isError)
    assertEquals(err.map(_.code), List(DiagCode.E080), err)
    assert(err.head.message.contains("Diverge"), err)
    accepted("fn forever() -> List of u64 with Diverge = List.unfold(0, (i, build) -> List.Cons(i, build(i)))\n")

    val wrap =
      "fn badWrap(n: u64) -> List of u64 = List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(i, build(i.wrappingAdd(2))))\n"
    assertEquals(compileCode(wrap).diagnostics.filter(_.isError).map(_.code), List(DiagCode.E080))
    val noGuard =
      "fn unguarded() -> List of u64 with Overflow = List.unfold(0, (i, build) -> List.Cons(i, build(i + 1)))\n"
    assertEquals(compileCode(noGuard).diagnostics.filter(_.isError).map(_.code), List(DiagCode.E080))
    val wrongDir =
      "fn wrongDir(n: u64) -> List of u64 with Overflow = List.unfold(n, (i, build) -> if i == 0: List.Nil else: List.Cons(i, build(i + 1)))\n"
    assertEquals(compileCode(wrongDir).diagnostics.filter(_.isError).map(_.code), List(DiagCode.E080))
    val tree = "data Tree:\n    Leaf\n    Node(l: Tree, r: Tree)\n\n"
    val oneBadSeed =
      tree +
        "fn halfBad(n: u64) -> Tree = Tree.unfold(n, (k, build) -> if k == 0: Tree.Leaf else: Tree.Node(build(k - 1), build(k)))\n"
    assertEquals(compileCode(oneBadSeed).diagnostics.filter(_.isError).map(_.code), List(DiagCode.E080))
    accepted(
      tree +
        "fn goodTree(n: u64) -> Tree = Tree.unfold(n, (k, build) -> if k == 0: Tree.Leaf else: Tree.Node(build(k - 1), build(k - 1)))\n"
    )
    accepted(
      "data Pair:\n    P(k: u64, v: u64)\n\n" +
        "fn fromPair(n: u64) -> List of u64 =\n" +
        "    List.unfold(Pair.P(n, 0), (p, build) -> match p:\n" +
        "        Pair.P(k, v) => if k == 0: List.Nil else: List.Cons(v, build(Pair.P(k - 1, v)))\n" +
        "    )\n"
    )
    accepted(
      "fn fromTuple(n: u64) -> List of u64 =\n" +
        "    List.unfold((n, 0), (p, build) ->\n" +
        "        let (k, v) = p\n" +
        "        if k == 0: List.Nil else: List.Cons(v, build((k - 1, v)))\n" +
        "    )\n"
    )
    accepted(
      "fn copyList(xs: List of u64) -> List of u64 =\n" +
        "    List.unfold(xs, (s, build) -> match s:\n" +
        "        List.Nil => List.Nil\n" +
        "        List.Cons(h, t) => List.Cons(h, build(t))\n" +
        "    )\n"
    )
    val nonStrict =
      "fn loopList(xs: List of u64) -> List of u64 =\n" +
        "    List.unfold(xs, (s, build) -> match s:\n" +
        "        List.Nil => List.Nil\n" +
        "        List.Cons(h, _) => List.Cons(h, build(s))\n" +
        "    )\n"
    assertEquals(compileCode(nonStrict).diagnostics.filter(_.isError).map(_.code), List(DiagCode.E080))

  test(
    "Rules 7.4.i & 7.4.i.1: termination proof and unfoldN remove only traversal Diverge, preserving callback effects"
  ):
    val spin = "rec fn spin(n: u64) -> u64 with Diverge = spin(n)\n\n"
    val log = "effect Log:\n    fn write(n: u64) -> ()\n\n"
    val provedWithDiv = spin +
      "fn f(n: u64) -> List of u64 =\n" +
      "    List.unfold(0, (i, build) -> if i >= n: List.Nil else: List.Cons(spin(i), build(i + 1)))\n"
    assertEquals(compileCode(provedWithDiv).diagnostics.filter(_.isError).map(_.code), List(DiagCode.E080))
    accepted(provedWithDiv.replace("-> List of u64 =", "-> List of u64 with Diverge ="))
    accepted(
      "fn nats(n: u64) -> List of u64 with Overflow = List.unfoldN(n, 0, List.Nil, (i, build) -> List.Cons(i, build(i + 1)))\n"
    )
    accepted("fn consts(n: u64) -> List of u64 = List.unfoldN(n, 0, List.Nil, (i, build) -> List.Cons(i, build(i)))\n")
    val boundedDiv = spin +
      "fn g(n: u64) -> List of u64 = List.unfoldN(n, 0, List.Nil, (i, build) -> List.Cons(spin(i), build(i)))\n"
    val boundedDivErr = compileCode(boundedDiv).diagnostics.filter(_.isError)
    assertEquals(boundedDivErr.map(_.code), List(DiagCode.E080), boundedDivErr)
    assert(boundedDivErr.head.message.contains("Diverge"), boundedDivErr)
    accepted(boundedDiv.replace("-> List of u64 =", "-> List of u64 with Diverge ="))
    val boundedLog = log +
      "fn h(n: u64) -> List of u64 = List.unfoldN(n, 0, List.Nil, (i, build) ->\n    Log.write(i)\n    List.Cons(i, build(i))\n)\n"
    val boundedLogErr = compileCode(boundedLog).diagnostics.filter(_.isError)
    assertEquals(boundedLogErr.map(_.code), List(DiagCode.E080), boundedLogErr)
    assert(boundedLogErr.head.message.contains("Log"), boundedLogErr)
    accepted(boundedLog.replace("-> List of u64 =", "-> List of u64 with Log ="))

  test("Rule 7.4.i: shadowing aliases and conditions preserve defining lexical environments"):
    val shadow =
      "fn bad(n: u64) -> List of u64 with Overflow =\n" +
        "    List.unfold(n, (k, build) ->\n" +
        "        let base = k\n" +
        "        let k = n\n" +
        "        let next = k - 1\n" +
        "        let k = base\n" +
        "        if k == 0: List.Nil else: List.Cons(k, build(next))\n" +
        "    )\n"
    val err = compileCode(shadow).diagnostics.filter(_.isError)
    assertEquals(err.map(_.code), List(DiagCode.E080), err)
    assert(err.head.message.contains("Diverge"), err)
    accepted(shadow.replace("with Overflow =", "with Overflow + Diverge ="))

    val shadowCond =
      "fn badCond(n: i64) -> List of i64 with Overflow =\n" +
        "    List.unfold(n, (k, build) ->\n" +
        "        let orig = k\n" +
        "        let k = n\n" +
        "        if k <= 0:\n" +
        "            List.Nil\n" +
        "        else:\n" +
        "            let k = orig\n" +
        "            List.Cons(k, build(k - 1))\n" +
        "    )\n"
    val condErr = compileCode(shadowCond).diagnostics.filter(_.isError)
    assertEquals(condErr.map(_.code), List(DiagCode.E080), condErr)
    assert(condErr.head.message.contains("Diverge"), condErr)

  test("Rule 7.4.i: single-variant recursive, mutually recursive, and polymorphic-recursive seeds terminate analysis"):
    val direct =
      "data Loop:\n    More(n: u64, next: Loop)\n\n" +
        "fn bad(x: Loop) -> List of u64 with Diverge = List.unfold(x, (i, build) -> List.Cons(0, build(i)))\n"
    accepted(direct)
    val directNoDiv = direct.replace("with Diverge ", "")
    assertEquals(compileCode(directNoDiv).diagnostics.filter(_.isError).map(_.code), List(DiagCode.E080))

    val mutual =
      "data A:\n    A(b: B)\n\ndata B:\n    B(a: A)\n\n" +
        "fn badM(x: A) -> List of u64 with Diverge = List.unfold(x, (i, build) -> List.Cons(0, build(i)))\n"
    accepted(mutual)

    val polyRec =
      "data Nest of T:\n    Nest(v: T, more: Nest of Tuple of (T, T))\n\n" +
        "fn badP(x: Nest of u64) -> List of u64 with Diverge = List.unfold(x, (i, build) -> List.Cons(0, build(i)))\n"
    accepted(polyRec)

  test("Rule 7.4.h: growing polymorphic recursion does not make unrelated bound bodies call each other"):
    val cap = "cap C:\n    fn c -> u64\n\n"
    val p = "data P of (A is C):\n    P(a: A)\n\nP satisfies C:\n    fn c = self.a.c()\n\n"
    val r = "data R of (A is C):\n    R(a: A)\n\nR satisfies C:\n    fn c = self.a.c()\n\n"
    val w = "data W:\n    W(n: u64)\n\nW satisfies C:\n    fn c = self.n\n\n"
    val grow = "rec fn growing(x: T is C, n: u64) -> u64 with Diverge =\n" +
      "    if n == 0: x.c()\n    else: growing(P.P(x), n - 1)\n"
    accepted(cap + p + r + w + grow + "fn main() -> u64 with Diverge = growing(R.R(W.W(1)), 3)\n")
    val real = cap + p + "data W:\n    W(n: u64)\n\nW satisfies C:\n    fn c = P.P(self).c()\n"
    assertEquals(rejected(real).map(_.message), List("`P.c` and `W.c` call each other"))

object TotalitySuite:

  /** The T027 diagnostics of `source`, which has no other error. */
  def rejected(source: String): List[Diagnostic] =
    val ds = compileCode(source).diagnostics.filter(_.isError)
    assert(ds.nonEmpty && ds.forall(_.code == DiagCode.T027), ds)
    ds

  def accepted(source: String): Unit =
    val u = compileCode(source)
    assert(!u.hasErrors, u.diagnostics)
