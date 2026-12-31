package fixed.typer

import fixed.compileCode
import fixed.core.{SymbolId, Type}
import fixed.diagnostics.DiagCode

class SatisfactionSuite extends munit.FunSuite, TyperTestSupport:

  private val decls =
    """|data Shape:
       |    Circle(r: u64)
       |    Dot
       |data Box of A:
       |    Box(value: A)
       |data Sink of A:
       |    Sink(consume: A -> ())
       |data Paired of A:
       |    Paired(p: Tuple of (A, u64))
       |data Forest of A:
       |    Forest(value: A, kids: List of Forest of A)
       |data Ma of A:
       |    Ma(b: Mb of A)
       |data Mb of A:
       |    Nb
       |    Mb(a: Ma of A, x: A)
       |data Holder:
       |    Holder(f: u64 -> u64)
       |cap Container extends Folding
       |cap Ring extends Numeric
       |fn uses(n: N is Ring, c: C is Container) -> u64 = 0
       |cap Tagged extends Concat
       |bool satisfies Tagged
       |""".stripMargin

  private val state: TyperState =
    val (_, table) = indexed(decls)
    TyperState(table)

  private def sym(name: String): SymbolId = state.symbols.scope(name)
  private def tref(name: String, args: Type*): Type = Type.TypeRef(sym(name), args.toList)
  private def param(fn: String, name: String): Type =
    Type.TypeRef(state.symbols.typeParamsOf(sym(fn)).find(state.symbols(_).name == name).get, Nil)
  private def holds(t: Type, cap: String, args: Type*): Boolean =
    Satisfaction.holds(state, t, sym(cap), args.toList).isDefined

  private val u64 = Type.PrimType("u64")

  test("Map and Indexed share one satisfaction and preserve key and value order"):
    def program(declared: String, required: String) =
      s"""|data Store:
          |    Store(v: u64)
          |Store satisfies $declared of (String, u64):
          |    fn get(key: String) = Optional.some(self.v)
          |fn read(m: is $required of (String, u64)) -> is Optional of u64 = m.get("x")
          |fn check() -> is Optional of u64 = read(Store.Store(7))
          |""".stripMargin
    val code = program("Map", "Indexed")
    assertEquals(typedUnit(code).diags, Nil)
    assertEquals(typedUnit(program("Indexed", "Map")).diags, Nil)
    assert(codes(typedUnit(code.replace("key: String", "key: u64"))).nonEmpty)
    assert(codes(typedUnit(code.replace(
      "Indexed of (String, u64)",
      "Indexed of (u64, String)"
    ))).contains(DiagCode.T010))

  test("declared satisfactions, through the capability's extends closure"):
    assert(holds(tref("List", u64), "Folding"))
    assert(holds(tref("String"), "Concat"))
    assert(holds(tref("String"), "Eq"))
    assert(!holds(tref("String"), "Folding"))
    assert(holds(Type.PrimType("bool"), "Concat"), "bool satisfies Tagged, which extends Concat")

  test("capability arguments must match the satisfying type's element"):
    assert(holds(tref("List", u64), "Folding", u64))
    assert(!holds(tref("List", u64), "Folding", tref("String")))

  test("primitives: numeric closure, declared Show, Clone"):
    assert(holds(u64, "Numeric"))
    assert(holds(u64, "Ord"))
    assert(holds(u64, "Show"))
    assert(holds(u64, "Clone"))
    assert(!holds(Type.PrimType("bool"), "Numeric"))

  test(
    "Numeric holds arithmetic only: an integer type is Ord besides, a float Numeric, Float and StrictPartialOrd only"
  ):
    val floats = List("f32", "f64").map(Type.PrimType(_))
    val ints = List("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64").map(Type.PrimType(_))
    List("Eq", "StrictPartialOrd", "PartialOrd", "Ord").foreach { c =>
      ints.foreach(t => assert(holds(t, c), (t, c)))
      floats.foreach(t => assert(holds(t, c) == (c == "StrictPartialOrd"), (t, c)))
    }
    floats.foreach(t => assert(holds(t, "Numeric") && holds(t, "Float"), t))
    ints.foreach(t => assert(!holds(t, "Float"), t))
    val code = "fn lt(a: N is Numeric, b: N) -> bool = a < b\nfn eq(a: f64, b: f64) -> bool = a == b\n" +
      "fn le(a: f32, b: f32) -> bool = a <= b\ndata W:\n    W(x: f64)\nfn same(a: W, b: W) -> bool = a == b\n"
    assertEquals(
      typedUnit(code).diags.map(d => (d.code, d.message)),
      List(
        (DiagCode.T022, "`<` on a value of type N needs the bound `StrictPartialOrd`"),
        (DiagCode.T010, "`==` on f64: f64 does not satisfy Eq"),
        (DiagCode.T010, "`<=` on f32: f32 does not satisfy PartialOrd"),
        (DiagCode.T010, "W does not satisfy Eq")
      )
    )
    assertEquals(
      typedUnit("f64 satisfies Ord\n").diags.map(d => (d.code, d.message)),
      List((DiagCode.T010, "f64 does not satisfy Ord: missing compare, eq")),
      "a float's order is no built-in: a program's `f64 satisfies Ord` must write it"
    )

  test("auto-derivation: Folding, field-wise Show, Functor over a covariant rightmost parameter"):
    assert(holds(tref("Shape"), "Folding"))
    assert(holds(tref("Shape"), "Show"))
    assert(holds(tref("Box", u64), "Functor"))
    assert(!holds(tref("Sink", u64), "Functor"))
    assert(!holds(tref("Paired", u64), "Functor"))
    assert(holds(tref("Forest", u64), "Functor"))
    assert(holds(tref("Ma", u64), "Functor"))
    assert(!holds(tref("Holder"), "Show"))
    assert(!holds(tref("Shape"), "Optional"))

  test("type variables satisfy what their bound reaches; Numeric through extends"):
    assert(holds(param("uses", "N"), "Numeric"))
    assert(holds(param("uses", "C"), "Folding"))
    assert(!holds(param("uses", "C"), "Numeric"))
    assert(Members.isNumeric(state, param("uses", "N")))

  test("a bound's capability arguments must unify with the ones a declared satisfaction writes"):
    /** `t` is written in, or reaches, every satisfaction but `C`'s; each call needs `u64` there.
      * `D` writes no arguments for `Bytes`: its own argument, `t`, is `Bytes`'s.
      */
    def program(t: String) =
      s"""|data B:
          |    B(n: u64)
          |B satisfies Sized of (u8, $t):
          |    fn size = 0
          |cap Bytes of (T is Numeric) extends Sized of (u8, T):
          |    fn raw -> u64
          |u32 satisfies Bytes of $t:
          |    fn raw = 0
          |    fn size = 0
          |data C:
          |    C(n: u64)
          |C satisfies Bytes:
          |    fn raw = 0
          |    fn size = 0
          |data D of (T is Numeric):
          |    D(n: T)
          |D satisfies Bytes:
          |    fn raw = 0
          |    fn size = 0
          |cap Q extends R + Sized of (u8, $t):
          |    fn q -> u64
          |cap R extends Q:
          |    fn r -> u64
          |i16 satisfies Q:
          |    fn q = 0
          |    fn r = 0
          |    fn size = 0
          |data Store of V:
          |    Store(v: V)
          |Store satisfies Map of (String, V):
          |    fn get(key: String) = Optional.some(self.v)
          |cap Coll extends Sized of (Part, u64):
          |    fn raw -> u64
          |data Bag of A:
          |    Bag(a: A)
          |Bag satisfies Coll:
          |    fn raw = 0
          |    fn size = 0
          |fn need(_b: is Sized of (u8, u64)) -> u64 = 0
          |fn look(_m: is Map of (String, u64)) -> u64 = 0
          |fn whole(_b: is Sized of (u64, u64)) -> u64 = 0
          |fn sz(b: is Sized of (u8, S is Numeric)) -> S = b.size()
          |fn f(x: u32, y: $t, z: i16) -> u64 =
          |    need(B.B(1)) + need(x) + need(z) + look(Store.Store(y)) + whole(Bag.Bag(y)) + need(D.D(y)) +
          |        need(C.C(1))
          |fn g() -> u64 = sz(B.B(1))
          |""".stripMargin
    val bad = program("u16")
    val calls = List(
      "need(B.B(1))",
      "need(x)",
      "need(z)",
      "look(Store.Store(y))",
      "whole(Bag.Bag(y))",
      "need(D.D(y))",
      "sz(B.B(1))"
    )
    assertEquals(
      typedUnit(bad).diags.map(d => (d.code, d.span.start)),
      calls.map(c => (DiagCode.T010, bad.indexOf(c) + c.indexOf('(') + 1)),
      bad
    )
    assertEquals(typedUnit(program("u64")).diags, Nil)

  test("Ord's compare and PartialOrd's lt: found by name on a deriving data value, need their capability"):
    val ok =
      "data P:\n    P(a: u64)\nfn f(x: P, y: P) -> bool = x.compare(y).fold(() -> true, () -> false, () -> false)\n" +
        "fn g(x: P, y: P) -> bool = x.lt(y)\n"
    assertEquals(typedUnit(ok).diags, Nil)
    val bad =
      "data H:\n    H(f: u64 -> u64)\nfn f(x: H) -> bool = x.compare(x).fold(() -> true, () -> false, () -> false)\n" +
        "fn g(x: T) -> bool = x.compare(x).fold(() -> true, () -> false, () -> false)\n" +
        "fn h(x: H) -> bool = x.lt(x)\n"
    assertEquals(
      typedUnit(bad).diags.map(d => (d.code, d.span.start)),
      List(
        (DiagCode.T010, bad.indexOf("x.compare")),
        (DiagCode.T022, bad.lastIndexOf("x.compare")),
        (DiagCode.T010, bad.indexOf("x.lt"))
      )
    )

  test("Rule 7.4.c: map is found with no Functor declaration, beside another capability's map"):
    val box = "data Box of A:\n    Box(v: A)\nfn f(b: Box of u64) -> Box of bool = b.map((v) -> v == 1)\n"
    val mappy = "cap Mappy:\n    fn map(n: u64) -> u64\nBox satisfies Mappy:\n    fn map(n: u64) -> u64 = n\n"
    assertEquals(typedUnit(box).diags, Nil)
    assertEquals(typedUnit(box + mappy).diags, Nil)

  test("Rule 6.1: Part in a default body of a capability without `of` is one rigid type, not any type"):
    val ok = "cap Firsts extends Sequencing:\n    fn firstOr(d: Part) -> Part = self.head().fold((x) -> x, () -> d)\n"
    assertEquals(typedUnit(ok).diags, Nil)
    val bad = "cap Bad extends Folding:\n    fn first0 -> Part = 0\n"
    assertEquals(typedUnit(bad).diags.map(_.code), List(DiagCode.T002), "Part is no integer")

  test("Rule 5.3: Part in a capability with `of` is its first used parameter, at the satisfaction's argument"):
    val coll = "cap Coll of (T, A):\n    fn get -> A\n    fn same(d: Part) -> Part = d\n" +
      "data Two of (P, Q):\n    Two(p: P, q: Q)\n"
    def codes(src: String) = typedUnit(coll + src).diags.filter(_.isError).map(d => (d.code, d.message))
    val block = "Two satisfies Coll of (bool, u8):\n    fn get = "
    assertEquals(codes(block + "1\nfn f(t: Two of (String, bool)) -> u8 = t.same(t.get())\n"), Nil)
    assertEquals(
      codes(block + "\"x\"\n"),
      List((DiagCode.T002, "expected u8, got String")),
      "the argument, not any type"
    )
    val written = block + "1\n    fn same(d: u8) -> u8 = d\n"
    assertEquals(codes(written), Nil, "a block writes Part as the argument")
    assertEquals(codes(written.replace("(d: u8)", "(d: bool)")).map(_._1), List(DiagCode.T002))
    assertEquals(codes(block + "1\nfn f(t: Two of (bool, bool)) -> bool = t.same(1)\n").map(_._1), List(DiagCode.T002))
    val bound = "fn f(c: T is Coll of (bool, u16)) -> u16 = c.same(c.get())\n"
    assertEquals(typedUnit(coll + bound).diags.filter(_.isError), Nil, "through a bound")
    val default = coll.replace("= d", "= \"s\"")
    assertEquals(
      typedUnit(default).diags.filter(_.isError).map(d => (d.code, d.message)),
      List((DiagCode.T002, "expected A, got String")),
      "rigid A in the default"
    )
    val sub = "cap Sub of (B) extends Coll of (u8, B):\n    fn b -> B\nTwo satisfies Sub of u32:\n    fn b = 1\n"
    assertEquals(codes(sub + "    fn get = 2\n"), Nil)
    assertEquals(
      codes(sub + "    fn get = \"x\"\n"),
      List((DiagCode.T002, "expected u32, got String")),
      "through extends"
    )
    val named = "cap Coll of A:\n    fn get -> A\ncap Sub of B extends Coll of Part:\n    fn b -> B\n" +
      "data One:\n    One(n: u8)\nOne satisfies Sub of u8:\n    fn b = self.n\n    fn get = self.n\n" +
      "fn f(s: T is Sub of u8) -> u8 = s.get()\n"
    assertEquals(typedUnit(named).diags.filter(_.isError), Nil, "Part in an extends clause is Sub's")
    val phantom = "cap Mk of (Tag, A is Coll of Tag):\n    fn get -> A\n    fn same(d: Part) -> Part = d\n"
    assertEquals(typedUnit(phantom.replace("Coll of Tag", "Eq")).diags.filter(_.isError), Nil)
    val value =
      "cap Fix of (n: u64, A):\n    fn get -> A\ndata B:\n    B(x: u8)\nB satisfies Fix of (3, u8):\n    fn get = self.x\n" +
        "fn f(b: T is Fix of (3, u8)) -> u8 = b.get()\nfn g() -> u8 = f(B.B(1))\n"
    assertEquals(typedUnit(value).diags.filter(_.isError), Nil, "a value parameter takes no type argument")

  test("Rule 5.3: `Part` in a capability with two type parameters none named, or only value parameters, is T034"):
    val door = "cap Door of (State, Mode):\n    fn name -> String\n    fn f(p: Part) -> Part =\n" +
      "        let k = (x: Part) -> x\n        k(p)\n"
    val ds = compileCode(door).diagnostics.filter(_.isError)
    val at = Iterator.iterate(door.indexOf("Part"))(i => door.indexOf("Part", i + 1)).takeWhile(_ >= 0).toList
    assertEquals(ds.map(d => (d.code, d.span.start)), at.map((DiagCode.T034, _)), "each use, the result's too")
    assertEquals(ds.flatMap(_.suggestion).distinct, List("write one of `State`, `Mode` in place of `Part`"))
    assertEquals(
      ds.head.message,
      "`Part` in `Door`, whose signatures name none of its type parameters `State`, `Mode` (Rule 5.3)"
    )
    val value = compileCode("cap Lim of (n: u64):\n    fn at(p: Part) -> u64\n").diagnostics.filter(_.isError)
    assertEquals(
      value.map(d => (d.code, d.message, d.suggestion)),
      List(
        (
          DiagCode.T034,
          "`Part` in `Lim`, whose `of` clause has no type parameter (Rule 5.3)",
          Some("give `Lim`'s `of` clause a type parameter")
        )
      )
    )
    val noPart = door.replace("Part", "u8")
    assertEquals(compileCode(noPart).diagnostics.filter(_.isError), Nil)

  test("Rule 5.3: `Part` alone in a capability with one type parameter is that parameter"):
    val coll = "cap Coll of A:\n    fn same(d: Part) -> Part = d\ndata Two of (X, Y):\n    Two(a: X, b: Y)\n" +
      "Two satisfies Coll of u8\nfn f(t: Two of (String, bool)) -> u8 = t.same(5)\n"
    assertEquals(typedUnit(coll).diags.filter(_.isError), Nil)
    val wrong = typedUnit(coll.replace("-> u8 = t.same(5)", "-> String = t.same(5)")).diags.filter(_.isError)
    assertEquals(wrong.map(d => (d.code, d.message)), List((DiagCode.T002, "expected String, got u8")))
    val mix = "cap Mix of (T, n: u64):\n    fn at(p: Part) -> T\n"
    assertEquals(typedUnit(mix).diags.filter(_.isError), Nil, "a value parameter is not counted")

  test("Rule 5.3: a type without arguments does not satisfy a capability that takes `Part` from them (T010)"):
    val pick = "cap Pick:\n    fn pick -> Part\n"
    val ds = typedUnit(pick + "u8 satisfies Pick:\n    fn pick = self\n").diags.filter(_.isError)
    assertEquals(ds.map(_.code), List(DiagCode.T010))
    assert(ds.head.message.contains("Pick uses `Part`"), ds)
    val data = pick + "data T:\n    T(n: u8)\ncap Sub extends Pick\nT satisfies Sub:\n    fn pick = 1\n"
    assertEquals(typedUnit(data).diags.filter(_.isError).map(_.code), List(DiagCode.T010), "through extends")
    val box = pick + "data B of A:\n    B(a: A)\nB satisfies Pick:\n    fn pick = self.a\n"
    assertEquals(typedUnit(box).diags.filter(_.isError), Nil)
    val written = pick + "cap Bytes extends Pick of u8:\n    fn raw -> u8\ndata Buf:\n    Buf(n: u8)\n" +
      "Buf satisfies Bytes:\n    fn raw = 0\n    fn pick = self.n\n"
    assertEquals(typedUnit(written).diags.filter(_.isError), Nil, "an extends clause writes the element type")
    val open = pick +
      "cap K of A extends Pick:\n    fn k -> A\ndata T:\n    T(n: u8)\nT satisfies K of u8:\n    fn k = 1\n    fn pick = 1\n"
    val bare = typedUnit(open).diags.filter(_.isError)
    assertEquals(bare.map(d => (d.code, d.suggestion)), List((DiagCode.T010, Some("write `extends Pick of A` in `K`"))))
    assertEquals(typedUnit(open.replace("extends Pick:", "extends Pick of A:")).diags.filter(_.isError), Nil)
    assertEquals(ds.flatMap(_.suggestion), List("give `Pick` an `of` clause that names the element type"))
    val partless =
      open.replace("cap K of A extends Pick:\n    fn k -> A", "cap K of (Q, R) extends Pick:\n    fn k -> u8")
        .replace("K of u8", "K of (u8, u8)")
    assertEquals(
      typedUnit(partless).diags.filter(_.isError).flatMap(_.suggestion),
      List("give `Pick` an `of` clause that names the element type"),
      "K has no `Part` to pass on"
    )

  test("a call of a member a data type's clause gives at its own parameter is typed at the receiver's argument"):
    val holds =
      "cap Holds of (E):\n    fn held -> E\ndata Box of A:\n    Box(a: A)\nBox satisfies Holds of A:\n    fn held = self.a\n"
    assertEquals(typedUnit(holds + "fn f(b: Box of u8) -> u8 = b.held()\n").diags.filter(_.isError), Nil)
    val wrong = typedUnit(holds + "fn f(b: Box of u8) -> String = b.held()\n").diags.filter(_.isError)
    assertEquals(wrong.map(d => (d.code, d.message)), List((DiagCode.T002, "expected String, got u8")))
    val first = holds.replace("data Box of A:\n    Box(a: A)", "data Box of (A, B):\n    Box(a: A, b: B)")
    val pair = typedUnit(first + "fn f(b: Box of (u8, String)) -> String = b.held()\n").diags.filter(_.isError)
    assertEquals(
      pair.map(d => (d.code, d.message)),
      List((DiagCode.T002, "expected String, got u8")),
      "A, not the last"
    )

  test("Rule 6.1.1: the types a satisfies body writes are resolved and must fit the requirement's"):
    val d =
      "data D:\n    D(n: u64)\ncap Greet:\n    fn greet(t: T, n: u64) -> u64\ncap Shout:\n    fn shout(t: T is Show) -> u64\n" +
        "data P of (A is Ord, B):\n    P(a: A, b: B)\ncap Fold2:\n    fn fold2(init: R, f: (R, Part) -> R) -> R\n"
    val wrong = List(
      "D satisfies Eq:\n    fn eq(o: Strng) = true\n" -> ("Strng", DiagCode.T002, "expected D, got Strng"),
      "D satisfies Eq:\n    fn eq(o: u64) = true\n" -> ("u64) =", DiagCode.T002, "expected D, got u64"),
      "D satisfies Eq:\n    fn eq(o: i128) = true\n" ->
        ("i128", DiagCode.T032, "i128 is reserved; the widest integer type is i64"),
      "D satisfies Eq:\n    fn eq(o: D) -> u64 = true\n" -> ("u64 =", DiagCode.T002, "expected bool, got u64"),
      "D satisfies Eq:\n    fn eq(o: D) -> X = true\n" -> ("X =", DiagCode.T002, "expected bool, got X"),
      "P satisfies Ord:\n    fn compare(other: P of (B, A)) = Order.Equal\n" ->
        ("P of (B, A)", DiagCode.T002, "expected P of (A, B), got P of (B, A)"),
      "D satisfies Greet:\n    fn greet(t: T, n: String) = 1\n" ->
        ("String) =", DiagCode.T002, "expected u64, got String"),
      "D satisfies Greet:\n    fn greet(t: X, n: X) = 1\n" -> ("X) =", DiagCode.T002, "expected u64, got T"),
      "P satisfies Ord:\n    fn compare(other: P of A) = Order.Equal\n" ->
        ("P of A", DiagCode.T006, "P takes 2 argument(s), given 1"),
      "P satisfies Fold2:\n    fn fold2(init: S is Show, f: (S, B) -> S) = init\n" ->
        ("S is Show", DiagCode.T010, "R does not satisfy Show")
    )

    /** One error each, but for two written types that are wrong twice: `P of A` also differs from the
      * requirement's `P of (A, B)` (`T002`), and `P of (B, A)` gives `B` where `P` needs `Ord` (`T010`).
      */
    wrong.foreach { case (code, (at, c, message)) =>
      val ds = typedUnit(d + code).diags.filter(_.isError).map(x => (x.code, x.span.start, x.message))
      assertEquals(ds.filter(_._1 == c), List((c, (d + code).indexOf(at), message)), code)
      val second = Map("P of A" -> List(DiagCode.T002), "P of (B, A)" -> List(DiagCode.T010)).getOrElse(at, Nil)
      assertEquals(ds.map(_._1).diff(List(c)), second, code)
    }

    /** `Self`, the data type at its parameters (`B` is `P`'s `Part`), `Part`, the requirement's type
      * variables under any name, with a bound they already have, and an anonymous bound that holds.
      */
    val right = "P satisfies Ord:\n    fn compare(other: P of (A, B)) = other.a.compare(self.a)\n" +
      "D satisfies Eq:\n    fn eq(o: Self) -> bool = o.n == self.n\nD satisfies Greet:\n    fn greet(t: X, n: u64) = n\n" +
      "P satisfies Fold2:\n    fn fold2(init: S, f: (S, B) -> S) -> S = init\n" +
      "data L of A:\n    Nil\n    Cons(h: A, t: L of A)\nL satisfies Fold2:\n    fn fold2(init: R, f: (R, Part) -> R) = init\n" +
      "L satisfies Show:\n    fn show() -> is Show = \"l\"\nD satisfies Shout:\n    fn shout(t: X is Show) = 1\n"
    assertEquals(typedUnit(d + right).diags.filter(_.isError), Nil)

  test("a type that declares its Eq derives no order: <, compare, a field and a bound are T010 with the hint"):
    val mod = "data Mod:\n    Mod(n: u8)\nMod satisfies Eq:\n    fn eq(other: Mod) = self.n % 2 == other.n % 2\n" +
      "data W:\n    W(m: Mod)\ndata Box of A:\n    Box(a: A)\ndata L:\n    Nil\n    Cons(h: Mod, t: L)\n" +
      "data F:\n    F(g: Mod -> u8)\nfn srt(a: N is Ord) -> N = a\nfn psrt(a: N is PartialOrd) -> N = a\n"
    val strict = List(
      "fn lt(a: Mod, b: Mod) -> bool = a < b",
      "fn bl(a: Box of Mod, b: Box of Mod) -> bool = a < b",
      "fn ll(a: L, b: L) -> bool = a < b"
    )
    val partial = List(
      "fn ge(a: Mod, b: Mod) -> bool = a >= b",
      "fn wl(a: W, b: W) -> bool = a <= b",
      "fn pbound(m: Mod) -> Mod = psrt(m)"
    )
    val total = List("fn cmp(a: Mod, b: Mod) = a.compare(b)", "fn bound(m: Mod) -> Mod = srt(m)")
    def errors(code: String) = typedUnit(mod + code + "\n").diags.filter(_.isError).map(d => (d.code, d.suggestion))
    val hint = "Mod declares its `Eq`, so it derives no order: write "
    def written(caps: String*) = Some(hint + caps.map(c => s"`Mod satisfies $c`").mkString(" or "))
    strict.foreach(use =>
      assertEquals(errors(use), List((DiagCode.T010, written("StrictPartialOrd", "PartialOrd", "Ord"))), use)
    )
    partial.foreach(use => assertEquals(errors(use), List((DiagCode.T010, written("PartialOrd", "Ord"))), use))
    total.foreach(use => assertEquals(errors(use), List((DiagCode.T010, Some(hint + "`Mod satisfies Ord`"))), use))
    assertEquals(errors("fn fl(a: F, b: F) -> bool = a < b"), List((DiagCode.T010, None)), "a function has no order")
    val lt = "Mod satisfies PartialOrd:\n    fn lt(other: Mod) = false\n    fn le(other: Mod) = true\n"
    assertEquals(
      errors(lt + (strict ++ partial).mkString("\n")).size,
      3,
      "a written PartialOrd serves Mod, not W, Box or L"
    )
    assertEquals(errors(lt + List(strict(0), partial(0), partial(2)).mkString("\n")), Nil)
    val noOrd = List.fill(2)(Some(hint + "`Mod satisfies Ord`"))
    assertEquals(errors(lt + total.mkString("\n")).map(_._2), noOrd, "a PartialOrd alone is no Ord")
    val ord = "Mod satisfies Ord:\n    fn compare(other: Mod) = Order.Equal\n"
    assertEquals(errors(ord + (partial ++ total).mkString("\n")), Nil, "a written Ord serves the type and its fields")
