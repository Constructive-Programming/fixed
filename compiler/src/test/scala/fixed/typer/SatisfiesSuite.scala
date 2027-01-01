package fixed.typer

import fixed.diagnostics.DiagCode

/** A satisfaction's coverage (P6 D17): the members it must define, those derivation, defaults and the compiler define,
  * and those it must not.
  */
class SatisfiesSuite extends munit.FunSuite, TyperTestSupport:

  test("P6 D17: a satisfaction must define every member without a default (T010 names them)"):
    val cap = "cap Shape:\n    fn area -> u64\n    fn sides -> u64\n    fn big -> bool = self.area > 9\n"
    val data = "data Sq:\n    Sq(w: u64)\n    Dot\n"
    val none = typedUnit(cap + data + "Sq satisfies Shape\n")
    assertEquals(codes(none), List(DiagCode.T010))
    assertEquals(none.diags.head.message, "Sq does not satisfy Shape: missing area, sides")
    val one = typedUnit(cap + data + "Sq satisfies Shape:\n    fn area = 4\n")
    assertEquals(one.diags.map(_.message), List("Sq does not satisfy Shape: missing sides"))
    assertEquals(typedUnit(cap + data + "Sq satisfies Shape:\n    fn area = 4\n    fn sides = 4\n").diags, Nil)

  test("P6 D17: members inherited through extends are required too, unless another satisfaction covers them"):
    val caps =
      "cap Base:\n    fn base -> u64\ncap Top extends Base:\n    fn top -> u64\ndata D:\n    D(n: u64)\n    E\n"
    assertEquals(
      typedUnit(caps + "D satisfies Top:\n    fn top = 1\n").diags.map(_.message),
      List("D does not satisfy Top: missing base")
    )
    assertEquals(typedUnit(caps + "D satisfies Top:\n    fn top = 1\n    fn base = 2\n").diags, Nil)
    assertEquals(
      typedUnit(caps + "D satisfies Base:\n    fn base = 2\nD satisfies Top:\n    fn top = 1\n").diags,
      Nil
    )

  test("P6 D17: derivation defines members: fold, accessors, Functor.map, field-wise Show"):
    val folds =
      "cap Sum2:\n    Self.fn a -> Self\n    Self.fn b -> Self\n    fn fold(onA: () -> R, onB: () -> R) -> R\n" +
        "data AB:\n    A\n    B\nAB satisfies Sum2:\n    A as a\n    B as b\n"
    assertEquals(typedUnit(folds).diags, Nil)
    val acc = "cap Named:\n    fn name -> String\ndata P(name: String, n: u64)\nP satisfies Named\n"
    assertEquals(typedUnit(acc).diags, Nil)
    assertEquals(typedUnit("data Box of A:\n    Box(v: A)\nBox satisfies Functor\n").diags, Nil)
    assertEquals(typedUnit("data Pt:\n    Pt(x: u64)\nPt satisfies Show\n").diags, Nil)
    assertEquals(
      typedUnit("data Holder:\n    Holder(f: u64 -> u64)\nHolder satisfies Show\n").diags.map(_.message),
      List("Holder does not satisfy Show: missing show")
    )

  test("P6 D17: a covering satisfaction must name the capability; reaching it is not enough"):
    val caps =
      "cap Base:\n    fn base -> u64\ncap T1 extends Base:\n    fn t1 -> u64\ncap T2 extends Base:\n    fn t2 -> u64\n" +
        "data D:\n    D(n: u64)\n    E\n"
    val diags = typedUnit(caps + "D satisfies T1:\n    fn t1 = 1\nD satisfies T2:\n    fn t2 = 1\n").diags
    assertEquals(
      diags.map(_.message),
      List("D does not satisfy T1: missing base", "D does not satisfy T2: missing base")
    )
    val bt = "cap Base:\n    fn base -> u64\ncap Top extends Base:\n    fn top -> u64\ndata D:\n    D(n: u64)\n    E\n"
    assertEquals(
      typedUnit(bt + "D satisfies Base\nD satisfies Top:\n    fn top = 1\n").diags.map(_.message),
      List("D does not satisfy Base: missing base")
    )

  test("P6 D17: defaults and statics: a default needs no definition, an inherited constructor needs a body"):
    val d = "data D:\n    D(n: u64)\n    E\n"
    val dflt = "cap Base:\n    fn base -> u64 = 3\ncap Top extends Base:\n    fn top -> u64\n"
    assertEquals(typedUnit(dflt + d + "D satisfies Top:\n    fn top = 1\n").diags, Nil)
    val st = "cap Base:\n    Self.fn mk -> Self\ncap Top extends Base:\n    fn top -> u64\n" + d
    assertEquals(
      typedUnit(st + "D satisfies Top:\n    fn top = 1\n").diags.map(_.message),
      List("D does not satisfy Top: missing mk")
    )
    assertEquals(typedUnit(st + "D satisfies Top:\n    fn top = 1\n    Self.fn mk -> Self = D.E\n").diags, Nil)
    val own = "cap Z:\n    Self.fn zero -> Self\n    Self.fn one -> Self = Z.zero\n    fn m -> u64\n" + d
    assertEquals(typedUnit(own + "D satisfies Z:\n    E as zero\n    fn m = 1\n").diags, Nil)
    assertEquals(typedUnit(own + "D satisfies Z\n").diags.map(_.message), List("D does not satisfy Z: missing zero, m"))
    assertEquals(typedUnit(own + "D satisfies Z:\n    Self.fn zero -> Self = D.E\n    fn m = 1\n").diags, Nil)
    val viaSelf = own.replace("Self.fn one -> Self = Z.zero", "Self.fn one -> Self = Self.zero()")
    assertEquals(typedUnit(viaSelf + "D satisfies Z:\n    Self.fn zero -> Self = D.E\n    fn m = 1\n").diags, Nil)
    val inBody = viaSelf +
      "D satisfies Z:\n    Self.fn zero -> Self = D.E\n    Self.fn one -> Self = Self.zero()\n    fn m = 1\n"
    assertEquals(typedUnit(inBody).diags, Nil, "`Self` in a `satisfies` body is the data type")
    val nil = own.replace("Z.zero", "Self.nil()") + "D satisfies Z:\n    E as zero\n    fn m = 1\n"
    assertEquals(typedUnit(nil).diags.map(_.message), List("not found: Self.nil"))
    val prim =
      "cap P:\n    Self.fn zero -> Self\n    Self.fn one -> Self\nu8 satisfies P:\n    Self.fn zero -> Self = 0\n" +
        "    Self.fn one -> Self = Self.zero()\n"
    assertEquals(typedUnit(prim).diags, Nil, "`Self` in a primitive's block is the primitive")
    val nope = typedUnit(prim.replace("= Self.zero()", "= Self.nope()")).diags.map(d => (d.code, d.message))
    assertEquals(nope, List((DiagCode.T001, "not found: member nope of u8")))
    val text =
      typedUnit(prim.replace("u8 satisfies", "String satisfies").replace("= 0", "= \"\"").replace("zero", "start"))
    assertEquals(text.diags, Nil, "`String` is the prelude's data type, its `Self` too")

  test("stdlib §4.15: the compiler provides Decimal's members on the prelude's BigDecimal only"):
    assertEquals(typedUnit("fn f(d: BigDecimal) -> bool = d.isInteger() && d < d\n").diags, Nil)
    val missing = (src: String) => typedUnit(src).diags.map(_.message).filter(_.contains("does not satisfy Decimal"))
    assertEquals(missing("data D:\n    A\nD satisfies Decimal\n").size, 1)
    assertEquals(missing("data BigDecimal:\n    A\nBigDecimal satisfies Decimal\n").size, 1)
    val number = (arg: String) => typedUnit(s"fn n() -> Json = Json.Number($arg)\n").diags.map(_.code)
    assertEquals(number("BigDecimal.fromI64(1)"), Nil)
    assert(number("1.5").nonEmpty, "an f64 is not a Json number (stdlib §3.2)")

  test("P6 D17: what derivation does not define"):
    val ab = "data AB:\n    A\n    B\n"
    assertEquals(
      typedUnit(ab + "AB satisfies Folding\n").diags.map(_.message),
      List("AB does not satisfy Folding: missing fold, foldRight")
    )
    assertEquals(
      typedUnit(ab + "cap K:\n    fn fold(x: u64) -> bool\nAB satisfies K\n").diags.map(_.message),
      List("AB does not satisfy K: missing fold")
    )
    val named = "cap Named:\n    fn name -> String\n"
    List(
      named + "data P(name: u64)\nP satisfies Named\n",
      named + "data P:\n    P(name: String)\n    Q(name: String)\nP satisfies Named\n"
    ).foreach(code =>
      assertEquals(typedUnit(code).diags.map(_.message), List("P does not satisfy Named: missing name"))
    )
    assertEquals(
      typedUnit("data F of A:\n    F(f: A -> u64)\nF satisfies Functor\n").diags.map(_.message),
      List("F does not satisfy Functor: missing map")
    )
    val h = "data H:\n    H(f: u64 -> u64)\n"
    assertEquals(typedUnit(h + "H satisfies Eq\n").diags.map(_.message), List("H does not satisfy Eq: missing eq"))
    assertEquals(
      typedUnit(h + "H satisfies Clone\n").diags.map(_.message),
      List("H does not satisfy Clone: missing clone")
    )
    assertEquals(
      typedUnit(h + "H satisfies Ord\n").diags.map(_.message),
      List("H does not satisfy Ord: missing compare, eq")
    )
    assertEquals(
      typedUnit(h +
        "H satisfies Eq:\n    fn eq(other: H) = true\nH satisfies PartialOrd:\n    fn le(other: H) = true\n")
        .diags.map(_.message),
      List("H does not satisfy PartialOrd: missing lt"),
      "lt comes from compare only in a satisfaction of Ord; le, where not written, from lt"
    )
    assertEquals(typedUnit(h + "H satisfies Show:\n    fn show = \"h\"\n").diags, Nil)
    assertEquals(
      typedUnit("data Pt:\n    Pt(x: u64)\nPt satisfies Eq\nPt satisfies Ord\nPt satisfies Clone\n").diags,
      Nil
    )

  test("Rule 7.4: a type reached by several paths is derived once: two fields of one type, 26 deep, type at once"):
    val levels = (1 to 26).map(i => s"data A$i:\n    A$i(a: A${i - 1}, b: A${i - 1})\n").mkString
    val uses =
      "fn f(a: A26) -> bool = a == a\nfn g(a: A26, b: A26) -> bool = a < b\nfn h(a: A26) -> String = a.show()\n"
    val start = System.nanoTime()
    assertEquals(typedUnit("data A0:\n    A0(n: u8)\n" + levels + uses).diags.filter(_.isError), Nil)
    val seconds = (System.nanoTime() - start) / 1e9
    assert(seconds < 10, s"$seconds s: each path walked again is 2^26 walks, 38 s before")
    def lacking(a0: String) = typedUnit(a0 + levels + uses).diags.filter(_.isError).map(_.code)
    val three = List(DiagCode.T010, DiagCode.T010, DiagCode.T010)
    assertEquals(lacking("data A0:\n    A0(f: u8 -> u8)\n"), three, "the answer is unchanged where a field lacks it")
    assertEquals(lacking("data A0:\n    Yes(n: u8)\n    No(f: u8 -> u8)\n"), three, "a variant after one that holds")
    val open = "data Box of T:\n    Box(v: T)\n\ndata Tag of T:\n    Tag\n\n" +
      "data W:\n    A(x: Box of N, a: N is Show)\n    B(y: Box of M, z: Tag of (M is Eq))\n\nfn h(w: W) -> String = w.show()\n"
    assertEquals(
      typedUnit(open).diags.filter(_.isError).map(_.code),
      List(DiagCode.T010),
      "a variable is not remembered"
    )

  test("Clone is derived on request: only a data type that declares `satisfies Clone` has it"):
    val p = "data P:\n    P(a: u64)\n"
    val bare = typedUnit(p + "fn f(x: P) -> P = x.clone()\n").diags
    assertEquals(bare.map(_.code), List(DiagCode.T010))
    assertEquals(bare.head.suggestion, Some("declare it: `P satisfies Clone`"))
    assertEquals(typedUnit(p + "P satisfies Clone\nfn f(x: P) -> P = x.clone()\n").diags, Nil)
    val need = "fn need(x: is Clone) -> () = ()\n"
    assertEquals(codes(typedUnit(p + need + "fn f(x: P) -> () = need(x)\n")), List(DiagCode.T010))
    assertEquals(typedUnit(p + need + "P satisfies Clone\nfn f(x: P) -> () = need(x)\n").diags, Nil)
    val box = typedUnit("data Box of A:\n    Box(v: A)\nfn f(x: Box of u64) -> Box of u64 = x.clone()\n").diags
    assertEquals(
      box.map(d => (d.message, d.suggestion)),
      List(("Box of u64 does not satisfy Clone", Some("declare it: `Box satisfies Clone`")))
    )
    val inP = Some("P inside it does not; declare `P satisfies Clone`")
    List(
      p + "fn f(x: List of List of P) -> List of List of P = x.clone()\n" -> inP,
      p + "fn f(x: (P, u64)) -> (P, u64) = x.clone()\n" -> inP,
      p + "data Box of A:\n    Box(v: A)\nBox satisfies Clone\nfn f(x: Box of P) -> Box of P = x.clone()\n" -> inP,
      "fn f(g: u64 -> u64 with E) -> (u64 -> u64 with E) = g.clone()\n" -> None
    ).foreach((c, h) => assertEquals(typedUnit(c).diags.map(d => (d.code, d.suggestion)), List((DiagCode.T010, h)), c))
    assertEquals(
      typedUnit(p + "data Q:\n    Q(p: P)\nQ satisfies Clone\n").diags.map(_.message),
      List("Q does not satisfy Clone: missing clone")
    )
    assertEquals(typedUnit(p + "P satisfies Clone\ndata Q:\n    Q(p: P)\nQ satisfies Clone\n").diags, Nil)
    assertEquals(
      typedUnit(p +
        "fn f(x: P) -> String = x.show()\nfn need(x: is Eq) -> () = ()\nfn g(x: P) -> () = need(x)\n").diags,
      Nil
    )
    List(
      "fn f(xs: List of u64) -> List of u64 = xs.clone()\n",
      "fn f(x: u64) -> u64 = x.clone()\n",
      "fn f(x: (u64, String)) -> (u64, String) = x.clone()\n"
    ).foreach(code => assertEquals(typedUnit(code).diags, Nil, code))

  test("P6 D17: compiler-provided capabilities of primitive types need no definitions; others do"):
    assertEquals(
      typedUnit("cap Tw:\n    fn twice -> u64\nu64 satisfies Tw\n").diags.map(_.message),
      List("u64 does not satisfy Tw: missing twice")
    )
    assertEquals(
      typedUnit("cap Tw:\n    fn twice -> u64 with Overflow\nu64 satisfies Tw:\n    fn twice = self * 2\n").diags,
      Nil
    )
    assertEquals(typedUnit("cap Sh extends Show:\n    fn sh -> u64 = 1\nu64 satisfies Sh\n").diags, Nil)
    assertEquals(
      typedUnit("u64 satisfies Concat\n").diags.map(_.message),
      List("u64 does not satisfy Concat: missing concat")
    )
    assertEquals(
      typedUnit("char satisfies Boolean:\n    Self as yes\n    Self as no\n").diags.map(_.message),
      List("char does not satisfy Boolean: missing fold")
    )
    assertEquals(
      typedUnit("cap Tw:\n    fn twice -> u64\nString satisfies Tw\n").diags.map(_.message),
      List("String does not satisfy Tw: missing twice")
    )

  test("Rule 7.4.c: no derived Functor where map cannot rebuild a field; the diagnostic names the field"):
    val w = "data W of A:\n    W(p: Tuple of (A, u64))\n"
    val why = Some("a derived map cannot rebuild field W.p: Tuple of (A, u64)")
    def one(code: String): (DiagCode, Int, Option[String]) =
      val d = typedUnit(code).diags
      assertEquals(d.size, 1, d)
      (d.head.code, d.head.span.start, d.head.suggestion)
    val call = w + "fn f(x: W of u64) -> W of u64 = x.map((v) -> v)\n"
    assertEquals(one(call), (DiagCode.T001, call.indexOf("x.map"), why))
    val decl = w + "W satisfies Functor\n"
    assertEquals(one(decl), (DiagCode.T010, decl.indexOf("W satisfies"), why))
    val pass = w + "fn g(xs: is Functor of u64) -> u64 = 0\nfn h(x: W of u64) -> u64 = g(x)\n"
    assertEquals(one(pass), (DiagCode.T010, pass.indexOf("g(x)") + 2, why))
    val m = "data M of (A, B):\n    Nil\n    X(a: A, r: M of (B, A))\nM satisfies Functor\n"
    assertEquals(
      one(m)._3,
      Some("a derived map cannot rebuild field X.r: M of (B, A)")
    )
    val bounded = "data Box of (K, A is Numeric):\n    Box(key: K, value: A)\nBox satisfies Functor\n"
    val boundedWhy = "map is not derived: the last type parameter of Box is bounded (A is Numeric), " +
      "and map must accept any result type"
    assertEquals(one(bounded)._3, Some(boundedWhy))
    val nested =
      "data Box of (A is Numeric):\n    Box(value: A)\ndata W of A:\n    W(b: Box of A)\nW satisfies Functor\n"

    /** `Box of A` is also rejected as written: `W` does not bound `A`. */
    val ds = typedUnit(nested).diags
    assertEquals(
      ds.map(d => (d.code, d.suggestion)),
      List(
        (DiagCode.T010, Some("a derived map cannot rebuild field W.b: Box of A")),
        (DiagCode.T010, None)
      )
    )
    assertEquals(ds.last.message, "Box of A: A does not satisfy Numeric, the bound of Box's parameter A")

  test("Rule 6.3.4: no type satisfies a refinement, nor what is no capability"):
    val lib =
      "data One:\n    One\n\ncap Above(n: u64):\n    fn mk(i: u64) -> u64\n\ncap Other:\n    fn other -> u64\n\n" +
        "fn above(n: u64) -> cap of u64 =\n    prop big: n <= Self\n\n"
    def refused(clause: String, body: String): List[(DiagCode, String)] =
      val code = s"$lib$clause$body\nfn main() -> () = ()\n"
      val found = fixed.compileCode(code).diagnostics.filter(_.isError).toList
      found.map(d => d.code -> code.substring(d.span.start).takeWhile(!Set(':', '\n')(_)))
    val untyped = ":\n    fn mk(i: u64) -> u64 = \"text\".nothing(zzz)\n"
    for
      name <- List("Above(5)", "Above(5, \"x\", 7)", "above(5)", "Show(5)", "u64")
      body <- List(untyped, "\n")
    do assertEquals(refused(s"One satisfies $name", body), List(DiagCode.T010 -> name), name)
    assertEquals(refused("u64 satisfies above(5)", untyped), List(DiagCode.T010 -> "above(5)"))
    assertEquals(refused("One satisfies One", "\n"), List(DiagCode.T010 -> "One"))
    assertEquals(refused("One satisfies Above", ":\n    fn mk(i: u64) -> u64 = i\n"), List(DiagCode.T010 -> "Above"))
    val valued = "cap Fix of (n: u64, A):\n    fn get -> A\n\nOne satisfies Fix of (3, u8):\n    fn get = 1\n"
    assertEquals(refused(valued, ""), Nil, "a value in the `of` clause is no argument of a refinement")
    val member = "cap Mk:\n    fn mk(i: u64) -> u64 is above(5)\n\nOne satisfies Mk:\n    fn mk(i: u64) -> u64 = "
    assertEquals(refused(member, "if i < 5: 5 else: i\n"), Nil, "the way that the hint names")
    assertEquals(refused(member, "0\n").map(_._1), List(DiagCode.E107))

  test("Rule 6.3.4: no type satisfies an alias of capabilities, which is a bound; its hint names what to write"):
    val lib = "data One:\n    One\n\ncap Ca:\n    fn a -> u64\n\ncap Cb of A:\n    fn b -> A\n\n"
    def found(code: String) =
      fixed.compileCode(s"$lib$code\nfn main() -> () = ()\n").diagnostics.map(d =>
        (d.code, d.message, d.suggestion)
      ).toList
    def refused(name: String, of: String, hint: String) =
      (DiagCode.T010, s"One cannot satisfy `$name`: it is an alias of $of, which is a bound", Some(hint))
    val wrong = ":\n    fn a = \"text\".nothing(zzz)\n    fn b = 2\n"
    val each = "write `One satisfies Ca` and `One satisfies Cb of u64`"
    assertEquals(
      found(s"type Both = Ca + Cb of u64\n\nOne satisfies Both$wrong"),
      List(refused("Both", "Ca + Cb of u64", s"$each, or declare `cap Both extends Ca + Cb of u64`"))
    )
    assertEquals(
      found("type Solo = Cb of u64\n\nOne satisfies Solo:\n    fn b = 2\n"),
      List(refused("Solo", "Cb of u64", "write `One satisfies Cb of u64`"))
    )
    assertEquals(found("type Same = Ca\n\nOne satisfies Same:\n    fn a = 1\n"), Nil, "an alias of a name is that name")
    val whole = "cap Both extends Ca + Cb of u64\n\nOne satisfies Both:\n    fn a = 1\n    fn b = 2\n"
    assertEquals(found(whole), Nil, "the way that the hint names")
    assertEquals(found(whole.replace("= 2", "= true")).map(_._1), List(DiagCode.T002))

  test("Rule 5.8: a value of an alias of capabilities gives a bound the arguments that the alias writes"):
    def first(alias: String, result: String) =
      codes(typedUnit(
        s"type Names = $alias\nfn names() -> is Names = Updating.tabulate(3, (_) -> \"a\")\n" +
          "fn first(a: C is Updating of (A, u64)) -> A with OutOfBounds = a.at(0)\n" +
          s"fn f() -> $result with OutOfBounds = first(names())\n"
      ))
    List("Updating of (String, u64)", "RandomAccess of (String, u64) + Updating of (String, u64)").foreach { alias =>
      assertEquals(first(alias, "String"), Nil)
      assertEquals(first(alias, "u64"), List(DiagCode.T010))
    }

  test("Rule 5.4: a type parameter gives a bound the arguments of its own, through `extends` too"):
    val first = "fn first(a: C is DenseIndexed of (A, u64)) -> A with OutOfBounds = a.at(0)\n"
    def of(result: String) =
      codes(typedUnit(first + s"fn f(d: D is RandomAccess of (String, u64)) -> $result with OutOfBounds = first(d)\n"))
    assertEquals(of("String"), Nil)
    assertEquals(of("u64"), List(DiagCode.T010))
    val returned = "fn f(d: D is Updating of (String, u64)) -> is Updating of (u64, u64) = d\n"
    assertEquals(codes(typedUnit(returned)), List(DiagCode.T010))
    val member = "cap Coll of E:\n    fn add(xs: is RandomAccess of (E, u64)) -> Self with OutOfBounds\n" +
      "data Bag of B:\n    Bag(x: B)\n" +
      "Bag satisfies Coll:\n    fn add(xs: is RandomAccess of (B, u64)) = Bag.Bag(first(xs))\n"
    assertEquals(codes(typedUnit(first + member)), Nil, "a member's bound is read at the satisfying type")
