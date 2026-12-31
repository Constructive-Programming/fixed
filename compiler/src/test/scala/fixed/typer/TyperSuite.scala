package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, Type, render}
import fixed.diagnostics.{DiagCode, Reporter}
import fixed.parsing.Parser
import fixed.source.SourceFile

class TyperSuite extends munit.FunSuite, TyperTestSupport:

  /** Index `decls`, then type `expr` against them; returns the finished state, the expression tree and its type. */
  private def typed(expr: String, decls: String = ""): (TyperState, Tree, String) =
    val (_, table) = indexed(decls)
    val src = SourceFile.fromString("<expr>", expr)
    val rep = new Reporter(src)
    val tree = Parser.parseExpr(src, rep)
    assert(rep.errorCount == 0, rep.formatAll)
    given Context = Context(Map.empty, table.scope, SymbolId.Root)
    val (s, _) = Typer.typedExpr(TyperState(table), tree, Proto.Wildcard)
    val done = s.finish
    (done, tree, done.symbols.render(done.typeOf(tree).get))

  /** The capability constructors `s` resolves outside the prelude's bodies, as the data type and the variant. */
  private def own(s: TyperState): List[(String, String)] =
    s.constructors.diff(TyperPhase.prelude.constructors).map((_, d, v) => s.symbols(d).name -> v)

  test("M3: 1 + 2 * 3 is i64 at every node"):
    val (s, tree, t) = typed("1 + 2 * 3")
    assertEquals(t, "i64")
    tree match
      case Trees.BinOp(Trees.BinOperator.Add, l, r @ Trees.BinOp(Trees.BinOperator.Mul, a, b, _), _) =>
        List(l, r, a, b).foreach(n => assertEquals(s.typeOf(n), s.typeOf(tree), n))
      case other => fail(s"unexpected tree $other")

  test("literals default per kind; tuples and logic"):
    assertEquals(typed("1.5 * 2")._3, "f64")
    assertEquals(typed("(1, \"a\")")._3, "(i64, String)")
    assertEquals(typed("1 < 2 && !false")._3, "bool")

  test("identifiers resolve to their symbols; calls check arguments"):
    val decls = "fn half(n: u64) -> u64 = n\nfn greet(name: String) -> () = ()\n"
    assertEquals(typed("half(4) + 1", decls)._3, "u64")
    assertEquals(codes(typed("greet(4)", decls)._1), List(DiagCode.T002))
    assertEquals(codes(typed("half(1, 2)", decls)._1), List(DiagCode.T006))
    assertEquals(codes(typed("nope + 1", decls)._1), List(DiagCode.T001))

  test("generic functions instantiate per call; Numeric bounds are checked"):
    val decls = "fn twice(n: N is Numeric) -> N = n\n"
    assertEquals(typed("twice(3)", decls)._3, "i64")
    assertEquals(typed("twice(2.5)", decls)._3, "f64")
    val bad = "twice(\"x\")"
    assertEquals(
      typed(bad, decls)._1.diags.map(d => (d.code, d.span.start)),
      List((DiagCode.T002, bad.indexOf("\"x\"")))
    )

  /** Type the body of the last `fn` in `code`, with its parameters in scope. */
  private def typedBody(code: String): (TyperState, String) =
    val unit = Parser.parse(SourceFile.fromString("<body>", code))
    assert(!unit.hasErrors, unit.diagnostics)
    val (table, _) = Namer.index(unit.tree)
    val (fn, body) = unit.tree match
      case Trees.CompilationUnit(items, _) =>
        val f = items.collect { case f: Trees.FnDecl => f }.last
        (f, f.body.getOrElse(fail("no body")))
      case other => fail(s"unexpected $other")
    val fnId = table.scope(fn.name)
    val params = table.denotations.filter(d => d.owner == fnId).map(d => d.name -> d.id)
    given Context = Context(params.toMap, table.scope, fnId)
    val (st, ty) = Typer.typedExpr(TyperState(table), body, Proto.Wildcard)
    val done = st.finish
    (done, done.symbols.render(done.unifier.zonk(ty)))

  test("let binds names for the rest of the block, including tuple patterns"):
    val (s, t) = typedBody("fn f(y: u64) -> u64 =\n    let x = 2\n    let (a, b) = (x, true)\n    a * y\n")
    assertEquals(s.diags, Nil)
    assertEquals(t, "u64")

  test("parentheses around one pattern group it; `()` is the unit pattern"):
    val code =
      "fn f(x: u64, u: ()) -> u64 =\n    let (y) = x\n    match u:\n        () => match y:\n            (n) => n\n"
    assertEquals(typedUnit(code).diags, Nil)

  test("Rule M3.6: a struct pattern names every field or ends with `..`, on a data type with one variant"):
    val data = "data S(r: u64, k: bool)\ndata Two:\n    A(x: u64)\n    B(x: u64)\n"
    val ok = data + "fn f(s: S) -> u64 =\n    let S { r, .. } = s\n    match s:\n        S { k: true, r: n } => n\n" +
      "        S { k, r } => r\n"
    assertEquals(typedUnit(ok).diags, Nil)
    val partial = data + "data O:\n    Sm(s: S)\n    Nn\nfn f(s: S, o: O) -> u64 =\n    let a = match s:\n" +
      "        S { k: true, .. } => 1\n    match o:\n        Sm(S { k: true, .. }) => a\n        Nn => 0\n"
    assertEquals(
      typedUnit(partial).diags.map(d => (d.code, d.span.start, d.message)),
      List(
        (DiagCode.E091, partial.indexOf("match s"), "non-exhaustive match: missing case S.S(_, false)"),
        (DiagCode.E091, partial.indexOf("match o"), "non-exhaustive match: missing case O.Sm(S.S(_, false))")
      )
    )
    val bad = data + "data V:\n    W(x: u64)\nfn f(s: S, t: Two, v: V) -> u64 =\n    let S { r } = s\n" +
      "    let S { q, .. } = s\n    let Two { x } = t\n    let V { x, .. } = v\n    x\n"
    def variant(t: String) = s"not found: $t.$t as the one variant of $t, which a struct pattern needs"
    assertEquals(
      typedUnit(bad).diags.map(d => (d.code, d.span.start, d.message)),
      List(
        (DiagCode.T006, bad.indexOf("S { r }"), "missing field(s) k; name them or end with `..`"),
        (DiagCode.T001, bad.indexOf("q,"), "not found: field q of S"),
        (DiagCode.T001, bad.indexOf("Two { x }"), variant("Two")),
        (DiagCode.T001, bad.indexOf("V { x"), variant("V"))
      )
    )

  test("TyperState.errors counts errors, not warnings"):
    val s = TyperState(indexed("fn f() -> u64 = 0\n")._2)
    val warned = s.unsupported(fixed.source.Span(0, 1), "x")
    assertEquals((warned.diags.size, warned.errors), (1, s.errors))
    assertEquals(warned.error(DiagCode.T002, fixed.source.Span(0, 1), "x").errors, s.errors + 1)

  test("let type mismatches surface at the use site"):
    val code = "fn f(y: u64) -> u64 =\n    let (a, b) = (1, \"s\")\n    b * y\n"
    assertEquals(
      typedBody(code)._1.diags.map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.T002, code.indexOf("b * y"), "expected a Numeric operand, got String"))
    )

  test("inside a generic body, literals adopt the Numeric type variable"):
    val (s, t) = typedBody("fn inc(n: N is Numeric) -> N = n + 1\n")
    assertEquals(s.diags, Nil)
    assertEquals(t, "N")

  test("arithmetic on a non-Numeric type and calling a non-function are errors"):
    val (s1, _) = typedBody("fn f(s: String) -> String = s + s\n")
    assertEquals(codes(s1), List(DiagCode.T002))
    val (s2, _) = typedBody("fn f(x: u64) -> u64 = x(1)\n")
    assertEquals(codes(s2), List(DiagCode.T007))

  test("M4: lambdas take parameter types from the expected function type"):
    val s =
      typedUnit(
        "fn apply(f: u64 -> u64, x: u64) -> u64 = f(x)\nfn g() -> u64 with Overflow = apply((n) -> n.add(2), 3)\n"
      )
    assertEquals(s.diags, Nil)
    assertEquals(
      codes(typedUnit("fn apply(f: u64 -> u64, x: u64) -> u64 = f(x)\nfn g() -> u64 = apply((n) -> \"s\", 3)\n")),
      List(DiagCode.T002)
    )

  test("derived fold: only Self as declared is pre-folded, not an element or a field at other arguments (Rule 7.4.a)"):
    val tree = "data Tree of A:\n    Leaf\n    Node(left: Tree of A, value: A, right: Tree of A)\n\n" +
      "data M of (A, B):\n    Nil\n    X(a: A, r: M of (B, A))\n\n"
    val elem =
      (body: String) =>
        typedUnit(tree + s"fn f(t: Tree of Tree of u64) -> u64 with Overflow = t.fold(() -> 0, (l, v, r) -> $body)\n")
    assertEquals(elem("l + r").diags, Nil)
    assertEquals(codes(elem("l + v + r")), List(DiagCode.T002))
    val other = (row: String, body: String) =>
      tree + s"fn g(m: M of (u64, u64)) -> u64$row = m.fold(() -> 0, (a, r) -> $body)\n"
    assertEquals(typedUnit(other("", "a")).diags, Nil)
    val sum = other(" with Overflow", "a + r")
    assertEquals(
      typedUnit(sum).diags.map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.T002, sum.lastIndexOf("r)"), "expected u64, got M of (u64, u64)"))
    )

  test("M4: if/else branches agree; the condition is bool"):
    assertEquals(typedUnit("fn f(x: u64) -> u64 =\n    if x > 1: x else: 0\n").diags, Nil)
    assertEquals(codes(typedUnit("fn f(x: u64) -> u64 =\n    if x: x else: 0\n")), List(DiagCode.T002))
    val disagree = "fn f(x: u64) -> u64 =\n    let y = if x > 1: x else: \"s\"\n    x\n"
    assertEquals(
      typedUnit(disagree).diags.map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.T002, disagree.indexOf("\"s\""), "expected u64, got String"))
    )

  test("M4: members through satisfies, fields of single-variant data, and effect operations"):
    val s = typedUnit(
      "use std.io.Console\nfn f(n: u64, p: Tuple of (u64, String)) -> () with Console =\n    Console.printLine(n.show().concat(p.second))\n"
    )
    assertEquals(s.diags, Nil)
    assertEquals(codes(typedUnit("fn f(n: u64) -> String = n.nope()\n")), List(DiagCode.T001))

  test("M4: a derived unfold's step builds each part with `build`; derived fold takes one function per variant"):
    val s = typedUnit(
      "fn depth(n: u64) -> u64 with Overflow =\n    Nat.unfold(n, (k, build) ->\n        if k == 0: Nat.Zero\n        else: Nat.Succ(build(k - 1))\n    ).fold(() -> 0, (d) -> d + 1)\n"
    )
    assertEquals(s.diags, Nil)
    val bad =
      typedUnit(
        "fn bad(n: u64) -> u64 with Overflow =\n    Nat.unfold(n, (k, build) -> Nat.Succ(build(\"x\"))).fold(() -> 0, (d) -> d + 1)\n"
      )
    assertEquals(codes(bad), List(DiagCode.T002))

  test("M5: match binds variant fields and checks top-level exhaustiveness"):
    val decls = "data Shape:\n    Circle(r: u64)\n    Square(side: u64)\n    Dot\n"
    assertEquals(
      typedUnit(
        decls +
          "fn area(s: Shape) -> u64 with Overflow =\n    match s:\n        Shape.Circle(r) => r * r\n        Shape.Square(x) => x * x\n        Shape.Dot => 0\n"
      ).diags,
      Nil
    )
    assertEquals(
      codes(typedUnit(
        decls +
          "fn area(s: Shape) -> u64 with Overflow =\n    match s:\n        Shape.Circle(r) => r * r\n        Shape.Dot => 0\n"
      )),
      List(DiagCode.E091)
    )
    assertEquals(
      typedUnit(decls +
        "fn area(s: Shape) -> u64 =\n    match s:\n        Shape.Circle(r) => r\n        _ => 0\n").diags,
      Nil
    )
    assertEquals(
      codes(typedUnit(decls +
        "fn area(s: Shape) -> u64 =\n    match s:\n        Shape.Circle(r) => \"no\"\n        _ => 0\n")),
      List(DiagCode.T002)
    )
    assertEquals(
      codes(typedUnit(decls +
        "fn area(s: Shape) -> u64 =\n    match s:\n        Shape.Circle(r, q) => r\n        _ => 0\n")),
      List(DiagCode.T006)
    )

  test("Rule M5.6.e: a guarded case covers nothing; a later case must cover its pattern"):
    val decls = "data A:\n    X(t: u8)\n    Y(t: u8)\n"
    def missing(body: String) = typedUnit(decls + body).diags.map(d => (d.code, d.message))
    assertEquals(
      missing("fn f(a: A) -> u8 = match a:\n    A.X(t) if t > 3 => 1\n"),
      List((DiagCode.E091, "non-exhaustive match: missing case A.X(_)"))
    )
    assertEquals(
      missing("fn f(a: A) -> u8 = match a:\n    A.X(t) | A.Y(t) if t > 3 => 1\n    A.Y(_) => 2\n"),
      List((DiagCode.E091, "non-exhaustive match: missing case A.X(_)"))
    )
    assertEquals(missing("fn f(a: A) -> u8 = match a:\n    A.X(t) if t > 3 => 1\n    A.X(_) | A.Y(_) => 2\n"), Nil)

  test("Rule M5.6.a: a guard that is not bool is T002 at its expression, as any other condition"):
    val src = "data A:\n    X(t: u8)\n\nfn f(a: A) -> u8 = match a:\n    A.X(t) if t => 1\n    _ => 0\n"
    val List(d) = typedUnit(src).diags: @unchecked
    assertEquals((d.code, d.span.start, d.message), (DiagCode.T002, src.indexOf("t =>"), "expected bool, got u8"))

  test("M5: matches on bool and numbers need full coverage or a catch-all"):
    assertEquals(typedUnit("fn f(b: bool) -> u64 =\n    match b:\n        true => 1\n        false => 0\n").diags, Nil)
    assertEquals(
      codes(typedUnit("fn f(n: u64) -> u64 =\n    match n:\n        0 => 1\n        1 => 0\n")),
      List(DiagCode.E091)
    )

  test("Rule M6.1: literals of bool and variants inside variant and tuple patterns are covered jointly"):
    val decls = "data B:\n    T\n    F\ndata O:\n    S(x: B)\n    N\ndata W(n: u64, b: bool)\n"
    def missing(body: String) = typedUnit(decls + body).diags.map(d => (d.code, d.message))
    assertEquals(missing("fn g(w: W) -> u64 = match w:\n    W(n, true) => n\n    W(n, false) => 0\n"), Nil)
    assertEquals(missing("fn f(o: O) -> u64 = match o:\n    S(T) => 1\n    S(F) => 2\n    N => 0\n"), Nil)
    assertEquals(
      missing("fn f(o: O) -> u64 = match o:\n    S(T) => 1\n    N => 0\n"),
      List((DiagCode.E091, "non-exhaustive match: missing case O.S(B.F)"))
    )
    assertEquals(
      missing("fn h(w: W) -> u64 = match w:\n    W(n, true) => n\n"),
      List((DiagCode.E091, "non-exhaustive match: missing case W.W(_, false)"))
    )
    assertEquals(
      missing("fn a(b: bool, c: bool) -> u64 = match (b, c):\n    (true, _) => 1\n    (_, true) => 2\n"),
      List((DiagCode.E091, "non-exhaustive match: missing case (false, false)"))
    )
    assertEquals(
      missing("fn a(x: u64) -> u64 = match (x, 2):\n    (_, 3) => 7\n") ++
        missing("fn s(o: Maybe of String) -> u64 = match o:\n    Maybe.Just(\"a\") => 1\n    Maybe.Nothing => 0\n"),
      List(
        (DiagCode.E091, "non-exhaustive match: missing case (_, _)"),
        (DiagCode.E091, "non-exhaustive match: missing case Maybe.Just(_)")
      )
    )
    assertEquals(
      missing("fn f(o: O) -> u64 = match o:\n    O.Q(x) => 1\n    N => 0\n"),
      List((DiagCode.T001, "not found: variant O.Q")),
      "a pattern in error is not checked for coverage"
    )

  test("Rule M4.2: a tuple pattern of irrefutable patterns is a catch-all; one with a literal is not"):
    val f = "fn f(p: ((u64, bool), u64)) -> u64 with Overflow =\n    match p:\n"
    assertEquals(typedUnit(f + "        ((a, _), z) => a + z\n").diags, Nil)
    assertEquals(
      typedUnit(f.replace(" with Overflow", "") + "        ((0, true), z) => z\n        (q, z) => z\n").diags,
      Nil
    )
    val partial = f + "        ((a, true), z) => a + z\n"
    assertEquals(
      typedUnit(partial).diags.map(d => (d.code, d.span.start)),
      List((DiagCode.E091, partial.indexOf("match")))
    )

  test("spec 4.9: Numeric members on a numeric literal and N.fromI64 on a type parameter; no fromF64 yet"):
    assertEquals(typed("3.add(4).mul(2)")._3, "i64")
    assertEquals(typed("2.5.add(1.0)")._3, "f64")
    assertEquals(List("3 + 2.5", "3.add(2.5)", "2.5 * 3").map(typed(_)._3), List("f64", "f64", "f64"))
    val floats = "fn a(x: u64) -> u64 with Overflow = x + 2.5\nfn c() -> u8 with Overflow = 3.add(2.5)\n"
    val at = List(floats.indexOf("2.5"), floats.lastIndexOf("2.5"))
    val ds = typedUnit(floats).diags
    assertEquals(
      ds.map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.T002, at(0), "expected u64, got f64"), (DiagCode.T002, at(1), "expected u8, got f64"))
    )

    /** `Numeric` has no `fromF64` yet: a float literal at a type parameter is accepted (`Unifier.isFloat`). */
    assertEquals(typedUnit("fn b(x: N is Numeric) -> N with Arithmetic = x + 2.5\n").diags, Nil)
    assertEquals(typedUnit("fn d(x: f32) -> f32 with Rounding = x + 2.5 + 3\n").diags, Nil)
    val (s, t) = typedBody("fn f(x: N is Numeric) -> N with Arithmetic = N.fromI64(300).add(x)\n")
    assertEquals((s.diags, t), (Nil, "N"))
    val code = "fn f() -> u64 = 3.concat(4)\n"
    assertEquals(
      typedUnit(code).diags.map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.T001, code.indexOf("3.concat"), "not found: member concat of i64"))
    )

  test("M5: handle binds operation parameters; resume takes the operation's result"):
    val eff = "effect Ask:\n    fn ask(prompt: String) -> u64\nfn ignoreLen(s: String) -> u64 = 0\n"
    val ok = typedUnit(
      eff +
        "fn run(f: () -> u64 with Ask) -> u64 with Overflow =\n    handle f():\n        Ask.ask(p) => resume(p.concat(\"!\") |> ignoreLen)\n        return(v) => v + 1\n"
    )
    assertEquals(ok.diags, Nil)
    val bad =
      typedUnit(eff + "fn run(f: () -> u64 with Ask) -> u64 =\n    handle f():\n        Ask.ask(p) => resume(\"no\")\n")
    assertEquals(codes(bad), List(DiagCode.T002))
    assertEquals(codes(typedUnit("fn f() -> u64 = resume(1)\n")), List(DiagCode.T009))

  test("a program's type that satisfies Numeric takes a named bound, the operators and literals (stdlib §4.9)"):
    val use = "fn twice(a: T is Numeric) -> T with Arithmetic = a + a * 2\n" +
      "fn f(x: M) -> M with Arithmetic = twice(x) - -x / (3 is M) % x\n"
    val m = "data M:\n    M(n: i64)\n\n"
    val satisfied = m + "M satisfies Numeric:\n    Self.fn fromI64(n: i64) -> M with Overflow = M.M(n)\n\n" + use
    assertEquals(codes(typedUnit(satisfied)), List(DiagCode.T010), "only the members the block does not write")

    /** A program capability's default restating a `checked…` member replaces the prelude's: no second body (`E068`). */
    val members = List("add", "sub", "mul").map(n => s"    fn $n(other: M) -> M with Overflow = self\n").mkString +
      List("div", "rem").map(n => s"    fn $n(other: M) -> M with Arithmetic = self\n").mkString +
      "    fn negate -> M with Overflow = self\n" +
      List("wrappingAdd", "wrappingSub", "wrappingMul", "saturatingAdd", "saturatingSub", "saturatingMul")
        .map(n => s"    fn $n(other: M) -> M = self\n").mkString +
      List("wrappingDiv", "wrappingRem", "saturatingDiv")
        .map(n => s"    fn $n(other: M) -> M with DivideByZero = self\n").mkString +
      List("wrappingNegate", "saturatingNegate").map(n => s"    fn $n -> M = self\n").mkString
    val fancy = "cap Fancy extends Numeric:\n    fn checkedAdd(other: Self) -> is Optional of Self = Maybe.Nothing\n\n"
    val block = "M satisfies Fancy:\n    Self.fn fromI64(n: i64) -> M with Overflow = M.M(n)\n" + members
    assertEquals(typedUnit(m + fancy + block).diags.filter(_.isError), Nil)
    val mixed = "M satisfies Numeric:\n    Self.fn fromI64(n: i64) -> M with Overflow = M.M(n)\n" + members +
      "    fn checkedSub(other: M) -> is Optional of M = Maybe.Nothing\n"
    assertEquals(typedUnit(m + mixed).diags.filter(_.isError), Nil, "one written, five defaults")
    val missing = typedUnit(satisfied).diags.map(_.message).mkString
    assert(missing.contains("wrappingAdd") && !missing.contains("checked"), s"the defaults are not missing: $missing")
    val big = satisfied + "fn g() -> M with Arithmetic = 9223372036854775808 is M\n"
    assertEquals(codes(typedUnit(big)), List(DiagCode.T010, DiagCode.T023), "the range of `fromI64`'s i64")
    val rows = List("fn g() -> M = 5 is M\n", "fn g() -> M =\n    let a = 2 + 3\n    a + (1 is M)\n")
    rows.foreach(g => assertEquals(codes(typedUnit(satisfied + g)).distinct, List(DiagCode.T010, DiagCode.E080), g))
    val pattern = satisfied + "fn h(x: M) -> u8 =\n    match x:\n        0 => 1\n        _ => 2\n"
    assertEquals(codes(typedUnit(pattern)), List(DiagCode.T002, DiagCode.T010), "match its variants")
    val plain = codes(typedUnit(m + use))
    assert(plain.nonEmpty && plain.forall(_ == DiagCode.T002), plain)

  test("M5: nested fns are typed and scoped to their block"):
    assertEquals(
      typedUnit(
        "fn outer(x: u64) -> u64 with Overflow =\n    fn inner(y: u64) -> u64 with Overflow = y * 2\n    inner(x)\n"
      ).diags,
      Nil
    )
    assertEquals(
      codes(typedUnit("fn outer(x: u64) -> u64 =\n    fn inner(y: u64) -> u64 = \"s\"\n    inner(x)\n")),
      List(DiagCode.T002)
    )

  test("a nested function generic in its own bounded type parameters is typed (their bounds read in the new table)"):
    val show = "data L:\n    L(n: u64)\n\nL satisfies Show:\n    fn show = \"l\"\n\n"
    val src = show + "fn outer(v: L) -> String =\n    fn inner(z: R is Show) -> String = z.show()\n" +
      "    fn pair(x: T is Show, y: S is Show) -> String = x.show().concat(y.show())\n" +
      "    fn chain(w: Q is Show) -> String = inner(w).concat(pair(w, 7 is u8))\n    chain(v)\n"
    assertEquals(typedUnit(src).diags, Nil)
    val lambda = show + "fn help(y: U is Show) -> String = y.show()\nfn outer(v: u8) -> String =\n" +
      "    fn inner(z: R is Show) -> String = z.show()\n    let f = (x: Q is Show) -> help(x)\n    inner(v).concat(f(v))\n"
    assertEquals(codes(typedUnit(lambda)), Nil, "a lambda's annotation entered after it")

  test("M5: cap statics, do-notation and higher-kinded type variables"):
    val s = typedUnit(
      "cap Box of A:\n    Self.fn wrap(value: A) -> Self\n    fn flatMap(f: A -> Self of B) -> Self of B\n" +
        "fn twice(b: M is Box of u64) -> M of u64 with Overflow =\n    do:\n        x <- b\n        M.wrap(x.add(2))\n"
    )
    assertEquals(s.diags, Nil)

  test("M5: overloaded fold picks the candidate whose arguments fit"):
    val s = typedUnit(
      "fn sum(xs: List of u64) -> u64 with Overflow = xs.fold(0, (acc, x) -> acc + x)\n" +
        "rec fn len(xs: List of u64) -> u64 with Overflow = xs.fold((h, t) -> t + 1, () -> 0)\n"
    )
    assertEquals(s.diags, Nil)
    val bad = "fn bad(xs: List of u64) -> u64 = xs.fold(\"x\")\n"
    assertEquals(
      typedUnit(bad).diags.map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.T006, bad.indexOf("xs.fold"), "expected 2 argument(s), got 1"))
    )

  test("M5: pipes insert the left side as the first argument"):
    val add = "fn add(a: u64, b: u64) -> u64 with Overflow = a + b\n"
    assertEquals(typedUnit(add + "fn f(x: u64) -> u64 with Overflow = x |> add(1)\n").diags, Nil)
    assertEquals(
      codes(typedUnit(add + "fn f(x: String) -> u64 with Overflow = x |> add(1)\n")),
      List(DiagCode.T002)
    )
    val pre = "fn pre(s: String, n: u64) -> String = s\n"
    assertEquals(typedUnit(pre + "fn f(x: String) -> String = x |> pre(1)\n").diags, Nil)

  private val optionalCap =
    "cap Opt:\n    Self.fn some(value: Part) -> Self\n    Self.fn none -> Self\ndata Maybe of A:\n    Just(value: A)\n    Nothing\n"

  test("3.1.M3: satisfies covers every constructor requirement exactly once"):
    assertEquals(typedUnit(optionalCap + "Maybe satisfies Opt:\n    Just as some\n    Nothing as none\n").diags, Nil)
    assertEquals(codes(typedUnit(optionalCap + "Maybe satisfies Opt:\n    Just as some\n")), List(DiagCode.T010))
    assertEquals(
      codes(typedUnit(optionalCap + "Maybe satisfies Opt:\n    Just as some\n    Just as some\n    Nothing as none\n")),
      List(DiagCode.T014)
    )
    assertEquals(
      codes(typedUnit(optionalCap +
        "Maybe satisfies Opt:\n    Just as some\n    Nothing as none\n    Nothing as other\n")),
      List(DiagCode.T014)
    )
    assertEquals(typedUnit(optionalCap + "Maybe satisfies Opt:\n    Just as some\n    impossible as none\n").diags, Nil)

  test("Rule 5.9.a: a data type's argument nothing fixes is () without a bound, T029 with one of any kind"):
    val mb = "data Mb of A:\n    Just(value: A)\n    Nothing\n"
    assertEquals(typedUnit(mb + "fn count(x: Mb of A) -> u8 = 0\nfn g() -> u8 = count(Mb.Nothing)\n").diags, Nil)
    val zero = "cap Zero:\n    Self.fn zero -> Self\n" + mb + "fn needs(x: Mb of (A is Zero)) -> u8 = 0\n"
    val needs = typedUnit(zero + "fn g() -> u8 = needs(Mb.Nothing)\n").diags.map(d => (d.code, d.message))
    val message = "cannot infer the type argument of `Mb` here, which must satisfy Zero; ascribe a type"
    assertEquals(needs, List((DiagCode.T029, message)))
    val numeric = typedUnit(mb + "fn total(x: Mb of (A is Numeric)) -> u8 = 0\nfn g() -> u8 = total(Mb.Nothing)\n")
    assertEquals(numeric.diags.map(_.code), List(DiagCode.T029))
    val named = "cap Named:\n    fn name -> String\n" + mb + "fn need(x: Mb of (A is Named)) -> u8 = 0\n"
    val nothing = named + "fn g() -> u8 = need(Mb.Nothing)\n"
    val at = typedUnit(nothing).diags.map(d => (d.code, nothing.substring(d.span.start, d.span.end)))
    assertEquals(at, List((DiagCode.T029, "Mb.Nothing")), "at the value whose type holds the variable")
    val unrelated = typedUnit(named + "fn g() -> u8 =\n    let b = 1 + true\n    need(Mb.Nothing)\n").diags.map(_.code)
    assert(unrelated.contains(DiagCode.T029), s"an unrelated error does not hide it: $unrelated")
    val ascribed = named +
      "String satisfies Named:\n    fn name = self\nfn none() -> Mb of String = Mb.Nothing\nfn g() -> u8 = need(none())\n"
    assertEquals(typedUnit(ascribed).diags, Nil)

  test("Rule S4.9.d: a variant pattern on a value typed only by `is Result of (E, A)` binds at the bound's arguments"):
    val res = "data Res of (E, A):\n    Good(v: A)\n    Bad(e: E)\nRes satisfies Result of (E, A):\n    Good as ok\n" +
      "    Bad as err\ncap Mk:\n    Self.fn mk(n: u8) -> is Result of (String, Self)\n    fn val -> u8\n" +
      "fn f(x: T is Mk) -> u8 = match T.mk(1):\n    Res.Good(k) => k.val()\n    Res.Bad(e) => 0\n"
    assertEquals(typedUnit(res).diags, Nil)
    val wrong = typedUnit(res.replace("Res.Bad(e) => 0", "Res.Bad(e) => e")).diags.filter(_.isError)
    assertEquals(wrong.map(d => (d.code, d.message)), List((DiagCode.T002, "expected u8, got String")))
    val twice = res.replace(
      "data Res of (E, A):\n    Good(v: A)\n    Bad(e: E)\n",
      "data Res of (A, E):\n    Good(v: A)\n    Bad(e: E)\n"
    )
      .replace(
        "Res satisfies Result of (E, A):\n    Good as ok\n    Bad as err\n",
        "Res satisfies Result of (E, A):\n    Good as ok\n    Bad as err\nRes satisfies Result of (A, E):\n    Good as err\n    Bad as ok\n"
      )
    val ambiguous = typedUnit(twice).diags.filter(_.isError).map(d => (d.code, d.message, d.suggestion))
    val message =
      "ambiguous satisfaction for is Result of (String, T): the pattern's type may be Res of (T, String) or Res of (String, T)"
    assertEquals(ambiguous, List.fill(2)((DiagCode.T011, message, Some("declare `Res satisfies Result` once"))))
    val one = twice.replace("Result of (A, E):", "Result of (ParseError, E):")
    assertEquals(typedUnit(one).diags, Nil, "a second satisfaction that does not fit the bound is no ambiguity")

  test("Rule S4.9.d: a variant pattern binds at the bound's arguments on a parameter typed by the bound"):
    val byParam =
      "fn f(r: is Result of (ParseError, i8)) -> i8 = match r:\n    Parsed.Ok(v) => v\n    Parsed.Err(_) => 0\n"
    assertEquals(typedUnit(byParam).diags, Nil)
    assertEquals(typedUnit(byParam.replace("r: is Result", "r: R is Result")).diags, Nil, "a named bound too")
    val wrong = typedUnit(byParam.replace("=> v", "=> \"v\"")).diags.filter(_.isError).map(_.code)
    assertEquals(wrong, List(DiagCode.T002), "the field is an i8")
    val other =
      "cap Zero:\n    fn isZero -> bool\nfn f(r: is Zero) -> u8 = match r:\n    Parsed.Ok(_) => 1\n    _ => 0\n"
    assertEquals(typedUnit(other).diags.filter(_.isError).map(_.code), List(DiagCode.T002), "Parsed is not a Zero")
    val half = byParam.replace("    Parsed.Err(_) => 0\n", "")
    val missing = typedUnit(half).diags.map(d => (d.code, d.message))
    assertEquals(
      missing,
      List((DiagCode.E091, "non-exhaustive match: missing case Parsed.Err(_)")),
      "the variants of the pattern's type"
    )
    val named = typedUnit(half.replace("r: is Result", "r: R is Result")).diags.map(_.code)
    assertEquals(named, List(DiagCode.E091), "a named bound's too")
    val literal =
      typedUnit(byParam.replace("Parsed.Ok(v) => v", "Parsed.Ok(0) => 0")).diags.map(d => (d.code, d.message))
    assertEquals(
      literal,
      List((DiagCode.E091, "non-exhaustive match: missing case Parsed.Ok(_)")),
      "a literal field is not every i8"
    )
    val open = "fn f(r: R is Eq) -> u8 = match r:\n    Maybe.Just(x) => x\n    Maybe.Nothing => 0\n"
    val unfixed = typedUnit(open).diags.filter(_.isError).map(_.code)
    assertEquals(unfixed, List(DiagCode.T002, DiagCode.T002), "a bound that does not fix the pattern's arguments")
    val call = "fn f(s: String) -> i8 = match i8.parse(s):\n    Parsed.Ok(v) => v\n"
    assertEquals(typedUnit(call).diags.map(_.code), List(DiagCode.E091), "a call's result too")

  test("Rule M6.1: a variant pattern below the top, on a value typed by bounds, is checked for its cases"):
    val tuple = "fn f(s: String) -> i8 = match (i8.parse(s), 1):\n    (Parsed.Ok(v), _n) => v\n"
    assertEquals(
      typedUnit(tuple).diags.map(d => (d.code, d.message)),
      List((DiagCode.E091, "non-exhaustive match: missing case (Parsed.Err(_), _)"))
    )
    assertEquals(typedUnit(tuple + "    (Parsed.Err(_), n) => n\n").diags, Nil)
    val box = "data Box:\n    Box(r: is Result of (ParseError, i8))\n\nfn f(b: Box) -> i8 = match b:\n" +
      "    Box.Box(Parsed.Ok(v)) => v\n"
    assertEquals(
      typedUnit(box).diags.map(d => (d.code, d.message)),
      List((DiagCode.E091, "non-exhaustive match: missing case Box.Box(Parsed.Err(_))"))
    )
    val literal = box.replace("Ok(v)) => v", "Ok(0)) => 0") + "    Box.Box(Parsed.Err(_)) => 1\n"
    assertEquals(
      typedUnit(literal).diags.map(_.message),
      List("non-exhaustive match: missing case Box.Box(Parsed.Ok(_))")
    )
    assertEquals(typedUnit(box + "    Box.Box(Parsed.Err(_)) => 0\n").diags, Nil)
    val or = "fn f(s: String) -> i8 = match i8.parse(s):\n    Parsed.Ok(_) | Parsed.Ok(0) => 1\n"
    assertEquals(
      typedUnit(or).diags.map(_.message),
      List("non-exhaustive match: missing case Parsed.Err(_)"),
      "an or-pattern's alternatives"
    )
    assertEquals(typedUnit(or.replace("Parsed.Ok(0)", "Parsed.Err(_)")).diags, Nil)

  test("Rule M6.1: variant patterns of two data types at one place of a value typed by bounds are E097"):
    val res = "data Res of A:\n    Good(v: A)\n    Bad(e: ParseError)\n\nRes satisfies Result of (ParseError, A):\n" +
      "    Good as ok\n    Bad as err\n\n"
    val top = res + "fn f(s: String) -> i8 = match i8.parse(s):\n    Parsed.Ok(v) => v\n    Parsed.Err(_) => 1\n" +
      "    Res.Bad(_) => 0\n"
    val List(d) = typedUnit(top).diags: @unchecked
    assertEquals(
      (d.code, d.span.start, d.message),
      (DiagCode.E097, top.indexOf("Res.Bad"), "variant patterns of `Parsed` and `Res` on one value typed by bounds")
    )
    val nested = res + "fn f(s: String) -> i8 = match (i8.parse(s), i8.parse(s)):\n    (Res.Good(v), _) => v\n" +
      "    (Parsed.Err(_), _) => 0\n    _ => 1\n"
    assertEquals(typedUnit(nested).diags.map(_.code), List(DiagCode.E097))
    val apart = res +
      "fn f(s: String) -> i8 = match (i8.parse(s), i8.parse(s)):\n    (Res.Good(v), Parsed.Ok(_)) => v\n" +
      "    _ => 1\n"
    assertEquals(typedUnit(apart).diags, Nil, "two places, one type each")
    val or = res +
      "fn f(s: String) -> i8 = match i8.parse(s):\n    Parsed.Ok(v) => v\n    Parsed.Err(_) | Res.Bad(_) => 0\n"
    assertEquals(typedUnit(or).diags.map(_.code), List(DiagCode.E097), "in an or-pattern")
    val box = res + "data Box(r: is Result of (ParseError, i8), n: i8)\n\nfn f(b: Box) -> i8 = match b:\n" +
      "    Box { r: Res.Good(v), .. } => v\n    Box.Box(Parsed.Err(_), _) => 0\n    _ => 1\n"
    assertEquals(typedUnit(box).diags.map(_.code), List(DiagCode.E097), "a struct pattern's field is the variant's")

  test("Rule M5.5.a: the alternatives of an or-pattern bind the same names, E095"):
    val a = "data A:\n    X(t: u8)\n    Y(t: u8)\n    Z\n\nfn f(a: A) -> u8 = match a:\n"
    assertEquals(typedUnit(a + "    A.X(t) | A.Y(t) => t\n    A.Z => 0\n").diags, Nil)
    val List(d) = typedUnit(a + "    A.X(t) | A.Z => t\n    A.Y(t) => t\n").diags: @unchecked
    assertEquals((d.code, d.message), (DiagCode.E095, "or-pattern alternatives bind different names: t"))
    val right = typedUnit(a + "    A.Z | A.X(t) => t\n    A.Y(t) => t\n").diags.map(_.code)
    assertEquals(right, List(DiagCode.E095), "a name only the right alternative binds")
    val types = "data B:\n    X(t: u8)\n    Y(t: String)\n\nfn f(b: B) -> u8 = match b:\n    B.X(t) | B.Y(t) => 0\n"
    assertEquals(typedUnit(types).diags.map(_.code), List(DiagCode.T002), "at one type")

  test("3.1.M3: a mapped variant's fields must fit the requirement's parameters"):
    val swapped = optionalCap + "Maybe satisfies Opt:\n    Nothing as some\n    Just as none\n"
    assertEquals(
      typedUnit(swapped).diags.map(d => (d.code, d.span.start, d.message)),
      List(
        (DiagCode.T010, swapped.indexOf("Nothing as"), "Maybe.Nothing has 0 field(s), some takes 1"),
        (
          DiagCode.T010,
          swapped.indexOf("Just as"),
          "Maybe.Just has 1 field(s), none takes 0 (the extra fields need defaults)"
        )
      )
    )
    val misfit =
      "cap Opt2:\n    Self.fn some(value: u64) -> Self\n    Self.fn none -> Self\ndata Sb:\n    J(value: String)\n" +
        "    N\nSb satisfies Opt2:\n    J as some\n    N as none\n"
    assertEquals(
      typedUnit(misfit).diags.map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.T010, misfit.indexOf("J as some"), "Sb.J field String does not fit some's u64"))
    )
    assertEquals(
      codes(typedUnit(optionalCap + "Maybe satisfies Opt:\n    Jus as some\n    Nothing as none\n")),
      List(DiagCode.T001)
    )

  test("Rule 6.2: two parents' members of one name are two members, told apart by the arguments at a use"):
    val caps = "cap A:\n    fn go(x: u64) -> u64\ncap B:\n    fn go -> u64\ncap C extends A + B\n"
    assertEquals(typedUnit(caps).diags, Nil)
    assertEquals(typedUnit(caps + "fn f(c: is C) -> (u64, u64) = (c.go(1), c.go())\n").diags, Nil)
    assertEquals(
      typedUnit(caps + "fn f(c: is C) -> u64 = c.go\n").diags.map(_.message),
      List("`go` names 2 members here, and the arguments do not choose between them: A.go, B.go")
    )

  test("P6 D17: the prelude's Order satisfies Ordering: compare results fold, Ordering.gt is Order.Greater"):
    val s = typedUnit(
      "fn lesser(a: u64, b: u64) -> bool = a.compare(b).fold(() -> true, () -> false, () -> false)\n" +
        "fn lo() -> is Ordering = Ordering.lt\nfn same() -> is Ordering = Ordering.eq\nfn hi() -> is Ordering = Ordering.gt\n"
    )
    assertEquals(s.diags, Nil)

    assertEquals(
      own(s).map((d, v) => s"$d.$v").sorted,
      List("Order.Equal", "Order.Greater", "Order.Less")
    )

    /** A program's own Ordering satisfier now stands beside Order: an abstract result must name it. */
    val cmp = "data Cmp:\n    Lo\n    Mid\n    Hi\nCmp satisfies Ordering:\n    Lo as lt\n    Mid as eq\n    Hi as gt\n"
    assertEquals(codes(typedUnit(cmp + "fn f() -> is Ordering = Ordering.gt\n")), List(DiagCode.T011))
    val c = typedUnit(cmp + "fn g() -> Cmp = Ordering.gt\n")
    assertEquals((c.diags, own(c)), (Nil, List("Cmp" -> "Hi")))

  test("P6 D17: Json's fields carry Show + Eq, and Json satisfies Show and Eq"):
    val typed = typedUnit(
      "fn s(j: Json) -> String = j.show()\nfn e(a: Json, b: Json) -> bool = a == b\n" +
        "fn f(j: Json) -> bool = match j:\n    Json.Array(es) => es.show() == \"\" && es == es\n" +
        "    Json.Object(fs) => fs.show() == \"\" && fs == fs\n    _ => false\n"
    )
    assertEquals(typed.diags, Nil)
    val json = Type.TypeRef(typed.symbols.scope("Json"), Nil)
    assertEquals(typed.symbols.satisfactionsOf(json).map(typed.symbols.render).toSet, Set("Show", "Eq"))

  test("3.1.M3: the prelude passes the declaration checks (its satisfies and capability default bodies)"):
    val (named, _) = Namer.index(Parser.parse(SourceFile.fromString("<empty>", "")).tree)
    val (table, bodies) = MemberBodies.enter(named, Stdlib.prelude, prelude = true)
    val declared = Invariants.declared(table, Map.empty, Nil)
    val state = TyperState(table).copy(
      inPrelude = true,
      bodies = bodies,
      invariants = Invariants.of(table, declared),
      generators = Invariants.generators(table, declared)
    )
    assertEquals(Declarations.check(state, Stdlib.prelude).finish.diags, Nil)

  test("3.1.M4: satisfies method bodies are typed against the member they implement"):
    val base = optionalCap.replace("    Self.fn none -> Self\n", "    Self.fn none -> Self\n    fn present -> bool\n")
    val ok = typedUnit(
      base +
        "Maybe satisfies Opt:\n    Just as some\n    Nothing as none\n    fn present = match self:\n        Maybe.Just(_) => true\n        Maybe.Nothing => false\n"
    )
    assertEquals(ok.diags, Nil)
    val bad = typedUnit(base + "Maybe satisfies Opt:\n    Just as some\n    Nothing as none\n    fn present = 42\n")
    assertEquals(codes(bad), List(DiagCode.T002))
    val unknown = typedUnit(
      base +
        "Maybe satisfies Opt:\n    Just as some\n    Nothing as none\n    fn present = true\n    fn absent = true\n"
    )
    assertEquals(codes(unknown), List(DiagCode.T014))

  test("3.1.M4: cap default bodies see only what the capability promises"):
    val ok = typedUnit("cap Sized2:\n    fn size -> u64\n    fn empty -> bool = self.size == 0\n")
    assertEquals(ok.diags, Nil)
    val bad = typedUnit("cap Sized2:\n    fn size -> u64\n    fn empty -> bool = self.length == 0\n")
    assertEquals(codes(bad), List(DiagCode.T001))

  /** Constructor resolutions to the program's own data types. The prelude's `satisfies` bodies,
    * typed even where the program declares its own `Maybe`, add resolutions to the prelude's `Maybe`.
    */
  private def programConstructors(s: TyperState) =
    s.constructors.filter((_, d, _) => s.symbols(d).owner == SymbolId.Root)

  private val optSat = optionalCap + "Maybe satisfies Opt:\n    Just as some\n    Nothing as none\n"

  test("3.1.M5: Cap.ctor resolves through the expected type to the one satisfying constructor"):
    val s = typedUnit(optSat +
      "fn wrap(x: u64) -> is Opt of u64 = Opt.some(x)\nfn direct(x: u64) -> Maybe of u64 = Opt.some(x)\n")
    assertEquals(s.diags, Nil)
    assertEquals(
      programConstructors(s).map((_, d, v) => s"${s.symbols(d).name}.$v").sorted,
      List("Maybe.Just", "Maybe.Just")
    )

  test("3.1.M5: refinement calls are stripped before resolving (spec 8.5.1)"):
    val s = typedUnit(optSat +
      "fn between(lo: N is Ord, hi: N) -> cap of N\nfn wrap(x: u64) -> is Opt of u64 + between(1, 99) = Opt.some(x)\n")
    assertEquals(codes(s), List(DiagCode.E107), "resolved, and the refinement is not proved of the value")
    assertEquals(programConstructors(s).size, 1)

  test("3.1.M5: two satisfying constructors are ambiguous (T011); none in scope stays abstract"):
    val two = optSat +
      "data Box of A:\n    Full(value: A)\n    Hollow\nBox satisfies Opt:\n    Full as some\n    Hollow as none\n"
    assertEquals(codes(typedUnit(two + "fn wrap(x: u64) -> is Opt of u64 = Opt.some(x)\n")), List(DiagCode.T011))
    val none = typedUnit(optionalCap + "fn wrap(x: u64) -> is Opt of u64 = Opt.some(x)\n")
    assertEquals(none.diags, Nil)
    assertEquals(programConstructors(none), Nil)

  test("3.1.M5: a value built by a capability's constructor is not a type that lacks the capability"):
    val decls = "data Color:\n    Red\n    Green(n: u64)\nfn f(c: Color) -> u64 = 1\nfn h(n: u64) -> u64 = n\n" +
      "fn id(x: T) -> T = x\n"

    /** Each program passes an abstract constructor call, directly or through a variable, at `at`
      * (`o)` and `x)` find the argument of `f`).
      */
    val rejected = List(
      "fn g() -> u64 = f(Ordering.gt)\n" -> "Ordering.gt",
      "fn g() -> u64 = h(Ordering.lt)\n" -> "Ordering.lt",
      "fn g() -> u64 = f(id(Ordering.gt))\n" -> "id(Ordering.gt)",
      "fn g() -> u64 =\n    let o = Ordering.gt\n    f(o)\n" -> "o)",
      "fn g() -> Color = Optional.some(1)\n" -> "Optional.some(1)",
      "fn g(x: Ordering) -> u64 = f(x)\n" -> "x)"
    )
    rejected.foreach { (code, at) =>
      val ds = typedUnit(decls + code).diags
      assertEquals(ds.map(d => (d.code, d.span.start)), List((DiagCode.T010, (decls + code).lastIndexOf(at))), code)
    }
    assertEquals(typedUnit(decls + rejected.head._1).diags.map(_.message), List("Color does not satisfy Ordering"))

    /** The value meets a type that has the capability; the base compiler accepted these too. The
      * capability's arguments solve the literal's type before it defaults to `i64`.
      */
    List(
      "fn g() -> bool = Boolean.yes\n",
      "fn g() -> Maybe of u64 =\n    let o = Optional.some(7)\n    o\n",
      "fn g() -> (u64, u64) = Pair.pair(1, 2)\n",
      "fn o(x: is Ordering) -> u64 = 1\nfn g() -> u64 = o(Ordering.eq)\n"
    ).foreach(code => assertEquals(typedUnit(decls + code).diags, Nil, code))

  test("the integer literals of a list literal take the element type a bound asks for"):
    val code = "fn total(xs: is Folding of u64) -> u64 with Overflow = xs.fold(0, (acc, x) -> acc + x)\n" +
      "fn g() -> u64 with Overflow = total([1, 2, 3])\n"
    assertEquals(typedUnit(code).diags, Nil)

  test("Rule 8.1.a: trailing fields with defaults may be absent from the requirement"):
    val cap = "cap Queue:\n    Self.fn empty -> Self\n    fn size -> u64\n"
    val withDefault =
      cap +
        "data Simple(tasks: List of u64 = List.Nil)\nSimple satisfies Queue:\n    Simple as empty\n    fn size = 0\n"
    assertEquals(typedUnit(withDefault).diags, Nil)
    val resolved = typedUnit(withDefault + "fn make() -> Simple = Queue.empty\n")
    assertEquals(resolved.diags, Nil)
    assertEquals(own(resolved), List("Simple" -> "Simple"))
    val noDefault = cap +
      "data Simple(tasks: List of u64)\nSimple satisfies Queue:\n    Simple as empty\n    fn size = 0\n"
    assertEquals(codes(typedUnit(noDefault)), List(DiagCode.T010))

  /** `Sequencing`'s members that a `head`/`tail` product does not derive (its fields have other types). */
  private val seqBodies = "    fn head = Optional.some(self.head)\n    fn tail = self\n"

  test("Rule 8.1.a: a field may refine an is-bound parameter; it must satisfy the bound"):
    val nel = "data Nel of A (head: A, tail: List of A)\n"
    assertEquals(
      typedUnit(nel + "Nel satisfies Sequencing:\n    Nel as cons\n    impossible as empty\n" + seqBodies).diags,
      Nil
    )
    val bad = "data Bad of A (head: A, tail: u64)\n"
    assertEquals(
      codes(typedUnit(bad +
        "Bad satisfies Sequencing:\n    Bad as cons\n    impossible as empty\n" + seqBodies)),
      List(DiagCode.T010)
    )

  test("Rule S4.14.a: `size` performs nothing, so a satisfaction may not count with an addition that can abort"):
    val nel = "data Nel of A (head: A, tail: List of A)\nNel satisfies Sized of (A, u64):\n    fn size = "
    assertEquals(codes(typedUnit(nel + "self.tail.size.wrappingAdd(1)\n")), Nil)
    assertEquals(codes(typedUnit(nel + "self.tail.size + 1\n")), List(DiagCode.E080))
    assertEquals(codes(typedUnit("fn n(xs: is Sequencing of u64 + Sized of (u64, u64)) -> u64 = xs.tail.size\n")), Nil)
    assertEquals(codes(typedUnit("fn n(xs: is Sequencing of u64) -> u64 = xs.size\n")), List(DiagCode.T001))

  test("Rule S4.16.c: a `size` that reads itself, also through another type's, settles"):
    def block(t: String, of: String) =
      s"data $t:\n    N$t(rest: $of)\n    Z$t\n$t satisfies Sized of (u8, u64):\n    rec fn size = match self:\n" +
        s"        $t.Z$t => 0\n        $t.N$t(r) => r.size().wrappingAdd(1)\n"
    assertEquals(codes(typedUnit(block("P", "P"))), Nil)
    assertEquals(codes(typedUnit(block("P", "Q") + block("Q", "P"))), Nil)

  test("Rule 10.2.1: an expected primitive type reaches the lambdas of a generic call"):
    val pick = "fn pick(f: R -> R, g: () -> R) -> R = f(g())\n"
    assertEquals(typedUnit(pick + "fn c() -> u64 = pick((n) -> n.wrappingAdd(1), () -> 0)\n").diags, Nil)
    assertEquals(
      typedUnit("fn c(m: Maybe of u8) -> u64 = m.fold((_x) -> 1, () -> 0).wrappingAdd(1)\n").diags,
      Nil
    )

  test("Rule 8.1.a: a resolved requirement call is typed against the variant's fields"):
    val nel =
      "data Nel of A (head: A, tail: List of A)\nNel satisfies Sequencing:\n    Nel as cons\n    impossible as empty\n" +
        seqBodies
    assertEquals(
      typedUnit(nel + "fn grow(x: u64, xs: List of u64) -> Nel of u64 = Sequencing.cons(x, xs)\n").diags,
      Nil
    )
    assertEquals(
      codes(typedUnit(nel + "fn grow(x: u64, n: Nel of u64) -> Nel of u64 = Sequencing.cons(x, n)\n")),
      List(DiagCode.T002)
    )

  test("a member body sees the capability's type parameters and the member's own by name (Rule 6.1.1)"):
    val default = "cap Keep of E:\n    fn keep(d: E, b: B) -> E =\n        let f = (x: E) -> x\n" +
      "        let g = (y: B) -> y\n        f(g(b))\n"
    assertEquals(
      typedUnit(default).diags.map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.T002, default.indexOf("g(b)"), "expected E, got B"))
    )
    val satisfying = "cap Pick:\n    fn pick(a: B, n: u64) -> B\ndata D:\n    D(n: u64)\nD satisfies Pick:\n" +
      "    fn pick(a: B, n: u64) -> B =\n        let f = (x: B) -> x\n        f(n)\n"
    assertEquals(
      typedUnit(satisfying).diags.map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.T002, satisfying.lastIndexOf("n)"), "expected B, got u64"))
    )
