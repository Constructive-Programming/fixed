package fixed.parsing

import fixed.ast.{Tree, Trees}
import fixed.diagnostics.DiagCode
import fixed.source.SourceFile
import munit.FunSuite

/** Parser: error recovery, ParseResult API and example-file integration. */
class ParserRecoverySuite extends FunSuite with ParserTestSupport:

  /** The name of every Ident anywhere in `node`, a tree or a part of one. */
  private def identNames(node: Any): List[String] = node match
    case Trees.Ident(name, _) => List(name)
    case p: Product           => p.productIterator.toList.flatMap(identNames)
    case _                    => Nil

  /** `elems` are `1`, an Error, `3`. */
  private def assertOneErrorThree(elems: List[Tree]): Unit = elems match
    case List(IntValue(1), _: Trees.Error, IntValue(3)) => ()
    case other                                          => fail(s"expected 1, Error, 3; got $other")

  test("a stray closer in an effect row preserves the function body and following declaration"):
    val pr =
      parseResult("fn run() -> () with Console +} Diverge =\n    Console.printLine(\"ok\")\nfn next() -> () = ()\n")
    assertEquals(errorsAt(pr).map(_._1), List(DiagCode.E005, DiagCode.P001))
    topItems(pr) match
      case List(run: Trees.FnDecl, next: Trees.FnDecl) =>
        assert(run.body.isDefined)
        assertEquals(next.name, "next")
      case other => fail(s"expected two functions, got $other")

  test("M3.4: malformed param type leaves param shape and body intact"):
    val pr = parseResult("fn f(x: @ @ @) -> u64 = 0\n")
    assertEquals(errorsAt(pr), List((DiagCode.P004, 8)))
    topItems(pr) match
      case List(fn: Trees.FnDecl) =>
        assertEquals(fn.name, "f")
        assertEquals(fn.params.length, 1)
        fn.params.head.typeAnn match
          case _: Trees.Error => ()
          case other          => fail(s"expected Error type annotation, got $other")

        /** Return type and body must NOT have been swallowed by the bad type. */
        fn.returnType match
          case Some(Trees.PrimitiveType("u64", _)) => ()
          case other                               => fail(s"expected u64 return, got $other")
        fn.body match
          case Some(IntValue(0)) => ()
          case other             => fail(s"expected body 0, got $other")
      case other => fail(s"expected single FnDecl, got $other")

  test("M3.4: malformed return type leaves body intact"):
    val pr = parseResult("fn f() -> @ @ = 0\n")
    assertEquals(errorsAt(pr), List((DiagCode.P004, 10)))
    topItems(pr) match
      case List(fn: Trees.FnDecl) =>
        fn.returnType match
          case Some(_: Trees.Error) => ()
          case other                => fail(s"expected Error return type, got $other")
        fn.body match
          case Some(IntValue(0)) => ()
          case other             => fail(s"expected body 0, got $other")
      case other => fail(s"expected single FnDecl, got $other")

  test("M3.3: junk arg in middle of a call yields the three args, the junk one an Error"):
    val pr = parseResult("fn f() -> u64 = g(1, @, 3)\n")
    assertEquals(errorsAt(pr), List((DiagCode.P007, 21)))
    onlyFnBody(pr) match
      case Trees.Apply(_, args, _) => assertOneErrorThree(args)
      case other                   => fail(s"expected Apply, got $other")

  test("M3.3: extra tokens between an arg or a list element and `,` are absorbed into Error"):
    /** `g(1 @ @, 3)`: parseExpr returns `1`; the post-item check sees `@`
      * (not `,` or `)`), syncs to `,`, wraps in Error.
      */
    val pr = parseResult("fn f() -> u64 = g(1 @ @, 3)\n")
    assertEquals(errorsAt(pr), List((DiagCode.P012, 20)))
    onlyFnBody(pr) match
      case Trees.Apply(_, List(Trees.Error(List(IntValue(1)), _), IntValue(3)), _) => ()
      case other => fail(s"expected Apply of an Error holding 1, then 3; got $other")
    val list = parseResult("fn f() -> u64 = [1 @ @, 3]\n")
    assertEquals(errorsAt(list), List((DiagCode.P012, 19)))
    onlyFnBody(list) match
      case Trees.ListExpr(List(Trees.Error(List(IntValue(1)), _), IntValue(3)), _) => ()
      case other => fail(s"expected a list of an Error holding 1, then 3; got $other")

  test("M3.3: list literal with bad element parses with Error in place"):
    val pr = parseResult("fn f() -> u64 = [1, @, 3].first\n")
    assertEquals(errorsAt(pr), List((DiagCode.P007, 20)))
    onlyFnBody(pr) match
      case Trees.MethodCall(Trees.ListExpr(elems, _), "first", None, _) => assertOneErrorThree(elems)
      case other                                                        => fail(s"expected [..].first, got $other")

  test("M3.3: tuple with bad element retains the other elements"):
    val pr = parseResult("fn f() -> u64 = (1, @, 3).first\n")
    assertEquals(errorsAt(pr), List((DiagCode.P007, 20)))
    onlyFnBody(pr) match
      case Trees.MethodCall(Trees.TupleExpr(elems, _), "first", None, _) => assertOneErrorThree(elems)
      case other                                                         => fail(s"expected (..).first, got $other")

  test("M3.2: garbage statement is wrapped in Error; surrounding lets parse"):
    val pr = parseResult(
      """fn f() -> u64 =
        |    let x = 1
        |    @ @ @
        |    let y = 2
        |    y
        |""".stripMargin
    )

    /** The first `@` is no expression; the other two are junk after that statement. */
    assertEquals(errorsAt(pr), List((DiagCode.P007, 34), (DiagCode.P011, 36)))
    onlyFnBody(pr) match
      /** let x, one Error for the whole line (wrapping the failed expression), let y, y. */
      case Trees.Block(
            List(_: Trees.LetExpr, Trees.Error(List(_: Trees.Error), _), _: Trees.LetExpr, Trees.Ident("y", _)),
            _
          ) =>
        ()
      case other => fail(s"expected let x, one Error, let y, y; got $other")

  test("M3.2: trailing junk on one line doesn't poison subsequent lines"):
    val pr = parseResult(
      """fn f() -> u64 =
        |    let x = 1 @ @
        |    x
        |""".stripMargin
    )
    assertEquals(errorsAt(pr), List((DiagCode.P011, 30)))
    onlyFnBody(pr) match
      /** The broken let, wrapped in Error, then the bare `x`. */
      case Trees.Block(List(Trees.Error(List(_: Trees.LetExpr), _), Trees.Ident("x", _)), _) => ()
      case other => fail(s"expected a Block of the wrapped let and `x`, got $other")

  test("M3.1: junk between decls collapses into a single Error item"):
    /** Two valid fns sandwich three stray tokens: one Error covers the run. */
    val pr = parseResult(
      """fn a() -> u64 = 1
        |@ @ @
        |fn b() -> u64 = 2
        |""".stripMargin
    )
    assertEquals(errorsAt(pr), List((DiagCode.P002, 18)))
    topItems(pr) match
      case List(a: Trees.FnDecl, _: Trees.Error, b: Trees.FnDecl) => assertEquals((a.name, b.name), ("a", "b"))
      case other                                                  => fail(s"expected a, one Error, b; got $other")

  test("an error in a signature leaves the names of its body no declarations"):
    val pr = parseResult(
      """fn a(
        |    x: u64,
        |) -> u64 is Ord +\ Empty with Overflow =
        |    List.unfold(x, (k, build) ->
        |        if k == 0: List.Nil
        |        else: List.Cons(k, build(k - 1))
        |    ).size
        |
        |fn b() -> u64 = 2
        |""".stripMargin
    )
    assertEquals(topItems(pr).collect { case fn: Trees.FnDecl => fn.name }, List("a", "b"))
    assert(topItems(pr).sizeIs <= 5, topItems(pr))

  test("M3.1: unknown token before a real decl recovers without consuming the decl head"):
    /** A leading `@` must be skipped; the following `fn foo` must parse. */
    val pr = parseResult("@\nfn foo() -> u64 = 0\n")
    assertEquals(errorsAt(pr), List((DiagCode.P002, 0)))
    topItems(pr) match
      case List(_: Trees.Error, fn: Trees.FnDecl) => assertEquals(fn.name, "foo")
      case other                                  => fail(s"expected an Error then fn foo, got $other")

  test("M3.1: trailing junk after a valid decl yields a single Error item"):
    val pr = parseResult(
      """fn a() -> u64 = 1
        |@@@@
        |""".stripMargin
    )
    assertEquals(errorsAt(pr), List((DiagCode.P002, 18)))
    topItems(pr) match
      case List(fn: Trees.FnDecl, _: Trees.Error) => assertEquals(fn.name, "a")
      case other                                  => fail(s"expected fn a then one Error, got $other")

  test("M2: stub `mod` declaration produces a Trees.Error item"):
    /** `mod` is unimplemented: `unsupported` reports P099 and leaves an Error gap. The name after it then draws
      * a P002 of its own, not pinned here.
      */
    val pr = parseResult("mod foo\n")
    assertEquals(errorsAt(pr).headOption, Some((DiagCode.P099, 0)))
    topItems(pr) match
      case (_: Trees.Error) :: _ => ()
      case other                 => fail(s"expected an Error item first, got $other")

  test("M2: no Ident nodes named '<error>' or '<unsupported>' remain in the tree"):
    /** One input per gap the parser fills: top-level junk, an unimplemented declaration, a bad type and a bad
      * expression, an unfinished `match` and `handle`.
      */
    val srcs = Seq(
      "@@@\n",
      "mod foo\n",
      "fn f(x: @) -> u64 = g(1, @, 3)\n",
      "fn f(x: u64) -> u64 = match x\n",
      "fn f(x: u64) -> u64 = handle x\n"
    )
    for s <- srcs do
      val flat = identNames(parseResult(s).tree)
      assert(
        !flat.exists(n => n == "<error>" || n == "<unsupported>"),
        s"placeholder ident leaked into tree for input `${s.trim}`: $flat"
      )

  test("ParseResult: happy path returns tree and empty diagnostics"):
    val pr = parseResult("fn id(x: u64) -> u64 = x\n")
    assertEquals(pr.diagnostics, Nil)
    assert(pr.trivia.isEmpty, "no comments or blank lines in this input")
    topItems(pr) match
      case List(_: Trees.FnDecl) => ()
      case other                 => fail(s"expected single FnDecl, got $other")

  test("ParseResult: diagnostics surface without a caller Reporter"):
    /** missing name */
    val pr = parseResult("fn ()\n")
    assert(pr.hasErrors)
    assertEquals(errorsAt(pr), List((DiagCode.P001, 3)))

  test("parse examples/01_basics.fixed (M3 milestone)"):
    val pr = Parser.parse(SourceFile.fromPath("examples/01_basics.fixed"))
    assertEquals(errorsAt(pr), Nil)

    /** Top-level: 1 use + 4 fns (greet, fibIter, printFibs, main). */
    val items = topItems(pr)
    assertEquals(items.collect { case u: Trees.UseDecl => u }.length, 1)
    assertEquals(items.collect { case f: Trees.FnDecl => f.name }, List("greet", "fibIter", "printFibs", "main"))

end ParserRecoverySuite
