package fixed.parsing
import fixed.ast.{Tree, Trees}
import fixed.diagnostics.DiagCode
import munit.FunSuite

/** Parser: expressions and statements; corpus-triage regressions are in [[ParserTriageSuite]]. */
class ParserSuite extends FunSuite with ParserTestSupport:

  test("empty file parses to empty CompilationUnit"):
    assertEquals(topItems(parseClean("")), Nil)

  test("single use decl"):
    single(parseClean("use std.io.Console\n")) match
      case Trees.UseDecl(path, Nil, None, _) => assertEquals(path, List("std", "io", "Console"))
      case other                             => fail(s"expected single UseDecl, got $other")

  test("simplest fn"):
    single(parseClean("fn id(x: u64) -> u64 = x\n")) match
      case Trees.FnDecl(
            "id",
            _,
            List(Trees.FnParam("x", Trees.PrimitiveType("u64", _), None, _)),
            _,
            None,
            Some(Trees.Ident("x", _)),
            _
          ) => ()
      case other => fail(s"expected fn id(x: u64) = x, got $other")

  test("fn with a one-effect row"):
    single(parseClean("fn shout() -> () with Console = ()\n")) match
      case Trees.FnDecl(_, _, _, _, Some(Trees.WithClause(Trees.EffectBound("Console", None, _), _)), Some(_), _) => ()
      case other => fail(s"expected FnDecl with `with Console`, got $other")

  test("fn with a two-effect row"):
    single(parseClean("fn shout() -> () with Console + Fail of E = ()\n")) match
      case Trees.FnDecl(
            _,
            _,
            _,
            _,
            Some(
              Trees.WithClause(
                Trees.EffectRow(
                  List(
                    Trees.EffectBound("Console", None, _),
                    Trees.EffectBound("Fail", Some(Trees.TypeRef("E", None, _)), _)
                  ),
                  _
                ),
                _
              )
            ),
            Some(_),
            _
          ) => ()
      case other => fail(s"expected FnDecl with `with Console + Fail of E`, got $other")

  test("an exponent of more than nine digits is T023"):
    val at = "fn f() -> f64 = ".length
    assertEquals(errorsAt(parseResult("fn f() -> f64 = 1e1000000000\n")), List((DiagCode.T023, at)))
    assertEquals(errorsAt(parseResult("fn f() -> f64 = 2.5e-999999999\n")), Nil)

  test("named alias parameter"):
    single(parseClean("fn foo(n: N is Numeric) -> N = n\n")) match
      case Trees.FnDecl(
            _,
            _,
            List(Trees.FnParam("n", Trees.NamedAlias("N", List(Trees.CapRef("Numeric", None, _)), _), None, _)),
            _,
            _,
            _,
            _
          ) => ()
      case other => fail(s"expected parameter n: N is Numeric, got $other")

  test("if expression"):
    onlyFnBody(parseClean("fn f(x: u64) -> u64 = if x == 0: 1 else: 0\n")) match
      case Trees.IfExpr(
            Trees.BinOp(Trees.BinOperator.Eq, Trees.Ident("x", _), IntValue(0), _),
            IntValue(1),
            IntValue(0),
            _
          ) =>
        ()
      case other => fail(s"expected if x == 0: 1 else: 0, got $other")

  test("let expression with tuple pattern"):
    onlyFnBody(parseClean("fn f() -> u64 =\n    let (a, b) = (1, 2)\n    a\n")) match
      case Trees.Block(
            List(
              Trees.LetExpr(
                Trees.TuplePat(List(Trees.BinderPat("a", _), Trees.BinderPat("b", _)), _),
                Trees.TupleExpr(List(IntValue(1), IntValue(2)), _),
                _
              ),
              Trees.Ident("a", _)
            ),
            _
          ) => ()
      case other => fail(s"expected let (a, b) = (1, 2) then a, got $other")

  test("struct-destructure patterns: shorthand, `field: Pattern`, a closing `..`; `..` elsewhere is P001"):
    def let(pat: String) = s"fn f(s: S) -> u64 =\n    let $pat = s\n    0\n"
    List("S { r }", "S { k: 3, r: (a, _), }", "S { .. }", "S { r, .., }").foreach { src =>
      val pattern = onlyFnBody(parseClean(let(src))) match
        case Trees.Block(Trees.LetExpr(p, _, _) :: _, _) => p
        case other                                       => fail(s"expected a block starting with a let, got $other")
      pattern match
        case Trees.StructDestructurePat("S", fs, rest, _) =>
          assertEquals(fs.map(_._1), List("k", "r").filter(src.contains(_)), src)
          assertEquals(rest, src.contains(".."), src)
          fs.find(_._1 == "r").foreach(f =>
            assertEquals(f._2 == Trees.BinderPat("r", f._2.span), src.contains("{ r"), src)
          )
        case other => fail(s"$src: expected a struct pattern, got $other")
    }

    /** The P001 sits at the `,` after `..`. */
    assertEquals(errorsAt(parseResult(let("S { .., r }"))), List((DiagCode.P001, 34)))

  test("`implies` in a prop is right-associative, inside `forall`; its left operand is no `|>`"):
    single(parseClean("cap C:\n    prop p: forall (a: bool, b: bool) -> a implies b implies a\n")) match
      case Trees.CapDecl(_, _, _, _, List(Trees.PropDecl(_, f: Trees.ForallExpr, _, _)), _) =>
        f.body match
          case Trees.Implies(Trees.Ident("a", _), Trees.Implies(Trees.Ident("b", _), Trees.Ident("a", _), _), _) => ()
          case other => fail(s"expected a implies (b implies a), got $other")
      case other => fail(s"expected a cap with one prop, got $other")

    /** The P001 sits at the `implies` after `true |> id`. */
    assertEquals(errorsAt(parseResult("cap C:\n    prop p: true |> id implies true\n")), List((DiagCode.P001, 30)))

  test("method call chain is left-nested"):
    onlyFnBody(parseClean("fn f(x: String) -> String = x.concat(\"a\").concat(\"b\")\n")) match
      case Trees.MethodCall(
            Trees.MethodCall(Trees.Ident("x", _), "concat", Some(List(Trees.StringLit("a", _))), _),
            "concat",
            Some(List(Trees.StringLit("b", _))),
            _
          ) => ()
      case other => fail(s"expected x.concat(\"a\").concat(\"b\") nested left, got $other")

  test("static call"):
    onlyFnBody(parseClean("fn f() -> u64 = Nat.unfold(0)\n")) match
      case Trees.StaticCall("Nat", "unfold", Some(List(IntValue(0))), _) => ()
      case other                                                         => fail(s"expected StaticCall, got $other")

  test("a function-type parameter is an ArrowType and calling it is an Apply"):
    single(parseClean("fn f(g: (u64) -> u64) -> u64 = g(5)\n")) match
      case Trees.FnDecl(
            _,
            _,
            List(
              Trees.FnParam(
                "g",
                Trees.ArrowType(Trees.PrimitiveType("u64", _), Trees.PrimitiveType("u64", _), None, _, Nil),
                None,
                _
              )
            ),
            _,
            _,
            Some(Trees.Apply(Trees.Ident("g", _), List(IntValue(5)), _)),
            _
          ) => ()
      case other => fail(s"expected g: (u64) -> u64 and body g(5), got $other")

  test("the parameters of a function type may have names, which stand only before `->`"):
    def arrow(t: String) = single(parseClean(s"fn f(g: $t) -> u64 = 1\n")) match
      case Trees.FnDecl(_, _, List(Trees.FnParam("g", a: Trees.ArrowType, None, _)), _, _, _, _) => (a.names, a.lhs)
      case other => fail(s"expected a function type, got $other")
    val (names, lhs) = arrow("(k: u64, bool) -> u64")
    assertEquals(names, List(Some("k"), None))
    lhs match
      case Trees.TupleArrowLhs(List(Trees.PrimitiveType("u64", _), Trees.PrimitiveType("bool", _)), _) => ()
      case other => fail(s"expected the types alone, got $other")
    assertEquals(arrow("(p: (u64, u64)) -> u64")._1, List(Some("p")))
    assertEquals(arrow("(u64, bool) -> u64")._1, Nil)
    List("(k: u64)", "(k: u64, bool)").foreach(t =>
      assertEquals(errorsAt(parseResult(s"fn f(g: $t) -> u64 = 1\n")).map(_._1), List(DiagCode.P001), t)
    )

  test("inline lambda argument"):
    onlyFnBody(parseClean("fn f() -> u64 = call((x) -> x + 1)\n")) match
      case Trees.Apply(
            Trees.Ident("call", _),
            List(
              Trees.LambdaExpr(
                List(Trees.LambdaParam("x", None, None, _)),
                Trees.BinOp(Trees.BinOperator.Add, Trees.Ident("x", _), IntValue(1), _),
                _
              )
            ),
            _
          ) => ()
      case other => fail(s"expected call((x) -> x + 1), got $other")

  test("unary minus"):
    onlyFnBody(parseClean("fn f(x: i64) -> i64 = -x\n")) match
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, Trees.Ident("x", _), _) => ()
      case other                                                          => fail(s"expected UnaryOp, got $other")

  test("Rule 5.11: `e is T` binds tighter than `*` and looser than prefix `-`, one per operand"):
    onlyFnBody(parseClean("fn f() -> i8 = -128 is i8\n")) match
      case Trees.Ascribed(Trees.UnaryOp(Trees.UnaryOperator.Neg, IntValue(128), _), Trees.PrimitiveType("i8", _), _) =>
        ()
      case other => fail(s"expected (-128) is i8, got $other")
    onlyFnBody(parseClean("fn f() -> u16 = 2 * 3 is u16 + 1\n")) match
      case Trees.BinOp(
            Trees.BinOperator.Add,
            Trees.BinOp(Trees.BinOperator.Mul, IntValue(2), Trees.Ascribed(IntValue(3), _, _), _),
            IntValue(1),
            _
          ) => ()
      case other => fail(s"expected 2 * (3 is u16) + 1, got $other")
    onlyFnBody(parseClean("fn f() -> u64 = len([] is List of u8)\n")) match
      case Trees.Apply(_, List(Trees.Ascribed(Trees.ListExpr(Nil, _), Trees.TypeRef("List", Some(_), _), _)), _) => ()
      case other => fail(s"expected len([] is List of u8), got $other")
    onlyFnBody(parseClean("fn f(xs: List of u8) -> u8 = match xs is List of u8:\n    _ => 0\n")) match
      case Trees.MatchExpr(_: Trees.Ascribed, _, _) => ()
      case other                                    => fail(s"expected a match on an ascription, got $other")
    onlyFnBody(parseClean("fn f() -> u64 = ([1] is List of u8).size()\n")) match
      case Trees.MethodCall(_: Trees.Ascribed, "size", _, _) => ()
      case other                                             => fail(s"expected a call on an ascription, got $other")

  test("Rule 5.11: a parenthesised ascription before `->` ends a `suchThat` condition, not a lambda"):
    val src = "cap H:\n    fn h -> u8\n    prop p: forall (x: u8) suchThat (x is u8) -> x == x\n"
    single(parseClean(src)) match
      case Trees.CapDecl("H", _, _, _, List(_, Trees.PropDecl("p", f: Trees.ForallExpr, _, _)), _) =>
        f.suchThat match
          case Some(Trees.Ascribed(Trees.Ident("x", _), _, _)) => ()
          case other                                           => fail(s"expected (x is u8), got $other")
      case other => fail(s"expected a prop with suchThat (x is u8), got $other")

  test("Rule 5.11: a parenthesised name before `->` ends a `suchThat` condition, and a lambda in one is a lambda"):
    for cond <- List("(ok)", "x == x && (ok)", "((ok))", "any((y) -> y)", "(any((y) -> y))") do
      parseClean(s"prop p: forall (ok: bool, x: u8) suchThat $cond -> x == x\n")
      parseClean(s"prop p: forall (ok: bool) suchThat ok -> forall (x: u8) suchThat $cond -> x == x\n")

  test("integer literal"):
    onlyFnBody(parseClean("fn f() -> u64 = 42\n")) match
      case IntValue(42) => ()
      case other        => fail(s"expected IntLit 42 body, got $other")

  test("string literal"):
    onlyFnBody(parseClean("fn f() -> String = \"hello\"\n")) match
      case Trees.StringLit(s, _) => assertEquals(s, "hello")
      case other                 => fail(s"expected StringLit body, got $other")

  test("M4.8: handle with operation clause and return clause"):
    val src =
      """fn f() -> u64 = handle inner(input):
        |    Fail.fail(e) => Result.err(e)
        |    return(v) => Result.ok(v)
        |""".stripMargin
    onlyFnBody(parseClean(src)) match
      case Trees.HandleExpr(
            Trees.Apply(Trees.Ident("inner", _), List(Trees.Ident("input", _)), _),
            List(
              Trees.OperationClause(
                "Fail",
                "fail",
                List(Trees.BinderPat("e", _)),
                Trees.StaticCall("Result", "err", Some(List(Trees.Ident("e", _))), _),
                _,
                _
              )
            ),
            Some(
              Trees.ReturnClause(
                Trees.BinderPat("v", _),
                Trees.StaticCall("Result", "ok", Some(List(Trees.Ident("v", _))), _),
                _
              )
            ),
            _
          ) => ()
      case other => fail(s"expected handle with Fail.fail(e) and return(v), got $other")

  test("M4.8: handle clauses for an op with `()` and for one with no parameter list"):
    val src =
      """fn f() -> u64 = handle task():
        |    Async.spawn(t) => resume(())
        |    Async.yieldNow() => resume(())
        |    Async.tick => resume(())
        |""".stripMargin
    onlyFnBody(parseClean(src)) match
      case Trees.HandleExpr(_, clauses, None, _) =>
        assertEquals(
          clauses.map { case Trees.OperationClause(e, op, ps, _, _, _) => (e, op, ps.length) },
          List(("Async", "spawn", 1), ("Async", "yieldNow", 0), ("Async", "tick", 0))
        )
      case other => fail(s"expected HandleExpr, got $other")

  test("M4.8: handle with multi-line block body for a clause"):
    val src =
      """fn f() -> u64 = handle task():
        |    Async.spawn(t) =>
        |        let q = remaining.push(t)
        |        resume(())
        |""".stripMargin
    onlyFnBody(parseClean(src)) match
      case Trees.HandleExpr(_, List(c), None, _) =>
        c.body match
          case Trees.Block(
                List(
                  Trees.LetExpr(
                    Trees.BinderPat("q", _),
                    Trees.MethodCall(Trees.Ident("remaining", _), "push", Some(List(Trees.Ident("t", _))), _),
                    _
                  ),
                  Trees.Resume(Some(_: Trees.UnitLit), _)
                ),
                _
              ) => ()
          case other => fail(s"expected Block(let q = remaining.push(t), resume(())), got $other")
      case other => fail(s"expected HandleExpr with one clause, got $other")

  test("M4.7: do-block with binds and a pure-style tail"):
    val src =
      """fn f() -> u64 = do:
        |    x <- safeDivide(100.0, 3.0)
        |    y <- safeDivide(x, 2.0)
        |    Optional.pure(x + y)
        |""".stripMargin
    onlyFnBody(parseClean(src)) match
      case Trees.DoExpr(
            List(
              Trees.DoBind(
                Trees.BinderPat("x", _),
                Trees.Apply(Trees.Ident("safeDivide", _), List(Trees.FloatLit(a, _), Trees.FloatLit(b, _)), _),
                _
              ),
              Trees.DoBind(
                Trees.BinderPat("y", _),
                Trees.Apply(Trees.Ident("safeDivide", _), List(Trees.Ident("x", _), Trees.FloatLit(c, _)), _),
                _
              ),
              Trees.StaticCall(
                "Optional",
                "pure",
                Some(List(Trees.BinOp(Trees.BinOperator.Add, Trees.Ident("x", _), Trees.Ident("y", _), _))),
                _
              )
            ),
            _
          ) => assertEquals(List(a, b, c), List(BigDecimal(100), BigDecimal(3), BigDecimal(2)))
      case other => fail(s"expected x <- …, y <- …, Optional.pure(…), got $other")

  test("M4.7: a `<-` inside brackets does not make the statement a bind"):
    /** The `<-` of `y <- a` sits inside `M.pure(g(…))`, in a lambda's do-block: the outer statement is the
      * `M.pure` call and only the inner statement is a DoBind.
      */
    val src =
      """fn f() -> u64 = do:
        |    M.pure(g((a) ->
        |        do:
        |            y <- a
        |            M.pure(y)
        |    ))
        |""".stripMargin
    onlyFnBody(parseClean(src)) match
      case Trees.DoExpr(
            List(
              Trees.StaticCall(
                "M",
                "pure",
                Some(
                  List(
                    Trees.Apply(
                      Trees.Ident("g", _),
                      List(
                        Trees.LambdaExpr(
                          List(Trees.LambdaParam("a", None, None, _)),
                          Trees.Block(
                            List(
                              Trees.DoExpr(
                                List(
                                  Trees.DoBind(Trees.BinderPat("y", _), Trees.Ident("a", _), _),
                                  Trees.StaticCall("M", "pure", Some(List(Trees.Ident("y", _))), _)
                                ),
                                _
                              )
                            ),
                            _
                          ),
                          _
                        )
                      ),
                      _
                    )
                  )
                ),
                _
              )
            ),
            _
          ) => ()
      case other => fail(s"expected one M.pure(...) statement holding the inner bind, got $other")

  test("M5: else-if chain nests in the else branch"):
    onlyFnBody(parseClean("fn f(n: i64) -> i64 =\n    if n < 0: 0\n    else if n > 10: 10\n    else: n\n")) match
      case Trees.Block(
            List(
              Trees.IfExpr(
                Trees.BinOp(Trees.BinOperator.Lt, Trees.Ident("n", _), IntValue(0), _),
                IntValue(0),
                Trees.IfExpr(
                  Trees.BinOp(Trees.BinOperator.Gt, Trees.Ident("n", _), IntValue(10), _),
                  IntValue(10),
                  Trees.Ident("n", _),
                  _
                ),
                _
              )
            ),
            _
          ) => ()
      case other => fail(s"expected if n < 0: 0 else (if n > 10: 10 else: n), got $other")

  test("M5: TypeParamsHint on instance method"):
    single(parseClean("cap Foldable:\n    fn fold<R>(init: R, f: (R, Part) -> R) -> R\n")) match
      case Trees.CapDecl(_, _, _, _, List(im: Trees.InstanceMethod), _) => assertEquals(im.typeParamsHint, List("R"))
      case other                                                        => fail(s"expected CapDecl, got $other")

  test("M5: prop in data body and as fn-cap statement"):
    val items = topItems(parseClean(
      """data Bounded of (lo: u64, hi: u64):
        |    Bounded(value: u64)
        |
        |    prop inRange: lo <= Self && Self <= hi
        |
        |fn between(min: u64, max: u64) -> cap of u64 =
        |    prop inRange: min <= Self && Self <= max
        |""".stripMargin
    ))

    /** `lo <= Self && Self <= hi`, with `lo` and `hi` named. */
    def inRange(p: Tree, lo: String, hi: String): Boolean = p match
      case Trees.PropDecl(
            "inRange",
            Trees.BinOp(
              Trees.BinOperator.And,
              Trees.BinOp(Trees.BinOperator.Le, Trees.Ident(`lo`, _), Trees.Ident("Self", _), _),
              Trees.BinOp(Trees.BinOperator.Le, Trees.Ident("Self", _), Trees.Ident(`hi`, _), _),
              _
            ),
            _,
            _
          ) => true
      case _ => false
    items match
      case List(
            Trees.DataDecl("Bounded", _, List(_), List(dataProp), _),
            Trees.FnDecl("between", _, _, Some(_: Trees.CapType), _, Some(Trees.Block(List(fnProp), _)), _)
          ) =>
        assert(inRange(dataProp, "lo", "hi"), dataProp)
        assert(inRange(fnProp, "min", "max"), fnProp)
      case other => fail(s"expected data Bounded with one prop, then fn between whose body is one prop, got $other")

  test("M5: parameterised cap declaration"):
    single(parseClean("cap Between(min: u64, max: u64) of u64:\n    prop inRange: min <= Self && Self <= max\n")) match
      case Trees.CapDecl(
            "Between",
            List(
              Trees.FnParam("min", Trees.PrimitiveType("u64", _), None, _),
              Trees.FnParam("max", Trees.PrimitiveType("u64", _), None, _)
            ),
            List(Trees.PrimitiveType("u64", _)),
            Nil,
            List(
              Trees.PropDecl(
                "inRange",
                Trees.BinOp(
                  Trees.BinOperator.And,
                  Trees.BinOp(Trees.BinOperator.Le, Trees.Ident("min", _), Trees.Ident("Self", _), _),
                  Trees.BinOp(Trees.BinOperator.Le, Trees.Ident("Self", _), Trees.Ident("max", _), _),
                  _
                ),
                _,
                _
              )
            ),
            _
          ) => ()
      case other => fail(s"expected cap Between(min: u64, max: u64) of u64 with prop inRange, got $other")

  test("M5: literal arguments in `of (...)`"):
    single(parseClean("fn f() -> Bounded of (u64, 0, 10) = Bounded.Bounded(0)\n")) match
      case Trees.FnDecl(
            _,
            _,
            _,
            Some(Trees.TypeRef(
              "Bounded",
              Some(Trees.TupleArrowLhs(List(Trees.PrimitiveType("u64", _), IntValue(0), IntValue(10)), _)),
              _
            )),
            _,
            _,
            _
          ) => ()
      case other => fail(s"expected return type Bounded of (u64, 0, 10), got $other")

  test("M5: forall with suchThat in prop body"):
    val src =
      """cap Stack:
        |    prop popDec: forall (s: Self) suchThat s.size > 0 ->
        |        s.pop().size == s.size - 1
        |""".stripMargin
    single(parseClean(src)) match
      case Trees.CapDecl(
            "Stack",
            _,
            _,
            _,
            List(
              Trees.PropDecl(
                "popDec",
                Trees.ForallExpr(
                  List(Trees.FnParam("s", Trees.SelfType(None, _), None, _)),
                  Some(
                    Trees.BinOp(
                      Trees.BinOperator.Gt,
                      Trees.MethodCall(Trees.Ident("s", _), "size", None, _),
                      IntValue(0),
                      _
                    )
                  ),
                  Trees.BinOp(Trees.BinOperator.Eq, _, _, _),
                  _
                ),
                _,
                _
              )
            ),
            _
          ) => ()
      case other => fail(s"expected forall (s: Self) suchThat s.size > 0 -> … == …, got $other")

  test("M5: struct literal `T { field: value, ... }`"):
    onlyFnBody(parseClean("fn point(x: u64, y: u64) -> Point of u64 = Point { x: x, y: y }\n")) match
      case Trees.StructLit("Point", List(("x", Trees.Ident("x", _)), ("y", Trees.Ident("y", _))), _) => ()
      case other => fail(s"expected Point { x: x, y: y }, got $other")

  test("M5: use group import `use a.b.{X, Y}`"):
    single(parseClean("use std.io.{Console, FileSystem}\n")) match
      case u: Trees.UseDecl =>
        assertEquals(u.path, List("std", "io"))
        assertEquals(u.selectors, List("Console", "FileSystem"))
      case other => fail(s"expected UseDecl, got $other")

  test("M5: leading `+` continues a left-associative arithmetic chain"):
    onlyFnBody(parseClean("fn f(a: u64, b: u64, c: u64) -> u64 =\n    a\n    + b\n    + c\n")) match
      case Trees.Block(
            List(
              Trees.BinOp(
                Trees.BinOperator.Add,
                Trees.BinOp(Trees.BinOperator.Add, Trees.Ident("a", _), Trees.Ident("b", _), _),
                Trees.Ident("c", _),
                _
              )
            ),
            _
          ) => ()
      case other => fail(s"expected (a + b) + c, got $other")

  test("M5: bare-name single-ctor pattern `BoundingBox(mn, mx)`"):
    onlyFnBody(parseClean("fn f(b: BoundingBox) -> u64 = match b:\n    BoundingBox(mn, mx) => 0\n")) match
      case Trees.MatchExpr(
            Trees.Ident("b", _),
            List(
              Trees.MatchCase(
                Trees.DataVariantPat(
                  None,
                  "BoundingBox",
                  Some(List(Trees.BinderPat("mn", _), Trees.BinderPat("mx", _))),
                  _
                ),
                None,
                _,
                _
              )
            ),
            _
          ) => ()
      case other => fail(s"expected an unqualified BoundingBox(mn, mx) pattern, got $other")

  test("M5: handle on a parenthesised do-block whose lambdas nest two deep"):
    /** A multi-line lambda body inside a multi-line lambda body inside a do-block inside the handle's
      * parenthesised subject; the `)` at the outer indent closes them all, and the handle keeps its clause.
      */
    val body = onlyFnBody(parseClean(
      """fn main() -> () =
        |    handle (do:
        |        outer(() ->
        |            inner(() ->
        |                a
        |                b
        |            , 256)
        |        )
        |    ):
        |        Op.op(x) => resume(())
        |""".stripMargin
    ))
    body match
      case Trees.Block(List(Trees.HandleExpr(Trees.DoExpr(List(outer), _), List(clause), None, _)), _) =>
        outer match
          case Trees.Apply(
                Trees.Ident("outer", _),
                List(
                  Trees.LambdaExpr(
                    Nil,
                    Trees.Block(
                      List(
                        Trees.Apply(
                          Trees.Ident("inner", _),
                          List(
                            Trees.LambdaExpr(Nil, Trees.Block(List(Trees.Ident("a", _), Trees.Ident("b", _)), _), _),
                            IntValue(256)
                          ),
                          _
                        )
                      ),
                      _
                    ),
                    _
                  )
                ),
                _
              ) => ()
          case other => fail(s"expected outer(() -> inner(() -> a; b, 256)), got $other")
        clause match
          case Trees.OperationClause(
                "Op",
                "op",
                List(Trees.BinderPat("x", _)),
                Trees.Resume(Some(_: Trees.UnitLit), _),
                _,
                _
              ) =>
            ()
          case other => fail(s"expected Op.op(x) => resume(()), got $other")
      case other => fail(s"expected handle (do: outer(...)) with one clause, got $other")

  test("MatchCaseList and HandlerClauseList: one case or clause on the `:` line"):
    val items = topItems(parseClean(
      """fn f(x: u64) -> u64 =
        |    let y = match x: _ => 0
        |    let z = g(match y: 1 => 2, handle h(): return(v) => v)
        |    if z == 0: match z: _ => 1 else: handle k(): Fail.fail(e) => 3
        |    [match z: _ => 4, 5].size()
        |fn g(x: u64) -> u64 = match x: n => n
        |""".stripMargin
    ))
    items match
      case List(f: Trees.FnDecl, g: Trees.FnDecl) =>
        f.body match
          case Some(Trees.Block(List(Trees.LetExpr(_, m: Trees.MatchExpr, _), Trees.LetExpr(_, call, _), _, _), _)) =>
            assertEquals(m.cases.length, 1)
            call match
              case Trees.Apply(_, List(_: Trees.MatchExpr, h: Trees.HandleExpr), _) => assert(h.returnClause.isDefined)
              case other => fail(s"expected `g` at a match and a handle, got $other")
          case other => fail(s"expected a block of four statements, got $other")
        g.body match
          case Some(m: Trees.MatchExpr) => assertEquals(m.cases.length, 1)
          case other                    => fail(s"expected a match, got $other")
      case other => fail(s"expected two functions, got $other")

  test("MatchCaseList and HandlerClauseList: a second case or clause on the line, or below it, is one P001 at it"):
    List(
      ("    let y = match x: 1 => 0 _ => 2\n", "case", 50),
      ("    let y = match x: 1 => 0\n        _ => 2\n", "case", 58),
      ("    let y = handle h(): Fail.fail(e) => 0 return(v) => v\n", "clause", 64)
    ).foreach { (body, member, at) =>
      val pr = parseResult("fn f(x: u64) -> u64 =\n" + body + "    y\nfn after() -> u64 = 0\n")
      assertEquals(errorsAt(pr), List((DiagCode.P001, at)), body)
      assert(pr.diagnostics.head.message.contains("one-line body"), pr.diagnostics.toString)
      assert(pr.diagnostics.head.suggestion.exists(_.contains(s"holds one $member")), pr.diagnostics.toString)
      topItems(pr) match
        case List(f: Trees.FnDecl, a: Trees.FnDecl) =>
          assertEquals(a.sig.name, "after", body)
          f.body match
            case Some(Trees.Block(stmts, _)) => assertEquals(stmts.length, 2, body)
            case other                       => fail(s"expected a block, got $other")
        case other => fail(s"expected two functions, got $other")
    }

  test("MatchCaseList: the skip after a second case stops at the `,` the enclosing call waits for"):
    val pr = parseResult("fn f(x: u64) -> u64 = g(match x: 1 => 0 _ =>\n    2, 3)\nfn after() -> u64 = 0\n")

    /** The skipped block's indent level closes at the call's `)` (grammar A.3), so nothing is owed at top level. */
    assertEquals(errorsAt(pr), List((DiagCode.P001, 40)))
    topItems(pr) match
      case List(Trees.FnDecl(_, _, _, _, _, Some(Trees.Apply(_, args, _)), _), a: Trees.FnDecl) =>
        assertEquals((args.length, a.sig.name), (2, "after"))
      case other => fail(s"expected `f` calling `g` at two arguments, then `after`, got $other")

  test("Trees.subtrees reaches a parameter's type and default and a `cap` type's specification"):
    val all = Trees.subtrees(parseClean("fn f(x: cap extends Show = g(1)) -> u64 = 0\n").tree)
    assert(all.exists { case Trees.Apply(Trees.Ident("g", _), _, _) => true; case _ => false }, all)
    assert(all.exists { case Trees.CapRef("Show", _, _) => true; case _ => false }, all)

  test("a `match` or `handle` with no case is one P001 at its `:`; a one-line case may end before the `if`'s `:`"):
    val empty = List(
      "fn f(x: u64) -> u64 = match x:\nfn g() -> u64 = 0\n",
      "fn f() -> u64 =\n    handle 3:\n    0\n",
      "fn f(x: bool) -> u64 = if x: match x: else: 2\n",
      "fn f(x: u64) -> u64 = g(match x:, 1)\n"
    )
    for src <- empty do
      val keyword = src.indexOf(if src.contains("match") then "match" else "handle")
      assertEquals(errorsAt(parseResult(src)), List((DiagCode.P001, src.indexOf(":", keyword))), src)
    parseClean("fn f(x: bool) -> u64 = if match x: _ => true: 1 else: 2\n")

  /** A short shape of `t`: calls by name and arguments, blocks by their parts, anything else by its class. */
  private def shape(t: Tree): String = t match
    case Trees.Apply(Trees.Ident(f, _), args, _) => args.map(shape).mkString(s"$f(", ", ", ")")
    case Trees.MatchExpr(_, cases, _)            => cases.map(shape).mkString("match[", "; ", "]")
    case Trees.MatchCase(p, _, body, _)          => s"${shape(p)} => ${shape(body)}"
    case Trees.IfExpr(_, a, b, _)                => s"if[${shape(a)}; ${shape(b)}]"
    case Trees.HandleExpr(_, ops, ret, _)        =>
      (ops.map(o => s"${o.effect}.${o.op}/${o.params.length} => ${shape(o.body)}") ++
        ret.map(r => s"return => ${shape(r.body)}"))
        .mkString("handle[", "; ", "]")
    case Trees.LambdaExpr(ps, body, _)           => s"(${ps.length}) -> ${shape(body)}"
    case Trees.Block(stmts, _)                   => stmts.map(shape).mkString("{", "; ", "}")
    case Trees.StructLit(n, fs, _)               => s"$n{${fs.map(_._1).mkString(",")}}"
    case Trees.StructDestructurePat(n, fs, _, _) => s"$n{${fs.map(_._1).mkString(",")}}"
    case Trees.TupleExpr(es, _)                  => s"tuple/${es.length}"
    case d: Trees.FnDecl                         => s"fn ${d.sig.name}"
    case other                                   => other.getClass.getSimpleName

  /** Grammar A.3: each `stmt` (a block that ends at a `,` or closing bracket of a call) is followed by a second
    * statement of the same body, and its call has the expected shape.
    */
  test("grammar A.3: a block that ends at a `,` or `)` of a call takes its indent levels along"):
    val cases = List(
      "    f(match x:\n        0 => x is Pair of (A, B)\n        _ => x is Pair of (A, B), y)\n" ->
        "f(match[LiteralPat => Ascribed; WildcardPat => Ascribed], Ident)",
      "    f(match x:\n        _ => (1, 2), y)\n" -> "f(match[WildcardPat => tuple/2], Ident)",
      "    f(match x:\n        _ => h(1, 2), y)\n" -> "f(match[WildcardPat => h(IntLit, IntLit)], Ident)",
      "    f(match x:\n        _ => P { a: 1, b: 2 }, y)\n" -> "f(match[WildcardPat => P{a,b}], Ident)",
      "    f(match x:\n        0 => 1\n        P { a, b } => a, y)\n" ->
        "f(match[LiteralPat => IntLit; P{a,b} => Ident], Ident)",
      "    f(match x:\n        _ => (a, b) -> a, y)\n" -> "f(match[WildcardPat => (2) -> Ident], Ident)",
      "    f(handle h(1):\n        return(v) => v\n        Eff.op(a, b) => a, y)\n" ->
        "f(handle[Eff.op/2 => Ident; return => Ident], Ident)",
      "    f(if c:\n        1\n    else:\n        2, y)\n" -> "f(if[{IntLit}; {IntLit}], Ident)",
      "    f(g(match x:\n        _ => 1), y)\n" -> "f(g(match[WildcardPat => IntLit]), Ident)",
      "    f(match g(1):\n        1 => \"one\"\n        _ => \"other\")\n" ->
        "f(match[LiteralPat => StringLit; WildcardPat => StringLit])",
      "    g(match x:\n        _ => 1, 2)\n" -> "g(match[WildcardPat => IntLit], IntLit)",
      "    g(match x:\n        _ => 1\n    , 2)\n" -> "g(match[WildcardPat => IntLit], IntLit)",
      "    f(match x:\n        0 => 1\n        _ => 2, match c:\n        true => 3\n        _ => 4)\n" ->
        "f(match[LiteralPat => IntLit; WildcardPat => IntLit], match[LiteralPat => IntLit; WildcardPat => IntLit])",
      "    f(h(match x:\n        _ => 1), [match x:\n        _ => 2])\n" ->
        "f(h(match[WildcardPat => IntLit]), ListExpr)",
      "    f(g((x) ->\n        match x:\n            _ => 1))\n" -> "f(g((1) -> {match[WildcardPat => IntLit]}))",
      "    f(match x:\n        _ =>\n            fn id<A, B>(a: A, b: B) -> A = a\n            id(1, 2), y)\n" ->
        "f(match[WildcardPat => {fn id; id(IntLit, IntLit)}], Ident)",
      "    f(match x:\n        _ =>\n            fn id<A,\n                B, C>(a: A, b: B, c: C) -> A = a\n            id(1, 2, 3), y)\n" ->
        "f(match[WildcardPat => {fn id; id(IntLit, IntLit, IntLit)}], Ident)",
      "    f(match x:\n        _ => 1\n        , 2)\n" -> "f(match[WildcardPat => IntLit], IntLit)",
      "    f((a) ->\n        match a:\n            _ => 1\n        )\n" -> "f((1) -> {match[WildcardPat => IntLit]})"
    )
    for (stmt, expected) <- cases do
      onlyFnBody(parseClean("fn m(x: u8, c: bool) -> () =\n" + stmt + "    g(\"after\")\n")) match
        case Trees.Block(List(first, second), _) =>
          assertEquals((shape(first), shape(second)), (expected, "g(StringLit)"), stmt)
        case other => fail(s"expected two statements for\n$stmt\ngot $other")
