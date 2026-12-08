package fixed.parsing

import fixed.ast.Trees
import munit.FunSuite

/** Parser: corpus-triage regressions. */
class ParserTriageSuite extends FunSuite with ParserTestSupport:

  test("triage: `()` accepted as `of` argument (UnitType)"):
    single(parseClean("fn f(action: M is Monad of ()) -> M of () = action\n")) match
      case Trees.FnDecl(
            _,
            _,
            List(
              Trees.FnParam(
                "action",
                Trees.NamedAlias("M", List(Trees.CapRef("Monad", Some(_: Trees.UnitType), _)), _),
                None,
                _
              )
            ),
            Some(Trees.TypeRef("M", Some(_: Trees.UnitType), _)),
            _,
            _,
            _
          ) => ()
      case other => fail(s"expected `Monad of ()` and `M of ()`, got $other")

  test("triage: leading `.` on a continuation line (chained method call)"):
    val src =
      """fn f(s: String) -> String =
        |    s.concat("a")
        |     .concat("b")
        |     .concat("c")
        |""".stripMargin
    onlyFnBody(parseClean(src)) match
      case Trees.Block(
            List(
              Trees.MethodCall(
                Trees.MethodCall(
                  Trees.MethodCall(Trees.Ident("s", _), "concat", Some(List(Trees.StringLit("a", _))), _),
                  "concat",
                  Some(List(Trees.StringLit("b", _))),
                  _
                ),
                "concat",
                Some(List(Trees.StringLit("c", _))),
                _
              )
            ),
            _
          ) => ()
      case other => fail(s"expected one left-nested concat chain, got $other")

  test("triage: leading `|>` on a continuation line (pipeline)"):
    val src =
      """fn f(xs: List of u64) -> List of u64 =
        |    xs.find((x) -> x == 0)
        |        |> map((x) -> x + 1)
        |""".stripMargin
    onlyFnBody(parseClean(src)) match
      case Trees.Block(
            List(
              Trees.Pipe(
                Trees.MethodCall(Trees.Ident("xs", _), "find", Some(List(_: Trees.LambdaExpr)), _),
                Trees.Apply(Trees.Ident("map", _), List(_: Trees.LambdaExpr), _),
                _
              )
            ),
            _
          ) => ()
      case other => fail(s"expected Pipe(xs.find(…), map(…)), got $other")

  test("triage: multi-line lambda body inside an arg list closes at the outer comma"):
    val src =
      """fn f() -> u64 = call(
        |    (value) ->
        |        target.fold(
        |            () -> a,
        |            () -> b,
        |        ),
        |    () -> c,
        |)
        |""".stripMargin
    onlyFnBody(parseClean(src)) match
      case Trees.Apply(
            Trees.Ident("call", _),
            List(
              Trees.LambdaExpr(
                List(Trees.LambdaParam("value", None, None, _)),
                Trees.Block(
                  List(
                    Trees.MethodCall(
                      Trees.Ident("target", _),
                      "fold",
                      Some(List(
                        Trees.LambdaExpr(Nil, Trees.Ident("a", _), _),
                        Trees.LambdaExpr(Nil, Trees.Ident("b", _), _)
                      )),
                      _
                    )
                  ),
                  _
                ),
                _
              ),
              Trees.LambdaExpr(Nil, Trees.Ident("c", _), _)
            ),
            _
          ) => ()
      case other => fail(s"expected call with two lambdas, the first holding target.fold(…), got $other")

  test("triage: multi-line do-block inside an arg list closes at the outer comma"):
    /** The `do:` opens on the lambda's line; its block ends at the `,` after `step2(x)`, so `call` gets two
      * lambda arguments. (Example 06 writes the `do:` on the line below the lambda's `->`.)
      */
    val src =
      """fn f() -> u64 = call(
        |    (head) -> do:
        |        x <- step1
        |        step2(x),
        |    () -> c,
        |)
        |""".stripMargin
    onlyFnBody(parseClean(src)) match
      case Trees.Apply(
            Trees.Ident("call", _),
            List(
              Trees.LambdaExpr(
                List(Trees.LambdaParam("head", None, None, _)),
                Trees.DoExpr(
                  List(
                    Trees.DoBind(Trees.BinderPat("x", _), Trees.Ident("step1", _), _),
                    Trees.Apply(Trees.Ident("step2", _), List(Trees.Ident("x", _)), _)
                  ),
                  _
                ),
                _
              ),
              Trees.LambdaExpr(Nil, Trees.Ident("c", _), _)
            ),
            _
          ) => ()
      case other => fail(s"expected call with a do-lambda and () -> c, got $other")

  test("triage: nested `fn` declaration in a block"):
    onlyFnBody(parseClean("fn outer(x: u64) -> u64 =\n    fn inner(y: u64) -> u64 = y + 1\n    inner(x)\n")) match
      case Trees.Block(
            List(
              Trees.FnDecl("inner", _, _, _, _, _, _),
              Trees.Apply(Trees.Ident("inner", _), List(Trees.Ident("x", _)), _)
            ),
            _
          ) => ()
      case other => fail(s"expected the nested fn inner then inner(x), got $other")
