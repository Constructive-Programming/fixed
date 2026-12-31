package fixed.parsing

import fixed.ast.{Tree, Trees}
import fixed.diagnostics.DiagCode
import munit.FunSuite

/** Parser: declarations (effect, satisfies, match cases, type alias, cap, data) and the one-line body and
  * line-end rules.
  */
class ParserDeclSuite extends FunSuite with ParserTestSupport:

  /** The `match` that is the body of the only `fn` in `src`, which has no diagnostics. */
  private def fnMatch(src: String): Trees.MatchExpr = onlyFnBody(parseClean(src)) match
    case m: Trees.MatchExpr => m
    case other              => fail(s"expected a fn whose body is a match, got $other")

  test("M4.6: simple effect with one op"):
    single(parseClean("effect Fail of E:\n    fn fail(error: E) -> !\n")) match
      case Trees.EffectDecl(
            false,
            "Fail",
            List(Trees.TypeRef("E", None, _)),
            List(
              Trees.InstanceMethod(
                "fail",
                Nil,
                List(Trees.FnParam("error", Trees.TypeRef("E", None, _), None, _)),
                Some(_: Trees.NeverType),
                None,
                None,
                _
              )
            ),
            _
          ) => ()
      case other => fail(s"expected effect Fail of E with `fail(error: E) -> !`, got $other")

  test("M4.6: linear effect"):
    single(parseClean("linear effect File:\n    fn open(path: String) -> ()\n")) match
      case Trees.EffectDecl(true, "File", Nil, List(Trees.InstanceMethod("open", _, _, _, _, _, _)), _) => ()
      case other => fail(s"expected linear effect File with op `open`, got $other")

  test("M4.6: an effect op may omit its parameter list"):
    single(parseClean("effect Channel of A:\n    fn send(value: A) -> ()\n    fn receive -> A\n")) match
      case Trees.EffectDecl(
            false,
            "Channel",
            List(Trees.TypeRef("A", None, _)),
            List(
              Trees.InstanceMethod(
                "send",
                Nil,
                List(Trees.FnParam("value", Trees.TypeRef("A", None, _), None, _)),
                Some(_: Trees.UnitType),
                None,
                None,
                _
              ),
              Trees.InstanceMethod("receive", Nil, Nil, Some(Trees.TypeRef("A", None, _)), None, None, _)
            ),
            _
          ) => ()
      case other => fail(s"expected effect Channel of A with `send` and a parameterless `receive -> A`, got $other")

  test("M4.5: simple satisfies with constructor mappings"):
    single(parseClean("Maybe satisfies Optional:\n    Just as some\n    Nothing as none\n")) match
      case Trees.SatisfiesDecl(
            "Maybe",
            Trees.CapRef("Optional", None, _),
            List(Trees.ConstructorMapping("Just", "some", _), Trees.ConstructorMapping("Nothing", "none", _)),
            _
          ) => ()
      case other => fail(s"expected Maybe satisfies Optional with two constructor mappings, got $other")

  test("`Self` in the type of a field is the data type with its own parameters, `Self of B` with `B` for the last"):
    def shape(t: Tree): String =
      val name = t match
        case Trees.TypeRef(n, _, _)    => n
        case Trees.PrimitiveType(n, _) => n
        case other                     => other.getClass.getSimpleName
      Trees.children(t).map(shape).mkString(s"$name(", ", ", ")")
    def field(of: String, t: String): String =
      single(parseClean(s"data D$of:\n    V(x: $t)\n")) match
        case d: Trees.DataDecl => d.variants.flatMap(_.fields).map(f => shape(f.typeAnn)).mkString
        case other             => fail(s"expected a data type, got $other")
    List(
      ("", "Self", "D"),
      (" of T", "List of Self", "List of (D of T)"),
      (" of T", "Self of u64", "D of u64"),
      (" of (n: u64, A is Ord, B)", "Self -> u8", "(D of (n, A, B)) -> u8"),
      (" of (A, B)", "Self of (B, A)", "D of (B, A)"),
      (" of (A, B)", "Self of u8", "D of (A, u8)"),
      (" of (A, n: u64)", "Self of u8", "D of (u8, n)")
    ).foreach((of, self, full) => assertEquals(field(of, self), field(of, full), self))

  test("M4.5: satisfies with `Self as` and `impossible as`"):
    single(parseClean("u64 satisfies Optional of Self:\n    Self as some\n    impossible as none\n")) match
      case Trees.SatisfiesDecl(
            "u64",
            Trees.CapRef("Optional", Some(Trees.SelfType(None, _)), _),
            List(Trees.SelfMapping("some", _), Trees.ImpossibleMapping("none", _)),
            _
          ) => ()
      case other => fail(s"expected u64 satisfies Optional of Self with `Self as` then `impossible as`, got $other")

  test("M4.5: satisfies with method override"):
    val src =
      """Maybe satisfies Optional:
        |    fn isDefined = match self:
        |        Maybe.Nothing => false
        |        _ => true
        |""".stripMargin
    single(parseClean(src)) match
      case Trees.SatisfiesDecl(
            "Maybe",
            Trees.CapRef("Optional", None, _),
            List(Trees.InstanceMethod("isDefined", Nil, Nil, None, None, Some(m: Trees.MatchExpr), _)),
            _
          ) =>
        m match
          case Trees.MatchExpr(
                Trees.Ident("self", _),
                List(
                  Trees.MatchCase(
                    Trees.DataVariantPat(Some("Maybe"), "Nothing", None, _),
                    None,
                    Trees.BoolLit(false, _),
                    _
                  ),
                  Trees.MatchCase(Trees.WildcardPat(_), None, Trees.BoolLit(true, _), _)
                ),
                _
              ) => ()
          case other => fail(s"expected a two-case match on self, got $other")
      case other => fail(s"expected Maybe satisfies Optional with method isDefined, got $other")

  test("M4.5: empty satisfies (no body)"):
    single(parseClean("Maybe satisfies Optional\n")) match
      case Trees.SatisfiesDecl("Maybe", Trees.CapRef("Optional", None, _), Nil, _) => ()
      case other => fail(s"expected empty SatisfiesDecl, got $other")

  test("M4.4: simple match on unit data variants"):
    fnMatch("fn f(x: Direction) -> u64 = match x:\n    Direction.North => 1\n    Direction.South => 2\n") match
      case Trees.MatchExpr(
            Trees.Ident("x", _),
            List(
              Trees.MatchCase(Trees.DataVariantPat(Some("Direction"), "North", None, _), None, IntValue(1), _),
              Trees.MatchCase(Trees.DataVariantPat(Some("Direction"), "South", None, _), None, IntValue(2), _)
            ),
            _
          ) => ()
      case other => fail(s"expected cases Direction.North and Direction.South without fields, got $other")

  test("M4.4: constructor case then wildcard case"):
    fnMatch("fn f(x: Maybe of u64) -> u64 = match x:\n    Maybe.Just(v) => v\n    _ => 0\n").cases match
      case List(
            Trees.MatchCase(
              Trees.DataVariantPat(Some("Maybe"), "Just", Some(List(Trees.BinderPat("v", _))), _),
              None,
              Trees.Ident("v", _),
              _
            ),
            Trees.MatchCase(Trees.WildcardPat(_), None, IntValue(0), _)
          ) => ()
      case other => fail(s"expected Maybe.Just(v) then _, got $other")

  test("M4.4: or-pattern flattens left-associatively"):
    val src =
      "fn f(x: Direction) -> u64 = match x:\n    Direction.North | Direction.South | Direction.East => 1\n    _ => 0\n"
    fnMatch(src).cases.head.pattern match
      case Trees.OrPat(
            Trees.OrPat(
              Trees.DataVariantPat(Some("Direction"), "North", None, _),
              Trees.DataVariantPat(Some("Direction"), "South", None, _),
              _
            ),
            Trees.DataVariantPat(Some("Direction"), "East", None, _),
            _
          ) => ()
      case other => fail(s"expected OrPat(OrPat(North, South), East), got $other")

  test("M4.4: guard clause"):
    fnMatch("fn f(x: u64) -> u64 = match x:\n    n if n == 0 => 1\n    _ => 0\n").cases match
      case List(
            Trees.MatchCase(
              Trees.BinderPat("n", _),
              Some(Trees.BinOp(Trees.BinOperator.Eq, Trees.Ident("n", _), IntValue(0), _)),
              _,
              _
            ),
            Trees.MatchCase(Trees.WildcardPat(_), None, _, _)
          ) => ()
      case other => fail(s"expected a guard `n == 0` on the first case only, got $other")

  test("M4.4: case with multi-line block body"):
    val src =
      """fn f(x: Direction) -> u64 = match x:
        |    Direction.North =>
        |        let y = 1
        |        y + 1
        |    _ => 0
        |""".stripMargin
    fnMatch(src).cases.head.body match
      case Trees.Block(
            List(
              Trees.LetExpr(Trees.BinderPat("y", _), IntValue(1), _),
              Trees.BinOp(Trees.BinOperator.Add, Trees.Ident("y", _), IntValue(1), _)
            ),
            _
          ) => ()
      case other => fail(s"expected Block(let y = 1, y + 1), got $other")

  test("M4.3: simple chain alias"):
    single(parseClean("type Collection = Sequencing + Functor + Folding\n")) match
      case Trees.TypeAlias("Collection", Nil, Trees.IsBound(caps, _), _) =>
        assertEquals(caps.collect { case Trees.CapRef(n, None, _) => n }, List("Sequencing", "Functor", "Folding"))
      case other => fail(s"expected TypeAlias with an IsBound chain, got $other")

  test("M4.3: single-cap alias is unwrapped"):
    single(parseClean("type Foo = Functor\n")) match
      case Trees.TypeAlias("Foo", Nil, Trees.CapRef("Functor", None, _), _) => ()
      case other => fail(s"expected TypeAlias with a single CapRef rhs, got $other")

  test("M4.3: parameterised alias with refinement call"):
    single(parseClean("type PortRange(min: u16, max: u16) = u16 + between(min, max)\n")) match
      case Trees.TypeAlias(
            "PortRange",
            List(
              Trees.FnParam("min", Trees.PrimitiveType("u16", _), None, _),
              Trees.FnParam("max", Trees.PrimitiveType("u16", _), None, _)
            ),
            Trees.IsBound(
              List(
                Trees.PrimitiveType("u16", _),
                Trees.RefinementCall("between", List(Trees.Ident("min", _), Trees.Ident("max", _)), _)
              ),
              _
            ),
            _
          ) => ()
      case other => fail(s"expected TypeAlias with `u16 + between(min, max)`, got $other")

  test("M4.2: cap with instance and static methods"):
    val src =
      """cap Sequencing:
        |    fn head -> is Optional of Part
        |    fn tail -> Self
        |    Self.fn cons(h: Part, t: Self) -> Self
        |""".stripMargin
    single(parseClean(src)) match
      case Trees.CapDecl(
            "Sequencing",
            Nil,
            Nil,
            Nil,
            List(
              Trees.InstanceMethod("head", _, Nil, _, _, _, _),
              Trees.InstanceMethod("tail", _, Nil, _, _, _, _),
              sm @ Trees.StaticMethod("cons", _, _, _, _, _, _)
            ),
            _
          ) =>
        assertEquals(sm.params.map(_.name), List("h", "t"))
      case other => fail(s"expected cap Sequencing with head, tail and static cons, got $other")

  test("M4.2: cap extends another cap"):
    single(parseClean("cap Optional extends Functor + Folding:\n    fn isDefined -> Boolean\n")) match
      case Trees.CapDecl(
            "Optional",
            Nil,
            Nil,
            List(Trees.CapRef("Functor", None, _), Trees.CapRef("Folding", None, _)),
            List(Trees.InstanceMethod("isDefined", Nil, Nil, Some(Trees.TypeRef("Boolean", None, _)), None, None, _)),
            _
          ) => ()
      case other => fail(s"expected cap Optional extends Functor + Folding with isDefined, got $other")

  test("M4.2: cap of-clause with multiple type params"):
    single(parseClean("cap Sized of (Part, Size is Numeric):\n    fn size -> Size\n")) match
      case Trees.CapDecl(
            "Sized",
            Nil,
            List(Trees.TypeRef("Part", None, _), Trees.NamedAlias("Size", List(Trees.CapRef("Numeric", None, _)), _)),
            _,
            _,
            _
          ) => ()
      case other => fail(s"expected cap Sized of (Part, Size is Numeric), got $other")

  test("M4.2: empty cap (no `:` body)"):
    single(parseClean("cap Locked\n")) match
      case Trees.CapDecl("Locked", Nil, Nil, Nil, Nil, _) => ()
      case other                                          => fail(s"expected single empty CapDecl, got $other")

  test("M4.2: prop declaration in cap body"):
    single(parseClean("cap Sorted:\n    prop sorted: true\n")) match
      case Trees.CapDecl("Sorted", _, _, _, List(Trees.PropDecl("sorted", Trees.BoolLit(true, _), _, false)), _) => ()
      case other => fail(s"expected cap Sorted with `prop sorted: true`, got $other")

  test("P7.7: `assume prop` in cap, data and satisfies bodies; `assume` stays an identifier elsewhere"):
    val src =
      """cap Sorted:
        |    assume prop sorted: true
        |data D:
        |    A
        |    assume prop d: true
        |D satisfies Sorted:
        |    assume prop s: true
        |fn pos() -> cap of u64 =
        |    assume prop p: Self > 0
        |fn f(assume: u8) -> u8 =
        |    assume + 1
        |""".stripMargin
    val items = topItems(parseClean(src))
    val props = items.flatMap(Trees.subtrees).collect { case p: Trees.PropDecl => p }
    assertEquals(props.map(p => (p.name, p.assumed)), List("sorted" -> true, "d" -> true, "s" -> true, "p" -> true))
    assertEquals(props.head.span.start, src.indexOf("assume prop sorted"), "the span starts at `assume`")
    val body = items.last match
      case f: Trees.FnDecl => f.body
      case other           => fail(s"expected fn f, got $other")
    assert(
      body.exists(b =>
        Trees.subtrees(b).exists {
          case Trees.BinOp(Trees.BinOperator.Add, Trees.Ident("assume", _), _, _) => true; case _ => false
        }
      ),
      body
    )

  test("M4.1: simple unit-only enum"):
    single(parseClean("data Direction:\n    North\n    South\n    East\n    West\n")) match
      case Trees.DataDecl("Direction", Nil, vs, Nil, _) =>
        assertEquals(vs.map(v => (v.name, v.fields)), List("North", "South", "East", "West").map((_, Nil)))
      case other => fail(s"expected single DataDecl, got $other")

  test("M4.1: mixed-variants with fields and capability constraints"):
    single(parseClean("data Color:\n    Red\n    Green\n    RGB(red: N is Numeric, green: N, blue: N)\n")) match
      case Trees.DataDecl(
            "Color",
            Nil,
            List(
              Trees.DataVariant("Red", Nil, _),
              Trees.DataVariant("Green", Nil, _),
              Trees.DataVariant(
                "RGB",
                List(
                  Trees.FieldDecl("red", Trees.NamedAlias("N", List(Trees.CapRef("Numeric", None, _)), _), None, _),
                  Trees.FieldDecl("green", Trees.TypeRef("N", None, _), None, _),
                  Trees.FieldDecl("blue", Trees.TypeRef("N", None, _), None, _)
                ),
                _
              )
            ),
            Nil,
            _
          ) => ()
      case other => fail(s"expected Red, Green and RGB(red: N is Numeric, green: N, blue: N), got $other")

  test("M4.1: of-clause with single type param"):
    single(parseClean("data Maybe of A:\n    Just(value: A)\n    Nothing\n")) match
      case Trees.DataDecl("Maybe", List(Trees.TypeRef("A", None, _)), vs, Nil, _) =>
        assertEquals(vs.map(_.name), List("Just", "Nothing"))
      case other => fail(s"expected data Maybe of A, got $other")

  test("M4.1: of-clause with paren tuple of type params"):
    single(parseClean("data Tagged of (Tag, Value):\n    Tagged(value: Value)\n")) match
      case Trees.DataDecl("Tagged", List(Trees.TypeRef("Tag", None, _), Trees.TypeRef("Value", None, _)), _, _, _) => ()
      case other => fail(s"expected data Tagged of (Tag, Value), got $other")

  test("M4.1: single-ctor sugar"):
    single(parseClean("data Config(host: String, port: u16, debug: bool)\n")) match
      case Trees.DataDecl(
            "Config",
            Nil,
            List(
              Trees.DataVariant(
                "Config",
                List(
                  Trees.FieldDecl("host", Trees.TypeRef("String", None, _), None, _),
                  Trees.FieldDecl("port", Trees.PrimitiveType("u16", _), None, _),
                  Trees.FieldDecl("debug", Trees.PrimitiveType("bool", _), None, _)
                ),
                _
              )
            ),
            Nil,
            _
          ) => ()
      case other => fail(s"expected data Config with one variant Config, got $other")

  test("M4.1: of-clause with OfValueParam (named value param + default)"):
    single(parseClean("data Bounded of (N is Numeric, lo: N = 0, hi: N = 10):\n    Bounded(value: N)\n")) match
      case Trees.DataDecl(
            "Bounded",
            List(
              Trees.NamedAlias("N", List(Trees.CapRef("Numeric", None, _)), _),
              Trees.FnParam("lo", Trees.TypeRef("N", None, _), Some(IntValue(0)), _),
              Trees.FnParam("hi", Trees.TypeRef("N", None, _), Some(IntValue(10)), _)
            ),
            _,
            _,
            _
          ) => ()
      case other => fail(s"expected of (N is Numeric, lo: N = 0, hi: N = 10), got $other")

  test("M4.1: recursive references in fields"):
    single(parseClean("data Nat:\n    Zero\n    Succ(pred: Nat)\n")) match
      case Trees.DataDecl(
            "Nat",
            Nil,
            List(
              Trees.DataVariant("Zero", Nil, _),
              Trees.DataVariant("Succ", List(Trees.FieldDecl("pred", Trees.TypeRef("Nat", None, _), None, _)), _)
            ),
            Nil,
            _
          ) => ()
      case other => fail(s"expected Zero and Succ(pred: Nat), got $other")

  test("Rule 7.1.b: one member on the `:` line"):
    val src =
      """data One: Only
        |cap Named: fn name -> String
        |effect Abort: fn abort() -> !
        |Box satisfies Show: fn show = "box"
        |Box satisfies Named: fn name =
        |    "box"
        |""".stripMargin
    topItems(parseClean(src)) match
      case List(
            Trees.DataDecl("One", Nil, List(Trees.DataVariant("Only", Nil, _)), Nil, _),
            Trees.CapDecl(
              "Named",
              Nil,
              Nil,
              Nil,
              List(Trees.InstanceMethod("name", Nil, Nil, Some(Trees.TypeRef("String", None, _)), None, None, _)),
              _
            ),
            Trees.EffectDecl(
              false,
              "Abort",
              Nil,
              List(Trees.InstanceMethod("abort", Nil, Nil, Some(_: Trees.NeverType), None, None, _)),
              _
            ),
            Trees.SatisfiesDecl(
              "Box",
              _,
              List(Trees.InstanceMethod("show", _, _, _, _, Some(Trees.StringLit("box", _)), _)),
              _
            ),
            Trees.SatisfiesDecl(
              "Box",
              _,
              List(
                Trees.InstanceMethod("name", _, _, _, _, Some(Trees.Block(List(Trees.StringLit("box", _)), _)), _)
              ),
              _
            )
          ) => ()
      case other => fail(s"expected data, cap, effect and two satisfies, got $other")

  test("Rule 7.1.b: several members on one line, or more below one, are one P001 at what follows the first member"):
    List(
      ("data Two: A B\n", 12, List("A")),
      ("data Two: A, B\n", 11, List("A")),
      ("effect E: fn a() -> () fn b() -> ()\n", 23, List("a")),
      ("effect E: fn a() -> ()\n    fn b() -> ()\n", 27, List("a")),
      ("Box satisfies Show: fn show = \"box\"\n    fn debug -> String =\n        \"b\"\n", 40, List("show"))
    ).foreach { (src, at, members) =>
      val pr = parseResult(src + "data After: A\n")
      assertEquals(errorsAt(pr), List((DiagCode.P001, at)), src)
      assert(pr.diagnostics.head.message.contains("one-line body"), pr.diagnostics.toString)
      val names = topItems(pr) match
        case List(d: Trees.DataDecl, Trees.DataDecl("After", _, _, _, _))   => d.variants.map(_.name)
        case List(e: Trees.EffectDecl, Trees.DataDecl("After", _, _, _, _)) =>
          e.members.collect { case m: Trees.FnLike => m.name }
        case List(s: Trees.SatisfiesDecl, Trees.DataDecl("After", _, _, _, _)) =>
          s.mappings.collect { case m: Trees.FnLike => m.name }
        case other => fail(s"expected a declaration then data After, got $other")
      assertEquals(names, members, src)
    }

  test("Rule 7.1.b: a `:` with no member is one P013 at the next line"):
    val pr = parseResult("data X:\ndata Y: A\n")
    assertEquals(
      pr.diagnostics.map(d => (d.code, d.span.start, d.message)),
      List((DiagCode.P013, 8, "expected a variant name or `prop`, got Newline"))
    )
    topItems(pr) match
      case List(
            Trees.DataDecl("X", Nil, Nil, Nil, _),
            Trees.DataDecl("Y", Nil, List(Trees.DataVariant("A", Nil, _)), Nil, _)
          ) =>
        ()
      case other => fail(s"expected an empty data X then data Y with variant A, got $other")

  test("Rule 7.1.a: `data` without a body is an empty type"):
    topItems(parseClean("data Metres\ndata Length of U: Length(v: u64)\n")) match
      case List(Trees.DataDecl("Metres", Nil, Nil, Nil, _), _: Trees.DataDecl) => ()
      case other => fail(s"expected an empty data Metres then data Length, got $other")

  test("`data X = …` and `data X { … }` are one P013 that shows the forms of a data body"):
    List("data X = A | B\n", "data X { a: u64 }\n", "data X of A =\n    | A\n    | B\n").foreach { src =>
      val pr = parseResult(src + "data After: A\n")
      assertEquals(pr.diagnostics.map(_.code), List(DiagCode.P013), src)
      assert(pr.diagnostics.head.message.contains("`:` or `(` after `data X`"), pr.diagnostics.toString)
      assert(pr.diagnostics.head.suggestion.exists(_.contains("`data X(field: T, ...)`")), pr.diagnostics.toString)
      topItems(pr) match
        case List(x: Trees.DataDecl, a: Trees.DataDecl) => assertEquals((x.name, a.name), ("X", "After"), src)
        case other                                      => fail(s"expected two DataDecls, got $other")
    }

  test("a top-level `let` is a constant: a name, its type and its value, `pub` before it if exported"):
    def constants(src: String) =
      topItems(parseClean(src)).collect { case d @ Trees.FnDecl(n, _, Nil, Some(_), None, Some(_), _) =>
        (n, d.isPublic, d.isConstant)
      }
    assertEquals(
      constants("let a: u64 = 1\npub let b: is Folding of u64 =\n    let x = 2\n    [x]\nfn c() -> u64 = 1\n"),
      List(("a", false, true), ("b", true, true), ("c", false, false))
    )
    assertEquals(errorsAt(parseResult("let a = 1\nfn f() -> u64 = 1\n")).headOption, Some((DiagCode.P001, 6)))
    assertEquals(errorsAt(parseResult("let a: u64\nfn f() -> u64 = 1\n")).headOption, Some((DiagCode.P001, 11)))

  test("a declaration ends with its line: a second one on the line, or an indented line below, is one P001"):
    List(
      ("data Metres data Other: A\n", 12),
      ("cap Locked data X: A\n", 11),
      ("fn f() -> u64 = 0 fn g() -> u64 = 1\n", 18),
      ("data Metres\n    A\n", 16)
    ).foreach { (src, at) =>
      val pr = parseResult(src + "data After: A\n")
      assertEquals(errorsAt(pr), List((DiagCode.P001, at)), src)
      assert(pr.diagnostics.head.message.contains("the end of the line after a declaration"), pr.diagnostics.toString)
      topItems(pr) match
        case List(Trees.DataDecl("Metres", Nil, Nil, Nil, _), Trees.DataDecl("After", _, _, _, _))            => ()
        case List(Trees.CapDecl("Locked", Nil, Nil, Nil, Nil, _), Trees.DataDecl("After", _, _, _, _))        => ()
        case List(Trees.FnDecl("f", _, Nil, _, _, Some(IntValue(0)), _), Trees.DataDecl("After", _, _, _, _)) => ()
        case other => fail(s"$src: expected the first declaration then data After, got $other")
    }

  test(
    "after a declaration's own error, the rest of its line is one top-level P002, also when a bracket runs onto the next line"
  ):
    List(
      ("data X(a u64) junk\n", List((DiagCode.P001, 9), (DiagCode.P002, 14))),
      ("fn f() -> u64 = g(\nfn h() -> u64 = 1\n", List((DiagCode.P002, 26)))
    ).foreach { (src, expected) =>
      val pr = parseResult(src + "fn after() -> u64 = 0\n")

      /** Only the end is pinned: the errors inside the unclosed call are its argument list's own. */
      assertEquals(errorsAt(pr).takeRight(expected.length), expected, src)
      assertEquals(errorsAt(pr).count(_._1 == DiagCode.P001), expected.count(_._1 == DiagCode.P001), src)
      assertEquals(topItems(pr).lastOption.collect { case f: Trees.FnDecl => f.sig.name }, Some("after"), src)
    }

  test("Rule 6.2.f: a block summand: the capability, then aliases, exclusions and the short form"):
    single(parseClean("fn f(x: is Stack + {TaskQueue of u8 pop -> popFront, -head, -> one,}) -> u8 = 0\n")) match
      case Trees.FnDecl(_, _, List(p), _, _, _, _) =>
        p.typeAnn match
          case Trees.IsBound(List(_, Trees.AdaptedCap(Trees.CapRef("TaskQueue", Some(_), _), items, _)), _) =>
            assertEquals(
              items.collect { case Trees.AdaptItem(m, n, _, _) => (m, n) },
              List((Some("pop"), Some("popFront")), (Some("head"), None), (None, Some("one")))
            )
          case other => fail(s"expected a block summand, got $other")
      case other => fail(s"expected one fn, got $other")
    single(parseClean("type Q = {Stack push -> add}\n")) match
      case Trees.TypeAlias(_, _, Trees.AdaptedCap(Trees.CapRef("Stack", None, _), List(item), _), _) =>
        assertEquals(item, Trees.AdaptItem(Some("push"), Some("add"), item.span))
      case other => fail(s"expected an alias of a block, got $other")
    single(parseClean("cap Both extends Stack + {TaskQueue -head}\n")) match
      case Trees.CapDecl(
            _,
            _,
            _,
            List(_, Trees.AdaptedCap(_, List(Trees.AdaptItem(Some("head"), None, _, None)), _)),
            _,
            _
          ) => ()
      case other => fail(s"expected a block in extends, got $other")

  test("Rules 6.2.g, 6.2.h: a merge item in a block, and the short form of an equivalence in a satisfaction"):
    single(parseClean("fn f(x: is Sized + {Buffer size == Sized.size, -other}) -> u8 = 0\n")) match
      case Trees.FnDecl(_, _, List(p), _, _, _, _) =>
        p.typeAnn match
          case Trees.IsBound(List(_, Trees.AdaptedCap(_, items, _)), _) =>
            assertEquals(
              items.collect { case Trees.AdaptItem(m, n, _, o) => (m, n, o) },
              List((Some("size"), None, Some(("Sized", "size"))), (Some("other"), None, None))
            )
          case other => fail(s"expected a block summand, got $other")
      case other => fail(s"expected one fn, got $other")
    single(parseClean("Ring satisfies Buffer:\n    assume prop size == Sized.size\n")) match
      case Trees.SatisfiesDecl(_, _, List(p: Trees.PropDecl), _) =>
        assertEquals((p.name, p.assumed), ("size==Sized.size", true))
        assertEquals(p.body, Trees.Equivalence("size", "Sized", "size", p.body.span))
      case other => fail(s"expected a satisfaction with a prop, got $other")

  test("Rule 6.2.g: a malformed merge item is one parse error at the token that breaks it"):
    List(
      "fn a(x: is {A m == }) -> u8 = 0\n" -> "}",
      "fn b(x: is {A m == B}) -> u8 = 0\n" -> "})",
      "fn c(x: is {A m == b.m}) -> u8 = 0\n" -> "b.m"
    ).foreach { (src, at) =>
      val first = errorsAt(parseResult(src)).headOption
      assertEquals(first, Some((DiagCode.P001, src.indexOf(at, src.indexOf("==")))), src)
      assertEquals(errorsAt(parseResult(src)).count(_._1 == DiagCode.P001), 1, src)
    }
    val prop = "X satisfies A:\n    prop m == B\n"
    assertEquals(errorsAt(parseResult(prop)).headOption.map(_._1), Some(DiagCode.P001))

  test("Rule 6.2.f: a malformed block is a parse error at the token that breaks it"):
    val noName = "fn a(x: is {A m ->}) -> u8 = 0\n"
    assertEquals(errorsAt(parseResult(noName)).headOption, Some((DiagCode.P001, noName.indexOf("})"))))
    val noArrow = "fn b(x: is {A m n}) -> u8 = 0\n"
    assertEquals(errorsAt(parseResult(noArrow)).headOption, Some((DiagCode.P001, noArrow.indexOf("n}"))))
    val empty = "fn c(x: is {}) -> u8 = 0\n"
    assertEquals(errorsAt(parseResult(empty)).headOption, Some((DiagCode.P001, empty.indexOf("}"))))
    val comma = "fn d(x: is {A, -m}) -> u8 = 0\n"
    assertEquals(errorsAt(parseResult(comma)).headOption, Some((DiagCode.P005, comma.indexOf(", -m"))))
    val bareMinus = "fn e(x: is {A -}) -> u8 = 0\n"
    assertEquals(errorsAt(parseResult(bareMinus)).headOption, Some((DiagCode.P001, bareMinus.indexOf("})"))))
