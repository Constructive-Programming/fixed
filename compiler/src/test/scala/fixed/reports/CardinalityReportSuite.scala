package fixed.reports

import fixed.core.Count
import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.SourceFile

/** Deterministic regression tests for `--explain-cardinality` (`spec/reports.md` §4). */
class CardinalityReportSuite extends munit.FunSuite:

  private def compileCode(code: String): CompilationUnit =
    val unit = Compiler.compile(CompilationUnit(SourceFile.fromString("<cardinality-report>", code)))
    assertEquals(unit.diagnostics.filter(_.isError), Nil, code)
    unit

  test("closed data declarations and public signatures render deterministically in text and JSON"):
    val unit = compileCode(
      """use std.io.Console
        |
        |data Color:
        |    Red
        |    Green
        |    Blue
        |
        |data TwoStrings:
        |    First(s: String)
        |    Second(s: String)
        |
        |data LocalNat:
        |    Zero
        |    Succ(prev: LocalNat)
        |
        |fn flip(b: bool) -> bool = !b
        |fn xor(a: bool, b: bool) -> bool = a != b
        |fn answer() -> bool = true
        |fn greet() -> TwoStrings with Console =
        |    Console.printLine("hi")
        |    TwoStrings.First("hi")
        |fn runConsole(b: bool) -> bool with Console =
        |    Console.printLine("hi")
        |    b
        |""".stripMargin
    )
    val text1 = CardinalityReport.text(unit)
    val text2 = CardinalityReport.text(unit)
    assertEquals(text1, text2)
    assertEquals(
      text1,
      """data:
        |  Color: 3
        |  TwoStrings: 2ω
        |  LocalNat: ω
        |signatures:
        |  flip: bool -> bool => 4
        |  xor: (bool, bool) -> bool => 16
        |  answer: () -> bool => 2
        |  greet: () -> TwoStrings with Console => ε₀
        |  runConsole: bool -> bool with Console => 4ε₀""".stripMargin
    )
    val json1 = CardinalityReport.json(unit)
    val json2 = CardinalityReport.json(unit)
    assertEquals(json1, json2)
    assert(json1.startsWith("""{"data":["""))
    assert(json1.contains(
      """{"name":"Color","params":[],"kind":"closed","rendered":"3","coefficients":{"eps0":0,"omega_n":0,"omega":0,"finite":3},"upper_bound":false}"""
    ))
    assert(json1.contains(
      """{"name":"TwoStrings","params":[],"kind":"closed","rendered":"2ω","coefficients":{"eps0":0,"omega_n":0,"omega":2,"finite":0},"upper_bound":false}"""
    ))
    assert(json1.contains(
      """{"name":"greet","signature":"() -> TwoStrings with Console","params":[],"kind":"closed","rendered":"ε₀","coefficients":{"eps0":1,"omega_n":0,"omega":0,"finite":0},"upper_bound":false,"parametric":null}"""
    ))
    assert(json1.contains(
      """{"name":"runConsole","signature":"bool -> bool with Console","params":[],"kind":"closed","rendered":"4ε₀","coefficients":{"eps0":4,"omega_n":0,"omega":0,"finite":0},"upper_bound":false,"parametric":null}"""
    ))

  test("huge exponents never OOM or guess coefficients (Rule RP4.1.b)"):
    val bigExp = Count.finite(BigInt(1) << 64)
    assertEquals(Count.finite(2).tryPow(bigExp), Some(Count.Omega))
    assertEquals(Count.Omega.tryPow(bigExp), Some(Count.OmegaN))
    assertEquals((Count.One + Count.Omega).tryPow(bigExp), None)
    assertEquals((Count.Omega + Count.Omega).tryPow(bigExp), None)
    assertEquals((Count.One + Count.Omega).pow(bigExp), Count.OmegaN)
    assertEquals((Count.Eps0 + Count.Eps0).pow(bigExp), Count.Eps0)

    val unit = compileCode(
      """data TwoStrings:
        |    First(s: String)
        |    Second(s: String)
        |
        |fn bigBool(x: i64) -> bool = x == 0
        |fn bigMaybe(x: i64) -> Maybe of String = Maybe.Nothing
        |fn bigTwo(x: i64) -> TwoStrings = TwoStrings.First("a")
        |""".stripMargin
    )
    val text = CardinalityReport.text(unit)
    assert(text.contains("bigBool: i64 -> bool => ω"), text)
    assert(text.contains("bigMaybe: i64 -> Maybe of String => (ω + 1)^18446744073709551616"), text)
    assert(text.contains("bigTwo: i64 -> TwoStrings => (2ω)^18446744073709551616"), text)
    val json = CardinalityReport.json(unit)
    assert(
      json.contains(
        """"name":"bigMaybe","signature":"i64 -> Maybe of String","params":[],"kind":"symbolic","rendered":"(ω + 1)^18446744073709551616","coefficients":null"""
      ),
      json
    )

  test("refinements narrow finite counts and exclude capability generators from signatures (Rule RP4.1)"):
    val unit = compileCode(
      """fn between(min: N is Ord, max: N) -> cap of N =
        |    prop inRange: min <= Self && Self <= max
        |
        |fn positive() -> cap of u64 =
        |    prop isPos: Self > 0
        |
        |fn small(n: u64 is between(0, 2)) -> bool = n == 0
        |fn combined(n: u64 is between(0, 9) + positive()) -> bool = n == 1
        |fn range150(n: u8 is between(0, 150)) -> () = ()
        |""".stripMargin
    )
    val text = CardinalityReport.text(unit)
    assert(!text.contains("between:"), text)
    assert(!text.contains("positive:"), text)
    assert(text.contains("small: u64 -> bool => 8"), text)
    assert(text.contains("combined: u64 -> bool => 512"), text)
    assert(text.contains("range150: u8 -> () => 1"), text)
    assertEquals(
      RefinementCount.count(
        unit.typing.get,
        "u8",
        unit.symbols.refinementsOf(
          unit.symbols.membersOf(unit.symbols.scope("range150")).find(_.name == "n").get.id
        )
      ),
      Some(BigInt(151))
    )

  test("symbolic data and polymorphic signatures compute exact parametric counts or law-bounded (Rule RP4.2)"):
    val unit = compileCode(
      """use std.io.Console
        |
        |cap Marker:
        |    fn noop() -> () = ()
        |
        |cap Tag:
        |    fn tag() -> bool
        |
        |cap Step:
        |    fn next() -> Self
        |
        |data Box of T:
        |    Box(value: T)
        |
        |data Opt of A:
        |    None
        |    Some(value: A)
        |
        |data Chain of (T is Eq):
        |    End
        |    Link(head: T, tail: Chain of T)
        |
        |fn id(x: T) -> T = x
        |fn pick(a: T, b: T) -> T = a
        |fn choose(flag: bool, a: T, b: T) -> T = if flag: a else: b
        |fn swap(p: (A, B)) -> (B, A) =
        |    match p:
        |        (a, b) => (b, a)
        |fn wrap(x: T) -> Opt of T = Opt.Some(x)
        |fn unwrapOr(m: Opt of T, fallback: T) -> T =
        |    match m:
        |        Opt.None => fallback
        |        Opt.Some(v) => v
        |rec fn idDiv(x: T) -> T with Diverge = idDiv(x)
        |fn idConsole(x: T) -> T with Console =
        |    Console.printLine("x")
        |    x
        |fn same(a: T is Eq, b: T) -> bool = a == b
        |fn stepIt(x: T is Step) -> T = x.next()
        |fn tagged(x: T is Tag) -> bool = x.tag()
        |fn marked(x: T is Marker) -> T = x
        |""".stripMargin
    )
    val text = CardinalityReport.text(unit)
    assert(text.contains("Box of T: |T|"), text)
    assert(text.contains("Opt of A: |A| + 1"), text)
    assert(text.contains("Chain of T is Eq: rec(1, |T|)"), text)
    assert(text.contains("id: T -> T => |T|^|T| (parametric: 1)"), text)
    assert(text.contains("pick: (T, T) -> T => |T|^(|T| · |T|) (parametric: 2)"), text)
    assert(text.contains("choose: (bool, T, T) -> T => |T|^(2 · |T| · |T|) (parametric: 4)"), text)
    assert(text.contains("swap: ((A, B)) -> (B, A) => (|B| · |A|)^(|A| · |B|) (parametric: 1)"), text)
    assert(text.contains("wrap: T -> Opt of T => (|T| + 1)^|T| (parametric: 2)"), text)
    assert(text.contains("unwrapOr: (Opt of T, T) -> T => |T|^((|T| + 1) · |T|) (parametric: 2)"), text)
    assert(text.contains("idDiv: T -> T with Diverge => (|T| + 1)^|T| (parametric: 2)"), text)
    assert(text.contains("idConsole: T -> T with Console => ε₀ · |T|^|T|\n"), text)
    assert(text.contains("same: (T, T) -> bool => 2^(|T| · |T|) (parametric: law-bounded)"), text)
    assert(text.contains("stepIt: T -> T => |T|^|T| (parametric: law-bounded)"), text)
    assert(text.contains("tagged: T -> bool => 2^|T| (parametric: 4)"), text)
    assert(text.contains("marked: T -> T => |T|^|T| (parametric: 1)"), text)

    val json = CardinalityReport.json(unit)
    assert(
      json.contains(
        """"name":"id","signature":"T -> T","params":["T"],"kind":"symbolic","rendered":"|T|^|T|","coefficients":null,"upper_bound":false,"parametric":1"""
      ),
      json
    )
    assert(
      json.contains(
        """"name":"same","signature":"(T, T) -> bool","params":["T is Eq"],"kind":"symbolic","rendered":"2^(|T| · |T|)","coefficients":null,"upper_bound":false,"parametric":"law-bounded""""
      ),
      json
    )
    assert(
      json.contains(
        """"name":"idConsole","signature":"T -> T with Console","params":["T"],"kind":"symbolic","rendered":"ε₀ · |T|^|T|","coefficients":null,"upper_bound":false,"parametric":null"""
      ),
      json
    )

  test("data invariants mark state space as an upper bound"):
    val unit = compileCode(
      """data BoundedByte:
        |    BoundedByte(v: u8)
        |    prop small: self.v < 10
        |data Wrapper:
        |    Wrapper(b: BoundedByte)
        |fn wrap(b: BoundedByte) -> Wrapper = Wrapper.Wrapper(b)
        |""".stripMargin
    )
    val text = CardinalityReport.text(unit)
    assert(text.contains("BoundedByte: 256 (upper bound)"), text)
    assert(text.contains("Wrapper: 256 (upper bound)"), text)
    assert(text.linesIterator.exists(l => l.contains("wrap:") && l.endsWith("(upper bound)")), text)
    val json = CardinalityReport.json(unit)
    assert(
      json.contains(
        """"name":"BoundedByte","params":[],"kind":"closed","rendered":"256","coefficients":{"eps0":0,"omega_n":0,"omega":0,"finite":256},"upper_bound":true"""
      ),
      json
    )

  test("realistic example files produce valid deterministic reports"):
    List("examples/01_basics.fixed", "examples/03_option_result.fixed").foreach { path =>
      val unit = Compiler.compile(CompilationUnit(SourceFile.fromPath(path)))
      val text = CardinalityReport.text(unit)
      val json = CardinalityReport.json(unit)
      assert(text.nonEmpty, path)
      assert(json.startsWith("""{"data":[""") && json.endsWith("]}"), path)
      assert(!json.contains("is Optional of A is Optional of A"), path)
      assertEquals(json, CardinalityReport.json(unit), path)
    }
