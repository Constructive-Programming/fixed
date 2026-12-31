package fixed.props

import java.nio.file.{Files, Path}

import scala.concurrent.duration.Duration
import scala.concurrent.{Await, ExecutionContext, Future}

import fixed.diagnostics.{DiagCode, Diagnostic}
import fixed.prover.PropStatus
import fixed.{SlowTests, compileCode}

/** The laws of the prelude's capabilities as obligations of a program's own types (`spec/properties.md` Rule P3.1.b). */
class ProviderLawsSuite extends SlowTests:

  private def positions(get: String, size: String = "self.count", more: String = "") =
    s"""|data One:
        |    One(value: u64, count: u64, cells: Array of u64)
        |One satisfies DenseIndexed of (u64, u64):
        |    fn size = $size
        |    fn get(key: u64) = $get
        |$more""".stripMargin

  test("DenseIndexed.validIndex is shown of the bodies of `get` and `size`, and is E112 where it stays open"):
    val shown = List(
      positions("Optional.some(self.value)"),
      positions("if key < self.count: Optional.some(self.value) else: Optional.none"),
      positions("if key == 0: Optional.some(self.value) else: Optional.none", size = "1"),
      positions("self.cells.get(key)", size = "self.cells.size()"),
      positions("if key > 3: self.cells.get(key) else: Optional.some(1)", size = "self.cells.size()")
    )
    shown.foreach(p => assertEquals(compileCode(p).diagnostics.map(_.code), Nil, p))
    val open = List(
      positions("if key == 0: Optional.some(self.value) else: Optional.none"),
      positions("if key < self.count: Optional.none else: Optional.some(self.value)"),
      positions("self.cells.get(key)"),
      positions("self.cells.get(key.wrappingAdd(1))", size = "self.cells.size()")
    )
    open.foreach { p =>
      val codes = compileCode(p).diagnostics.map(_.code)
      assert(codes.exists(Set(DiagCode.E112, DiagCode.E102)), s"$p $codes")
    }
    val trusted = compileCode(open.head + "    assume prop validIndex\n")
    assertEquals(trusted.diagnostics, Nil)
    assertEquals(trusted.props.map(_.status), List(PropStatus.Assumed))

  test("an `at` that a type writes has a value at each position, or is E112"):
    def own(at: String) = positions("self.cells.get(key)", "self.cells.size()", s"    fn at(key: u64) = $at\n")
    val total = List(
      own("self.cells.at(key)"),
      own("if key < self.cells.size(): self.cells.at(key) else: OutOfBounds.outOfBounds()"),
      own("self.value")
    )
    total.foreach(p => assertEquals(compileCode(p).diagnostics.map(_.code), Nil, p))
    val fails = List(
      own("OutOfBounds.outOfBounds()"),
      own("self.cells.at(key.wrappingAdd(1))"),
      own("if key < 5: self.cells.at(key) else: OutOfBounds.outOfBounds()"),
      own("if self.value > 3: self.cells.at(3) else: self.cells.at(key)")
    )
    fails.foreach(p => assert(compileCode(p).diagnostics.map(_.code).contains(DiagCode.E112), p))

  test("a read whose position is proved performs no OutOfBounds, on every type; another one does"):
    val words = "is RandomAccess of (u64, u64)"
    val free = List(
      s"fn f(a: $words) -> u64 = if 0 < a.size(): a.at(0) else: 0\n",
      "fn f(a: is DenseIndexed of (u64, u64)) -> u64 = if 1 < a.size(): a.at(1) else: 0\n",
      "fn f(g: is Grid of u64) -> u64 = if 1 < g.width && 1 < g.height: g.at(1, 1) else: 0\n",
      "fn f(b: Array of u8) -> u16 = if 1 < b.size(): b.u16Le(0) else: 0\n",
      s"fn f(a: $words) -> $words + Updating of (u64, u64) = Updating.tabulate(a.size(), (i) -> a.at(i))\n"
    )
    free.foreach(p => assertEquals(compileCode(p).diagnostics.map(_.code), Nil, p))
    val performs = List(
      s"fn f(a: $words, i: u64) -> u64 = a.at(i)\n",
      s"fn f(a: $words, i: u64) -> u64 = if i <= a.size(): a.at(i) else: 0\n",
      "fn f(b: is DenseIndexed of (u8, u64) + LittleEndian) -> u16 = if 1 < b.size(): b.u16Le(0) else: 0\n",
      s"fn f(a: $words) -> $words + Updating of (u64, u64) = Updating.tabulate(9, (i) -> a.at(i))\n"
    )
    performs.foreach(p => assertEquals(compileCode(p).diagnostics.map(_.code), List(DiagCode.E080), p))

  test("DenseIndexed.validIndex is per satisfaction, including through extends, and is E112 where it stays open"):
    val code =
      """|cap Positions extends DenseIndexed of (u64, u64)
         |data One:
         |    One(value: u64)
         |One satisfies Positions:
         |    fn size = self.value
         |    fn get(key: u64) = if key == 0: Optional.some(self.value) else: Optional.none
         |""".stripMargin
    val unit = compileCode(code)
    assertEquals(unit.diagnostics.map(_.code), List(DiagCode.E112))
    assert(unit.diagnostics.head.message.contains("One.DenseIndexed.validIndex"), unit.diagnostics)
    assertEquals(unit.props.map(p => p.name -> p.status), List("One.DenseIndexed.validIndex" -> PropStatus.Open))
    val trusted = compileCode(code + "    assume prop validIndex\n")
    assertEquals(trusted.diagnostics, Nil)
    assertEquals(trusted.props.map(_.status), List(PropStatus.Assumed))
    val sparse = code.replace("One satisfies Positions:", "One satisfies Sized of (u64, u64):")
      .replace("    fn get", "One satisfies Map of (u64, u64):\n    fn get").replace("key == 0", "key == 35")
    val valid = compileCode(sparse)
    assertEquals(valid.diagnostics, Nil)
    assertEquals(valid.props, Nil)
    val invalid =
      compileCode(sparse + "fn need(_x: is DenseIndexed of (u64, u64)) -> () = ()\nfn f() -> () = need(One.One(7))\n")
    assert(invalid.diagnostics.exists(_.code == DiagCode.T010))

  test(
    "Rule P3.1.b: a program's provider of a prelude capability breaks a law with E102, and leaves one open with W116"
  ):
    val laws = List("unites", "removes", "least", "partitions", "staysWithin", "restores")
    def provider(isEmpty: String, body: (String, String) => String, more: String = "") = compileCode(
      s"""|data W:
          |    W(w: u64)
          |W satisfies BitSet:
          |    Self.fn upTo(size: u64) = W.W(u64.upTo(size))
          |    Self.fn single(place: u64) = W.W(u64.single(place))
          |    fn isEmpty = $isEmpty
          |    fn union(other: W) = ${body("union", "other.w")}
          |    fn minus(other: W) = ${body("minus", "other.w")}
          |    fn lowest = ${body("lowest", "")}
          |    fn up(within: W) = ${body("up", "within.w")}
          |    fn down = ${body("down", "")}
          |$more
          |fn main() -> () = ()
          |""".stripMargin
    )
    def named(d: Diagnostic) = laws.filter(l => d.message.contains(s"W.BitSet.$l"))
    val right = (member: String, other: String) => s"W.W(self.w.$member($other))"
    val open = provider("self.w == 0", right)
    assertEquals(open.diagnostics.map(d => d.code -> named(d)), laws.map(l => DiagCode.W116 -> List(l)))
    assert(open.props.forall(_.status == PropStatus.Open), open.props)
    assertEquals(provider("self.w == 0", right, laws.map(l => s"    assume prop $l").mkString("\n")).diagnostics, Nil)
    val wrong = provider("self.w == 1", (_, _) => "self").diagnostics
    assertEquals(wrong.map(d => d.code -> named(d)), laws.map(l => DiagCode.E102 -> List(l)))
    assertEquals(compileCode("fn f(a: u64, b: BitArray) -> bool = a.isEmpty() && b.isEmpty()\n").diagnostics, Nil)

  test(
    "Rule P3.1.b: the programs of `modes` that leave a law open are those that break it, or state it in a capability"
  ):
    val programs = Path.of("compiler", "src", "test", "fixed", "modes")
    val files =
      Files.list(programs).toArray.toList.collect { case p: Path if p.toString.endsWith(".fixed") => p }.sorted
    val lawful = "satisfies (DenseIndexed|RandomAccess|Updating|Grid|BitSet|SortedNonEmpty)".r
    val found = files.map(p => p.getFileName.toString.stripSuffix(".fixed") -> Files.readString(p))
      .filter((_, code) => lawful.findFirstIn(code).nonEmpty)
    given ExecutionContext = ExecutionContext.global
    val open = Await.result(
      Future.traverse(found)((name, code) =>
        Future(name -> compileCode(code).diagnostics.filter(_.code == DiagCode.W116).map(_.message.split(' ')(1)))
      ),
      Duration.Inf
    ).filter(_._2.nonEmpty)
    assertEquals(open, List("dense_indexed" -> List("SortedIndexed.sorted")))
