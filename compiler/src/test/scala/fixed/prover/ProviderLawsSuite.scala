package fixed.prover

import java.nio.file.{Files, Path}

import scala.concurrent.duration.Duration
import scala.concurrent.{Await, ExecutionContext, Future}

import fixed.util.{DiagCode, Diagnostic}
import fixed.{SlowTests, compileCode}

/** The laws of the prelude's capabilities as obligations of a program's own types (`spec/properties.md` Rule P3.1.b). */
class ProviderLawsSuite extends SlowTests:

  test("DenseIndexed.validIndex is per satisfaction, including through extends, and is W116 where it stays open"):
    val code =
      """|cap Positions extends DenseIndexed of (u64, u64)
         |data One:
         |    One(value: u64)
         |One satisfies Positions:
         |    fn size = 1
         |    fn get(key: u64) = if key == 0: Optional.some(self.value) else: Optional.none
         |""".stripMargin
    val unit = compileCode(code)
    assertEquals(unit.diagnostics.map(_.code), List(DiagCode.W116))
    assert(unit.diagnostics.head.message.contains("One.DenseIndexed.validIndex is open"), unit.diagnostics)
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
    val liar = List("Liar.DenseIndexed.validIndex")
    assertEquals(
      open,
      List(
        "array_callers" -> liar,
        "array_in_range" -> liar,
        "dense_indexed" -> List("SortedIndexed.sorted"),
        "grid_own_updating" -> liar
      )
    )
