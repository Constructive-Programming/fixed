package fixed.props

import fixed.driver.{CompilationUnit, Compiler}
import fixed.json.Json
import fixed.prover.{PropsLockJson, Prover}
import fixed.reports.PropReport
import fixed.source.SourceFile

import PropsLockJson.Value

/** Regression tests for [[Json]] escaping/rendering and [[PropReport]] (Rule P7.7.b). */
class PropReportSuite extends munit.FunSuite:

  private def compileNamed(
      path: String,
      code: String,
      steps: Long = Prover.defaultBudget,
      requireProved: Boolean = false
  ): CompilationUnit =
    Compiler.compile(CompilationUnit(
      SourceFile.fromString(path, code),
      proverSteps = steps,
      requireProved = requireProved
    ))

  private def parseJson(text: String): Value =
    PropsLockJson.parse(text).getOrElse(fail(s"invalid JSON:\n$text"))

  private def fieldsOf(v: Value): Map[String, Value] = v match
    case Value.Obj(fs) => fs.toMap
    case other         => fail(s"expected JSON object, got $other")

  private def keysOf(v: Value): List[String] = v match
    case Value.Obj(fs) => fs.map(_._1)
    case other         => fail(s"expected JSON object, got $other")

  private def itemsOf(v: Value): List[Value] = v match
    case Value.Arr(xs) => xs
    case other         => fail(s"expected JSON array, got $other")

  test("Json.quote escapes control characters, quotes, backslashes, and UTF-16 surrogates"):
    val raw = "a\"b\\c\bd\fe\nf\rg\th\u0000\u001f\uD83D\uDE00"
    val rendered = Json.render(Json.obj("text" -> Json.str(raw), "count" -> Json.num(42), "flag" -> Json.bool(true)))
    val parsed = fieldsOf(parseJson(rendered))
    assertEquals(parsed("text"), Value.Str(raw))
    assertEquals(parsed("count"), Value.Num(42))
    assertEquals(parsed("flag"), Value.Bool(true))
    assert(!rendered.contains('\n'))
    assert(rendered.contains("\\u0000"))
    assert(rendered.contains("\\u001f"))
    assert(rendered.contains("\\ud83d\\ude00"))

  test("PropReport single-file JSON covers proved, assumed, open, failed, locations, steps, and E102 error"):
    val code =
      """|cap Checked:
         |    fn size -> u8
         |    prop fits: forall (x: u8) suchThat x <= 150 -> x + 100 <= 255
         |    assume prop trusted: forall (s: Self) -> s.size <= 10
         |    prop openOne: forall (s: Self) -> s.size == 7
         |    prop bad: forall (x: u8) suchThat x <= 140 -> x + 100 < 240
         |fn main() -> () = ()
         |""".stripMargin
    val unit = compileNamed("verdicts.fixed", code)
    val raw = PropReport.json(unit)
    val root = fieldsOf(parseJson(raw))
    assertEquals(keysOf(parseJson(raw)), List("counts", "files"))
    val expectedCounts = Value.Obj(
      List("proved" -> Value.Num(1), "assumed" -> Value.Num(1), "open" -> Value.Num(1), "failed" -> Value.Num(1))
    )
    assertEquals(root("counts"), expectedCounts)

    val files = itemsOf(root("files"))
    assertEquals(files.size, 1)
    val fileObj = fieldsOf(files.head)
    assertEquals(fileObj("file"), Value.Str("verdicts.fixed"))
    assertEquals(fileObj("available"), Value.Bool(true))
    assertEquals(fileObj("require_proved"), Value.Bool(false))
    assertEquals(fileObj("counts"), expectedCounts)

    val props = itemsOf(fileObj("props")).map(fieldsOf)
    assertEquals(
      props.map(_("name")),
      List("Checked.fits", "Checked.trusted", "Checked.openOne", "Checked.bad").map(Value.Str(_))
    )
    assertEquals(
      props.map(_("status")),
      List("proved", "assumed", "open", "failed").map(Value.Str(_))
    )
    props.foreach { p =>
      val loc = fieldsOf(p("location"))
      assertEquals(loc("file"), Value.Str("verdicts.fixed"))
      assert(loc("line") match { case Value.Num(n) => n >= 3; case _ => false })
      assert(loc("column") match { case Value.Num(n) => n >= 1; case _ => false })
      assert(p("steps") match { case Value.Num(n) => n >= 0; case _ => false })
      assert(!p.contains("dependencies"), s"unexpected dependencies on $p")
    }
    assert(props(3).contains("counterexample"), props(3))

    val errors = itemsOf(fileObj("errors")).map(fieldsOf)
    assertEquals(errors.map(_("code")), List(Value.Str("E102")))
    assertEquals(errors.map(_("class")), List(Value.Num(11)))

  test("PropReport includes dependencies only when present and sorts them deterministically"):
    val code =
      """|cap Sized:
         |    fn size -> u8
         |cap Pa extends Sized:
         |    assume prop p: forall (x: Self) -> x.size <= 10
         |cap Pb extends Sized:
         |    assume prop p: forall (x: Self) -> x.size >= 5
         |cap C extends Pa + Pb:
         |    prop both: forall (x: Self) -> x.size <= 10 && x.size >= 5
         |fn main() -> () = ()
         |""".stripMargin
    val unit = compileNamed("deps.fixed", code)
    val raw1 = PropReport.json(unit)
    val raw2 = PropReport.json(compileNamed("deps.fixed", code))
    assertEquals(raw1, raw2)
    val fileObj = fieldsOf(itemsOf(fieldsOf(parseJson(raw1))("files")).head)
    val byName = itemsOf(fileObj("props")).map(fieldsOf).map(p => p("name") -> p).toMap
    assert(!byName(Value.Str("Pa.p")).contains("dependencies"))
    assert(!byName(Value.Str("Pb.p")).contains("dependencies"))
    assertEquals(
      byName(Value.Str("C.both"))("dependencies"),
      Value.Arr(List(Value.Str("Pa.p"), Value.Str("Pb.p")))
    )

  test("PropReport lists what each derived `==` states, a variant at a time, outside the counts"):
    val code =
      """|data Two:
         |    One(i: u64, on: bool)
         |    None
         |data Real:
         |    Real(x: f64)
         |data Box of A:
         |    Box(inner: A)
         |data Own:
         |    Own(i: u64)
         |Own satisfies Eq:
         |    fn eq(other: Self) -> bool = self.i == other.i
         |fn main() -> () = ()
         |""".stripMargin
    val file = fieldsOf(itemsOf(fieldsOf(parseJson(PropReport.json(compileNamed("eq.fixed", code))))("files")).head)
    val derived = itemsOf(file("derived")).map(fieldsOf).map(d => List("name", "variant", "states").map(d))
    assertEquals(
      derived,
      List(
        List("Two.==", "One", "a == b implies a.i == b.i && a.on == b.on"),
        List("Box.==", "Box", "a == b implies a.inner == b.inner")
      ).map(_.map(Value.Str(_)))
    )
    assertEquals(itemsOf(file("props")).map(fieldsOf(_)("name")).filter(_ == Value.Str("Two.==")), Nil)

  test("PropReport records --require-proved flag and E106 class-20 errors while keeping verdicts"):
    val code =
      """|cap C:
         |    fn size -> u8
         |    assume prop p: forall (s: Self) -> s.size <= 10
         |    prop q: forall (s: Self) -> s.size == 1
         |fn main() -> () = ()
         |""".stripMargin
    val unit = compileNamed("strict.fixed", code, requireProved = true)
    val fileObj = fieldsOf(itemsOf(fieldsOf(parseJson(PropReport.json(unit)))("files")).head)
    assertEquals(fileObj("available"), Value.Bool(true))
    assertEquals(fileObj("require_proved"), Value.Bool(true))
    assertEquals(
      fileObj("counts"),
      Value.Obj(List(
        "proved" -> Value.Num(0),
        "assumed" -> Value.Num(1),
        "open" -> Value.Num(1),
        "failed" -> Value.Num(0)
      ))
    )
    val errors = itemsOf(fileObj("errors")).map(fieldsOf)
    assertEquals(errors.map(_("code")), List(Value.Str("E106"), Value.Str("E106")))
    assertEquals(errors.map(_("class")), List(Value.Num(20), Value.Num(20)))

  test(
    "PropReport distinguishes unavailable verdicts (parse/type errors) from zero-prop files and aggregates multi-file runs"
  ):
    val zeroProps = compileNamed("zero.fixed", "fn main() -> () = ()\n")
    val okProps = compileNamed(
      "dir/\"quoted\"\\file.fixed",
      "cap Ok:\n    prop id: forall (x: u8) -> x <= 255\nfn main() -> () = ()\n"
    )
    val parseBad = compileNamed("parse_bad.fixed", "fn f(x: i64 -> i64 = x\n")
    val typeBad = compileNamed("type_bad.fixed", "fn f() -> u64 = true\nfn main() -> () = ()\n")

    val root = fieldsOf(parseJson(PropReport.json(Seq(zeroProps, okProps, parseBad, typeBad))))
    assertEquals(
      root("counts"),
      Value.Obj(List(
        "proved" -> Value.Num(1),
        "assumed" -> Value.Num(0),
        "open" -> Value.Num(0),
        "failed" -> Value.Num(0)
      ))
    )
    val files = itemsOf(root("files")).map(fieldsOf)
    assertEquals(
      files.map(_("file")),
      List("zero.fixed", "dir/\"quoted\"\\file.fixed", "parse_bad.fixed", "type_bad.fixed").map(Value.Str(_))
    )

    assertEquals(files(0)("available"), Value.Bool(true))
    assertEquals(
      files(0)("counts"),
      Value.Obj(List(
        "proved" -> Value.Num(0),
        "assumed" -> Value.Num(0),
        "open" -> Value.Num(0),
        "failed" -> Value.Num(0)
      ))
    )
    assertEquals(files(0)("props"), Value.Arr(Nil))
    assertEquals(files(0)("errors"), Value.Arr(Nil))

    assertEquals(files(1)("available"), Value.Bool(true))
    assertEquals(itemsOf(files(1)("props")).size, 1)

    assertEquals(files(2)("available"), Value.Bool(false))
    assertEquals(files(2)("counts"), Value.Null)
    assertEquals(files(2)("props"), Value.Null)
    assert(itemsOf(files(2)("errors")).nonEmpty)

    assertEquals(files(3)("available"), Value.Bool(false))
    assertEquals(files(3)("counts"), Value.Null)
    assertEquals(files(3)("props"), Value.Null)
    assertEquals(itemsOf(files(3)("errors")).map(fieldsOf).map(_("code")), List(Value.Str("T002")))
