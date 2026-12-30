package fixed.typer

import java.nio.file.{Files, Path}

import fixed.backend.{Backend, MemoryReport}
import fixed.driver.{CompilationUnit, Compiler}
import fixed.reports.EffectReport
import fixed.source.SourceFile

/** Regression tests for [[EffectReport]] (Rule E3.6.e.4) and memory report JSON schema preservation. */
class EffectReportSuite extends munit.FunSuite:

  private def compileNamed(path: String, code: String): CompilationUnit =
    Compiler.compile(CompilationUnit(SourceFile.fromString(path, code)))

  test("EffectReport JSON covers removable entries, never-removable effects, result terms, and deterministic ordering"):
    val code =
      """|fn per(a: i64, b: i64) -> i64 with Arithmetic = a / b
         |fn ap(f: (u64) -> u64 with Overflow, x: u64) -> u64 with Overflow = f(x)
         |fn pure(x: u64) -> u64 = x
         |fn t(n: u8) -> u8 with Overflow = n * 3
         |fn s(n: u8) -> u8 with Overflow = t(n + 1)
         |fn gd(n: u8) -> u8 with Overflow = if n > 9: Overflow.overflow() else: n
         |""".stripMargin
    val unit1 = compileNamed("effects.fixed", code)
    val unit2 = compileNamed("effects.fixed", code)
    val json1 = EffectReport.json(unit1)
    val json2 = EffectReport.json(unit2)
    assertEquals(json1, json2)

    val norm = json1.replaceAll("#[0-9]+", "")
    assert(norm.startsWith("{\"file\":\"effects.fixed\",\"functions\":["), norm)
    assert(norm.contains("\"function\":\"per\""), norm)
    assert(
      norm.contains(
        "\"effect\":\"DivideByZero\",\"removable\":true,\"entries\":[{\"location\":{\"file\":\"effects.fixed\",\"line\":1,"
      ),
      norm
    )
    assert(norm.contains("\"obligation\":\"b != 0\""), norm)
    assert(
      norm.contains(
        "\"effect\":\"Overflow\",\"removable\":true,\"entries\":[{\"location\":{\"file\":\"effects.fixed\",\"line\":1,"
      ),
      norm
    )
    assert(norm.contains("\"function\":\"ap\""), norm)
    assert(norm.contains("\"effect\":\"Overflow\",\"removable\":false,\"entries\":null"), norm)
    assert(norm.contains("\"function\":\"pure\""), norm)
    assert(norm.contains("\"effects\":[],\"result\":\"result == x\""), norm)
    assert(norm.contains("\"function\":\"t\""), norm)
    assert(norm.contains("\"result\":\"n * 3 >= 0 && n * 3 <= 255 => result == n * 3\""), norm)
    assert(norm.contains("\"function\":\"gd\""), norm)
    assert(norm.contains("\"obligation\":\"!(n > 9)\""), norm)
    assert(norm.indexOf("\"function\":\"per\"") < norm.indexOf("\"function\":\"ap\""))
    assert(norm.indexOf("\"function\":\"ap\"") < norm.indexOf("\"function\":\"pure\""))
    assert(norm.indexOf("\"function\":\"pure\"") < norm.indexOf("\"function\":\"t\""))
    assert(norm.indexOf("\"function\":\"t\"") < norm.indexOf("\"function\":\"s\""))
    assert(norm.indexOf("\"function\":\"s\"") < norm.indexOf("\"function\":\"gd\""))

  test("EffectReport returns empty string when typing is absent (parse error) and valid JSON when typing exists"):
    val parseBad = compileNamed("bad.fixed", "fn f(x: i64 -> i64 = x\n")
    assertEquals(parseBad.typing, None)
    assertEquals(EffectReport.json(parseBad), "")

    val emptyUnit = compileNamed("empty.fixed", "fn main() -> () = ()\n")
    assert(emptyUnit.typing.isDefined)
    assertEquals(EffectReport.json(emptyUnit), "{\"file\":\"empty.fixed\",\"functions\":[]}")

    val typeErrWithTables = compileNamed(
      "dir/\"odd\"\\name.fixed",
      "fn ok(x: u8) -> u8 with Overflow = x + 1\nfn bad() -> u64 = true\n"
    )
    assert(typeErrWithTables.typing.isDefined)
    val json = EffectReport.json(typeErrWithTables)
    assert(json.startsWith("{\"file\":\"dir/\\\"odd\\\"\\\\name.fixed\",\"functions\":["), json)
    assert(json.contains("\"function\":\"ok\""), json)

  test("MemoryReport JSON golden schema is preserved unchanged"):
    val unit = Compiler.compile(CompilationUnit(SourceFile.fromPath("examples/01_basics.fixed")))
    val analysed = Backend.analyse(unit).fold(ds => fail(s"lowering failed: $ds"), identity)
    val golden = Files.readString(Path.of("examples/golden/01_basics.memory.json")).trim
    assertEquals(MemoryReport.json(unit, analysed), golden)
