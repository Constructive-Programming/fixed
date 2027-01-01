package fixed.backend

import java.nio.file.{Files, Path}

/** End-to-end golden runs (default and `--no-specialise`, with runtime allocation/frame checks)
  * for all examples beyond `EmitSuite`'s initial four (`02`, `06`, `07`, `08`, `09`, `10`, `11`),
  * plus targeted feature tests for the compiler capabilities they exercise.
  */
class ExamplesSuite extends munit.FunSuite, EmitHarness:

  private val goldens = List(
    "02_collections",
    "06_functor_monad",
    "07_recursive_data",
    "08_effects_handlers",
    "09_interpreter",
    "10_geometry",
    "11_properties"
  )

  goldens.foreach { name =>
    test(s"example $name matches its golden output"):
      val golden = (ext: String) => Files.readString(Path.of("examples", "golden", s"$name.$ext"))
      check(name, Files.readString(Path.of("examples", s"$name.fixed")), golden("out"), golden("in"))
  }

  test("Rule 4.1.a & Rule 5.8: field-local choice point and arity-capped alias distribution"):
    val src =
      """use std.io.Console
        |
        |type SeqIdx = Sequencing + RandomAccess
        |
        |data Pixel:
        |    Blank
        |    Rgb(r: N is Numeric + Show, g: N, b: N)
        |
        |fn makeSeq() -> R is Sequencing of u64 + Show =
        |    R.cons(10, R.cons(20, R.empty))
        |
        |fn atOne(xs: C is SeqIdx of (A, u64)) -> is Optional of A = xs.get(1)
        |
        |fn main() -> () with Console =
        |    let xs = makeSeq()
        |    Console.printLine(atOne(xs).fold((v) -> v.show(), () -> "none"))
        |    let p = Pixel.Rgb(1, 2, 3)
        |    match p:
        |        Pixel.Rgb(r, g, b) => Console.printLine(r.show().concat(",").concat(g.show()).concat(",").concat(b.show()))
        |        Pixel.Blank => Console.printLine("blank")
        |""".stripMargin
    check("choice_and_alias", src, "20\n1,2,3\n")

  test("cap Name(params) sugar and parameterized refinement type aliases are checked statically"):
    val src =
      """use std.io.Console
        |
        |fn between(min: N is Ord, max: N) -> cap of N =
        |    prop inRange: min <= Self && Self <= max
        |
        |cap Between(min: N is Ord, max: N) of N:
        |    prop inRange: min <= Self && Self <= max
        |
        |type RangeAlias(lo: u16, hi: u16) = u16 + between(lo, hi)
        |
        |fn okSugar(n: u8 is Between(1, 10)) -> u8 = n
        |
        |fn okAlias(n: u16) -> u16 is RangeAlias(100, 200) with Fail of String =
        |    if n < 100 || n > 200: Fail.fail("out") else: n
        |
        |fn main() -> () with Console =
        |    Console.printLine(okSugar(5).show())
        |    handle okAlias(150):
        |        Fail.fail(e) => Console.printLine(e)
        |        return(v) => Console.printLine(v.show())
        |""".stripMargin
    check("refinement_sugar_alias", src, "5\n150\n")

  test("std.io.FileSystem writeFile/readFile and polymorphic multishot flat-value resume"):
    val src =
      """use std.io.{Console, FileSystem}
        |
        |data Msg(a: String, b: String)
        |
        |multishot effect Pipe of A:
        |    fn recv() -> A
        |
        |fn withPipe(v: A, body: () -> () with Pipe of A + E) -> () with E =
        |    handle body():
        |        Pipe.recv() => resume(v)
        |
        |fn main() -> () with Console + FileSystem =
        |    let path = "/tmp/fixed_fs_suite.txt"
        |    FileSystem.writeFile(path, "hello file")
        |    Console.printLine(FileSystem.readFile(path))
        |    withPipe(Msg.Msg("hi", "there"), () ->
        |        let m = Pipe.recv() is Msg
        |        Console.printLine(m.a.concat(" ").concat(m.b))
        |    )
        |""".stripMargin
    check("fs_and_poly_resume", src, "hello file\nhi there\n")
