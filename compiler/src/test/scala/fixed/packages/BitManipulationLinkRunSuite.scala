package fixed.packages

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import fixed.Main
import fixed.backend.Native
import fixed.cli.{CommonOptions, ShipConfig}
import fixed.linker.LinkCli

/** Separate package compilation and linking of `Bits`, `SignedBits`, `BitSize`, `BitComposition`
  * and `BitRotation` across package boundaries, including generic capability-table dispatch and
  * effect-polymorphic `foldSetBits` with multi-shot handlers.
  */
class BitManipulationLinkRunSuite extends munit.FunSuite:

  private def withTempDir[A](prefix: String)(f: Path => A): A =
    val dir = Files.createTempDirectory(prefix)
    try f(dir)
    finally Files.walk(dir).sorted(java.util.Comparator.reverseOrder()).forEach(p => {
        val _ = Files.deleteIfExists(p)
      })

  private def quiet(f: => Int): (Int, String) =
    val err = new ByteArrayOutputStream()
    val code = Console.withOut(new ByteArrayOutputStream())(Console.withErr(err)(f))
    (code, err.toString(UTF_8))

  private def compile(dir: Path, name: String, source: String, deps: Map[String, Path] = Map.empty): Path =
    val src = Files.createDirectories(dir.resolve(s"$name-src"))
    val depJson = deps.map((n, p) => s"\"$n\":\"$p\"").mkString("{", ",", "}")
    val _ = Files.writeString(
      src.resolve("fixed.json"),
      s"""{"format":"fixed-package-manifest","version":1,"name":"$name","versionLabel":"0.1.0","sources":["src.fixed"],"dependencies":$depJson}"""
    )
    val _ = Files.writeString(src.resolve("src.fixed"), source)
    val out = dir.resolve(name)
    val (status, errors) = quiet(Main.run(Array("compile", src.toString, "-o", out.toString)))
    assertEquals(status, 0, errors)
    out

  private def prints(dir: Path, app: Path, lib: Path, expected: String): Unit =
    val exe = dir.resolve("app.bin")
    val link = List("link", app.toString, lib.toString, "-o", exe.toString, "--lock", dir.resolve("l").toString)
    val (code, errors) = quiet(LinkCli.run(link, CommonOptions(), ShipConfig(stats = true)))
    assertEquals(code, 0, errors)
    val (status, out, err) = Native.run(exe)
    assertEquals((status, out), (0, expected), err)
    val counts = Native.counters(err)
    assertEquals(counts.get("allocs"), counts.get("frees"), s"leak: $err")
    assertEquals(counts.get("frame_allocs"), counts.get("frame_frees"), s"frame leak: $err")

  test("generic and concrete bit operations and multi-shot foldSetBits work across separately compiled packages"):
    withTempDir("fixed-bit-link") { dir =>
      val lib = compile(
        dir,
        "bitlib",
        """pub fn mix32(x: u32) -> u32 =
          |    let a = x.xor(x.shiftLeft(13))
          |    let b = a.xor(a.shiftRightLogical(17))
          |    b.xor(b.shiftLeft(5))
          |
          |pub fn clearGeneric(x: W is Bits, mask: W, d: u64) -> W =
          |    x.and(mask.not()).shiftLeft(d).shiftRightLogical(d)
          |
          |pub fn ashrGeneric(x: W is SignedBits, d: u64) -> W =
          |    x.shiftRightArithmetic(d)
          |
          |pub fn rotRoundTrip(x: W is BitRotation, d: u64) -> W =
          |    x.rotateLeft(d).rotateRight(d)
          |
          |pub fn inspectGeneric(x: W is BitComposition, i: u64) -> u64 =
          |    x.bitSize().wrappingAdd(x.countOnes()).wrappingAdd(x.leadingZeros())
          |        .wrappingAdd(x.trailingZeros()).wrappingAdd(if x.bitIndex(i): 1 else: 0)
          |
          |pub fn foldGeneric(x: W is BitComposition, init: R, f: (R, W) -> R with E) -> R with E =
          |    x.foldSetBits(init, f)
          |""".stripMargin
      )
      val app = compile(
        dir,
        "bitapp",
        """use bitlib.{mix32, clearGeneric, ashrGeneric, rotRoundTrip, inspectGeneric, foldGeneric}
          |use std.io.Console
          |
          |multishot effect Pick:
          |    fn choose() -> bool
          |
          |fn main() -> () with Console =
          |    Console.printLine(mix32(1).show())
          |    Console.printLine(clearGeneric(245 is u8, 15 is u8, 1).show())
          |    Console.printLine(ashrGeneric(-2 is i8, 8).show())
          |    Console.printLine(rotRoundTrip(44 is u8, 13).show())
          |    Console.printLine(inspectGeneric(44 is u8, 3).show())
          |    let subsets = handle foldGeneric(44 is u8, 0 is u64, (acc, bit) ->
          |        if Pick.choose(): acc.wrappingAdd(bit.toU64()) else: acc
          |    ):
          |        Pick.choose() => resume(true).wrappingAdd(resume(false))
          |    Console.printLine(subsets.show())
          |""".stripMargin,
        Map("bitlib" -> lib)
      )

      /** Expected: mix32(1)=270369, clearGeneric(245,15,1)=112, ashrGeneric(-2,8)=-1,
        * rotRoundTrip(44,13)=44, inspectGeneric(44,3)=16, subset sum of {4,8,32}=176.
        */
      prints(dir, app, lib, "270369\n112\n-1\n44\n16\n176\n")
    }
