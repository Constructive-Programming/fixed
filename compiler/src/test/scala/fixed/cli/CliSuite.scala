package fixed.cli
import java.io.ByteArrayOutputStream
import java.nio.file.{Files, Path}
import java.util.concurrent.TimeUnit

import fixed.backend.{Backend, MemoryReport}
import fixed.driver.CompilationUnit
import fixed.source.SourceFile

class CliSuite extends munit.FunSuite:

  /** One test starts four JVMs in turn, each with its own limit of 60 s: munit's 30 s is too short on a busy machine. */
  override val munitTimeout = scala.concurrent.duration.Duration(240, "s")

  private val testDir: Path = Files.createDirectories(Path.of("target", "cli-tests"))

  private def writeFixture(name: String, code: String): Path =
    Files.writeString(testDir.resolve(name), code)

  private def runCli(args: String*): (Int, String, String) =
    runCliWith(CliHandlers.Default, args*)

  private def runCliWith(handlers: CliHandlers, args: String*): (Int, String, String) =
    val out = new ByteArrayOutputStream()
    val err = new ByteArrayOutputStream()
    val code = Console.withErr(err)(Console.withOut(out)(Commands.runWith(args.toArray, handlers)))
    (code, out.toString, err.toString)

  private def runSubprocess(args: String*): (Int, String, String) =
    val jvm = Path.of(sys.props("java.home"), "bin", "java").toString
    val cmd = Seq(jvm, "-cp", sys.props("java.class.path"), "fixed.Main") ++ args
    val proc = new ProcessBuilder(cmd*).start()
    val out = new String(proc.getInputStream.readAllBytes())
    val err = new String(proc.getErrorStream.readAllBytes())
    assert(proc.waitFor(60, TimeUnit.SECONDS), s"CLI probe timed out: $args")
    (proc.exitValue(), out, err)

  private val mockHandlers: CliHandlers = CliHandlers(
    verdictJson = Some(u => s"""{"file":"${u.source.path}","props":${u.props.size},"errors":${u.hasErrors}}"""),
    verdictsJson = Some(us => s"""{"files":${us.size},"errors":${us.exists(_.hasErrors)}}"""),
    effectsJson = Some(u => s"""{"effects_for":"${u.source.path}"}"""),
    cardinalityText = Some(u => s"cardinality: ${u.source.path}"),
    cardinalityJson = Some(u => s"""{"data":[],"signatures":[],"file":"${u.source.path}"}"""),
    selectionReport = Some((u, fmt) =>
      fmt match
        case OutputFormat.Text => Right(s"selection: ${u.source.path}")
        case OutputFormat.Json => Right(s"""{"selection":"${u.source.path}"}""")
    ),
    link = Some((linkArgs, opts) => {
      println(s"""{"link":${linkArgs.size},"format":"${opts.format.toString.toLowerCase}"}""")
      0
    }),
    packageCompile = Some((manifestOrDir, outDir, opts) => {
      println(
        s"""{"pkg":"${manifestOrDir.getFileName}","out":"${outDir.getFileName}","steps":${opts.proverSteps.getOrElse(
            0L
          )}}"""
      )
      0
    })
  )

  test("planned, retired, composed and unknown subcommands are rejected with exit 2 and never read as paths"):
    for cmd <- List("link", "release", "falsify", "test", "bench") do
      val (code, out, err) = runCli(cmd, "examples/01_basics.fixed")
      assertEquals((code, out), (2, ""), cmd)
      assert(err.startsWith(s"usage: command '$cmd' is not implemented yet"), err)
      assert(!err.contains("cannot read"), err)

    val (vCode, vOut, vErr) = runCli("verify", "examples/01_basics.fixed")
    assertEquals((vCode, vOut), (2, ""))
    assert(vErr.startsWith("usage: command 'verify' is retired"), vErr)

    for args <- List(List("test", "+", "ship"), List("a.fixed", "+", "b.fixed")) do
      val (code, out, err) = runCli(args*)
      assertEquals((code, out), (2, ""), args.mkString(" "))
      assert(err.contains("composed commands"), err)

    for unknown <- List("build", "run", "foobar") do
      val (code, out, err) = runCli(unknown, "examples/01_basics.fixed")
      assertEquals((code, out), (2, ""), unknown)
      assert(err.startsWith(s"usage: unknown command '$unknown'"), err)
      assert(!err.contains("cannot read"), err)

  test("legitimate filenames are preserved: explicit relative paths, .fixed names, and paths after '--'"):
    val okCode = "fn main() -> () = ()\n"
    val linkNamed = writeFixture("link", okCode)
    val linkFixed = writeFixture("link.fixed", okCode)
    val dashNamed = writeFixture("-dash.fixed", okCode)

    val (c1, o1, e1) = runCli(linkNamed.toString)
    assertEquals((c1, e1), (0, ""))
    assert(o1.contains(linkNamed.toString), o1)

    val (c2, o2, e2) = runCli(linkFixed.toString)
    assertEquals((c2, e2), (0, ""))
    assert(o2.contains(linkFixed.toString), o2)

    val (c3, o3, e3) = runCli("--", dashNamed.toString)
    assertEquals((c3, e3), (0, ""))
    assert(o3.contains(dashNamed.toString), o3)

    val (c4, o4, e4) = runCli("--require-proved", "--", dashNamed.toString)
    assertEquals((c4, e4), (0, ""))
    assert(o4.contains(dashNamed.toString), o4)

    val ll = testDir.resolve("dash-out.ll")
    val (c5, o5, e5) = runCli("compile", "-o", ll.toString, "--", dashNamed.toString)
    assertEquals((c5, e5), (0, ""))
    assert(o5.startsWith("props:"), o5)

    val (c6, o6, e6) = runCli("./nonexistent-link")
    assertEquals((c6, o6), (2, ""))
    assert(e6.startsWith("cannot read ./nonexistent-link:"), e6)

  test("an open prop is said to be open, with why, on standard error; the lock says the same again"):
    val code =
      """data L:
        |    N
        |    C(h: u64, t: L)
        |rec fn never(a: L) -> bool = match a:
        |    L.N => false
        |    L.C(_, t) => never(t)
        |fn short(a: L) -> bool = match a:
        |    L.N => true
        |    L.C(_, t) => match t:
        |        L.N => true
        |        L.C(_, u) => match u:
        |            L.N => true
        |            L.C(_, _) => false
        |prop brief: forall (a: L) -> short(a) || never(a)
        |fn main() -> () = ()
        |""".stripMargin
    val src = writeFixture("open-prop.fixed", code).toString
    val (c1, o1, e1) = runCli(src, "--no-prop-cache")
    assertEquals(c1, 0)
    assert(e1.contains("warning[W121]: prop brief is open: "), e1)
    assert(o1.contains("1 open"), o1)
    val (c2, _, e2) = runCli(src)
    assertEquals((c2, e2), (0, e1))

  test("leading '--' from sbt 'run -- ...' works for subcommands, flags and files"):
    val src = writeFixture("sbt-ok.fixed", "fn main() -> () = ()\n").toString
    val ll = testDir.resolve("sbt-ok.ll").toString

    val (c1, o1, e1) = runCli("--", "compile", src, "-o", ll)
    assertEquals((c1, e1), (0, ""))
    assert(o1.startsWith("props:"), o1)

    val (c2, o2, e2) = runCli("--", src, "--require-proved")
    assertEquals((c2, e2), (0, ""))
    assert(o2.contains(src), o2)

    val (c3, o3, e3) = runCli("--", "--help")
    assertEquals((c3, e3), (0, ""))
    assert(o3.startsWith("usage:"), o3)

    val (c4, o4, e4) = runCli("--")
    assertEquals((c4, o4), (2, ""))
    assert(e4.startsWith("usage:"), e4)

  test("help commands and flags print to stdout and exit 0; invalid help topics exit 2"):
    for args <- List(
        List("--help"),
        List("-h"),
        List("help"),
        List("help", "compile"),
        List("help", "ship"),
        List("help", "link"),
        List("compile", "--help"),
        List("ship", "-h"),
        List("link", "--help")
      )
    do
      val (code, out, err) = runCli(args*)
      assertEquals((code, err), (0, ""), args.mkString(" "))
      assert(out.startsWith("usage:"), s"${args.mkString(" ")} -> $out")

    val (badCode, badOut, badErr) = runCli("help", "bogus")
    assertEquals((badCode, badOut), (2, ""))
    assert(badErr.startsWith("usage: unknown help topic 'bogus'"), badErr)

  test("unknown, malformed, scoped and conflicting flags fail with exit 2 and empty stdout"):
    val src = writeFixture("flags.fixed", "fn main() -> () = ()\n").toString
    val ll = testDir.resolve("flags.ll").toString
    val badInvocations: List[(List[String], String)] = List(
      List("--bogus", src) -> "unknown flag '--bogus'",
      List("compile", src, "-o", ll, "--bogus") -> "unknown flag '--bogus'",
      List("--prover-steps=-1", src) -> "invalid value '-1' for '--prover-steps'",
      List("--prover-steps=abc", src) -> "invalid value 'abc' for '--prover-steps'",
      List("--prover-steps=", src) -> "invalid value '' for '--prover-steps'",
      List("--prover-steps", src) -> "flag '--prover-steps' requires '=VALUE'",
      List("--constant-steps=-1", src) -> "invalid value '-1' for '--constant-steps'",
      List("--constant-steps", src) -> "flag '--constant-steps' requires '=VALUE'",
      List("--budget", "-1", src) -> "invalid value '-1' for '--budget'",
      List("--budget", "abc", src) -> "invalid value 'abc' for '--budget'",
      List(src, "--budget") -> "flag '--budget' requires a non-negative integer",
      List("--max-step-inline-size=-1", src) -> "invalid value '-1' for '--max-step-inline-size'",
      List("--max-step-inline-size=x", src) -> "invalid value 'x' for '--max-step-inline-size'",
      List("--require-proved=true", src) -> "flag '--require-proved' does not take a value",
      List("compile", src, "--explain-memory", "--format") -> "flag '--format' requires a value",
      List("compile", src, "--explain-memory", "--format", "xml") -> "unknown format 'xml'",
      List("compile", src, "--explain-memory", "--format=yaml") -> "unknown format 'yaml'",
      List("compile", src, "--explain-memory", "--format=text", "--format=json") -> "conflicting '--format' flags",
      List("--stats", src) -> "flag '--stats' is not valid in check mode",
      List("compile", src, "-o", ll, "--stats") -> "flag '--stats' is only valid with 'ship'",
      List("compile", src, "-o", ll, "--dev") -> "flag '--dev' is only valid with 'ship'",
      List("compile", src, "-o", ll, "--save-temps") -> "flag '--save-temps' is only valid with 'ship'",
      List("compile", src, "-o", ll, "--target=wasm32-wasip1") -> "flag '--target' is only valid with 'ship'",
      List("ship", src, "-o", ll, "--explain-memory") -> "flag '--explain-memory' is only valid with 'compile'",
      List("compile", src) -> "compile requires '-o <out>' or an '--explain-*' report flag",
      List("compile", src, "-o", ll, "--explain-memory") -> "cannot be combined",
      List("compile", src, "--explain-memory", "--explain-effects") -> "cannot be combined",
      List("compile", src, "-o") -> "flag '-o' requires an output path",
      List("compile", src, "-o", "") -> "flag '-o' requires a non-empty output path",
      List("compile", src, "-o", "--format", "json") -> "flag '-o' requires an output path",
      List("ship", src) -> "ship requires '-o <out>'",
      List("ship", "--target", "wasm32-wasip1", src, "-o", ll) -> "flag '--target' requires '=VALUE'"
    )
    for (args, expected) <- badInvocations do
      val (code, out, err) = runCli(args*)
      assertEquals((code, out), (2, ""), args.mkString(" "))
      assert(err.startsWith("usage:"), s"${args.mkString(" ")} -> $err")
      assert(err.contains(expected), s"${args.mkString(" ")}: expected '$expected' in '$err'")

  test("built-in --explain-memory accepts --format json, --format=json, --format text in any position"):
    val src = writeFixture("mem.fixed", "fn unused(x: u64) -> u64 = 0\nfn main() -> () = ()\n").toString
    val unit = fixed.driver.Compiler.compile(CompilationUnit(SourceFile.fromPath(src)))
    val expectedJson =
      MemoryReport.json(unit, Backend.analyse(unit).fold(ds => fail(s"lowering failed: $ds"), identity)) + "\n"

    for args <- List(
        List("compile", src, "--explain-memory", "--format", "json"),
        List("compile", src, "--explain-memory", "--format=json"),
        List("compile", "--format=json", src, "--explain-memory")
      )
    do
      val (code, out, err) = runCli(args*)
      assertEquals((code, out), (0, expectedJson), args.mkString(" "))
      assert(err.contains("warning[W021]"), err)

    val (tCode, tOut, tErr) = runCli("compile", src, "--explain-memory", "--format=text")
    assertEquals(tCode, 0, tErr)
    assert(tOut.contains("functions:"), tOut)
    assert(tErr.contains("warning[W021]"), tErr)

  test(
    "RP5.5 JSON routing for check: emits one JSON doc on stdout even on E106/type/parse errors; IO error leaves stdout empty"
  ):
    val warnSrc = writeFixture("chk-warn.fixed", "fn f(x: u64) -> u64 = 0\nfn main() -> () = ()\n").toString
    val assumedSrc =
      writeFixture(
        "chk-assumed.fixed",
        "cap C:\n    assume prop p: forall (s: Self) -> true\nfn main() -> () = ()\n"
      ).toString
    val badTypeSrc = writeFixture("chk-bad.fixed", "fn f() -> u64 = true\nfn main() -> () = ()\n").toString
    val badParseSrc = writeFixture("chk-parse.fixed", "fn f(x: i64 -> i64 = x\n").toString

    val (c1, o1, e1) = runCliWith(mockHandlers, warnSrc, "--format=json")
    assertEquals(c1, 0)
    assertEquals(o1, """{"files":1,"errors":false}""" + "\n")
    assert(e1.contains("warning[W021]"), e1)

    val (c2, o2, e2) = runCliWith(mockHandlers, assumedSrc, "--require-proved", "--format", "json")
    assertEquals(c2, 20)
    assertEquals(o2, """{"files":1,"errors":true}""" + "\n")
    assert(e2.contains("error[E106]"), e2)

    val (c3, o3, e3) = runCliWith(mockHandlers, badTypeSrc, "--format=json")
    assertEquals(c3, 6)
    assertEquals(o3, """{"files":1,"errors":true}""" + "\n")
    assert(e3.contains("error[T002]"), e3)

    val (c4, o4, e4) = runCliWith(mockHandlers, badParseSrc, "--format=json")
    assertEquals(c4, 4)
    assertEquals(o4, """{"files":1,"errors":true}""" + "\n")
    assert(e4.contains("error[P"), e4)

    val (c5, o5, e5) = runCliWith(mockHandlers, testDir.resolve("missing.fixed").toString, "--format=json")
    assertEquals((c5, o5), (2, ""))
    assert(e5.startsWith("cannot read"), e5)

  test("RP5.5 JSON routing for compile -o, --explain-effects, --explain-cardinality, --explain-selection and link"):
    val warnSrc = writeFixture("bld-warn.fixed", "fn f(x: u64) -> u64 = 0\nfn main() -> () = ()\n").toString
    val badTypeSrc = writeFixture("bld-bad.fixed", "fn f() -> u64 = true\nfn main() -> () = ()\n").toString
    val badParseSrc = writeFixture("bld-parse.fixed", "fn f(x: i64 -> i64 = x\n").toString
    val ll = testDir.resolve("bld-warn.ll").toString

    val (c1, o1, e1) = runCliWith(mockHandlers, "compile", warnSrc, "-o", ll, "--format=json")
    assertEquals(c1, 0, e1)
    assertEquals(o1, s"""{"file":"$warnSrc","props":0,"errors":false}\n""")
    assert(e1.contains("warning[W021]"), e1)

    val (c2, o2, e2) = runCliWith(mockHandlers, "compile", badTypeSrc, "-o", ll, "--format=json")
    assertEquals((c2, o2), (6, ""))
    assert(e2.contains("error[T002]"), e2)

    val (c3, o3, e3) = runCliWith(mockHandlers, "compile", warnSrc, "--explain-effects", "--format=json")
    assertEquals(c3, 0)
    assertEquals(o3, s"""{"effects_for":"$warnSrc"}\n""")
    assert(e3.contains("warning[W021]"), e3)

    val (c4, o4, e4) = runCliWith(mockHandlers, "compile", badParseSrc, "--explain-effects", "--format=json")
    assertEquals((c4, o4), (4, ""))
    assert(e4.contains("error[P"), e4)

    val (c5, o5, e5) = runCliWith(mockHandlers, "compile", warnSrc, "--explain-cardinality", "--format=json")
    assertEquals(c5, 0)
    assertEquals(o5, s"""{"data":[],"signatures":[],"file":"$warnSrc"}\n""")
    assert(e5.contains("warning[W021]"), e5)

    val (c6, o6, e6) = runCliWith(mockHandlers, "compile", badTypeSrc, "--explain-cardinality", "--format=json")
    assertEquals((c6, o6), (6, ""))
    assert(e6.contains("error[T002]"), e6)

    val (c7, o7, e7) = runCliWith(mockHandlers, "compile", warnSrc, "--explain-selection", "--format=json")
    assertEquals(c7, 0)
    assertEquals(o7, s"""{"selection":"$warnSrc"}\n""")
    assert(e7.contains("warning[W021]"), e7)

    val (c8, o8, e8) = runCliWith(mockHandlers, "link", "app.pkg", "--lock=app.lock", "--format=json")
    assertEquals((c8, e8), (0, ""))
    assertEquals(o8, """{"link":2,"format":"json"}""" + "\n")

    val pkgDir = Files.createDirectories(testDir.resolve("sample-pkg"))
    val manifest = Files.writeString(pkgDir.resolve("fixed.json"), "{}")
    val pkgOut = testDir.resolve("sample-pkg-out")
    val (c9, o9, e9) =
      runCliWith(mockHandlers, "compile", manifest.toString, "-o", pkgOut.toString, "--prover-steps=42")
    assertEquals((c9, e9), (0, ""))
    assertEquals(o9, """{"pkg":"fixed.json","out":"sample-pkg-out","steps":42}""" + "\n")

    val (c10, o10, e10) = runCliWith(mockHandlers, "compile", pkgDir.toString, "-o", pkgOut.toString)
    assertEquals((c10, e10), (0, ""))
    assertEquals(o10, """{"pkg":"sample-pkg","out":"sample-pkg-out","steps":0}""" + "\n")

  test("unwired optional report/link commands fail cleanly with exit 2 and empty stdout"):
    val src = writeFixture("unwired.fixed", "fn main() -> () = ()\n").toString
    for args <- List(
        List("compile", src, "--explain-cardinality"),
        List("compile", src, "--explain-selection"),
        List("link", "app-pkg")
      )
    do
      val (code, out, err) = runCli(args*)
      assertEquals((code, out), (2, ""), args.mkString(" "))
      assert(err.contains("is not implemented yet"), s"${args.mkString(" ")} -> $err")

  test("integrated real PropReport and EffectReport JSON output via Commands.run"):
    val okSrc = writeFixture("real-ok.fixed", "fn f(x: u64) -> u64 = 0\nfn main() -> () = ()\n").toString
    val badParseSrc = writeFixture("real-parse.fixed", "fn f(x: i64 -> i64 = x\n").toString
    val effSrc = writeFixture("real-eff.fixed", "fn per(a: i64, b: i64) -> i64 with Arithmetic = a / b\n").toString
    val ll = testDir.resolve("real-ok.ll").toString

    val (c1, o1, e1) = runCliWith(Commands.defaultHandlers, okSrc, "--format=json")
    assertEquals(c1, 0)
    assert(
      o1.trim.startsWith("{\"counts\":") && o1.contains("\"files\":[{\"file\":") && o1.contains("\"available\":true"),
      o1
    )
    assert(e1.contains("warning[W021]"), e1)

    val (c2, o2, e2) = runCliWith(Commands.defaultHandlers, badParseSrc, "--format", "json")
    assertEquals(c2, 4)
    assert(o2.contains("\"available\":false") && o2.contains("\"counts\":null"), o2)
    assert(e2.contains("error[P"), e2)

    val (c3, o3, e3) = runCliWith(Commands.defaultHandlers, "compile", okSrc, "-o", ll, "--format=json")
    assertEquals(c3, 0, e3)
    assert(o3.trim.startsWith("{\"counts\":") && o3.contains("\"available\":true"), o3)
    assert(e3.contains("warning[W021]"), e3)

    val (c4, o4, e4) = runCliWith(Commands.defaultHandlers, "compile", effSrc, "--explain-effects", "--format=json")
    assertEquals(c4, 0)
    assert(
      o4.trim.startsWith("{\"file\":") && o4.contains("\"function\":\"per\"") && o4.contains("\"DivideByZero\""),
      o4
    )
    assert(e4.contains(effSrc), e4)

    val (c5, o5, e5) =
      runCliWith(Commands.defaultHandlers, "compile", badParseSrc, "--explain-effects", "--format=json")
    assertEquals((c5, o5), (4, ""))
    assert(e5.contains("error[P"), e5)

  test("CLI subprocess probes: help exits 0, unsupported subcommand exits 2, memory and verdict JSON separate streams"):
    val (hCode, hOut, hErr) = runSubprocess("--help")
    assertEquals((hCode, hErr), (0, ""))
    assert(hOut.startsWith("usage:"), hOut)

    val (uCode, uOut, uErr) = runSubprocess("release", "examples/01_basics.fixed")
    assertEquals((uCode, uOut), (2, ""))
    assert(uErr.startsWith("usage: command 'release' is not implemented yet"), uErr)

    val warnSrc = writeFixture("probe-warn.fixed", "fn f(x: u64) -> u64 = 0\nfn main() -> () = ()\n").toString
    val (mCode, mOut, mErr) = runSubprocess("compile", warnSrc, "--explain-memory", "--format=json")
    assertEquals(mCode, 0, mErr)
    assert(mOut.trim.startsWith("{\"functions\":") && mOut.trim.endsWith("}"), mOut)
    assert(mErr.contains("warning[W021]"), mErr)

    val (vCode, vOut, vErr) = runSubprocess(warnSrc, "--format=json")
    assertEquals(vCode, 0, vErr)
    assert(vOut.trim.startsWith("{\"counts\":") && vOut.trim.endsWith("}"), vOut)
    assert(vErr.contains("warning[W021]"), vErr)

  test("default cardinality handlers count all four functions from bool to bool"):
    val src = writeFixture("card.fixed", "fn flip(b: bool) -> bool = !b\n").toString
    val args = List("compile", src, "--explain-cardinality")
    val (code, text, err) = runCliWith(Commands.defaultHandlers, args*)
    assertEquals((code, err), (0, ""))
    assert(text.contains("flip: bool -> bool => 4"), text)
    val (status, json, errors) = runCliWith(Commands.defaultHandlers, (args ++ List("--format", "json"))*)
    assertEquals((status, errors), (0, ""))
    assert(json.contains("\"finite\":4"), json)

  test("--prover-steps=N is taken from any position; a malformed one stays for the usage error"):
    assertEquals(
      Commands.proverSteps(List("compile", "--prover-steps=500", "f.fixed")),
      (Some(500L), List("compile", "f.fixed"))
    )
    assertEquals(Commands.proverSteps(List("--prover-steps=7", "f.fixed")), (Some(7L), List("f.fixed")))
    assertEquals(Commands.proverSteps(List("f.fixed", "--prover-steps=7")), (Some(7L), List("f.fixed")))
    assertEquals(Commands.proverSteps(List("f.fixed")), (None, List("f.fixed")))
    assertEquals(Commands.proverSteps(List("--prover-steps=-1")), (None, List("--prover-steps=-1")))
    assertEquals(Commands.proverSteps(List("--prover-steps=x")), (None, List("--prover-steps=x")))

  test("--warn-parameter-specificity and --no-warn-parameter-specificity control W119 and JSON edits"):
    val src = writeFixture(
      "w119-cli.fixed",
      """|pub fn pubGreater(a: f64, b: f64) -> f64 = if a.ieeeLt(b): b else: a
         |fn privGreater(a: f64, b: f64) -> f64 = if a.ieeeLt(b): b else: a
         |fn main() -> () =
         |    let x = 1.0
         |    let y = 2.0
         |    let _ = privGreater(x, y)
         |    let _ = pubGreater(x, y)
         |""".stripMargin
    ).toString
    val (cDef, oDef, eDef) = runCliWith(Commands.defaultHandlers, src, "--format=json")
    assertEquals(cDef, 0)
    assert(eDef.contains("warning[W119]: privGreater"), eDef)
    assert(!eDef.contains("pubGreater"), eDef)
    assert(oDef.contains("\"warnings\"") && oDef.contains("\"edits\""), oDef)

    val (cOff, oOff, eOff) =
      runCliWith(Commands.defaultHandlers, "--no-warn-parameter-specificity", src, "--format=json")
    assertEquals((cOff, eOff), (0, ""))
    assert(!oOff.contains("\"W119\""), oOff)

    val (cAll, _, eAll) = runCliWith(Commands.defaultHandlers, "--warn-parameter-specificity=all", src)
    assertEquals(cAll, 0)
    assert(eAll.contains("privGreater") && eAll.contains("pubGreater"), eAll)

    val (cBad, _, eBad) = runCli("--warn-parameter-specificity=bogus", src)
    assertEquals(cBad, 2)
    assert(eBad.contains("unknown mode 'bogus'"), eBad)

    val (cConf, _, eConf) = runCli("--no-warn-parameter-specificity", "--warn-parameter-specificity=all", src)
    assertEquals(cConf, 2)
    assert(eConf.contains("conflicting '--warn-parameter-specificity'"), eConf)
