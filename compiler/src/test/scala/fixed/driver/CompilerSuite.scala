package fixed.driver

import fixed.*
import fixed.ast.Trees
import fixed.backend.{Backend, MemoryReport}
import fixed.cli.Commands
import fixed.core.Type
import fixed.diagnostics.{DiagCode, Diagnostic, Severity}
import fixed.source.{SourceFile, Span}

class CompilerSuite extends munit.FunSuite:

  /** `fixed <args>`: its exit code, standard output and standard error. */
  private def runMain(args: String*): (Int, String, String) =
    val (out, err) = (java.io.ByteArrayOutputStream(), java.io.ByteArrayOutputStream())
    val code = Console.withErr(err)(Console.withOut(out)(Commands.run(args.toArray)))
    (code, out.toString, err.toString)

  private def driverFile(name: String, code: String): String =
    val dir = java.nio.file.Files.createDirectories(java.nio.file.Path.of("target", "driver-tests"))
    java.nio.file.Files.writeString(dir.resolve(name), code).toString

  private def compileFile(path: String) = Compiler.compile(CompilationUnit(SourceFile.fromPath(path)))

  test("every example runs through parser, Namer and Typer"):
    val examples = new java.io.File("examples").listFiles(_.getName.endsWith(".fixed")).sorted.toList
    assert(examples.nonEmpty)
    examples.foreach { f =>
      val unit = compileFile(f.getPath)
      assert(unit.tree.isDefined, f.getName)
      assert(unit.symbols.scope.nonEmpty, f.getName)
      assert(unit.typing.isDefined, f.getName)
    }

  test(
    "M4/M5: examples 01 through 06 compile with no error; their only warnings are W060 for the prelude names they take"
  ):
    val hidden = Map(
      2 -> List("Sequencing", "Folding", "Filtering", "Empty", "Optional", "Sized", "RandomAccess"),
      3 -> List("Optional", "Fail"),
      4 -> List("Json"),
      5 -> List("inspect"),
      6 -> List("Optional")
    )
    (1 to 6).foreach { i =>
      val f = new java.io.File("examples").listFiles(_.getName.startsWith(f"$i%02d_")).head
      val ds = compileFile(f.getPath).diagnostics
      assertEquals(ds.map(_.code).distinct.filter(_ != DiagCode.W060), Nil, f.getName)
      assertEquals(ds.map(_.message.drop(1).takeWhile(_ != '`')), hidden.getOrElse(i, Nil), f.getName)
    }

  test("item 46: examples 09 and 10 have no typer error; the only warning of 10 is T005, of a feature not built"):
    List("09_" -> Nil, "10_" -> List(DiagCode.T005)).foreach { (prefix, codes) =>
      val f = new java.io.File("examples").listFiles(_.getName.startsWith(prefix)).head
      assertEquals(compileFile(f.getPath).diagnostics.map(_.code).distinct, codes, f.getName)
    }

  test("4.0.M1: the typer hands its recorded types to later phases"):
    val unit = compileFile("examples/01_basics.fixed")
    val main = unit.tree.toList
      .flatMap { case Trees.CompilationUnit(items, _) => items; case _ => Nil }
      .collectFirst { case f: Trees.FnDecl if f.name == "main" => f }
      .get
    val stmts = main.body.collect { case Trees.Block(ss, _) => ss }.get
    val call = stmts.last match
      case a: Trees.Apply => a
      case other          => fail(s"expected `printFibs(20)`, got $other")
    assertEquals(unit.typeOf(call), Some(Type.UnitType))

    /** `printFibs(20)`: the literal's variable is solved to the parameter's type. */
    val literal = call.args.head
    assertEquals(unit.typeOf(literal), Some(Type.PrimType("u64")))

  test("a unit with parse errors stops before the typer"):
    val unit = compileCode("fn f(x: i64 -> i64 = x\n")
    assert(unit.hasErrors)
    assert(unit.diagnostics.forall(_.code.toString.startsWith("P")), unit.diagnostics)
    assertEquals(unit.typing, None)

  test("4.1.M4: --no-specialise is taken from any position"):
    val plain = List("compile", "f.fixed", "-o", "out")
    assertEquals(Commands.modeOf(plain), (backend.Mode.Default, plain))
    List(0, 1, 2, 4).foreach { i =>
      assertEquals(Commands.modeOf(plain.patch(i, List("--no-specialise"), 0)), (backend.Mode.NoSpecialise, plain))
    }

  test("--no-ownership-clones is taken from any position and combines with --budget"):
    val plain = List("ship", "f.fixed", "-o", "out")
    List(0, 1, 2, 4).foreach { i =>
      val off = Commands.modeOf(plain.patch(i, List("--no-ownership-clones"), 0))
      assertEquals(off, (backend.Mode.Default.copy(ownership = false), plain))
    }
    assertEquals(
      Commands.modeOf(plain ++ List("--budget", "7", "--no-ownership-clones"))._1,
      backend.Mode(7, ownership = false)
    )
    assertEquals(
      Commands.modeOf(List("--no-ownership-clones", "--no-specialise"))._1,
      backend.Mode(0, ownership = false)
    )

  test("--no-fusion is taken from any position and combines with --no-specialise"):
    val plain = List("ship", "f.fixed", "-o", "out")
    List(0, 2, 4).foreach { i =>
      assertEquals(
        Commands.modeOf(plain.patch(i, List("--no-fusion"), 0)),
        (backend.Mode.Default.copy(fusion = false), plain)
      )
    }
    assertEquals(Commands.modeOf(List("--no-fusion", "--no-specialise"))._1, backend.Mode(0, fusion = false))

  test("--no-scalar is taken from any position and combines with --no-specialise"):
    val plain = List("ship", "f.fixed", "-o", "out")
    List(0, 2, 4).foreach { i =>
      assertEquals(
        Commands.modeOf(plain.patch(i, List("--no-scalar"), 0)),
        (backend.Mode.Default.copy(scalar = false), plain)
      )
    }
    assertEquals(Commands.modeOf(List("--no-scalar", "--no-specialise"))._1, backend.Mode(0, scalar = false))

  test("--no-parallel is taken from any position"):
    val plain = List("ship", "f.fixed", "-o", "out")
    List(0, 2, 4).foreach { i =>
      val off = Commands.modeOf(plain.patch(i, List("--no-parallel"), 0))
      assertEquals(off, (backend.Mode.Default.copy(parallel = false), plain))
    }

  test("decision 16: --max-step-inline-size=N and --no-step-copies, anywhere; --no-specialise keeps the copies"):
    val plain = List("ship", "f.fixed", "-o", "out")
    assertEquals(Commands.modeOf(plain)._1.steps, Some(backend.Steps.defaultSize))
    assertEquals(
      Commands.modeOf("--max-step-inline-size=5" :: plain),
      (backend.Mode.Default.copy(steps = Some(5)), plain)
    )
    assertEquals(Commands.modeOf(plain :+ "--no-step-copies"), (backend.Mode.Default.copy(steps = None), plain))
    assertEquals(Commands.modeOf(List("--no-specialise"))._1.steps, Some(backend.Steps.defaultSize))
    assertEquals(Commands.modeOf(plain :+ "--max-step-inline-size=x")._2, plain :+ "--max-step-inline-size=x")
    assertEquals(Commands.modeOf(plain :+ "--max-step-inline-size=-1")._2, plain :+ "--max-step-inline-size=-1")
    assertEquals(Commands.modeOf(List("--max-step-inline-size=5", "--no-step-copies"))._1.steps, None)

  test(
    "ship's --target=, --sysroot=, --clang=, --gpu-arch= and --hipcc= are taken from any position; an empty one is a usage error"
  ):
    val plain = List("f.fixed", "-o", "out")
    val flags =
      List(
        "--target=wasm32-wasip1",
        "--sysroot=/sdk/root",
        "--clang=/sdk/clang",
        "--gpu-arch=gfx1151",
        "--hipcc=/r/hipcc"
      )
    for i <- 0 to plain.size do
      assertEquals(
        Commands.shipOptions(plain.patch(i, flags, 0)),
        (
          Some("wasm32-wasip1"),
          Some(java.nio.file.Path.of("/sdk/root")),
          Some("/sdk/clang"),
          Some("gfx1151"),
          Some("/r/hipcc"),
          plain
        )
      )
    assertEquals(Commands.shipOptions(plain), (None, None, None, None, None, plain))
    for flag <- List("--target=", "--sysroot=", "--clang=", "--gpu-arch=", "--hipcc=") do
      val (code, out, err) = runMain("ship", flag, "f.fixed", "-o", "out")
      assertEquals((code, out), (2, ""), flag)
      assert(err.startsWith("usage:"), err)
    assertEquals(runMain("ship", "--target=wasm32-wasip1", "f.fixed")._1, 2)

  test("a build's clang and sysroot: the explicit ones, and none beyond clang on PATH for a native target"):
    val (wasm, root) = (Some("wasm32-wasip1"), java.nio.file.Path.of("/sdk/root"))
    assertEquals(Backend.compilerFor(wasm, Some("/sdk/clang")), "/sdk/clang")
    assertEquals(Backend.compilerFor(None, None), "clang")
    assertEquals(Backend.compilerFor(Some("x86_64-linux-gnu"), None), "clang")
    assertEquals(Backend.sysrootFor(wasm, Some(root)), Right(Some(root)))
    assertEquals(Backend.sysrootFor(None, None), Right(None))
    assertEquals(Backend.sysrootFor(Some("x86_64-linux-gnu"), None), Right(None))

  test(
    "--cpu names the processor by the flag its architecture has, never fuses a product and a sum, and is not a GPU's"
  ):
    val v3 = Some("x86-64-v3")
    assertEquals(Backend.cpuFlags(Some("x86_64-linux-gnu"), v3), List("-march=x86-64-v3", "-ffp-contract=off"))
    assertEquals(
      Backend.cpuFlags(Some("aarch64-linux-gnu"), Some("cortex-a76")),
      List("-mcpu=cortex-a76", "-ffp-contract=off")
    )
    assertEquals(Backend.cpuFlags(None, None), Nil)
    val gpu = Backend.ship("", java.nio.file.Path.of("unused"), target = Some("amdgcn"), cpu = v3)
    assertEquals(gpu.left.map(_.code), Left(DiagCode.B004))
    val (code, out, err) = runMain("ship", "--cpu=", "f.fixed", "-o", "out")
    assertEquals((code, out), (2, ""))
    assert(err.startsWith("usage:"), err)

  test("4.1.M8: --budget <n> is taken from any position; a malformed one stays for the usage error"):
    val plain = List("ship", "f.fixed", "-o", "out")
    List(0, 1, 2, 4).foreach { i =>
      assertEquals(Commands.modeOf(plain.patch(i, List("--budget", "7"), 0)), (backend.Mode(7), plain))
    }
    assertEquals(Commands.modeOf(plain :+ "--budget")._2, plain :+ "--budget")
    assertEquals(Commands.modeOf(plain ++ List("--budget", "-1"))._2, plain ++ List("--budget", "-1"))

  test("Rule 7.1.a: no expression builds a value of a type with no body"):
    val unit = compileCode("data Metres\nfn mk() -> Metres = Metres.Metres\n")
    assertEquals(unit.diagnostics.map(_.code), List(DiagCode.T001))

  test("Rule RP5.5: every diagnostic code has a class of the table; a code is `W…` iff it is only a warning (class 0)"):
    val classes = Set(0) ++ (3 to 20).filterNot(_ == 13) + 99
    DiagCode.values.foreach(c => assert(classes.contains(c.errorClass), s"$c has class ${c.errorClass}"))
    DiagCode.values.foreach(c => assertEquals(c.toString.startsWith("W"), c.errorClass == 0, c))
    intercept[IllegalArgumentException](Diagnostic(Severity.Error, DiagCode.W021, Span(0, 0), ""))

  test("Rule P7.6: `--require-proved`, in any position, makes an assumed prop E106 and the run class 20"):
    val src = driverFile("assumed.fixed", "cap C:\n    assume prop p: forall (s: Self) -> true\nfn main() -> () = ()\n")
    val (plain, out, _) = runMain(src)
    assertEquals(plain, 0)
    assert(out.endsWith("props: 0 proved, 1 assumed, 0 open, 0 failed\n"), out)
    val ll = src.replace(".fixed", ".ll")
    List(
      List("--require-proved", src),
      List(src, "--require-proved"),
      List("compile", src, "--require-proved", "-o", ll)
    )
      .foreach { args =>
        val (code, _, err) = runMain(args*)
        assertEquals(code, 20, err)
        assert(err.contains("error[E106]: prop C.p is not proved (status: assumed)"), err)
      }

  test("Rule P7.6: `--no-prop-cache`, in any position, takes no result of a forged props.lock, on every command"):
    val src = driverFile("forged.fixed", "cap C:\n    prop p: false\nfn main() -> () = ()\n")
    val lock = java.nio.file.Path.of(src).resolveSibling("props.lock")
    assertEquals(runMain(src)._1, 11)
    val (props, others) = java.nio.file.Files.readString(lock).linesIterator.toList.partition(l =>
      l.contains(""""kind":"prop"""") && l.contains("forged.fixed")
    )
    val body = props.head.replace(""""status":"failed"""", """"status":"proved"""").replaceFirst(""","check":.*""", "}")
    val line = body.dropRight(1) + s""","check":"${prover.PropsLock.hash(body)}"}"""
    def forge() = java.nio.file.Files.writeString(lock, (others :+ line).mkString("", "\n", "\n"))
    val _ = forge()
    val (taken, out, _) = runMain("--require-proved", src)
    assertEquals(taken, 0)
    assert(out.contains("1 proved"), out)
    List(
      List("--no-prop-cache", src),
      List(src, "--no-prop-cache"),
      List("compile", src, "--no-prop-cache", "-o", src.replace(".fixed", ".ll")),
      List("compile", src, "--explain-selection", "--no-prop-cache"),
      List("link", src, "--no-prop-cache")
    ).foreach { args =>
      val _ = forge()
      val (code, _, err) = runMain(args*)
      assertEquals(code, 11, s"$args: $err")
      assert(err.contains("error[E102]: prop failed: C.p"), err)
    }

  test("a build that succeeds prints its warnings on the standard error and exits 0 (`fixed compile -o`, as `ship`)"):
    val src = driverFile("warn.fixed", "fn f(x: u64) -> u64 = 0\nfn main() -> () = ()\n")
    val (code, out, err) = runMain("compile", src, "-o", src.replace(".fixed", ".ll"))
    assertEquals((code, out), (0, "props: 0 proved, 0 assumed, 0 open, 0 failed\n"), err)
    assert(err.contains("warning[W021]"), err)

  test(
    "Rule RP5.5: `--explain-memory --format json` with a warning prints only the JSON report on the standard output"
  ):
    val src = driverFile("warn-json.fixed", "fn f(x: u64) -> u64 = 0\nfn main() -> () = ()\n")
    val (code, out, err) = runMain("compile", src, "--explain-memory", "--format", "json")
    val unit = compileFile(src)
    val report = MemoryReport.json(unit, Backend.analyse(unit).fold(ds => fail(s"lowering failed: $ds"), identity))
    assertEquals((code, out), (0, report + "\n"), err)
    assert(err.contains("warning[W021]"), err)

  test(
    "Rule RP5.5: a failing build prints its error on the standard error, and the check only its summary line on the standard output"
  ):
    val src = driverFile("bad.fixed", "fn f() -> u64 = true\nfn main() -> () = ()\n")
    val (code, out, err) = runMain("compile", src, "-o", src.replace(".fixed", ".ll"))
    assertEquals((code, out), (6, ""), err)
    assert(err.contains("error[T002]"), err)
    val (checked, line, errors) = runMain(src)
    assertEquals((checked, line), (6, s"$src: parsed 2 top-level items\n"), errors)
    assert(errors.contains("error[T002]"), errors)

  test("`fixed compile <file> --explain-effects` prints each function's effect summary table (Rule E3.6.e.4)"):
    val code = "fn per(a: i64, b: i64) -> i64 with Arithmetic = a / b\n" +
      "fn ap(f: (u64) -> u64 with Overflow, x: u64) -> u64 with Overflow = f(x)\nfn pure(x: u64) -> u64 = x\n" +
      "fn t(n: u8) -> u8 with Overflow = n * 3\nfn s(n: u8) -> u8 with Overflow = t(n + 1)\n" +
      "fn gd(n: u8) -> u8 with Overflow = if n > 9: Overflow.overflow() else: n\n"
    val src = driverFile("table.fixed", code)
    val (exit, out, err) = runMain("compile", src, "--explain-effects")
    assertEquals(exit, 0, err)
    val b = code.indexOf("a / b") + 1
    assertEquals(
      out.linesIterator.mkString("\n").replaceAll("#[0-9]+", ""),
      List(
        "fn per",
        "  DivideByZero: 1 entry",
        s"    $src:1:$b: b != 0",
        "  Overflow: 1 entry",
        s"    $src:1:$b: (a != -9223372036854775808 || b != -1)",
        "  result: b != 0; a == ( * b + ); (0 < b implies  < b && 0 < ( + b)); (b < 0 implies b <  && ( + b) < 0); " +
          "(0 <= a implies 0 <= ); (a <= 0 implies  <= 0) => result == ",
        "fn ap",
        "  Overflow: never removable",
        "fn pure",
        "  result: result == x",
        "fn t",
        "  Overflow: 1 entry",
        s"    $src:4:35: n * 3 >= 0 && n * 3 <= 255",
        "  result: n * 3 >= 0 && n * 3 <= 255 => result == n * 3",
        "  tests:",
        s"    $src:4:35: n * 3 >= 0 && n * 3 <= 255",
        "fn s",
        "  Overflow: 2 entries",
        s"    $src:5:37: (n + 1) >= 0 && (n + 1) <= 255",
        s"    $src:5:35: n~1 == (n + 1); (n + 1) >= 0 && (n + 1) <= 255 => n~1 * 3 >= 0 && n~1 * 3 <= 255",
        "  result: (n + 1) >= 0 && (n + 1) <= 255; n~1 == (n + 1); n~1 * 3 >= 0 && n~1 * 3 <= 255 => result == n~1 * 3",
        "  tests:",
        s"    $src:5:35: n~1 == (n + 1); (n + 1) >= 0 && (n + 1) <= 255 => n~1 * 3 >= 0 && n~1 * 3 <= 255",
        s"    $src:5:37: (n + 1) >= 0 && (n + 1) <= 255",
        "fn gd",
        "  Overflow: 1 entry",
        s"    $src:6:46: !(n > 9)",
        "  result: !(n > 9) => result == n"
      ).mkString("\n")
    )

  test("Rule RP5.5: an output that cannot be written is class 18, from `fixed compile -o` (pins Commands.backend)"):
    val dir = java.nio.file.Files.createDirectories(java.nio.file.Path.of("target", "driver-tests"))
    val src = java.nio.file.Files.writeString(dir.resolve("ok.fixed"), "fn main() -> () = ()\n")
    val jvm = java.nio.file.Path.of(sys.props("java.home"), "bin", "java").toString
    val cmd =
      Seq(jvm, "-cp", sys.props("java.class.path"), "fixed.Main", "compile", src.toString, "-o", dir.toString)
    val run = new ProcessBuilder(cmd*).redirectErrorStream(true).start()
    val out = String(run.getInputStream.readAllBytes())
    assert(run.waitFor(60, java.util.concurrent.TimeUnit.SECONDS), out)
    assertEquals(run.exitValue(), 18, out)
    assert(!out.contains("props:"), out)

  test("Rule RP5.5: the exit code is the smallest class among the errors of the run"):
    def exit(sources: String*) =
      Diagnostic.exitCode(sources.toList.flatMap(s =>
        compileCode(s).diagnostics
      ))
    assertEquals(exit("fn f() -> u64 = 0\n"), 0)
    assertEquals(exit("fn f(x: u64) -> u64 = 0\n"), 0, "a warning (W021) sets no exit code")
    assertEquals(exit("fn f(x: i64 -> i64 = x\n"), 4)
    assertEquals(exit("fn f() -> u64 = true\n"), 6)
    assertEquals(exit("effect A:\n    fn a() -> u64\nfn f() -> u64 = A.a()\n"), 8, "an undeclared effect (E080)")
    assertEquals(exit("fn f() -> u64 = true\nfn g() -> u64 = nope\n"), 5)
    assertEquals(exit("fn f() -> u64 = true\n", "fn g(x: i64 -> i64 = x\n"), 4)
    val unsupported = "fn h(_x: (is Show) of u64) -> u64 = 0\n"
    assertEquals(exit(unsupported), 99)
    assertEquals(exit(unsupported, "fn f() -> u64 = true\n"), 6, "a limit of the compiler ranks below a type error")
    val b004 =
      diagnostics.Diagnostic(diagnostics.Severity.Error, DiagCode.B004, source.Span.NoSpan, "`clang` not found on PATH")
    assertEquals(Diagnostic.exitCode(List(b004)), 18)

  test("a body of 2000 statements overflows a 1 MiB stack and compiles on the compiler's (stack.Deep)"):
    val body = (0 until 2000).map(i => s"    Console.printLine(\"$i\")\n").mkString
    val unit = compileCode(s"use std.io.Console\n\nfn main() -> () with Console =\n$body")
    assertEquals(unit.diagnostics.filter(_.isError), Nil)
    assert(backend.Backend.compile(unit).isRight)

    /** A thread of that name runs the entries in place: on 1 MiB, lowering overflows. */
    val out = java.util.concurrent.atomic.AtomicReference[scala.util.Try[Unit]](scala.util.Success(()))
    val lower: Runnable = () => out.set(scala.util.Try(backend.Backend.compile(unit)).map(_ => ()))
    val t = Thread(Thread.currentThread.getThreadGroup, lower, "fixed-compiler", 1L << 20)
    t.setUncaughtExceptionHandler((_, e) => out.set(scala.util.Failure(e)))
    t.start()
    t.join()
    out.get match
      case scala.util.Failure(_: StackOverflowError) => ()
      case other                                     => fail(s"expected a stack overflow on 1 MiB, got $other")

  test("stack.Deep rethrows what its body throws, a fatal error as it is, and runs a nested body in place"):
    intercept[ArithmeticException](stack.Deep.run(1 / "".length))
    val overflow = StackOverflowError()
    val caught =
      try stack.Deep.run(scala.util.Failure(overflow).get)
      catch case e: StackOverflowError => e
    assert(caught eq overflow, caught)
    stack.Deep.run {
      val outer = Thread.currentThread
      assertEquals(outer.getName, "fixed-compiler")
      assert(stack.Deep.run(Thread.currentThread) eq outer)
    }
