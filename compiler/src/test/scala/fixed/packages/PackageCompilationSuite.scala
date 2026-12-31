package fixed.packages

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import fixed.ast.ResumptionKind
import fixed.backend
import fixed.cli.{Commands, PackageCli}
import fixed.diagnostics.DiagCode
import fixed.driver.{CompiledPackage, PackageCompiler}
import fixed.json.ArtifactJson
import fixed.prover.{PropsLock, Prover}
import fixed.source.SourceFile

class PackageCompilationSuite extends munit.FunSuite:

  private def withTempDir[A](prefix: String)(f: Path => A): A =
    val dir = Files.createTempDirectory(prefix)
    try f(dir)
    finally deleteRec(dir)

  private def deleteRec(p: Path): Unit =
    if Files.exists(p) then
      if Files.isDirectory(p) then
        val s = Files.list(p)
        try s.forEach(deleteRec)
        finally s.close()
      Files.deleteIfExists(p)
      ()

  private def writeFile(p: Path, content: String): Path =
    Option(p.getParent).foreach(Files.createDirectories(_))
    Files.writeString(p, content, UTF_8)
    p

  private def manifestJson(
      name: String,
      sources: List[String],
      deps: Map[String, String] = Map.empty,
      proverSteps: Option[Long] = None,
      shipBodies: Option[Boolean] = None
  ): String =
    val fields = List(
      "format" -> ArtifactJson.Value.Str("fixed-package-manifest"),
      "version" -> ArtifactJson.Value.Num(1),
      "name" -> ArtifactJson.Value.Str(name),
      "versionLabel" -> ArtifactJson.Value.Str("0.1.0"),
      "sources" -> ArtifactJson.Value.Arr(sources.map(ArtifactJson.Value.Str(_))),
      "dependencies" -> ArtifactJson.Value.Obj(deps.toList.map((k, v) => k -> ArtifactJson.Value.Str(v)))
    ) ++ proverSteps.map(n => "prover-steps" -> ArtifactJson.Value.Num(n)) ++
      shipBodies.map(b => "ship-bodies" -> ArtifactJson.Value.Bool(b))
    ArtifactJson.render(ArtifactJson.Value.Obj(fields)) + "\n"

  test("a package's bodies carry static data and every operation, and read them back"):
    val src =
      "use std.io.Console\n\ndata P:\n    P(x: f64, k: u64)\n\nlet table: List of P = [P.P(1.5, 2), P.P(-0.5, 3)]\nlet names: List of String = [\"a\", \"\"]\nlet odd: Array of u16 = Updating.tabulate(3, (i) -> if i == 1: 65535 else: 2)\n" +
        "fn wave(x: f64, n: u64) -> f64 with Rounding = (x.sin() + x.cos() * x.exp() - x.log() / x.sqrt()).abs().floor() + (n % 9).toF64()\n" +
        "fn main() -> () with Console + Arithmetic =\n    Console.printLine(wave(1.5, 3).truncateToU64().show())\n    Console.printLine(table.size().show())\n    Console.printLine(names.size().show())\n    Console.printLine(odd.size().show())\n"
    val fns = backend.Backend.analyse(backend.Native.compiled("<unit>", src)).fold(ds => fail(ds.toString), _.fns)
    val cells = fns.filter(f =>
      backend.Core.lets(f.body).exists { (_, r) => r match { case _: backend.Rhs.Static => true; case _ => false } }
    )
    assert(cells.nonEmpty)
    fns.foreach(f => assertEquals(CoreCodec.decodeFn(CoreCodec.encodeFn(f)), Some(asked(f))))

  /** `f` with only the code that its proofs were found to need ([[backend.Needs]]). */
  private def asked(f: backend.Fn): backend.Fn =
    f.copy(body = backend.Core.mapLets(f.body) {
      case (_, backend.Rhs.Needs(n)) => backend.Rhs.Needs(n.copy(on = n.on.filter(_.needed)))
      case (_, r)                    => r
    })

  test("a package's bodies say what the proof of a check that they do not have needs, and read it back"):
    val src = Files.readString(Path.of("compiler/src/test/fixed/modes/forks_known.fixed"))
    val fns = backend.Backend.analyse(backend.Native.compiled("<unit>", src)).fold(ds => fail(ds.toString), _.fns)
    assert(fns.exists(f => backend.Needs.in(f.body).exists(_.on.exists(_.needed))))
    fns.foreach(f => assertEquals(CoreCodec.decodeFn(CoreCodec.encodeFn(f)), Some(asked(f))))

  test("a computed constant is a literal in the interface, and an importer proves with it"):
    withTempDir("fixed-pkg-computed") { dir =>
      val gcd = "rec fn gcd(a: u64, b: u64) -> u64 with Diverge + DivideByZero = if b == 0: a else: gcd(b, a % b)\n"
      def lib(constant: String, out: String) =
        writeFile(dir.resolve("a/a.fixed"), gcd + constant)
        writeFile(dir.resolve("a/fixed.json"), manifestJson("a", List("a.fixed")))
        PackageCompiler.compile(dir.resolve("a"), dir.resolve(out))
      def errors(r: Either[PackageError, CompiledPackage]) = r match
        case Left(PackageError.CompilationFailed(ds, _)) => ds.filter(_.isError).map(_.code)
        case other                                       => other.fold(e => fail(e.message), _ => Nil)
      val step = "pub let step: u64 = gcd(48, 36)\npub let table: Array of u64 = Updating.tabulate(3, (i) -> i)\n"
      assertEquals(errors(lib(step, "out-a")), Nil)
      assertEquals(errors(lib("pub let step: u64 = gcd(48, 36) / gcd(0, 0)\n", "out-bad")), List(DiagCode.E114))
      def user(at: Int) =
        writeFile(
          dir.resolve("b/b.fixed"),
          "use a.step\nfn low(n: u64) -> cap of u64 =\n    prop small: Self < n\n" +
            s"fn f(x: u64 is low(step)) -> u64 = x\npub fn g() -> u64 = f($at)\n"
        )
        writeFile(dir.resolve("b/fixed.json"), manifestJson("b", List("b.fixed"), deps = Map("a" -> "../out-a")))
        errors(PackageCompiler.compile(dir.resolve("b"), dir.resolve("out-b")))
      assertEquals(user(11), Nil)
      assertEquals(user(12), List(DiagCode.E107))
    }

  test("a package's build warns of an exported constant that is evaluated at each use"):
    withTempDir("fixed-pkg-constant") { dir =>
      writeFile(
        dir.resolve("a.fixed"),
        "pub let joined: String = \"a\".concat(\"b\")\npub let whole: String = \"ab\"\n"
      )
      val built = PackageCompiler.compile(
        writeFile(dir.resolve("fixed.json"), manifestJson("a", List("a.fixed"))),
        dir.resolve("out")
      )
      assertEquals(built.map(_.warnings.filter(_.code == DiagCode.W115).map(_.span.start)), Right(List(0)))
    }

  test("manifest validation rejects malformed, unsupported version, unknown fields, missing sources, and self-cycle"):
    withTempDir("fixed-pkg-manifest") { dir =>
      writeFile(dir.resolve("a.fixed"), "pub fn f() -> i64 = 1\n")

      val badJson = writeFile(dir.resolve("bad.json"), "{not json")
      assert(PackageCodec.readManifest(badJson) match
        case Left(_: PackageError.InvalidManifest) => true
        case _                                     => false)

      val badVer = writeFile(
        dir.resolve("v2.json"),
        """{"format":"fixed-package-manifest","version":2,"name":"a","sources":["a.fixed"]}"""
      )
      assert(PackageCodec.readManifest(badVer) match
        case Left(_: PackageError.UnsupportedVersion) => true
        case _                                        => false)

      val unknownField = writeFile(
        dir.resolve("unk.json"),
        """{"format":"fixed-package-manifest","version":1,"name":"a","sources":["a.fixed"],"extra":1}"""
      )
      assert(PackageCodec.readManifest(unknownField) match
        case Left(_: PackageError.InvalidManifest) => true
        case _                                     => false)

      val missingSrc = writeFile(dir.resolve("missing.json"), manifestJson("a", List("nope.fixed")))
      assert(PackageCodec.readManifest(missingSrc) match
        case Left(_: PackageError.InvalidManifest) => true
        case _                                     => false)

      val selfDep = writeFile(dir.resolve("cycle.json"), manifestJson("a", List("a.fixed"), deps = Map("a" -> ".")))
      assert(PackageCodec.readManifest(selfDep) match
        case Left(_: PackageError.CyclicDependency) => true
        case _                                      => false)
    }

  test("Rule P7.1.a prover budget precedence: CLI > manifest > props.lock > default"):
    withTempDir("fixed-pkg-budget") { dir =>
      writeFile(
        dir.resolve("src/laws.fixed"),
        """pub data Box:
          |  Box(v: u8)
          |  prop ok: forall (x: u8) -> x == x
          |pub fn id(x: i64) -> i64 = x
          |""".stripMargin
      )
      val mf = writeFile(
        dir.resolve("fixed.json"),
        manifestJson("budget.pkg", List("src/laws.fixed"), proverSteps = Some(42000L))
      )
      val out = dir.resolve("out")

      /** 1. Manifest overrides default and records 42000 in props.lock. */
      val r1 = PackageCompiler.compile(mf, out)
      assert(r1.isRight, s"expected success, got $r1")
      assertEquals(r1.toOption.get.effectiveBudget, 42000L)

      /** 2. CLI overrides manifest. */
      val r2 = PackageCompiler.compile(mf, out, cliProverSteps = Some(77000L))
      assert(r2.isRight, s"expected success, got $r2")
      assertEquals(r2.toOption.get.effectiveBudget, 77000L)

      /** 3. Removing manifest prover-steps falls back to props.lock (77000). */
      writeFile(mf, manifestJson("budget.pkg", List("src/laws.fixed"), proverSteps = None))
      val r3 = PackageCompiler.compile(mf, out)
      assert(r3.isRight, s"expected success, got $r3")
      assertEquals(r3.toOption.get.effectiveBudget, 77000L)

      /** 4. Deleting props.lock falls back to default 100000. */
      Files.deleteIfExists(dir.resolve("props.lock"))
      val r4 = PackageCompiler.compile(mf, out)
      assert(r4.isRight, s"expected success, got $r4")
      assertEquals(r4.toOption.get.effectiveBudget, Prover.defaultBudget)

      /** Standalone PropsLock.budget preserves precedence too. */
      val sf = SourceFile.fromPath(mf.toString)
      assertEquals(PropsLock.budget(sf, Some(123L), Some(456L)), 123L)
      assertEquals(PropsLock.budget(sf, None, Some(456L)), 456L)
    }

  test(
    "multi-file package compilation, real cross-package import, exports, typed props, usage summaries, and determinism"
  ):
    withTempDir("fixed-pkg-multi") { dir =>
      /** Package A: math.core (two source files). */
      val pkgADir = dir.resolve("math-core")
      writeFile(
        pkgADir.resolve("src/types.fixed"),
        """pub data Meter:
          |  Meter(n: i64)
          |  prop refl: forall (x: u8) -> x == x
          |
          |pub linear effect Audit:
          |  fn note(code: i64) -> ()
          |""".stripMargin
      )
      writeFile(
        pkgADir.resolve("src/ops.fixed"),
        """fn hiddenDouble(x: i64) -> i64 with Overflow = x + x
          |
          |pub fn addOne(x: i64) -> i64 with Overflow = x + 1
          |
          |pub fn twice(x: i64) -> i64 with Overflow = hiddenDouble(x)
          |""".stripMargin
      )
      writeFile(pkgADir.resolve("fixed.json"), manifestJson("math.core", List("src/types.fixed", "src/ops.fixed")))
      val outA = dir.resolve("out-a")
      val outA2 = dir.resolve("out-a2")

      val resA = PackageCompiler.compile(pkgADir, outA)
      assert(resA.isRight, s"Package A failed: $resA")
      val resA2 = PackageCompiler.compile(pkgADir, outA2)
      assert(resA2.isRight, s"Package A2 failed: $resA2")

      /** Determinism: byte-identical interface.json and body.json. */
      assertEquals(
        Files.readString(outA.resolve("interface.json"), UTF_8),
        Files.readString(outA2.resolve("interface.json"), UTF_8)
      )
      assertEquals(
        Files.readString(outA.resolve("body.json"), UTF_8),
        Files.readString(outA2.resolve("body.json"), UTF_8)
      )

      val loadedA = PackageCodec.readPackage(outA).toOption.get
      assertEquals(loadedA.interface.name, "math.core")
      assertEquals(loadedA.interface.exports.fns.map(_.name), List("addOne", "twice"))
      assert(!loadedA.interface.exports.fns.exists(_.name == "hiddenDouble"))
      assertEquals(loadedA.interface.exports.dataTypes.map(_.name), List("Meter"))
      assertEquals(loadedA.interface.exports.dataTypes.head.props.map(_.name), List("refl"))
      assertEquals(
        loadedA.interface.exports.effects.map(e => (e.name, e.modifier.contains(ResumptionKind.Linear))),
        List(("Audit", true))
      )
      assert(loadedA.body.isDefined)
      assert(loadedA.body.get.bodies.exists(_.name == "addOne"))

      /** Package B: shop.app importing math.core. */
      val pkgBDir = dir.resolve("shop-app")
      writeFile(
        pkgBDir.resolve("src/app.fixed"),
        """use math.core.{Meter, addOne}
          |
          |fn helper(v: i64) -> i64 with Overflow = addOne(v)
          |
          |pub fn compute(n: i64) -> i64 with Overflow = helper(n)
          |""".stripMargin
      )
      writeFile(
        pkgBDir.resolve("fixed.json"),
        manifestJson("shop.app", List("src/app.fixed"), deps = Map("math.core" -> "../out-a"))
      )
      val outB = dir.resolve("out-b")
      val resB = PackageCompiler.compile(pkgBDir, outB)
      assert(resB.isRight, s"Package B failed: $resB")

      val loadedB = PackageCodec.readPackage(outB).toOption.get
      assertEquals(
        loadedB.interface.dependencyHashes.get("math.core"),
        Some(loadedA.interface.forImporters.declarations)
      )

      /** Rule CM8.3: internal edge compute -> helper is folded so cross-package edge appears. */
      val computeUsage = loadedB.interface.usageSummaries.fnParams.find(p => p.fnName == "compute" && p.paramIndex == 0)
      assert(computeUsage.isDefined)
      assert(
        computeUsage.get.edges.exists(e => e.toPkg == "math.core" && e.toFn == "addOne" && e.toParam == 0),
        s"expected folded cross-package edge to math.core.addOne, got ${computeUsage.get.edges}"
      )

      /** LLVM IR calls external floor symbol @"math.core::addOne". */
      assert(loadedA.llvmIr.exists(_.contains("@\"math.core::addOne\" = alias i64 (i64)")))
      assert(loadedB.llvmIr.exists(_.contains("@\"math.core::addOne\"")))
    }

  test("Rule CM5.5: a library's functions are not marked to be put in the place of their calls"):
    withTempDir("fixed-pkg-inline-"): dir =>
      val src = "fn small(x: u64) -> u64 = if x > 3: x / 3 else: x.wrappingAdd(1)\n\n" +
        "pub fn twice(x: u64) -> u64 = small(x).wrappingAdd(small(x / 2))\n"
      writeFile(dir.resolve("lib/lib.fixed"), src)
      val manifest = writeFile(dir.resolve("lib/fixed.json"), manifestJson("lib", List("lib.fixed")))
      val out = dir.resolve("out")
      assert(PackageCompiler.compile(manifest, out).isRight)
      val code = PackageCodec.readPackage(out).toOption.get.llvmIr.get
      assert(code.contains("fx_u_small") && !code.contains("alwaysinline"), code)

  test("Rule MM7.1: a `pub fn` takes the area for its result inside its package only, and may call back"):
    withTempDir("fixed-pkg-dest") { dir =>
      val lists =
        """
          |data L:
          |    E
          |    C(h: u64, t: L)
          |
          |rec fn build(n: u64) -> L with Diverge + Overflow = if n == 0: L.E else: L.C(n, build(n - 1))
          |
          |rec fn total(xs: L) -> u64 with Overflow =
          |    match xs:
          |        L.C(h, t) => h + total(t)
          |        L.E => 0
          |"""

      /** With a record a cell: these are about where a result's cell is. */
      val cells = fixed.backend.Mode.Default.copy(flat = false)
      def built(pkg: String, source: String, deps: Map[String, String] = Map.empty): String =
        val _ = writeFile(dir.resolve(s"$pkg/src/p.fixed"), (source + lists).stripMargin)
        val mf = writeFile(dir.resolve(s"$pkg/fixed.json"), manifestJson(pkg, List("src/p.fixed"), deps = deps))
        val out = dir.resolve(s"out-$pkg")
        assertEquals(
          PackageCompiler.compile(mf, out, mode = cells).map(_.warnings.map(_.code).filterNot(_ == DiagCode.W117)),
          Right(Nil)
        )
        Files.readString(out.resolve(PackageCodec.LlvmFile))
      val lib = built(
        "lib",
        """pub data P:
          |    P(a: u64, b: u64)
          |
          |pub data G:
          |    G(f: u64 -> u64 with Diverge + Overflow)
          |
          |pub fn mk(x: u64) -> P = P.P(x, x)
          |
          |pub fip fn sum(x: u64) -> u64 with Overflow =
          |    let p = mk(x)
          |    p.a + p.b
          |
          |pub fn back(g: G, n: u64) -> u64 with Diverge + Overflow =
          |    match g:
          |        G.G(f) => f(n)
          |
          |pub fn direct(f: u64 -> u64, n: u64) -> u64 with Diverge + Overflow =
          |    if n == 0: 0 else: total(build(n)) + f(n - 1)
          |"""
      )
      assert(
        lib.contains("define ptr @\"lib::mk\"(i64 %0) {\n  %r = tail call ptr @\"fx_u_mk\"(i64 %0, ptr null)"),
        lib
      )
      val app = built(
        "app",
        """use lib.{G, back}
          |
          |pub rec fn down(n: u64) -> u64 with Diverge + Overflow =
          |    if n == 0: 0 else: total(build(n)) + back(G.G((m) -> down(m)), n - 1)
          |""",
        Map("lib" -> "../out-lib")
      )

      /** Each level of `down`, and of an importer's function that `direct` calls back, would keep its list until the last
        * returns.
        */
      List(lib, app).foreach(ir => assert("fx_u_build\\W+i64 \\S+, ptr @fx_frame_a".r.findFirstIn(ir).isEmpty, ir))
    }

  test("Rule P3.2.a: an importer upholds the invariants of a package's data type where it builds a value"):
    withTempDir("fixed-pkg-invariant") { dir =>
      def compiled(name: String, code: String, deps: Map[String, String] = Map.empty) =
        writeFile(dir.resolve(s"$name/$name.fixed"), code)
        val mf = writeFile(dir.resolve(s"$name/fixed.json"), manifestJson(name, List(s"$name.fixed"), deps))
        PackageCompiler.compile(mf, dir.resolve(s"out-$name"))
      def lib(name: String, within: String) =
        val made = compiled(
          name,
          s"${within}fn within(v: u64) -> bool = v < 4\n\npub data Slot:\n    Slot(v: u64)\n    prop low: self.v < 9\n" +
            "    prop within: forall (d: Self) -> match d:\n        Slot.Slot(v) => within(v)\n"
        )
        assert(made.isRight, made)
      lib("open", "pub ")
      lib("shut", "")
      def app(lib: String, uses: String, code: String) =
        val head = s"use $lib.Slot\n$uses\n"
        compiled("app", head + code, Map(lib -> s"../out-$lib")) match
          case Left(PackageError.CompilationFailed(ds, _)) => ds.map(d => d.code -> d.message)
          case other                                       => assert(other.isRight, other); Nil
      val tested =
        "fn f(n: u64) -> Maybe of Slot = if n < 9 && within(n): Maybe.Just(Slot.Slot(n)) else: Maybe.Nothing\n"
      assertEquals(app("open", "use open.within\n", tested + "fn g(s: Slot) -> u64 = 9 - s.v\n"), Nil)
      assertEquals(
        app("open", "", "fn f() -> Slot = Slot.Slot(9)\n"),
        List(
          DiagCode.E111 -> "prop Slot.low does not hold for this value: counterexample: v = 9",
          DiagCode.E111 ->
            ("the prover does not show that `Slot.within` holds for this value: " +
              "nothing known here says what `within` gives for its fields")
        )
      )
      val own = "fn within(v: u64) -> bool = v < 9\n\n"
      assertEquals(
        app("shut", own, tested).map(_._1).filter(_ == DiagCode.E111),
        List(DiagCode.E111),
        "another function of the same name"
      )
    }

  test("Rule CM7.1: an interface has the `of` values of a data type with their defaults, and an importer reads them"):
    withTempDir("fixed-pkg-values") { dir =>
      def compiled(name: String, code: String, deps: Map[String, String] = Map.empty) =
        writeFile(dir.resolve(s"$name/$name.fixed"), code)
        val mf = writeFile(dir.resolve(s"$name/fixed.json"), manifestJson(name, List(s"$name.fixed"), deps))
        PackageCompiler.compile(mf, dir.resolve(s"out-$name"))
      val made = compiled(
        "values",
        "pub data Kinds of (A is Show, z: i64 = -3, f: f64 = 1.5, on: bool = true, c: char = '\\'', q: String = \"a\\\"b\"):\n" +
          "    Kinds(n: i64, a: A)\n    prop above: self.n > z\n\npub data One of (n: u64):\n    One(i: u64)\n\n" +
          "pub fn kept(k: Kinds of u8, _o: One of (4)) -> Kinds of u8 = k\n"
      )
      val data =
        made.fold(e => fail(e.toString), _.artifact.interface.exports.dataTypes.map(d => d.name -> d.typeParams).toMap)
      assertEquals(
        data("Kinds"),
        List("A is Show", "z: i64 = -3", "f: f64 = 1.5", "on: bool = true", "c: char = '\\''", "q: String = \"a\\\"b\"")
      )
      assertEquals(data("One"), List("n: u64"))
      val app = (code: String) =>
        compiled("app", s"use values.{Kinds, One, kept}\n$code", Map("values" -> "../out-values"))
      val read = app(
        "pub fn f(k: Kinds of u8) -> i64 with Overflow = 6 / (k.n + 3) + kept(k, One.One(1)).z\n" +
          "pub fn g(k: Kinds of u8) -> String = if k.on: k.q else: k.c.show()\n"
      )
      assert(read.isRight, read)
      assert(app("pub fn f() -> Kinds of u8 = Kinds.Kinds(-3, 1)\n").isLeft, "the invariant at the default")
    }

  test("Rule P7.6: `--no-prop-cache` proves a package's range goals without the lock that came with it"):
    withTempDir("fixed-pkg-forged") { dir =>
      def source(row: String) = writeFile(dir.resolve("src/add.fixed"), s"pub fn add(a: u8, b: u8) -> u8$row = a + b\n")
      val mf = writeFile(dir.resolve("fixed.json"), manifestJson("forged.pkg", List("src/add.fixed")))
      val out = dir.resolve("out")
      val _ = source(" with Overflow")
      assert(PackageCompiler.compile(mf, out).isRight)
      val lock = scala.util.Using.resource(Files.walk(dir))(_.filter(_.endsWith("props.lock")).findFirst.get)
      val forged = Files.readString(lock).linesIterator.map { l =>
        val body = l.replace(""""status":"refuted"""", """"status":"proved"""").replaceFirst(""","check":.*""", "}")
        if body.contains(""""kind":"goal"""") then
          body.dropRight(1) + s""","check":"${fixed.prover.PropsLock.hash(body)}"}"""
        else l
      }.mkString("", "\n", "\n")
      val _ = Files.writeString(lock, forged)
      val _ = source("")
      assert(PackageCompiler.compile(mf, out).isRight, "the forged lock removes the check")
      val _ = Files.writeString(lock, forged)
      PackageCompiler.compile(mf, out, noPropCache = true) match
        case Left(PackageError.CompilationFailed(ds, code)) =>
          assertEquals((ds.map(_.code), code), (List(fixed.diagnostics.DiagCode.E080), 8))
        case other => fail(s"expected E080, got $other")
    }

  test("visibility: private declarations cannot be imported (T001) and cannot leak in pub signatures (E063)"):
    withTempDir("fixed-pkg-vis") { dir =>
      /** Package with private type exposed in pub fn -> E063. */
      val leakDir = dir.resolve("leak")
      writeFile(
        leakDir.resolve("a.fixed"),
        """data Secret:
          |  Secret(x: i64)
          |
          |pub fn expose(s: Secret) -> i64 = 1
          |""".stripMargin
      )
      writeFile(leakDir.resolve("fixed.json"), manifestJson("leak.pkg", List("a.fixed")))
      PackageCompiler.compile(leakDir, dir.resolve("out-leak")) match
        case Left(PackageError.CompilationFailed(ds, code)) =>
          assert(ds.exists(_.code == DiagCode.E063), s"expected E063, got $ds")
          assertEquals(code, 5)
        case other => fail(s"expected E063 failure, got $other")

      /** Rule 8.6.a: pub satisfies of a private data type for a pub cap is allowed. */
      val satDir = dir.resolve("sat")
      writeFile(
        satDir.resolve("a.fixed"),
        """pub cap Tag:
          |  fn tag() -> i64
          |
          |data Hidden:
          |  Hidden(x: i64)
          |
          |pub Hidden satisfies Tag:
          |  fn tag() -> i64 = 1
          |""".stripMargin
      )
      writeFile(satDir.resolve("fixed.json"), manifestJson("sat.pkg", List("a.fixed")))
      val satRes = PackageCompiler.compile(satDir, dir.resolve("out-sat"))
      assert(satRes.isRight, s"expected pub satisfies of private data to succeed, got $satRes")

      /** Attempting to import private symbol from compiled package -> T001. */
      val impDir = dir.resolve("imp")
      writeFile(
        impDir.resolve("b.fixed"),
        """use sat.pkg.Hidden
          |pub fn f() -> i64 = 1
          |""".stripMargin
      )
      writeFile(
        impDir.resolve("fixed.json"),
        manifestJson("imp.pkg", List("b.fixed"), deps = Map("sat.pkg" -> "../out-sat"))
      )
      PackageCompiler.compile(impDir, dir.resolve("out-imp")) match
        case Left(PackageError.CompilationFailed(ds, code)) =>
          assert(ds.exists(_.code == DiagCode.T001), s"expected T001 for private import, got $ds")
          assertEquals(code, 5)
        case other => fail(s"expected T001 failure, got $other")
    }

  test("Rule CM7.3 ship-bodies=false omits body.json while preserving interface facts and typed props"):
    withTempDir("fixed-pkg-nobody") { dir =>
      val pkgDir = dir.resolve("lib")
      writeFile(
        pkgDir.resolve("lib.fixed"),
        """pub data Counter:
          |  Counter(v: u8)
          |  prop idProp: forall (x: u8) -> x == x
          |
          |pub fn inc(x: i64) -> i64 with Overflow = x + 1
          |""".stripMargin
      )
      val out = dir.resolve("out")

      /** First compile with ship-bodies=true so body.json exists. */
      writeFile(pkgDir.resolve("fixed.json"), manifestJson("lib.core", List("lib.fixed"), shipBodies = Some(true)))
      assert(PackageCompiler.compile(pkgDir, out).isRight)
      assert(Files.isRegularFile(out.resolve("body.json")))

      /** Compile with ship-bodies=false: stale body.json is removed while props stay in interface.json. */
      writeFile(pkgDir.resolve("fixed.json"), manifestJson("lib.core", List("lib.fixed"), shipBodies = Some(false)))
      val res = PackageCompiler.compile(pkgDir, out)
      assert(res.isRight, s"expected success, got $res")
      assert(!Files.exists(out.resolve("body.json")), "body.json must be omitted when ship-bodies=false")

      val loaded = PackageCodec.readPackage(out).toOption.get
      assertEquals(loaded.interface.shipBodies, false)
      assertEquals(loaded.interface.bodyHash, None)
      assertEquals(loaded.body, None)
      assertEquals(loaded.interface.exports.dataTypes.head.props.map(_.name), List("idProp"))
    }

  test("stale and tampered artifacts are rejected deterministically"):
    withTempDir("fixed-pkg-stale") { dir =>
      val dirA = dir.resolve("a")
      writeFile(dirA.resolve("a.fixed"), "pub fn f(x: i64) -> i64 with Overflow = x + 1\n")
      writeFile(dirA.resolve("fixed.json"), manifestJson("pkg.a", List("a.fixed")))
      val outA = dir.resolve("out-a")
      assert(PackageCompiler.compile(dirA, outA).isRight)

      val dirB = dir.resolve("b")
      writeFile(dirB.resolve("b.fixed"), "use pkg.a.f\npub fn g(x: i64) -> i64 with Overflow = f(x)\n")
      writeFile(dirB.resolve("fixed.json"), manifestJson("pkg.b", List("b.fixed"), deps = Map("pkg.a" -> "../out-a")))
      val outB = dir.resolve("out-b")
      assert(PackageCompiler.compile(dirB, outB).isRight)

      /** Missing body.json when shipBodies=true -> MissingBodyTier. */
      val bodyCopy = Files.readString(outA.resolve("body.json"), UTF_8)
      Files.delete(outA.resolve("body.json"))
      assert(PackageCodec.readPackage(outA) match
        case Left(_: PackageError.MissingBodyTier) => true
        case _                                     => false)
      Files.writeString(outA.resolve("body.json"), bodyCopy, UTF_8)

      /** Recompile A to v2 (another parameter). */
      writeFile(dirA.resolve("a.fixed"), "pub fn f(y: i64) -> i64 with Overflow = y + 2\npub fn extra() -> i64 = 0\n")
      assert(PackageCompiler.compile(dirA, outA).isRight)

      /** Restoring old body.json against new interface.json -> StaleArtifact. */
      val newBody = Files.readString(outA.resolve("body.json"), UTF_8)
      Files.writeString(outA.resolve("body.json"), bodyCopy, UTF_8)
      assert(PackageCodec.readPackage(outA) match
        case Left(_: PackageError.StaleArtifact) => true
        case _                                   => false)
      Files.writeString(outA.resolve("body.json"), newBody, UTF_8)

      /** Package C depends on A (v2) and B (compiled against A v1) -> StaleArtifact. */
      val dirC = dir.resolve("c")
      writeFile(dirC.resolve("c.fixed"), "use pkg.a.f\nuse pkg.b.g\npub fn h(x: i64) -> i64 with Overflow = f(g(x))\n")
      writeFile(
        dirC.resolve("fixed.json"),
        manifestJson("pkg.c", List("c.fixed"), deps = Map("pkg.a" -> "../out-a", "pkg.b" -> "../out-b"))
      )
      val resC = PackageCompiler.compile(dirC, dir.resolve("out-c"))
      assert(
        resC match
          case Left(_: PackageError.StaleArtifact) => true
          case _                                   => false
        ,
        s"expected StaleArtifact, got $resC"
      )

      /** Tampering interface.json -> InvalidArtifact. */
      val ifacePath = outA.resolve("interface.json")
      val tampered = Files.readString(ifacePath, UTF_8).replace("0.1.0", "0.1.1")
      Files.writeString(ifacePath, tampered, UTF_8)
      assert(PackageCodec.readInterface(outA) match
        case Left(_: PackageError.InvalidArtifact) => true
        case _                                     => false)
    }

  test("CLI probes: PackageCli.compile seam and standalone single-file Commands.run workflow preserved"):
    withTempDir("fixed-pkg-cli") { dir =>
      val pkgDir = dir.resolve("cli-pkg")
      writeFile(pkgDir.resolve("m.fixed"), "pub fn answer() -> i64 = 42\n")
      writeFile(pkgDir.resolve("fixed.json"), manifestJson("cli.pkg", List("m.fixed")))
      val outDir = dir.resolve("cli-out")

      assert(PackageCli.isPackageTarget(pkgDir.toString))
      assert(PackageCli.isPackageTarget(pkgDir.resolve("fixed.json").toString))
      val rcPkg = PackageCli.compile(
        pkgDir.toString,
        outDir.toString,
        Some(50000L),
        requireProved = false,
        fixed.backend.Mode.Default
      )
      assertEquals(rcPkg, 0)
      assert(Files.isRegularFile(outDir.resolve("interface.json")))
      assert(Files.isRegularFile(outDir.resolve("body.json")))

      assertEquals(Commands.run(Array("compile", pkgDir.toString, "-o", outDir.toString)), 0)
      val blocked = writeFile(dir.resolve("blocked"), "existing file")
      assertEquals(Commands.run(Array("compile", pkgDir.toString, "-o", blocked.toString)), 18)

      /** Invalid manifest via PackageCli -> exit 2. */
      val badMf = writeFile(dir.resolve("bad-fixed.json"), "{}")
      val rcBad =
        PackageCli.compile(badMf.toString, outDir.toString, None, requireProved = false, fixed.backend.Mode.Default)
      assertEquals(rcBad, 2)

      /** Standalone single-file workflow preserved via Commands.run -> exit 0. */
      val single = writeFile(dir.resolve("single.fixed"), "fn main() -> i64 = 7\n")
      assert(!PackageCli.isPackageTarget(single.toString))
      val outLl = dir.resolve("single.ll")
      val rcSingle = Commands.run(Array("compile", single.toString, "-o", outLl.toString))
      assertEquals(rcSingle, 0)
      assert(Files.isRegularFile(outLl))
    }
