package fixed.packages

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import fixed.ast.{ResumptionKind, Trees}
import fixed.core.SymKind
import fixed.diagnostics.DiagCode
import fixed.driver.{CompiledPackage, PackageCompiler}
import fixed.json.ArtifactJson

/** Effect and per-operation resumption contracts in package interfaces (Rule CM7.1). */
class MultishotPackageSuite extends munit.FunSuite:

  private def withTempDir[A](prefix: String)(f: Path => A): A =
    val dir = Files.createTempDirectory(prefix)
    try f(dir)
    finally deleteRec(dir)

  private def deleteRec(p: Path): Unit =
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

  private def manifest(dir: Path, name: String, deps: Map[String, String]): Unit =
    val json = ArtifactJson.Value.Obj(
      List(
        "format" -> ArtifactJson.Value.Str("fixed-package-manifest"),
        "version" -> ArtifactJson.Value.Num(1),
        "name" -> ArtifactJson.Value.Str(name),
        "versionLabel" -> ArtifactJson.Value.Str("0.1.0"),
        "sources" -> ArtifactJson.Value.Arr(List(ArtifactJson.Value.Str("src.fixed"))),
        "dependencies" -> ArtifactJson.Value.Obj(deps.toList.map((k, v) => k -> ArtifactJson.Value.Str(v)))
      )
    )
    writeFile(dir.resolve("fixed.json"), ArtifactJson.render(json) + "\n")
    ()

  private def pkg(root: Path, name: String, src: String, deps: Map[String, String]): Path =
    val dir = root.resolve(name)
    writeFile(dir.resolve("src.fixed"), src)
    manifest(dir, name, deps)
    dir

  private def compilePkg(
      root: Path,
      name: String,
      src: String,
      deps: Map[String, String] = Map.empty
  ): CompiledPackage =
    PackageCompiler
      .compile(pkg(root, name, src, deps), root.resolve(s"out-$name"), emitLlvm = false)
      .fold(err => fail(s"compilation of $name failed: $err"), identity)

  private val mixed =
    "pub effect Search:\n" +
      "    linear fn visited(node: u64) -> ()\n" +
      "    multishot fn choose() -> bool\n" +
      "    affine fn hint() -> u64\n" +
      "    fn defaultAffine() -> u64\n" +
      "    fn prune() -> !\n"

  test("effect modifier and per-operation contracts round-trip through the codec"):
    withTempDir("fixed-multishot-mixed") { root =>
      val lib = compilePkg(root, "search.lib", mixed)
      val eff = lib.artifact.interface.exports.effects.find(_.name == "Search").get
      assertEquals(eff.modifier, None)
      assertEquals(
        eff.operations.map(o => o.name -> o.resumption),
        List(
          "visited" -> Some(ResumptionKind.Linear),
          "choose" -> Some(ResumptionKind.Multishot),
          "hint" -> Some(ResumptionKind.Affine),
          "defaultAffine" -> Some(ResumptionKind.Affine),
          "prune" -> None
        )
      )
      val json = Files.readString(root.resolve("out-search.lib").resolve("interface.json"), UTF_8)
      assert(json.contains("\"modifier\":null"), json)
      assert(json.contains("\"resumption\":\"linear\""), json)
      assert(json.contains("\"resumption\":\"multishot\""), json)
      val read = PackageCodec.readInterface(root.resolve("out-search.lib")).fold(e => fail(e.message), identity)
      val reff = read.exports.effects.find(_.name == "Search").get
      assertEquals(reff.operations.map(_.resumption), eff.operations.map(_.resumption))
      assertEquals(PackageCodec.interfaceJson(read), PackageCodec.interfaceJson(lib.artifact.interface))
    }

  test("the SHA-256 identity changes when an operation or effect changes modifier"):
    withTempDir("fixed-multishot-hash") { root =>
      def opHash(label: String, opMod: String): String =
        val pkgName = s"h$label"
        val lib = compilePkg(root, pkgName, s"pub effect E:\n    ${opMod}fn op -> ()\n")
        lib.artifact.interface.exports.effects.find(_.name == "E").get.contentHash
      val hashes = List(
        opHash("lin", "linear "),
        opHash("aff", "affine "),
        opHash("multi", "multishot "),
        opHash("plain", "")
      )
      assertEquals(hashes.distinct.size, 4, hashes)
      val uniform = compilePkg(root, "affineeff", "pub affine effect E:\n    fn op -> ()\n")
      val plain = compilePkg(root, "plaineff", "pub effect E:\n    fn op -> ()\n")
      val hUniform = uniform.artifact.interface.exports.effects.find(_.name == "E").get.contentHash
      val hPlain = plain.artifact.interface.exports.effects.find(_.name == "E").get.contentHash
      assertNotEquals(hUniform, hPlain)
      assertEquals(
        uniform.artifact.interface.exports.effects.find(_.name == "E").get.operations.map(_.resumption),
        List(Some(ResumptionKind.Affine))
      )
    }

  test("older interfaces without modifier or resumption fields decode to the compatible defaults"):
    withTempDir("fixed-multishot-compat") { root =>
      val lib = compilePkg(root, "old.lib", "pub effect Plain:\n    fn op -> u64\n    fn prune -> !\n")
      val out = root.resolve("out-old.lib")
      val file = out.resolve("interface.json")
      val text = Files.readString(file, UTF_8)
      val legacy = text
        .replace("\"modifier\":null,", "")
        .replace(",\"resumption\":\"affine\"", "")
      assertNotEquals(legacy, text)
      Files.writeString(file, legacy, UTF_8)
      val read = PackageCodec.readInterface(out).fold(e => fail(e.message), identity)
      val eff = read.exports.effects.find(_.name == "Plain").get
      assertEquals(eff.modifier, None)
      assertEquals(
        eff.operations.map(o => o.name -> o.resumption),
        List("op" -> Some(ResumptionKind.Affine), "prune" -> None)
      )
      assertEquals(
        read.exports.effects.find(_.name == "Plain").map(_.contentHash),
        lib.artifact.interface.exports.effects.find(_.name == "Plain").map(_.contentHash)
      )
    }

  test("interface materialization keeps modifiers and imported contracts reach downstream compilation"):
    withTempDir("fixed-multishot-import") { root =>
      val lib = compilePkg(root, "search.lib", mixed)
      val trees = InterfaceLoader.materialize(lib.artifact.interface).fold(e => fail(e.message), identity)
      val decl = trees.collectFirst { case e: Trees.EffectDecl if e.name == "Search" => e }.get
      assertEquals(decl.modifier, None)
      assertEquals(
        decl.members.collect { case m: Trees.InstanceMethod => m.name -> m.resumption },
        List(
          "visited" -> Some(ResumptionKind.Linear),
          "choose" -> Some(ResumptionKind.Multishot),
          "hint" -> Some(ResumptionKind.Affine),
          "defaultAffine" -> Some(ResumptionKind.Affine),
          "prune" -> None
        )
      )

      val app = compilePkg(
        root,
        "search.app",
        "use search.lib.{Search}\npub fn pick() -> bool with Search = Search.choose()\n",
        deps = Map("search.lib" -> "../out-search.lib")
      )
      val sym = app.unit.symbols.scope.getOrElse("Search", fail("missing imported Search"))
      assertEquals(app.unit.symbols(sym).kind, SymKind.Effect)
      val q = app.unit.quantities.get
      assertEquals(q.operationContract(sym, "visited"), ResumptionKind.Linear)
      assertEquals(q.operationContract(sym, "choose"), ResumptionKind.Multishot)
      assertEquals(q.operationContract(sym, "hint"), ResumptionKind.Affine)
      assertEquals(q.operationContract(sym, "defaultAffine"), ResumptionKind.Affine)
      assert(q.isOperationDeclaredLinear(sym, "visited"))
      assert(q.isOperationMultishot(sym, "choose"))
      assert(q.effectHasMultishotOp(sym))
    }

  test("a non-multishot row variable contract crosses package boundaries"):
    withTempDir("fixed-multishot-rowvar") { root =>
      val lib = compilePkg(
        root,
        "hold.lib",
        "use std.io.Console\n\npub data Handle:\n  Handle(n: u64)\n\n" +
          "pub Handle satisfies Resource of Console:\n  fn release = ()\n\n" +
          "pub fn hold(consume h: Handle, g: () -> ()) -> Handle with Console =\n  g()\n  h\n"
      )
      val own = lib.artifact.interface.exports.fns.find(_.name == "hold").flatMap(_.ownership).get
      assertEquals(own.nonMultishotRowVars, List("" -> None))
      def app(name: String, src: String) = PackageCompiler.compile(
        pkg(root, name, src, Map("hold.lib" -> "../out-hold.lib")),
        root.resolve(s"out-$name"),
        emitLlvm = false
      )
      val bad = app(
        "bad",
        "use std.io.Console\nuse hold.lib.{Handle, hold}\npub multishot effect Pulse:\n  fn pulse() -> ()\n" +
          "pub fn bad() -> () with Console + Pulse =\n" +
          "  let h = hold(Handle.Handle(1), () -> Pulse.pulse())\n  h.release()\n"
      )
      bad match
        case Left(PackageError.CompilationFailed(ds, _)) =>
          assert(ds.exists(_.code == DiagCode.E072), ds.toString)
        case other => fail(s"expected E072, got $other")
      val ok = app(
        "ok",
        "use std.io.Console\nuse hold.lib.{Handle, hold}\n" +
          "pub fn ok() -> () with Console =\n" +
          "  let h = hold(Handle.Handle(1), () -> Console.printLine(\"hi\"))\n  h.release()\n"
      )
      assert(ok.isRight, s"non-multishot callback failed: $ok")
    }

  test("a row variable across which a generic value is held names the type parameter in the interface"):
    withTempDir("fixed-multishot-held") { root =>
      val lib = compilePkg(
        root,
        "two.lib",
        "pub data Two of A:\n  Two(a: A, b: A)\npub fn gen(f: () -> B) -> Two of B = Two.Two(f(), f())\n"
      )
      val own = lib.artifact.interface.exports.fns.find(_.name == "gen").flatMap(_.ownership).get
      assertEquals(own.nonMultishotRowVars, List("" -> Some("B")))
      def app(name: String, of: String, value: String) = PackageCompiler.compile(
        pkg(
          root,
          name,
          "use std.io.Console\nuse two.lib.{Two, gen}\npub multishot effect Pulse:\n  fn pulse() -> u64\n" +
            "pub data Handle:\n  Handle(n: u64)\npub Handle satisfies Resource of Console:\n  fn release = ()\n" +
            s"pub fn f() -> Two of $of with Console + Pulse = gen(() -> $value)\n",
          Map("two.lib" -> "../out-two.lib")
        ),
        root.resolve(s"out-$name"),
        emitLlvm = false
      )
      val plain = app("plain", "u64", "Pulse.pulse()")
      assert(plain.isRight, s"a plain value failed: $plain")
      app("owner", "Handle", "Handle.Handle(Pulse.pulse())") match
        case Left(PackageError.CompilationFailed(ds, _)) =>
          assertEquals(ds.filter(_.severity == fixed.diagnostics.Severity.Error).map(_.code), List(DiagCode.E072))
        case other => fail(s"expected E072, got $other")
    }

  test("a uniform multi-shot effect keeps its modifier across interface materialization and import"):
    withTempDir("fixed-multishot-uniform") { root =>
      val lib = compilePkg(root, "choice.lib", "pub multishot effect Choice:\n    fn choose() -> bool\n")
      val eff = lib.artifact.interface.exports.effects.find(_.name == "Choice").get
      assertEquals(eff.modifier, Some(ResumptionKind.Multishot))
      assert(eff.modifier.contains(ResumptionKind.Multishot))
      val trees = InterfaceLoader.materialize(lib.artifact.interface).fold(e => fail(e.message), identity)
      assert(trees.exists { case e: Trees.EffectDecl => e.name == "Choice" && e.isMultishot; case _ => false })
      val app = compilePkg(
        root,
        "choice.app",
        "use choice.lib.{Choice}\npub fn pick() -> bool with Choice = Choice.choose()\n",
        deps = Map("choice.lib" -> "../out-choice.lib")
      )
      val sym = app.unit.symbols.scope.getOrElse("Choice", fail("missing imported Choice"))
      assert(app.unit.quantities.exists(_.effectHasMultishotOp(sym)))
    }
