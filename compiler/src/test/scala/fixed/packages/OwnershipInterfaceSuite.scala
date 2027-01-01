package fixed.packages

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import fixed.ast.Trees
import fixed.diagnostics.DiagCode
import fixed.driver.{CompiledPackage, PackageCompiler}
import fixed.json.ArtifactJson
import fixed.qtt.PortableType

/** Item 52 in package interfaces: ownership contracts, cleanup rows, `consume` and `singular` survive export,
  * serialization and materialization, are validated on import, and bind dependent packages.
  */
class OwnershipInterfaceSuite extends munit.FunSuite:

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

  private def pkg(root: Path, name: String, src: String, deps: Map[String, String] = Map.empty): Path =
    val dir = root.resolve(name)
    writeFile(dir.resolve("src.fixed"), src)
    manifest(dir, name, deps)
    dir

  private def codes(r: Either[PackageError, CompiledPackage]): List[DiagCode] = r match
    case Left(PackageError.CompilationFailed(ds, _)) => ds.filter(_.isError).map(_.code)
    case _                                           => Nil

  private val Lib =
    """use std.io.Console
      |
      |pub fn identity(x: T) -> T = x
      |pub fn first(a: T, consume b: T) -> T = a
      |pub fn duplicate(x: T) -> T = first(x, x)
      |pub fn ignore(x: T) -> () = ()
      |pub fn discard(consume x: T) -> () = ()
      |pub fn written(consume x: T) -> () with Cleanup of T = ()
      |
      |pub singular cap Token
      |
      |pub data Ticket:
      |  Ticket(n: u64)
      |
      |pub Ticket satisfies AffineResource
      |
      |pub data Handle:
      |  Handle(n: u64)
      |
      |pub Handle satisfies Resource of Console:
      |  fn release = Console.printLine(self.n.show())
      |""".stripMargin

  private def fnContract(iface: InterfaceTier, name: String): OwnershipContract =
    iface.exports.fns.find(_.name == name).flatMap(_.ownership).getOrElse(fail(s"no ownership contract for $name"))

  private def sample: ExportedFn =
    val floor = ExportedVersion("", "p::discard", Nil, classPolymorphic = true, "none", "none")
    ExportedFn(
      "discard",
      "p::discard",
      List("T"),
      List(ParamSpec("x", "T", consume = true)),
      "()",
      List("Cleanup of T"),
      "none",
      floor,
      Nil,
      "symbolic",
      Nil,
      "h",
      Some(OwnershipContract(List(OwnershipParam("x", "dispose", true, false)), false, List("T"), Nil))
    )

  test("contract validation rejects mismatches and normalizes an unguarded dispose to affine-only"):
    val at = Path.of("dep")
    assertEquals(PackageOwnership.validate(at, "p", sample), Right(sample))
    def rejects(f: ExportedFn) = assert(PackageOwnership.validate(at, "p", f).isLeft, f.toString)
    val c = sample.ownership.get
    rejects(sample.copy(params = List(ParamSpec("x", "T"))))
    rejects(sample.copy(effects = Nil))
    rejects(sample.copy(ownership = Some(c.copy(params = List(OwnershipParam("x", "borrow", true, false))))))
    rejects(sample.copy(ownership = Some(c.copy(params = List(OwnershipParam("x", "steal", true, false))))))
    rejects(sample.copy(ownership = Some(c.copy(cleanupTypeParams = List("U")))))
    val weakened = sample.copy(effects = Nil, ownership = Some(c.copy(cleanupTypeParams = Nil)))
    val normalized = PackageOwnership.validate(at, "p", weakened).toOption.flatMap(_.ownership)
    assertEquals(normalized.map(_.params.map(_.affineOnly)), Some(List(true)))

  test("materialized stubs keep `consume`, `singular` and the cleanup row"):
    val cap = ExportedCap("Token", Nil, Nil, Nil, Nil, "h", singular = true)
    val exports = PackageExports(List(sample), Nil, List(cap), Nil, Nil, Nil)
    val iface = InterfaceTier(
      "p",
      "0",
      "",
      Map.empty,
      Map.empty,
      false,
      None,
      None,
      exports,
      Nil,
      UsageSummaries(Nil, Nil),
      Nil,
      PropCounts(0, 0, 0, 0)
    )
    val trees = InterfaceLoader.materialize(iface).fold(e => fail(e.message), identity)
    assert(trees.exists { case c: Trees.CapDecl => c.name == "Token" && c.isSingular; case _ => false })
    val fn = trees.collectFirst { case f: Trees.FnDecl if f.name == "discard" => f }.get
    assert(fn.params.head.binding.isConsume)
    assert(fn.withClause.nonEmpty)

  test("compiled interface exports inferred modes, cleanup rows and `singular`, and round-trips"):
    withTempDir("fixed-own-lib") { root =>
      val out = root.resolve("out-lib")
      val res = PackageCompiler.compile(pkg(root, "res.lib", Lib), out, emitLlvm = false)
      assert(res.isRight, s"lib failed: $res")
      val written = res.toOption.get.artifact.interface
      val iface = PackageCodec.readInterface(out).fold(e => fail(e.message), identity)
      assertEquals(PackageCodec.interfaceJson(iface), PackageCodec.interfaceJson(written))
      assertEquals(iface.effectImports, Map("Console" -> "std.io"))
      def modes(n: String) = fnContract(iface, n).params.map(_.mode)
      assertEquals(modes("identity"), List("transfer"))
      assertEquals(modes("first"), List("transfer", "dispose"))
      assertEquals(modes("duplicate"), List("duplicate"))
      assertEquals(modes("ignore"), List("borrow"))
      assertEquals(modes("discard"), List("dispose"))
      assertEquals(fnContract(iface, "ignore").cleanupTypeParams, Nil)
      assertEquals(fnContract(iface, "identity").cleanupTypeParams, Nil)
      for n <- List("discard", "written") do
        assertEquals(fnContract(iface, n).cleanupTypeParams, List("T"), n)
        assert(iface.exports.fns.find(_.name == n).get.effects.contains("Cleanup of T"), n)
        assert(iface.exports.fns.find(_.name == n).get.params.head.consume, n)
      assert(iface.exports.caps.find(_.name == "Token").exists(_.singular))
      assert(PackageOwnership.validateInterface(out, iface).isRight)
    }

  test("dependent packages are bound by imported contracts and cannot bypass them"):
    withTempDir("fixed-own-cross") { root =>
      val libOut = root.resolve("out-lib")
      assert(PackageCompiler.compile(pkg(root, "res.lib", Lib), libOut, emitLlvm = false).isRight)
      val deps = Map("res.lib" -> "../out-lib")
      def app(name: String, body: String) =
        val src = "use std.io.Console\nuse res.lib.{identity, duplicate, ignore, discard, Token, Ticket, Handle}\n" +
          body
        PackageCompiler.compile(pkg(root, name, src, deps), root.resolve(s"out-$name"), emitLlvm = false)

      val ok = app(
        "ok",
        """pub fn keep(h: Handle) -> Handle = identity(h)
          |pub fn look(h: Handle) -> Handle =
          |  ignore(h)
          |  h
          |pub fn plain(n: u64) -> u64 = duplicate(n)
          |""".stripMargin
      )
      assert(ok.isRight, s"accepted uses failed: $ok")

      val dup = app("dup", "pub fn twice(t: Ticket) -> Ticket = duplicate(t)\n")
      assert(codes(dup).contains(DiagCode.E072), s"duplicating an imported resource accepted: $dup")
      assert(codes(app("noclean", "pub fn drop(h: Handle) -> () = discard(h)\n")).contains(DiagCode.E080))
      assert(codes(app("forge", "Handle satisfies Token\n")).contains(DiagCode.E066))
      val inherited =
        app("forgechild", "cap Closer extends Resource of Console\nHandle satisfies Closer:\n  fn release = ()\n")
      assert(
        codes(inherited).contains(DiagCode.E066),
        s"inherited singular satisfaction of an imported type: $inherited"
      )
      val hiding = app("hiding", "cap Resource:\n  fn weight -> u64\nHandle satisfies Resource:\n  fn weight = 1\n")
      assert(!codes(hiding).contains(DiagCode.E066), s"a capability hiding a singular one is taken for it: $hiding")
      val own = app("own", "data Mine:\n  Mine(n: u64)\nMine satisfies Token\npub fn mk() -> u64 = 1\n")
      assert(!codes(own).contains(DiagCode.E066), s"own-type singular satisfaction rejected: $own")
      val cleaned = app("cleaned", "pub fn drop(h: Handle) -> () with Console = discard(h)\n")
      assert(cleaned.isRight, s"discard with its cleanup effect declared failed: $cleaned")
    }

  test("imported cleanup retains every effect in a row argument"):
    withTempDir("fixed-own-row") { root =>
      val lib = Lib.replace("Resource of Console", "Resource of (Console + Decode)")
        .replace("Console.printLine(self.n.show())", "Console.printLine(Console.readLine())")
      val result = PackageCompiler.compile(pkg(root, "res.rows", lib), root.resolve("out-lib"), emitLlvm = false)
      assert(result.isRight, result.left.toOption.map(_.message))
      def drop(name: String, row: String) =
        val src =
          s"use std.io.Console\nuse res.rows.{Handle, discard}\npub fn drop(h: Handle) -> () with $row = discard(h)\n"
        PackageCompiler.compile(
          pkg(root, name, src, Map("res.rows" -> "../out-lib")),
          root.resolve(s"out-$name"),
          emitLlvm = false
        )
      assert(codes(drop("missing", "Console")).contains(DiagCode.E080))
      val ok = drop("both", "Console + Decode")
      assert(ok.isRight, ok.left.toOption.map(_.message))
    }

  test("a tampered contract is rejected and a weakened one cannot discard a mandatory resource"):
    withTempDir("fixed-own-tamper") { root =>
      val libOut = root.resolve("out-lib")
      assert(PackageCompiler.compile(pkg(root, "res.lib", Lib), libOut, emitLlvm = false).isRight)
      val artifact = PackageCodec.readPackage(libOut).fold(e => fail(e.message), identity)
      def rewrite(f: ExportedFn => ExportedFn): Unit =
        val fns = artifact.interface.exports.fns.map(fn => if fn.name == "discard" then f(fn) else fn)
        val iface = artifact.interface.copy(exports = artifact.interface.exports.copy(fns = fns))
        assert(PackageCodec.writePackage(libOut, artifact.copy(interface = iface)).isRight)
      val src = "use res.lib.{discard, Handle}\npub fn drop(h: Handle) -> () = discard(h)\n"
      def compileApp(n: String) =
        PackageCompiler.compile(
          pkg(root, n, src, Map("res.lib" -> "../out-lib")),
          root.resolve(s"out-$n"),
          emitLlvm = false
        )

      rewrite(fn => fn.copy(ownership = fn.ownership.map(c => c.copy(params = c.params.map(_.copy(mode = "borrow"))))))
      assert(compileApp("borrowed") match
        case Left(_: PackageError.InvalidArtifact) => true
        case _                                     => false)

      rewrite(fn =>
        fn.copy(
          effects = fn.effects.filterNot(_ == "Cleanup of T"),
          ownership =
            fn.ownership.map(c => c.copy(params = c.params.map(_.copy(mode = "dispose")), cleanupTypeParams = Nil))
        )
      )
      assert(codes(compileApp("weakened")).contains(DiagCode.E072))
    }

  test("exchange exports two transfers and no cleanup row"):
    withTempDir("fixed-own-exchange") { root =>
      val src =
        "pub data Two of (A, B):\n  Two(first: A, second: B)\npub fn exchange(a: A, b: B) -> Two of (B, A) = Two.Two(b, a)\n"
      val res = PackageCompiler.compile(pkg(root, "res.pairs", src), root.resolve("out"), emitLlvm = false)
      val iface = res.fold(e => fail(e.message), _.artifact.interface)
      assertEquals(fnContract(iface, "exchange").params.map(_.mode), List("transfer", "transfer"))
      assertEquals(fnContract(iface, "exchange").cleanupTypeParams, Nil)
      val facts = iface.exports.fns.find(_.name == "exchange").get.floor.demands
      assertEquals(facts.map(f => (f.param, f.root, f.escape)), List(("a", "own", "return"), ("b", "own", "return")))
    }

  test("changing a parameter's ownership changes interface identity"):
    withTempDir("fixed-own-hash") { root =>
      def hash(version: String, src: String) =
        val dir = pkg(root.resolve(version), "h", src)
        PackageCompiler.compile(dir, root.resolve(s"out-$version"), emitLlvm = false)
          .fold(e => fail(e.message), _.artifact.interface.exports.fns.head.contentHash)
      assertNotEquals(hash("v1", "pub fn f(x: T) -> () = ()\n"), hash("v2", "pub fn f(consume x: T) -> () = ()\n"))
    }

  test("cleanup inferred from generic abort sources is exported and binds importers"):
    withTempDir("fixed-own-abort") { root =>
      val lib = Lib +
        "pub fn hold(consume x: T, f: () -> () with E) -> T with E =\n  f()\n  x\n" +
        "pub fn keep(consume x: T, consume y: U) -> T = x\n"
      val libOut = root.resolve("out-lib")
      val res = PackageCompiler.compile(pkg(root, "res.abort", lib), libOut, emitLlvm = false)
      val iface = res.fold(e => fail(e.message), _.artifact.interface)
      assertEquals(fnContract(iface, "hold").cleanupTypeParams, List("T"))
      assertEquals(fnContract(iface, "keep").cleanupTypeParams, List("T", "U"))
      assertEquals(fnContract(iface, "identity").cleanupTypeParams, Nil)
      val deps = Map("res.abort" -> "../out-lib")
      def app(name: String, body: String) =
        val src = "use std.io.Console\nuse res.abort.{hold, keep, Handle}\n" + body
        PackageCompiler.compile(pkg(root, name, src, deps), root.resolve(s"out-$name"), emitLlvm = false)
      assert(codes(app("bare", "pub fn k() -> Handle = keep(Handle.Handle(1), 2)\n")).contains(DiagCode.E080))
      val ok = app("ok", "pub fn k() -> Handle with Console = keep(Handle.Handle(1), 2)\n")
      assert(ok.isRight, s"keep with its cleanup effect declared failed: $ok")
    }

  /** Rule E3.3.a / Rule Q7.6.b across packages: the `hiddenpayload.fixed` pattern. `R`'s release fails with an `H` while `work`'s `String` failure is pending; `inner` catches `Fail of H` only, so the `H` leaves it suppressed on the `String` failure, and whoever receives that failure must release it (`Fail of Code`). */
  private val Hidden =
    """pub data Code:
      |  Code(n: u64)
      |pub data H:
      |  H(n: u64)
      |pub H satisfies Resource of (Fail of Code):
      |  fn release = ()
      |pub data Box of T:
      |  Box(v: T)
      |pub data R:
      |  R(n: u64)
      |pub R satisfies Resource of (Fail of Box of H):
      |  fn release = Fail.fail(Box.Box(H.H(self.n)))
      |pub fn work() -> () with Fail of Box of H + Fail of String =
      |  let r = R.R(2)
      |  Fail.fail("primary")
      |pub fn inner() -> () with Fail of String + Fail of Code =
      |  handle work():
      |    Fail.fail(h: Box of H) => ()
      |pub fn total() -> () with Fail of Code =
      |  handle work():
      |    Fail.fail(h: Box of H) => ()
      |    Fail.fail(s: String) => ()
      |pub fn proj(e: SuppressedFailure) -> Maybe of T = e.payload()
      |""".stripMargin

  /** The satisfaction of the payload's type may be private: its importers release it all the same. */
  for (visible, lib) <- List("public" -> Hidden, "private" -> Hidden.replace("pub H satisfies", "H satisfies")) do
    test(
      s"suppressed payloads and generic projections cross package boundaries, a $visible release (Rule E3.3.a, CM4.3)"
    ):
      withTempDir("fixed-own-hidden") { root =>
        val libOut = root.resolve("out-lib")
        val res = PackageCompiler.compile(pkg(root, "res.hidden", lib), libOut, emitLlvm = false)
        val written = res.fold(e => fail(e.message), _.artifact.interface)

        /** Round trip: the exact instance and its payload type, with type arguments, survive serialization. */
        val iface = PackageCodec.readInterface(libOut).fold(e => fail(e.message), identity)
        assertEquals(PackageCodec.interfaceJson(iface), PackageCodec.interfaceJson(written))
        val boxed = List(SuppressedPayload(
          failOf(ref("res.hidden", "Box", ref("res.hidden", "H"))),
          ref("res.hidden", "Box", ref("res.hidden", "H"))
        ))
        for n <- List("work", "inner") do assertEquals(fnContract(iface, n).suppresses, boxed, n)
        for n <- List("total", "proj") do assertEquals(fnContract(iface, n).suppresses, Nil, n)
        assertEquals(fnContract(iface, "proj").projects, List("T"))
        assertEquals(fnContract(iface, "inner").projects, Nil)

        /** Not a primary effect: the row a caller can catch is unchanged. */
        assertEquals(iface.exports.fns.find(_.name == "inner").get.effects, List("Fail of String", "Fail of Code"))

        val deps = Map("res.hidden" -> "../out-lib")
        def app(name: String, body: String) =
          val src = "use res.hidden.{Code, H, Box, inner, total, proj}\n" + body
          PackageCompiler.compile(pkg(root, name, src, deps), root.resolve(s"out-$name"), emitLlvm = false)
        val top =
          "pub fn top() -> () =\n  handle inner():\n    Fail.fail(s: String) => ()\n    Fail.fail(c: Code) => ()\n"

        /** Each receiving clause releases the hidden `Box of H`, whose release performs `Fail of Code`. */
        assertEquals(codes(app("hidden", top)), List(DiagCode.E080, DiagCode.E080))
        val declared = app("declared", top.replace("-> () =", "-> () with Fail of Code ="))
        assert(declared.isRight, s"receiver declaring the hidden release effect failed: $declared")

        /** The hidden instance is still not a primary failure of `inner`: no clause can catch it. */
        val catching = app(
          "catching",
          "pub fn top() -> () with Fail of String + Fail of Code =\n  handle inner():\n    Fail.fail(h: Box of H) => ()\n"
        )
        assert(codes(catching).nonEmpty, s"a clause caught the suppressed instance as primary: $catching")

        /** Unrelated control: `total` catches everything, so nothing suppressed leaves it. */
        val unrelated = app("unrelated", "pub fn top() -> () =\n  handle total():\n    Fail.fail(c: Code) => ()\n")
        assert(unrelated.isRight, s"a call that suppresses nothing needed a release: $unrelated")

        def projecting(at: String) =
          "pub fn top() -> () with Fail of Code =\n  handle inner():\n    Fail.fail(s: String) =>\n" +
            "      match Fail.suppressed():\n        Cons(e, _) =>\n" +
            s"          match (proj(e) is Maybe of $at):\n            Just(_) => ()\n            Nothing => ()\n" +
            "        Nil => ()\n    Fail.fail(c: Code) => ()\n"
        assertEquals(codes(app("projowner", projecting("Box of H"))), List(DiagCode.E085))
        val plain = app("projplain", projecting("u64"))
        assert(plain.isRight, s"an imported projection at a plain type failed: $plain")
      }

  private def ref(module: String, name: String, args: PortableType*): PortableType.Ref =
    PortableType.Ref(module, name, args.toList)
  private def failOf(payload: PortableType): PortableType.Ref = ref("", "Fail", payload)

  test("malformed suppression data is rejected on load, never dropped"):
    withTempDir("fixed-own-hidden-bad") { root =>
      val libOut = root.resolve("out-lib")
      assert(PackageCompiler.compile(pkg(root, "res.hidden", Hidden), libOut, emitLlvm = false).isRight)
      val artifact = PackageCodec.readPackage(libOut).fold(e => fail(e.message), identity)
      def withInner(c: OwnershipContract => OwnershipContract): InterfaceTier =
        val fns = artifact.interface.exports.fns.map(fn =>
          if fn.name == "inner" then fn.copy(ownership = fn.ownership.map(c)) else fn
        )
        artifact.interface.copy(exports = artifact.interface.exports.copy(fns = fns))
      def check(sp: SuppressedPayload) =
        PackageOwnership.validateSuppressions(
          Map("res.hidden" -> withInner(_.copy(suppresses = List(sp)))),
          _ => libOut
        )
      val h = ref("res.hidden", "H")
      val boxH = ref("res.hidden", "Box", h)
      assertEquals(check(SuppressedPayload(failOf(boxH), boxH)), Right(()))
      for (bad, why) <- List(
          SuppressedPayload(h, h) -> "is not an effect",
          SuppressedPayload(failOf(boxH), ref("", "String")) -> "payload, not",
          SuppressedPayload(failOf(boxH), h) -> "payload, not",
          SuppressedPayload(ref("", "Fail"), boxH) -> "takes 1 type arguments",
          SuppressedPayload(ref("", "Fail", boxH, h), boxH) -> "takes 1 type arguments",
          SuppressedPayload(failOf(ref("res.hidden", "Box")), ref("res.hidden", "Box")) -> "takes 1 type arguments",
          SuppressedPayload(failOf(ref("res.hidden", "Box", h, h)), ref("res.hidden", "Box", h, h)) ->
            "takes 1 type arguments",
          SuppressedPayload(failOf(ref("res.hidden", "Nope")), ref("res.hidden", "Nope")) -> "declares no `Nope`",
          SuppressedPayload(failOf(ref("res.other", "H")), ref("res.other", "H")) -> "not a dependency here",
          SuppressedPayload(failOf(ref("", "H")), ref("", "H")) -> "declares no `H`",
          SuppressedPayload(failOf(PortableType.Param("T")), PortableType.Param("T")) -> "not a type parameter",
          SuppressedPayload(ref("", "Diverge"), boxH) -> "no abortive operation",
          SuppressedPayload(failOf(ref("res.hidden", "Code", h)), ref("res.hidden", "Code", h)) ->
            "takes 0 type arguments",
          SuppressedPayload(failOf(ref("", "Fail", h)), ref("", "Fail", h)) -> "is an effect, not a type"
        )
      do
        check(bad) match
          case Left(e: PackageError.InvalidArtifact) => assert(e.message.contains(why), s"$bad: ${e.message}")
          case other                                 => fail(s"$bad accepted: $other")
      assert(PackageOwnership.validate(
        libOut,
        "res.hidden",
        withInner(_.copy(projects = List("U"))).exports.fns.find(_.name == "inner").get
      ).isLeft)

      /** A dependent compiling against a tampered artifact is rejected before any analysis. */
      val tampered = withInner(_.copy(suppresses = List(SuppressedPayload(failOf(boxH), ref("", "String")))))
      assert(PackageCodec.writePackage(libOut, artifact.copy(interface = tampered)).isRight)
      val app = PackageCompiler.compile(
        pkg(root, "app", "use res.hidden.{inner}\npub fn f() -> () = ()\n", Map("res.hidden" -> "../out-lib")),
        root.resolve("out-app"),
        emitLlvm = false
      )
      assert(
        app match { case Left(e: PackageError.InvalidArtifact) => e.message.contains("payload, not"); case _ => false },
        s"$app"
      )

      /** An artifact that drops the field entirely is not read as "suppresses nothing". */
      val json = Files.readString(libOut.resolve("interface.json"), UTF_8)
      assert(json.contains("\"suppresses\""), "no suppresses field written")
      Files.writeString(libOut.resolve("interface.json"), json.replace("\"suppresses\"", "\"dropped\""), UTF_8)
      PackageCodec.readInterface(libOut) match
        case Left(e)  => assert(e.message.contains("missing or invalid interface fields"), e.message)
        case Right(_) => fail("interface without `suppresses` accepted")
    }

  test("suppressed payloads are part of a function's interface identity"):
    withTempDir("fixed-own-hidden-hash") { root =>
      def hash(version: String, src: String) =
        PackageCompiler.compile(pkg(root.resolve(version), "h", src), root.resolve(s"out-$version"), emitLlvm = false)
          .fold(e => fail(e.message), _.artifact.interface.exports.fns.find(_.name == "inner").get.contentHash)
      val caught = Hidden.replace(
        "    Fail.fail(h: Box of H) => ()\n",
        "    Fail.fail(h: Box of H) => ()\n    Fail.fail(s: String) => ()\n"
      )
      assertNotEquals(hash("v1", Hidden), hash("v2", caught))
    }

  test("a suppressed payload may name the function's own type parameters"):
    val box = ExportedData("Box", List("A"), Nil, "boxed", "", Nil, "", Nil, "h")
    val boxT = ref("p", "Box", PortableType.Param("T"))
    def iface(sp: SuppressedPayload) =
      val c = sample.ownership.get.copy(suppresses = List(sp))
      val exports = PackageExports(List(sample.copy(ownership = Some(c))), List(box), Nil, Nil, Nil, Nil)
      InterfaceTier(
        "p",
        "0",
        "",
        Map.empty,
        Map.empty,
        false,
        None,
        None,
        exports,
        Nil,
        UsageSummaries(Nil, Nil),
        Nil,
        PropCounts(0, 0, 0, 0)
      )
    def check(sp: SuppressedPayload) = PackageOwnership.validateSuppressions(Map("p" -> iface(sp)), _ => Path.of("dep"))
    assertEquals(check(SuppressedPayload(failOf(boxT), boxT)), Right(()))
    val boxU = ref("p", "Box", PortableType.Param("U"))
    assert(check(SuppressedPayload(failOf(boxU), boxU)).isLeft, "undeclared type parameter accepted")

    /** A tuple argument to a one-parameter type, and a primitive payload, check against the operation exactly. */
    val pair = PortableType.Tuple(List(PortableType.Param("T"), PortableType.Prim("u64")))
    assertEquals(check(SuppressedPayload(failOf(ref("p", "Box", pair)), ref("p", "Box", pair))), Right(()))
    assert(check(SuppressedPayload(failOf(PortableType.Prim("u64")), PortableType.Prim("u8"))).isLeft)

  /** Transitive payload types keep their defining package, also where another package and the dependent itself define a type of the same spelling. */
  private val Core =
    """pub data H:
      |  H(n: u64)
      |pub H satisfies Resource of (Fail of u64):
      |  fn release = ()
      |pub data Box of T:
      |  Box(v: T)
      |pub data R:
      |  R(n: u64)
      |pub R satisfies Resource of (Fail of Box of H):
      |  fn release = Fail.fail(Box.Box(H.H(self.n)))
      |pub fn work() -> () with Fail of Box of H + Fail of String =
      |  let r = R.R(2)
      |  Fail.fail("primary")
      |""".stripMargin

  test("transitive suppressed payloads keep their defining package across same-spelling types"):
    withTempDir("fixed-own-transitive") { root =>
      def build(name: String, src: String, deps: Map[String, String] = Map.empty) =
        PackageCompiler.compile(pkg(root, name, src, deps), root.resolve(s"out-$name"), emitLlvm = false)
      assert(build("res.c", Core).isRight)
      val other = "pub data H:\n  H(n: u64)\npub H satisfies Resource of (Fail of String):\n  fn release = ()\n"
      assert(build("res.d", other).isRight)
      val mid = "use res.c.{work, H, Box}\npub fn inner() -> () with Fail of String + Fail of u64 =\n" +
        "  handle work():\n    Fail.fail(h: Box of H) => ()\n"
      val b = build("res.b", mid, Map("res.c" -> "../out-res.c"))
      val iface = b.fold(e => fail(e.message), _.artifact.interface)
      val boxH = ref("res.c", "Box", ref("res.c", "H"))
      assertEquals(fnContract(iface, "inner").suppresses, List(SuppressedPayload(failOf(boxH), boxH)))
      assertEquals(iface.exports.fns.find(_.name == "inner").get.effects, List("Fail of String", "Fail of u64"))

      /** The dependent's own `H` releases with `Fail of String`; `res.c`'s with `Fail of u64`. */
      def top(row: String) =
        "use res.b.{inner}\ndata H:\n  H(n: u64)\nH satisfies Resource of (Fail of String):\n  fn release = ()\n" +
          s"pub fn top() -> ()$row =\n  handle inner():\n    Fail.fail(s: String) => ()\n    Fail.fail(c: u64) => ()\n"
      val all = Map("res.b" -> "../out-res.b", "res.c" -> "../out-res.c", "res.d" -> "../out-res.d")
      assertEquals(codes(build("app1", top(""), all)), List(DiagCode.E080, DiagCode.E080))
      assertEquals(codes(build("app2", top(" with Fail of String"), all)).distinct, List(DiagCode.E080))
      val ok = build("app3", top(" with Fail of u64"), all)
      assert(ok.isRight, s"receiver declaring the transitive release effect failed: $ok")

      /** Without `res.c` the payload type cannot be named: the interface is rejected, the payload not forgotten. */
      build("app4", top(" with Fail of u64"), Map("res.b" -> "../out-res.b")) match
        case Left(e: PackageError.InvalidArtifact) => assert(e.message.contains("res.c"), e.message)
        case other                                 => fail(s"missing defining package accepted: $other")
    }

  test("a refined parameter of a `pub fn`, which the interface has without its refinement, is E107"):
    withTempDir("fixed-refined-pub") { root =>
      def build(name: String, refined: String) =
        val src =
          s"fn low() -> cap of u64 =\n    prop low: Self < 10\npub fn tripled(n: $refined) -> u64 = n % 10 * 3\n"
        PackageCompiler.compile(pkg(root, name, src), root.resolve(s"out-$name"), emitLlvm = false)
      assertEquals(codes(build("refined", "u64 is low()")), List(DiagCode.E107))
      assert(build("plain", "u64").isRight)
      val cap =
        "fn low() -> cap of u64 =\n    prop low: Self < 10\npub cap Slots:\n    fn put(n: u64 is low()) -> Self\n"
      for (name, code) <-
          List(
            "member" -> cap,
            "result" -> cap.replace("n: u64 is low()) -> Self", "n: u64) -> u64 is low()"),
            "callback" -> cap.replace("n: u64 is low()", "f: (u64 is low()) -> u64")
          )
      do
        val out = PackageCompiler.compile(pkg(root, name, code), root.resolve(s"out-$name"), emitLlvm = false)
        assertEquals(codes(out), List(DiagCode.E107), name)
      val generic = cap.replaceAll("(?s)pub cap.*", "pub fn shown(n: N is Show + low()) -> String = n.show()\n")
      val out = PackageCompiler.compile(pkg(root, "generic", generic), root.resolve("out-generic"), emitLlvm = false)
      assert(codes(out).contains(DiagCode.E107), codes(out))
    }

  test("the interface names the members called on a type parameter, and a resource that one hands on is E072"):
    withTempDir("fixed-own-uses") { root =>
      def build(name: String, src: String, deps: Map[String, String] = Map.empty) =
        PackageCompiler.compile(pkg(root, name, src, deps), root.resolve(s"out-$name"), emitLlvm = false)
      val lib = build(
        "late.lib",
        "pub cap Me:\n  fn me -> Self\n" +
          "pub fn rest(xs: C is Sequencing of E) -> C = xs.tail()\n" +
          "pub fn count(xs: C is Sized of (E, u64)) -> u64 = xs.size\n" +
          "pub fn mine(x: T is Me) -> T = x.me\n"
      ).fold(e => fail(e.message), _.artifact.interface)
      assertEquals(fnContract(lib, "rest").memberUses, List(("C", "tail", List("C"))))
      assertEquals(fnContract(lib, "count").memberUses, List(("C", "size", Nil)))
      val tampered = lib.exports.fns.find(_.name == "rest").map(f =>
        f.copy(ownership = f.ownership.map(_.copy(memberUses = List(("X", "tail", Nil)))))
      )
      assert(tampered.exists(PackageOwnership.validate(Path.of("dep"), "late.lib", _).isLeft))
      def app(name: String, body: String) = build(
        name,
        "use std.io.Console\nuse late.lib.{Me, count, mine, rest}\ndata H:\n  H(n: u64)\n" +
          "H satisfies Resource of Console:\n  fn release = Console.printLine(self.n.show())\n" +
          s"data Box of A:\n  Box(v: A)\nBox satisfies Me:\n  fn me = self\npub fn run() -> u64 with Console =\n$body\n",
        Map("late.lib" -> "../out-late.lib")
      )
      val bad =
        List("let xs = [H.H(1)]\n  let _ = rest(xs)\n  1", "let b = Box.Box(H.H(1))\n  let _ = mine(b)\n  1")
      bad.zipWithIndex.foreach((b, i) => assertEquals(codes(app(s"bad$i", "  " + b)), List(DiagCode.E072), b))
      val ok = app("ok", "  let xs = [H.H(1)]\n  let _ = rest([1, 2])\n  let _ = mine(Box.Box(1))\n  count(xs)")
      assert(ok.isRight, ok.toString)
    }

  test("the producer reports suppressed payloads its interface cannot carry"):
    withTempDir("fixed-own-unportable") { root =>
      def build(name: String, src: String) =
        PackageCompiler.compile(pkg(root, name, src), root.resolve(s"out-$name"), emitLlvm = false)

      /** Only `inner` is exported with the payload behind it: no public signature names `H`. */
      val privateH = List("pub data H:", "pub H satisfies", "pub data R:", "pub R satisfies", "pub fn work")
        .foldLeft(Hidden)((src, p) => src.replace(p, p.stripPrefix("pub ")))
      assertEquals(codes(build("privtype", privateH)).distinct, List(DiagCode.E085))

      /** A private type that nothing exported can leave suppressed is fine. */
      val local = privateH.replace("pub fn inner", "fn inner")
      assert(build("local", local).isRight, build("local2", local).toString)
    }
