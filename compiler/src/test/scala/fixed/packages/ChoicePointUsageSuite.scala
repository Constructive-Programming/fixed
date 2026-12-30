package fixed.packages

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import fixed.driver.PackageCompiler
import fixed.json.ArtifactJson

class ChoicePointUsageSuite extends munit.FunSuite:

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

  private def compilePkg(dir: Path, name: String, source: String): (Path, InterfaceTier) =
    val srcDir = dir.resolve("src")
    Files.createDirectories(srcDir)
    Files.writeString(srcDir.resolve("main.fixed"), source, UTF_8)
    val manifest = ArtifactJson.render(
      ArtifactJson.obj(
        "format" -> ArtifactJson.Value.Str("fixed-package-manifest"),
        "version" -> ArtifactJson.Value.Num(1),
        "name" -> ArtifactJson.Value.Str(name),
        "versionLabel" -> ArtifactJson.Value.Str("0.1.0"),
        "sources" -> ArtifactJson.strArr(List("src/main.fixed")),
        "dependencies" -> ArtifactJson.obj()
      )
    ) + "\n"
    val mfPath = dir.resolve("fixed.json")
    Files.writeString(mfPath, manifest, UTF_8)
    val outDir = dir.resolve("out")
    val res = PackageCompiler.compile(mfPath, outDir, emitLlvm = false)
    assert(res.isRight, s"package `$name` failed to compile: $res")
    val loaded = PackageCodec.readInterface(outDir)
    assert(loaded.isRight, s"failed to read interface.json: $loaded")
    (outDir, loaded.toOption.get)

  test("CM8.3: direct calls, let aliases, chained helpers, pipes, and abstract ctor arg types on #result choice point"):
    withTempDir("fixed-cp-result") { dir =>
      val code =
        """pub cap BoxCap:
          |  Self.fn wrap(v: i64) -> Self
          |  fn peek() -> i64
          |  fn isEmpty() -> bool
          |
          |data MyBox:
          |  MyBox(v: i64)
          |
          |pub MyBox satisfies BoxCap:
          |  Self.fn wrap(v: i64) -> MyBox = MyBox.MyBox(v)
          |  fn peek() -> i64 = self.v
          |  fn isEmpty() -> bool = false
          |
          |pub fn makeBox(n: i64) -> is BoxCap =
          |  let built = BoxCap.wrap(n)
          |  built
          |
          |fn leaf(b: T is BoxCap) -> i64 =
          |  let alias = b
          |  alias.peek()
          |
          |fn middle(b: T is BoxCap) -> i64 = leaf(b)
          |
          |pub fn useAll(n: i64) -> i64 =
          |  let a = makeBox(n)
          |  let b = a
          |  let _ = b.isEmpty()
          |  let _ = middle(a)
          |  a |> leaf
          |""".stripMargin

      val (outDir, iface) = compilePkg(dir, "cp.result", code)
      val cpId = "cp.result::makeBox#result"
      assert(iface.choicePoints.exists(_.id == cpId), s"missing choice point $cpId in ${iface.choicePoints}")

      val usage = iface.usageSummaries.choicePoints.find(_.id == cpId)
      assert(usage.isDefined, s"missing usage for $cpId")
      val u = usage.get
      assertEquals(u.methods.get("isEmpty"), Some(1L))
      assertEquals(u.methods.get("peek"), Some(2L))
      assertEquals(u.ctorArgTypes, List("i64"))

      /** Verify exact PackageReader JSON schema compatibility for usageSummaries.choicePoints. */
      val rawJson = ArtifactJson.parse(Files.readString(outDir.resolve("interface.json"), UTF_8))
      val cpJson = rawJson
        .flatMap(ArtifactJson.asObj)
        .flatMap(_.get("usageSummaries"))
        .flatMap(ArtifactJson.asObj)
        .flatMap(ArtifactJson.arr(_, "choicePoints"))
        .flatMap(_.headOption)
        .flatMap(ArtifactJson.asObj)
      assert(cpJson.isDefined)
      assertEquals(ArtifactJson.str(cpJson.get, "id"), Some(cpId))
      assertEquals(ArtifactJson.strListField(cpJson.get, "ctorArgTypes"), Some(List("i64")))
      val methodsObj = cpJson.get.get("methods").flatMap(ArtifactJson.asObj)
      assertEquals(methodsObj.flatMap(ArtifactJson.num(_, "peek")), Some(2L))
      assertEquals(methodsObj.flatMap(ArtifactJson.num(_, "isEmpty")), Some(1L))
    }

  test("CM8.3: data-field choice point usage via field read, alias, match destructuring, helper, and ctor arg types"):
    withTempDir("fixed-cp-field") { dir =>
      val code =
        """pub cap TagCap:
          |  Self.fn tagOf(code: i64, label: String) -> Self
          |  fn score() -> i64
          |
          |data PlainTag:
          |  PlainTag(code: i64, label: String)
          |
          |pub PlainTag satisfies TagCap:
          |  Self.fn tagOf(code: i64, label: String) -> PlainTag = PlainTag.PlainTag(code, label)
          |  fn score() -> i64 = self.code
          |
          |pub data Holder:
          |  Holder(item: is TagCap)
          |
          |fn readScore(t: T is TagCap) -> i64 = t.score()
          |
          |pub fn buildHolder(n: i64) -> Holder =
          |  Holder.Holder(TagCap.tagOf(n, "ok"))
          |
          |pub fn inspectHolder(h: Holder) -> i64 =
          |  let direct = h.item
          |  let _ = direct.score()
          |  let _ = readScore(h.item)
          |  match h:
          |    Holder.Holder(v) => v.score()
          |""".stripMargin

      val (_, iface) = compilePkg(dir, "cp.field", code)
      val cpId = "cp.field::Holder#Holder.item"
      assert(iface.choicePoints.exists(_.id == cpId), s"missing choice point $cpId in ${iface.choicePoints}")

      val u = iface.usageSummaries.choicePoints.find(_.id == cpId).get

      /** 1 (direct.score) + 1 (readScore(h.item)) + 8 (match arm at depth 1) = 10. */
      assertEquals(u.methods.get("score"), Some(10L))

      /** Positional argument order preserved: i64 then String. */
      assertEquals(u.ctorArgTypes, List("i64", "String"))
    }

  test("CM8.3: list literal choice point records element constructor argument type and branch-weighted method calls"):
    withTempDir("fixed-cp-list") { dir =>
      val code =
        """pub fn nums() -> is Folding of i64 = [1, 2]
          |
          |pub fn checkNums(flag: bool) -> i64 =
          |  let xs = nums()
          |  if flag:
          |    xs.fold(0, (a, b) -> a)
          |  else:
          |    0
          |""".stripMargin

      val (_, iface) = compilePkg(dir, "cp.list", code)
      val cpId = "cp.list::nums#result"
      val u = iface.usageSummaries.choicePoints.find(_.id == cpId).get
      assertEquals(u.ctorArgTypes, List("i64"))
      assertEquals(u.methods.get("fold"), Some(8L))
    }
