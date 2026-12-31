package fixed.specificity
import java.nio.file.Files

import fixed.backend.{Backend, Mode}
import fixed.diagnostics.DiagCode
import fixed.driver.{CompilationUnit, Compiler, PackageCompiler}
import fixed.reports.PropReport
import fixed.source.SourceFile

/** Release-gate tests for advisory `W119` parameter-specificity diagnostics (`docs/plans/parameter-specificity.md`). */
class ParameterSpecificitySuite extends munit.FunSuite:

  private val localBits: String =
    """|cap Bits:
       |    fn demoAnd(other: Self) -> Self
       |    fn demoOr(other: Self) -> Self
       |    fn demoXor(other: Self) -> Self
       |    fn demoNot -> Self
       |    fn demoShiftLeft(distance: u64) -> Self
       |    fn demoShiftRightLogical(distance: u64) -> Self
       |
       |u32 satisfies Bits:
       |    fn demoAnd(other: Self) -> Self = self
       |    fn demoOr(other: Self) -> Self = other
       |    fn demoXor(other: Self) -> Self = self.wrappingAdd(other)
       |    fn demoNot -> Self = self
       |    fn demoShiftLeft(distance: u64) -> Self = if distance == 0: self else: self.wrappingAdd(1)
       |    fn demoShiftRightLogical(distance: u64) -> Self = if distance == 0: self else: self
       |""".stripMargin

  private def compile(code: String, mode: SpecificityMode = SpecificityMode.Default): CompilationUnit =
    Compiler.compile(
      CompilationUnit(
        SourceFile.fromString("test.fixed", code),
        noPropCache = true,
        parameterSpecificity = mode
      )
    )

  private def w119s(unit: CompilationUnit) = unit.diagnostics.filter(_.code == DiagCode.W119)

  test("key case: mix(x: u32) -> u32 suggests fn mix(x: N is Bits) -> N, keeps generator boundary, is idempotent"):
    val code =
      localBits +
        """|
           |fn mix(x: u32) -> u32 =
           |    let a = x.demoXor(x.demoShiftLeft(13))
           |    let b = a.demoXor(a.demoShiftRightLogical(17))
           |    b.demoXor(b.demoShiftLeft(5))
           |
           |fn generator(seed: u32) -> u32 = mix(seed.wrappingAdd(1))
           |
           |fn main() -> () =
           |    let _ = generator(7 is u32)
           |""".stripMargin
    val unit = compile(code)
    assert(!unit.hasErrors, unit.diagnostics)
    val ws = w119s(unit)
    assertEquals(ws.size, 1, unit.diagnostics)
    val w = ws.head
    assertEquals(w.message, "mix fixes x to u32 but only requires Bits")
    val hint = w.suggestion.getOrElse("")
    assert(hint.contains("demoXor, demoShiftLeft and demoShiftRightLogical preserve the receiver type"), hint)
    assert(hint.contains("fn mix(x: N is Bits) -> N"), hint)
    assertEquals(w.edits.size, 2)
    val rewritten = SpecificityVerify.applyEdits(code, w.edits).get
    assert(rewritten.contains("fn mix(x: N is Bits) -> N ="), rewritten)
    val second = compile(rewritten)
    assert(!second.hasErrors, second.diagnostics)
    assertEquals(w119s(second), Nil, second.diagnostics)

  test("tied parameters vs unrelated parameters: clear shares N, independent capabilities stay separate"):
    val code =
      localBits +
        """|
           |cap Tag:
           |    fn tag -> u64
           |
           |u32 satisfies Tag:
           |    fn tag -> u64 = self.toU64()
           |
           |fn clear(x: u32, mask: u32) -> u32 = x.demoAnd(mask.demoNot())
           |
           |fn both(a: u32, b: u32) -> u64 = a.tag().wrappingAdd(b.tag())
           |
           |fn main() -> () =
           |    let x = 3 is u32
           |    let m = 1 is u32
           |    let _ = clear(x, m)
           |    let _ = both(x, m)
           |""".stripMargin
    val unit = compile(code)
    assert(!unit.hasErrors, unit.diagnostics)
    val ws = w119s(unit)
    assertEquals(ws.size, 3, ws)
    val clearDiag = ws.find(_.message.startsWith("clear ")).get
    assertEquals(clearDiag.message, "clear fixes x and mask to u32 but only requires Bits")
    assert(clearDiag.suggestion.get.contains("fn clear(x: N is Bits, mask: N) -> N"), clearDiag.suggestion)
    val bothDiags = ws.filter(_.message.startsWith("both "))
    assertEquals(bothDiags.size, 2)
    val rewritten = SpecificityVerify.applyEdits(code, ws.flatMap(_.edits)).get
    assert(rewritten.contains("fn clear(x: N is Bits, mask: N) -> N ="), rewritten)
    assert(rewritten.contains("fn both(a: is Tag, b: is Tag) -> u64 ="), rewritten)
    val second = compile(rewritten)
    assert(!second.hasErrors, second.diagnostics)
    assertEquals(w119s(second), Nil, second.diagnostics)

  test("inherited capabilities resolve to declaring capability and minimize redundant ancestors"):
    val code =
      localBits +
        """|
           |cap SignedBits extends Bits:
           |    fn demoShiftRightArithmetic(distance: u64) -> Self
           |
           |i32 satisfies Bits:
           |    fn demoAnd(other: Self) -> Self = self
           |    fn demoOr(other: Self) -> Self = other
           |    fn demoXor(other: Self) -> Self = self.wrappingAdd(other)
           |    fn demoNot -> Self = self
           |    fn demoShiftLeft(distance: u64) -> Self = self
           |    fn demoShiftRightLogical(distance: u64) -> Self = self
           |
           |i32 satisfies SignedBits:
           |    fn demoShiftRightArithmetic(distance: u64) -> Self = self
           |
           |fn maskOnly(x: i32) -> i32 = x.demoXor(x.demoShiftLeft(3))
           |
           |fn arithShift(x: i32) -> i32 = x.demoXor(x.demoShiftRightArithmetic(1))
           |
           |fn main() -> () =
           |    let v = 5 is i32
           |    let _ = maskOnly(v)
           |    let _ = arithShift(v)
           |""".stripMargin
    val unit = compile(code)
    assert(!unit.hasErrors, unit.diagnostics)
    val ws = w119s(unit)
    assertEquals(ws.size, 2, ws)
    assertEquals(
      ws.find(_.message.startsWith("maskOnly ")).get.message,
      "maskOnly fixes x to i32 but only requires Bits"
    )
    assertEquals(
      ws.find(_.message.startsWith("arithShift ")).get.message,
      "arithShift fixes x to i32 but only requires SignedBits"
    )
    val rewritten = SpecificityVerify.applyEdits(code, ws.flatMap(_.edits)).get
    assertEquals(w119s(compile(rewritten)), Nil)

  test("fresh type variable avoids name capture when N is already in scope"):
    val code =
      localBits +
        """|
           |data N:
           |    N
           |
           |fn flip(x: u32) -> u32 = x.demoNot()
           |
           |fn main() -> () =
           |    let v = 4 is u32
           |    let _ = flip(v)
           |""".stripMargin
    val unit = compile(code)
    assert(!unit.hasErrors, unit.diagnostics)
    val ws = w119s(unit)
    assertEquals(ws.size, 1, ws)
    val rewritten = SpecificityVerify.applyEdits(code, ws.head.edits).get
    assert(rewritten.contains("fn flip(x: T is Bits) -> T ="), rewritten)
    val second = compile(rewritten)
    assert(!second.hasErrors, second.diagnostics)
    assertEquals(w119s(second), Nil)

  test("real built-in Float.ieeeLt: greater suggests fn greater(a: N is Float, b: N) -> N"):
    val code =
      """|fn greater(a: f64, b: f64) -> f64 = if a.ieeeLt(b): b else: a
         |
         |fn main() -> () =
         |    let x = 1.0
         |    let y = 2.0
         |    let _ = greater(x, y)
         |""".stripMargin
    val unit = compile(code)
    assert(!unit.hasErrors, unit.diagnostics)
    val ws = w119s(unit)
    assertEquals(ws.size, 1, unit.diagnostics)
    assertEquals(ws.head.message, "greater fixes a and b to f64 but only requires Float")
    val rewritten = SpecificityVerify.applyEdits(code, ws.head.edits).get
    assert(rewritten.contains("fn greater(a: N is Float, b: N) -> N ="), rewritten)
    assertEquals(w119s(compile(rewritten)), Nil)

  test("intersection alias: drops unused Updating while preserving RandomAccess and never rewrites alias"):
    val code =
      """|type Image = RandomAccess of (f32, u64) + Updating of (f32, u64)
         |
         |fn make() -> Image with Rounding = Updating.tabulate(4, (i) -> i.toF32())
         |
         |fn pixel(img: Image, i: u64) -> f32 with OutOfBounds = img.at(i)
         |
         |fn main() -> () with OutOfBounds + Rounding =
         |    let img = make()
         |    let _ = pixel(img, 0)
         |""".stripMargin
    val unit = compile(code)
    assert(!unit.hasErrors, unit.diagnostics)
    val ws = w119s(unit)
    assertEquals(ws.size, 1, unit.diagnostics)
    val rewritten = SpecificityVerify.applyEdits(code, ws.head.edits).get
    assert(rewritten.contains("type Image = RandomAccess of (f32, u64) + Updating of (f32, u64)"), rewritten)
    assert(rewritten.contains("fn pixel(img: is RandomAccess of (f32, u64), i: u64)"), rewritten)
    assertEquals(w119s(compile(rewritten)), Nil)

  test("named intersection bound drops unused capability while preserving shared type variable"):
    val code =
      """|fn formatPair(a: T is Show + Eq, b: T) -> String = a.show().concat(b.show())
         |
         |fn main() -> () =
         |    let _ = formatPair(1, 2)
         |""".stripMargin
    val unit = compile(code)
    assert(!unit.hasErrors, unit.diagnostics)
    val ws = w119s(unit)
    assertEquals(ws.size, 1, unit.diagnostics)
    val rewritten = SpecificityVerify.applyEdits(code, ws.head.edits).get
    assert(rewritten.contains("fn formatPair(a: T is Show, b: T) -> String ="), rewritten)
    assertEquals(w119s(compile(rewritten)), Nil)

  test("self-recursive invariant intersection parameter with refinement preserves within(parent)"):
    val code =
      """|type Labels = RandomAccess of (u64, u64) + Updating of (u64, u64)
         |
         |fn make() -> Labels = Updating.tabulate(4, (i) -> i)
         |
         |rec fn root(parent: Labels, i: u64 is within(parent)) -> u64 is within(parent) with OutOfBounds =
         |    let p = parent.at(i)
         |    if p < i: root(parent, p) else: i
         |
         |fn main() -> () with OutOfBounds =
         |    let parent = make()
         |    let _ = root(parent, 0)
         |""".stripMargin
    val unit = compile(code)
    assert(!unit.hasErrors, unit.diagnostics)
    val ws = w119s(unit)
    assertEquals(ws.size, 1, unit.diagnostics)
    val rewritten = SpecificityVerify.applyEdits(code, ws.head.edits).get
    assert(rewritten.contains("fn root(parent: is RandomAccess of (u64, u64), i: u64 is within(parent))"), rewritten)
    assertEquals(w119s(compile(rewritten)), Nil)

  test(
    "negatives: literal-only callers, explicit ascription, shadowed locals/caps, pub, escaping, width-dependent arithmetic"
  ):
    val code =
      localBits +
        """|
           |cap Tag:
           |    fn tag -> u64
           |
           |u32 satisfies Tag:
           |    fn tag -> u64 = self.toU64()
           |
           |fn litOnly(x: u32) -> u64 = x.tag()
           |
           |fn pinnedByAscription(x: u32) -> u32 =
           |    let x = x is u32
           |    x.demoNot()
           |
           |fn shadowedLocal(x: u32) -> u32 =
           |    let _ = x
           |    let x = 1 is u32
           |    x.demoNot()
           |
           |fn widthArith(x: u32) -> u32 =
           |    ((x % 2).wrappingAdd(1) % 2).wrappingMul(2)
           |
           |pub fn exportedPrivateCap(x: u32) -> u32 = x.demoNot()
           |
           |pub fn exportedPublicCap(a: f64, b: f64) -> f64 = if a.ieeeLt(b): b else: a
           |
           |fn callbackFn(x: u32) -> u32 = x.demoNot()
           |
           |fn applyIt(f: u32 -> u32, v: u32) -> u32 = f(v)
           |
           |fn uncalled(x: u32) -> u32 = x.demoNot()
           |
           |fn main() -> () =
           |    let v = 9 is u32
           |    let _ = litOnly(42)
           |    let _ = pinnedByAscription(v)
           |    let _ = shadowedLocal(v)
           |    let _ = widthArith(v)
           |    let _ = exportedPrivateCap(v)
           |    let _ = exportedPublicCap(1.0, 2.0)
           |    let _ = applyIt(callbackFn, v)
           |""".stripMargin
    val unit = compile(code, SpecificityMode.Default)
    assert(!unit.hasErrors, unit.diagnostics)
    assertEquals(w119s(unit), Nil, w119s(unit))

    val optIn = compile(code, SpecificityMode.All)
    assert(!optIn.hasErrors, optIn.diagnostics)
    val optInNames = w119s(optIn).map(_.message.takeWhile(_ != ' ')).toSet
    assert(optInNames.contains("exportedPublicCap"), optInNames)
    assert(!optInNames.contains("exportedPrivateCap"), optInNames)
    assert(optInNames.contains("uncalled"), optInNames)
    assert(!optInNames.contains("litOnly"), optInNames)
    assert(!optInNames.contains("pinnedByAscription"), optInNames)
    assert(!optInNames.contains("shadowedLocal"), optInNames)
    assert(!optInNames.contains("widthArith"), optInNames)
    assert(!optInNames.contains("callbackFn"), optInNames)

  test("negative: shadowed prelude capability stays silent"):
    val code =
      """|cap Float:
         |    fn fake -> u64
         |
         |fn greater(a: f64, b: f64) -> f64 = if a.ieeeLt(b): b else: a
         |
         |fn main() -> () =
         |    let x = 1.0
         |    let y = 2.0
         |    let _ = greater(x, y)
         |""".stripMargin
    val unit = compile(code)
    assert(!unit.hasErrors, unit.diagnostics)
    assertEquals(w119s(unit), Nil, w119s(unit))

  test("negative: resource obligation is never dropped from an intersection"):
    val code =
      """|effect Close:
         |    fn close -> ()
         |
         |data Handle:
         |    Handle(id: u64)
         |
         |Handle satisfies Resource of Close:
         |    fn release -> () with Close = Close.close()
         |
         |fn showHandle(h: is Show + Resource of Close) -> String with Close =
         |    h.show()
         |
         |fn main() -> () =
         |    let _ = handle showHandle(Handle.Handle(1)):
         |        Close.close() => resume(())
         |""".stripMargin
    val unit = compile(code)
    assert(!unit.hasErrors, unit.diagnostics)
    assertEquals(w119s(unit), Nil, w119s(unit))

  test("lane-local par callbacks and linear effect handlers are verified safely"):
    val code =
      """|linear effect Tick:
         |    fn tick -> u64
         |
         |type Image = RandomAccess of (f32, u64) + Updating of (f32, u64)
         |
         |fn make() -> Image with Rounding = Updating.tabulate(4, (i) -> i.toF32())
         |
         |fn samplePair(img: Image) -> (f32, f32) with OutOfBounds =
         |    par((img.at(0), img.at(1)))
         |
         |fn sampleWithTick(img: Image) -> f32 with Tick + OutOfBounds =
         |    let _ = Tick.tick()
         |    img.at(0)
         |
         |fn main() -> () with OutOfBounds + Rounding =
         |    let img = make()
         |    let _ = samplePair(img)
         |    let _ = handle sampleWithTick(img):
         |        Tick.tick() => resume(1)
         |""".stripMargin
    val unit = compile(code)
    assert(!unit.hasErrors, unit.diagnostics)
    val ws = w119s(unit)
    assertEquals(ws.size, 2, ws)
    val rewritten = SpecificityVerify.applyEdits(code, ws.flatMap(_.edits)).get
    val second = compile(rewritten)
    assert(!second.hasErrors, second.diagnostics)
    assertEquals(w119s(second), Nil)

  test("warning-on vs warning-off produces identical LLVM IR, JSON edits, and identical package interface hashes"):
    val code =
      """|pub fn api(x: f64, y: f64) -> f64 = greater(x, y)
         |
         |fn greater(a: f64, b: f64) -> f64 = if a.ieeeLt(b): b else: a
         |
         |fn main() -> () =
         |    let _ = api(1.0, 2.0)
         |""".stripMargin
    val on = compile(code, SpecificityMode.Default)
    val off = compile(code, SpecificityMode.Off)
    assertEquals(w119s(on).size, 1)
    assertEquals(w119s(off), Nil)
    val Right((_, irOn)) = Backend.build(on, Mode.Default): @unchecked
    val Right((_, irOff)) = Backend.build(off, Mode.Default): @unchecked
    assertEquals(irOn, irOff)
    val json = PropReport.json(on)
    assert(json.contains("\"W119\""), json)
    assert(json.contains("\"edits\""), json)

    val dir = Files.createTempDirectory("fixed-w119-pkg")
    val srcDir = Files.createDirectories(dir.resolve("src"))
    val manifest = dir.resolve("fixed.json")
    val _ = Files.writeString(
      manifest,
      """{"format":"fixed-package-manifest","version":1,"name":"w119pkg","versionLabel":"0.1.0","sources":["src/main.fixed"],"dependencies":{}}"""
    )
    val _ = Files.writeString(srcDir.resolve("main.fixed"), code)
    val outOn = dir.resolve("out-on")
    val outOff = dir.resolve("out-off")
    val Right(pkgOn) =
      PackageCompiler.compile(
        manifest,
        outOn,
        noPropCache = true,
        parameterSpecificity = SpecificityMode.Default
      ): @unchecked
    val Right(pkgOff) =
      PackageCompiler.compile(
        manifest,
        outOff,
        noPropCache = true,
        parameterSpecificity = SpecificityMode.Off
      ): @unchecked
    assertEquals(pkgOn.warnings.count(_.code == DiagCode.W119), 1)
    assertEquals(pkgOff.warnings.count(_.code == DiagCode.W119), 0)
    assertEquals(pkgOn.artifact.interface.contentHash, pkgOff.artifact.interface.contentHash)
    assertEquals(pkgOn.artifact.llvmIr, pkgOff.artifact.llvmIr)

  test("editing a caller in a sibling file invalidates a previously verified suggestion"):
    val dir = Files.createTempDirectory("fixed-w119-callers")
    val manifest = dir.resolve("fixed.json")
    val _ = Files.writeString(
      manifest,
      """{"format":"fixed-package-manifest","version":1,"name":"callers","versionLabel":"0.1.0","sources":["helper.fixed","caller.fixed"],"dependencies":{}}"""
    )
    val _ = Files.writeString(
      dir.resolve("helper.fixed"),
      """|cap Tag:
         |    fn tag -> u64
         |
         |u32 satisfies Tag:
         |    fn tag -> u64 = self.toU64()
         |
         |fn tagValue(x: u32) -> u64 = x.tag()
         |""".stripMargin
    )
    def warnings(expr: String, build: String) =
      val _ = Files.writeString(dir.resolve("caller.fixed"), s"pub fn run() -> u64 = tagValue($expr)\n")
      val Right(pkg) = PackageCompiler.compile(manifest, dir.resolve(build), noPropCache = true): @unchecked
      pkg.warnings.filter(d => d.code == DiagCode.W119 && d.message.startsWith("tagValue "))

    assertEquals(warnings("42 is u32", "pinned").size, 1)
    assertEquals(warnings("42", "inferred"), Nil)
