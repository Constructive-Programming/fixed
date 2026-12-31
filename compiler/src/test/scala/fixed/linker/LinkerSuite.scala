package fixed.linker

import java.io.ByteArrayOutputStream
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}

import scala.sys.process.Process

import fixed.cli.Commands
import fixed.diagnostics.DiagCode
import fixed.linker.AppLock.ScoringMode
import fixed.linker.LinkModel.*

class LinkerSuite extends munit.FunSuite:

  private def withTempDir[A](prefix: String)(f: Path => A): A =
    val dir = Files.createTempDirectory(prefix)
    try f(dir)
    finally
      Files.walk(dir).sorted(java.util.Comparator.reverseOrder()).forEach(p => { val _ = Files.deleteIfExists(p) })

  private def captureOut(f: => Int): (Int, String, String) =
    val out = new ByteArrayOutputStream()
    val err = new ByteArrayOutputStream()
    val code = Console.withOut(out)(Console.withErr(err)(f))
    (code, out.toString(UTF_8), err.toString(UTF_8))

  private def samplePackages(): List[PackageArtifact] =
    val cp = ChoicePoint(
      id = "app::makeStore::result",
      packageName = "app",
      declaration = "makeStore",
      position = "result",
      writtenBounds = List("Store"),
      canonicalBounds = List("Store"),
      capabilityMembers = Map("Store" -> List("get", "put")),
      capabilityPackages = Map("Store" -> "lib"),
      localUsage = Map("get" -> 10.0),
      edges = List(UsageEdge("lib", "consumeStore", 0, 2.0)),
      lifetimeClass = LifetimeClass.Heap,
      sizeClass = "medium",
      requiredCostProps = List(CostRequirement("Store", "get", steps = Some(CostClass.OLogN))),
      undefinedSymbols = List("cp_app_makeStore_witness")
    )
    val libParam = ParamUsageSummary(
      fnName = "consumeStore",
      paramIndex = 0,
      usage = Map("get" -> 5.0, "put" -> 3.0)
    )
    val fast = Candidate(
      satisfactionId = "lib::FastStore",
      dataType = "FastStore",
      packageName = "lib",
      satisfactionPackage = "lib",
      declarationOrder = 0,
      satisfiedBounds = Set("Store"),
      costClaims = List(
        CostClaim("get", CostClass.O1, CostClass.O1, "proved"),
        CostClaim("put", CostClass.OLogN, CostClass.O1, "proved")
      ),
      footprintBytes = 32.0,
      localityScore = 9.0,
      cardinality = "ω",
      cardinalityCoeffs = Some(("0", "0", "1", "0")),
      witnessSymbol = "fx_w_FastStore"
    )
    val compact = Candidate(
      satisfactionId = "app::CompactStore",
      dataType = "CompactStore",
      packageName = "app",
      satisfactionPackage = "app",
      declarationOrder = 1,
      satisfiedBounds = Set("Store"),
      costClaims = List(
        CostClaim("get", CostClass.OLogN, CostClass.O1, "proved"),
        CostClaim("put", CostClass.O1, CostClass.O1, "proved")
      ),
      footprintBytes = 8.0,
      localityScore = 8.0,
      cardinality = "256",
      cardinalityCoeffs = Some(("0", "0", "0", "256")),
      witnessSymbol = "fx_w_CompactStore"
    )
    val slow = Candidate(
      satisfactionId = "lib::LinearStore",
      dataType = "LinearStore",
      packageName = "lib",
      satisfactionPackage = "lib",
      declarationOrder = 2,
      satisfiedBounds = Set("Store"),
      costClaims = List(
        CostClaim("get", CostClass.ON, CostClass.O1, "proved"),
        CostClaim("put", CostClass.O1, CostClass.O1, "proved")
      ),
      footprintBytes = 16.0,
      localityScore = 5.0,
      cardinality = "ω",
      witnessSymbol = "fx_w_LinearStore"
    )
    List(
      PackageArtifact(
        "app",
        isRoot = true,
        choicePoints = List(cp),
        candidates = List(compact),
        assumedProps = List("storeLaw")
      ),
      PackageArtifact("lib", isRoot = false, paramSummaries = List(libParam), candidates = List(fast, slow))
    )

  test("CM8.3 + CT8.1: cross-package usage propagation and cost contract viability filter"):
    val pkgs = samplePackages()
    val res = Selector.select(pkgs, target = "x86_64-unknown-linux-gnu")
    val sel = res.fold(ds => fail(s"unexpected error: $ds"), identity)
    assertEquals(sel.decisions.size, 1)
    val dec = sel.decisions.head

    /** Usage: local get=10 + 2 * (lib get=5, put=3) => get=20, put=6. */
    val usageMap = dec.usageVector.map((m, w, _) => m -> w).toMap
    assertEquals(usageMap("get"), 20.0)
    assertEquals(usageMap("put"), 6.0)

    /** LinearStore fails O(log N) requirement on get -> not viable. */
    val linearEval = dec.evaluations.find(_.candidate.dataType == "LinearStore").get
    assert(!linearEval.viable)
    assert(linearEval.failedContracts.exists(_.contains("exceeds required O(log N)")))
    assertEquals(dec.mode, ScoringMode.StaticFallback)
    assertEquals(dec.assumedProps, List("storeLaw"))

  test("CT8.1 + RP5.5: zero viable candidates produces E060 (class 16)"):
    val cp = ChoicePoint(
      id = "app::bad::result",
      packageName = "app",
      declaration = "bad",
      position = "result",
      writtenBounds = List("FastCap"),
      canonicalBounds = List("FastCap"),
      capabilityMembers = Map("FastCap" -> List("get")),
      requiredCostProps = List(CostRequirement("FastCap", "get", steps = Some(CostClass.O1)))
    )
    val cand = Candidate(
      satisfactionId = "app::Slow",
      dataType = "Slow",
      packageName = "app",
      satisfactionPackage = "app",
      declarationOrder = 0,
      satisfiedBounds = Set("FastCap"),
      costClaims = List(CostClaim("get", CostClass.ON, CostClass.O1, "proved"))
    )
    val res = Selector.select(
      List(PackageArtifact("app", isRoot = true, choicePoints = List(cp), candidates = List(cand))),
      "x86_64-unknown-linux-gnu"
    )
    res match
      case Left(List(d)) =>
        assertEquals(d.code, DiagCode.E060)
        assertEquals(d.code.errorClass, 16)
        assert(d.message.contains("app::bad::result"))
        assert(d.message.contains("Slow"))
      case other => fail(s"expected single E060 diagnostic, got $other")

  test("Rule 6.5.3: open refinement prop makes candidate non-viable, proved/assumed viable"):
    val cp = ChoicePoint("app::r::result", "app", "r", "result", List("Pos"), List("Pos"), Map.empty)
    val openCand = Candidate(
      "app::OpenC",
      "OpenC",
      "app",
      "app",
      0,
      satisfiedBounds = Set("Pos"),
      refinementProps = List("isPos" -> "open")
    )
    val assumedCand = Candidate(
      "app::AssumedC",
      "AssumedC",
      "app",
      "app",
      1,
      satisfiedBounds = Set("Pos"),
      refinementProps = List("isPos" -> "assumed")
    )
    val sel = Selector
      .select(
        List(PackageArtifact("app", isRoot = true, choicePoints = List(cp), candidates = List(openCand, assumedCand))),
        "x86_64-unknown-linux-gnu"
      )
      .fold(ds => fail(s"$ds"), identity)
    assertEquals(sel.decisions.head.chosen.dataType, "AssumedC")
    assert(!sel.decisions.head.evaluations.find(_.candidate.dataType == "OpenC").get.viable)

  test(
    "CT8.2 + CT8.2.b: measured CPU cycles scoring, zero-cost scoring, target mismatch ignored, all-zero demand preserved"
  ):
    val pkgs = samplePackages()
    val target = "x86_64-unknown-linux-gnu"
    val profile = Profile.Data(
      target = target,
      demand = List(
        DemandRecord("app::makeStore::result", UsageSource.Bench, Map("get" -> 1.0, "put" -> 100.0)),
        DemandRecord("app::makeStore::result", UsageSource.Production, Map("get" -> 10.0, "put" -> 0.0))
      ),
      supply = List(
        /** put has 0 usage in production, so missing put measurement is ignored (Rule CT8.2). */
        SupplyRecord(
          "lib::FastStore",
          "get",
          "medium",
          target,
          "bench",
          "call",
          "obs-1",
          Map("cycles" -> MetricSample(BigDecimal(2), "cycles"))
        ),
        SupplyRecord(
          "app::CompactStore",
          "get",
          "medium",
          target,
          "bench",
          "call",
          "obs-2",
          Map("cycles" -> MetricSample(BigDecimal(4), "cycles"))
        )
      )
    )
    val sel = Selector.select(pkgs, target, profile = Some(profile)).fold(ds => fail(s"$ds"), identity)
    val dec = sel.decisions.head
    assertEquals(dec.mode, ScoringMode.Measured)
    assertEquals(dec.chosen.dataType, "FastStore")
    assertEquals(dec.usageVector.find(_._1 == "get").get._3, UsageSource.Production)

    /** Costs [20, 40] -> scores [10, 5]. */
    assertEquals(dec.evaluations.find(_.candidate.dataType == "FastStore").get.score.get, BigDecimal(10))
    assertEquals(dec.evaluations.find(_.candidate.dataType == "CompactStore").get.score.get, BigDecimal(5))

    /** Wrong target profile is ignored -> static fallback. */
    val wrongTarget =
      Selector.select(pkgs, "aarch64-unknown-linux-gnu", profile = Some(profile)).fold(ds => fail(s"$ds"), identity)
    assertEquals(wrongTarget.decisions.head.mode, ScoringMode.StaticFallback)

    /** Observed all-zero production vector is NOT replaced by bench/static -> static fallback ("no positive usage"). */
    val zeroProfile = profile.copy(demand =
      List(
        DemandRecord("app::makeStore::result", UsageSource.Production, Map("get" -> 0.0, "put" -> 0.0)),
        DemandRecord("app::makeStore::result", UsageSource.Bench, Map("get" -> 50.0, "put" -> 50.0))
      )
    )
    val zeroSel = Selector.select(pkgs, target, profile = Some(zeroProfile)).fold(ds => fail(s"$ds"), identity)
    assertEquals(zeroSel.decisions.head.mode, ScoringMode.StaticFallback)
    assertEquals(zeroSel.decisions.head.fallbackReason, Some("no positive usage"))

  test(
    "CT8.2.a + CM8.5 + Rule 6.5.5: custom deterministic objective, objective change excludes hysteresis, viable pin survives"
  ):
    val pkgs = samplePackages()
    val target = "x86_64-unknown-linux-gnu"
    val profile = Profile.Data(
      target = target,
      demand = List(DemandRecord("app::makeStore::result", UsageSource.Production, Map("get" -> 10.0))),
      supply = List(
        SupplyRecord(
          "lib::FastStore",
          "get",
          "medium",
          target,
          "bench",
          "device",
          "obs-1",
          Map(
            "joules" -> MetricSample(BigDecimal(10), "joules"),
            "elapsed_seconds" -> MetricSample(BigDecimal(2), "seconds")
          )
        ),
        SupplyRecord(
          "app::CompactStore",
          "get",
          "medium",
          target,
          "bench",
          "device",
          "obs-2",
          Map(
            "joules" -> MetricSample(BigDecimal(3), "joules"),
            "elapsed_seconds" -> MetricSample(BigDecimal(3), "seconds")
          )
        )
      )
    )

    /** Custom declarative JSON objective: average power = sum(u * joules) / sum(u * elapsed_seconds). */
    val objJson =
      """{
        |  "format": "fixed-linker-objective",
        |  "version": 1,
        |  "name": "avg-power-watts",
        |  "outputUnit": "watts",
        |  "requirements": [
        |    {"metric": "joules", "unit": "joules", "scope": "device"},
        |    {"metric": "elapsed_seconds", "unit": "seconds", "scope": "device"}
        |  ],
        |  "expr": {
        |    "op": "div",
        |    "left": {"op": "sum", "row": {"op": "mul", "left": {"op": "usage"}, "right": {"op": "metric", "name": "joules"}}},
        |    "right": {"op": "sum", "row": {"op": "mul", "left": {"op": "usage"}, "right": {"op": "metric", "name": "elapsed_seconds"}}}
        |  }
        |}""".stripMargin
    val customObj = Objective.parseJson(objJson).fold(e => fail(e), identity)

    /** Same JSON produces identical deterministic SHA-256 identity. */
    assertEquals(customObj.id, Objective.parseJson(objJson).toOption.get.id)
    assert(customObj.id.startsWith("custom:"))

    /** Prior lock recorded FastStore under default cycles objective. */
    val priorLock = AppLock.LockFile(
      target,
      Map(
        "app::makeStore::result" -> AppLock.Entry(
          choicePointId = "app::makeStore::result",
          chosenSatisfaction = "lib::FastStore",
          chosenType = "FastStore",
          score = BigDecimal(10),
          objectiveId = Objective.DefaultCycles.id,
          mode = ScoringMode.Measured
        )
      )
    )

    /** Under avg-power: FastStore = 100/20 = 5W, CompactStore = 30/30 = 1W -> CompactStore wins, prior excluded due to objective change. */
    val sel = Selector.select(pkgs, target, priorLock, Some(profile), customObj).fold(ds => fail(s"$ds"), identity)
    val dec = sel.decisions.head
    assertEquals(dec.chosen.dataType, "CompactStore")
    assert(dec.objectiveExcludedPrior)
    assert(dec.differsFromLock)

    /** With a user pin on FastStore, pin survives objective change (Rule 6.5.5 step 1). */
    val pinnedLock = priorLock.copy(entries =
      priorLock.entries.updated(
        "app::makeStore::result",
        priorLock.entries("app::makeStore::result").copy(pin = Some("lib::FastStore"))
      )
    )
    val pinnedSel =
      Selector.select(pkgs, target, pinnedLock, Some(profile), customObj).fold(ds => fail(s"$ds"), identity)
    assertEquals(pinnedSel.decisions.head.chosen.dataType, "FastStore")
    assert(pinnedSel.decisions.head.decidingRule.contains("rule 1"))

  test("CT8.2.b: negative custom objective result is class 17 link error (L001), never silent fallback"):
    val pkgs = samplePackages()
    val target = "x86_64-unknown-linux-gnu"
    val profile = Profile.Data(
      target = target,
      demand = List(DemandRecord("app::makeStore::result", UsageSource.Production, Map("get" -> 1.0))),
      supply = List(
        SupplyRecord(
          "lib::FastStore",
          "get",
          "medium",
          target,
          "bench",
          "call",
          "o1",
          Map("cycles" -> MetricSample(BigDecimal(5), "cycles"))
        ),
        SupplyRecord(
          "app::CompactStore",
          "get",
          "medium",
          target,
          "bench",
          "call",
          "o2",
          Map("cycles" -> MetricSample(BigDecimal(5), "cycles"))
        )
      )
    )
    val negObj = Objective.parseJson(
      """{
        |  "format": "fixed-linker-objective",
        |  "version": 1,
        |  "name": "bad-neg",
        |  "outputUnit": "cycles",
        |  "requirements": [{"metric": "cycles", "unit": "cycles", "scope": "call"}],
        |  "expr": {"op": "sub", "left": {"op": "const", "value": 0}, "right": {"op": "sum", "row": {"op": "metric", "name": "cycles"}}}
        |}""".stripMargin
    ).fold(e => fail(e), identity)
    Selector.select(pkgs, target, profile = Some(profile), objective = negObj) match
      case Left(List(d)) =>
        assertEquals(d.code, DiagCode.L001)
        assertEquals(d.code.errorClass, 17)
      case other => fail(s"expected L001 class 17, got $other")

  test(
    "CT8.2.a/b: elapsed-time, energy (joules), and average-power (watts) including zero denominator -> static fallback"
  ):
    val pkgs = samplePackages()
    val target = "x86_64-unknown-linux-gnu"
    val demand = List(DemandRecord("app::makeStore::result", UsageSource.Production, Map("get" -> 10.0)))

    /** Elapsed time: CompactStore is faster (0.001s vs 0.005s). */
    val timeProf = Profile.Data(
      target,
      demand,
      List(
        SupplyRecord(
          "lib::FastStore",
          "get",
          "medium",
          target,
          "bench",
          "call",
          "t1",
          Map("elapsed_seconds" -> MetricSample(BigDecimal("0.005"), "seconds"))
        ),
        SupplyRecord(
          "app::CompactStore",
          "get",
          "medium",
          target,
          "bench",
          "call",
          "t2",
          Map("elapsed_seconds" -> MetricSample(BigDecimal("0.001"), "seconds"))
        )
      )
    )
    val timeSel = Selector.select(pkgs, target, profile = Some(timeProf), objective = Objective.ElapsedTime).fold(
      ds => fail(s"$ds"),
      identity
    )
    assertEquals(timeSel.decisions.head.mode, ScoringMode.Measured)
    assertEquals(timeSel.decisions.head.chosen.dataType, "CompactStore")
    assertEquals(timeSel.decisions.head.outputUnit, "seconds")

    /** Energy (joules): FastStore uses fewer joules (1 vs 4). */
    val energyProf = Profile.Data(
      target,
      demand,
      List(
        SupplyRecord(
          "lib::FastStore",
          "get",
          "medium",
          target,
          "bench",
          "device",
          "e1",
          Map("joules" -> MetricSample(BigDecimal(1), "joules"))
        ),
        SupplyRecord(
          "app::CompactStore",
          "get",
          "medium",
          target,
          "bench",
          "device",
          "e2",
          Map("joules" -> MetricSample(BigDecimal(4), "joules"))
        )
      )
    )
    val energySel = Selector.select(pkgs, target, profile = Some(energyProf), objective = Objective.Energy).fold(
      ds => fail(s"$ds"),
      identity
    )
    assertEquals(energySel.decisions.head.mode, ScoringMode.Measured)
    assertEquals(energySel.decisions.head.chosen.dataType, "FastStore")
    assertEquals(energySel.decisions.head.outputUnit, "joules")

    /** Average power with zero total elapsed time -> Unavailable -> static fallback for ALL candidates. */
    val zeroDenomProf = Profile.Data(
      target,
      demand,
      List(
        SupplyRecord(
          "lib::FastStore",
          "get",
          "medium",
          target,
          "bench",
          "device",
          "p1",
          Map(
            "joules" -> MetricSample(BigDecimal(5), "joules"),
            "elapsed_seconds" -> MetricSample(BigDecimal(0), "seconds")
          )
        ),
        SupplyRecord(
          "app::CompactStore",
          "get",
          "medium",
          target,
          "bench",
          "device",
          "p2",
          Map(
            "joules" -> MetricSample(BigDecimal(3), "joules"),
            "elapsed_seconds" -> MetricSample(BigDecimal(1), "seconds")
          )
        )
      )
    )
    val zeroDenomSel = Selector.select(
      pkgs,
      target,
      profile = Some(zeroDenomProf),
      objective = Objective.AveragePower
    ).fold(ds => fail(s"$ds"), identity)
    assertEquals(zeroDenomSel.decisions.head.mode, ScoringMode.StaticFallback)
    assert(zeroDenomSel.decisions.head.fallbackReason.exists(_.contains("division by zero")))

  test("Rule 6.5.5: hysteresis retains prior choice within ε=0.5 under same objective"):
    val pkgs = samplePackages()
    val target = "x86_64-unknown-linux-gnu"
    val profile = Profile.Data(
      target = target,
      demand = List(DemandRecord("app::makeStore::result", UsageSource.Production, Map("get" -> 10.0))),
      supply = List(
        SupplyRecord(
          "lib::FastStore",
          "get",
          "medium",
          target,
          "bench",
          "call",
          "o1",
          Map("cycles" -> MetricSample(BigDecimal(97), "cycles"))
        ),
        SupplyRecord(
          "app::CompactStore",
          "get",
          "medium",
          target,
          "bench",
          "call",
          "o2",
          Map("cycles" -> MetricSample(BigDecimal(100), "cycles"))
        )
      )
    )

    /** CompactStore scores 9.7 vs FastStore 10.0 -> diff 0.3 <= 0.5 -> prior CompactStore retained. */
    val priorLock = AppLock.LockFile(
      target,
      Map(
        "app::makeStore::result" -> AppLock.Entry(
          "app::makeStore::result",
          "app::CompactStore",
          "CompactStore",
          BigDecimal(10),
          Objective.DefaultCycles.id,
          ScoringMode.Measured
        )
      )
    )
    val sel = Selector.select(pkgs, target, priorLock, Some(profile), Objective.DefaultCycles).fold(
      ds => fail(s"$ds"),
      identity
    )
    assertEquals(sel.decisions.head.chosen.dataType, "CompactStore")
    assert(sel.decisions.head.decidingRule.contains("rule 2"))
    assert(!sel.decisions.head.differsFromLock)

  test(
    "CM7.1 + CM8.2: linking compiled package artifact directories without body.json emits binding IR and fixed.lock"
  ):
    withTempDir("fixed-linker-pkgs") { dir =>
      val appPkg = dir.resolve("app-pkg")
      val libPkg = dir.resolve("lib-pkg")
      val _ = Files.createDirectories(appPkg)
      val _ = Files.createDirectories(libPkg)

      val appIface =
        """{
          |  "name": "app",
          |  "versionLabel": "0.1.0",
          |  "shipBodies": false,
          |  "choicePoints": [
          |    {
          |      "id": "app::make::result",
          |      "declaration": "make",
          |      "position": "result",
          |      "writtenBounds": ["Store"],
          |      "canonicalBounds": ["Store"],
          |      "capabilityMembers": {"Store": ["get"]},
          |      "localUsage": {"get": 4},
          |      "undefinedSymbols": ["cp_app_make_w"]
          |    }
          |  ]
          |}""".stripMargin
      val libIface =
        """{
          |  "name": "lib",
          |  "versionLabel": "0.1.0",
          |  "shipBodies": false,
          |  "candidates": [
          |    {
          |      "satisfactionId": "lib::PackedStore",
          |      "dataType": "PackedStore",
          |      "satisfiedBounds": ["Store"],
          |      "costClaims": [{"member": "get", "steps": "O(1)", "netCells": "O(1)", "status": "proved"}],
          |      "footprintBytes": 8,
          |      "localityScore": 9,
          |      "cardinality": "ω",
          |      "witnessSymbol": "fx_w_PackedStore"
          |    }
          |  ]
          |}""".stripMargin
      val _ = Files.writeString(appPkg.resolve("interface.json"), appIface, UTF_8)
      val _ = Files.writeString(libPkg.resolve("interface.json"), libIface, UTF_8)
      val _ = Files.writeString(appPkg.resolve("package.ll"), "; app ir\n", UTF_8)
      val _ = Files.writeString(libPkg.resolve("package.ll"), "@\"fx_w_PackedStore\" = global ptr null\n", UTF_8)

      val lockFile = dir.resolve("fixed.lock")
      val outLl = dir.resolve("linked.ll")
      val (code, stdout, stderr) = captureOut {
        Commands.run(
          Array(
            "link",
            appPkg.toString,
            libPkg.toString,
            "-o",
            outLl.toString,
            s"--lock=${lockFile}",
            "--explain-selection",
            "--format",
            "json"
          )
        )
      }
      assertEquals(code, 0, s"stderr: $stderr")
      assert(Files.isRegularFile(lockFile), "fixed.lock should be written")
      assert(!Files.exists(dir.resolve("props.lock")), "props.lock must remain distinct and untouched")
      val reportJson = LinkerJson.parse(stdout).fold(e => fail(s"invalid report JSON: $e\n$stdout"), identity)
      val reportFields = reportJson.asObj.toOption.get
      assertEquals(reportFields("format").asStr.toOption, Some("fixed-selection-report"))
      val linkedIr = Files.readString(outLl, UTF_8)
      assert(
        linkedIr.contains("cp_app_make_w") && linkedIr.contains("fx_w_PackedStore"),
        s"missing binding in:\n$linkedIr"
      )
    }

  test(
    "E2E real executable with alternative representations switches behavior via profile, custom objective, and lock pin"
  ):
    withTempDir("fixed-linker-e2e") { dir =>
      val agnosticSrc =
        """use std.io.Console
          |
          |cap Boxed:
          |    Self.fn make(v: i64) -> Self
          |    fn read -> i64
          |
          |data FastBox:
          |    Fast(v: i64)
          |
          |FastBox satisfies Boxed:
          |    Fast as make
          |    fn read = match self:
          |        FastBox.Fast(v) => v.wrappingAdd(100)
          |
          |data CompactBox:
          |    Compact(v: i64)
          |
          |CompactBox satisfies Boxed:
          |    Compact as make
          |    fn read = match self:
          |        CompactBox.Compact(v) => v.wrappingAdd(200)
          |
          |fn makeBox(n: i64) -> R is Boxed =
          |    Boxed.make(n)
          |
          |fn buildBox(n: i64) -> is Boxed =
          |    makeBox(n)
          |
          |fn main() -> () with Console =
          |    let b = buildBox(7)
          |    Console.printLine(b.read().show())
          |""".stripMargin

      val file = dir.resolve("app.fixed")
      val _ = Files.writeString(file, agnosticSrc, UTF_8)
      val lockPath = dir.resolve("fixed.lock")
      val target = LinkModel.hostTarget

      /** 1. Profile favouring FastBox (lower CPU cycles). */
      val profFast = dir.resolve("profile-fast.json")
      val _ = Files.writeString(
        profFast,
        s"""{
           |  "format": "fixed-profile",
           |  "version": 1,
           |  "target": "$target",
           |  "demand": [
           |    {"choicePointId": "app::buildBox::result", "source": "production", "usage": {"read": 100}}
           |  ],
           |  "supply": [
           |    {"satisfactionId": "app::FastBox", "member": "read", "sizeClass": "default", "target": "$target", "scope": "call", "observationId": "o1", "metrics": {"cycles": {"value": 3, "unit": "cycles"}}},
           |    {"satisfactionId": "app::CompactBox", "member": "read", "sizeClass": "default", "target": "$target", "scope": "call", "observationId": "o2", "metrics": {"cycles": {"value": 12, "unit": "cycles"}}}
           |  ]
           |}""".stripMargin,
        UTF_8
      )

      val exeFast = dir.resolve("app_fast")
      val (code1, out1, err1) = captureOut {
        Commands.run(
          Array(
            "link",
            file.toString,
            "-o",
            exeFast.toString,
            s"--lock=$lockPath",
            s"--profile=$profFast",
            "--explain-selection"
          )
        )
      }
      assertEquals(code1, 0, s"link fast failed:\n$err1")
      assert(out1.contains("chosen: app::FastBox (FastBox)"))
      assert(out1.contains("scoring mode: measured"))
      val runFast = Process(Seq(exeFast.toString)).!!.trim
      assertEquals(runFast, "107")

      /** Verify fixed.lock exists and is distinct from props.lock. */
      val lockText1 = Files.readString(lockPath, UTF_8)
      assert(lockText1.contains("fixed-application-lock"))
      assert(lockText1.contains("app::FastBox"))

      /** 2. Switch to CompactBox via a custom energy objective (different objectiveId -> no hysteresis lock-in). */
      val profEnergy = dir.resolve("profile-energy.json")
      val _ = Files.writeString(
        profEnergy,
        s"""{
           |  "format": "fixed-profile",
           |  "version": 1,
           |  "target": "$target",
           |  "demand": [
           |    {"choicePointId": "app::buildBox::result", "source": "production", "usage": {"read": 100}}
           |  ],
           |  "supply": [
           |    {"satisfactionId": "app::FastBox", "member": "read", "sizeClass": "default", "target": "$target", "scope": "device", "observationId": "e1", "metrics": {"joules": {"value": 9, "unit": "joules"}}},
           |    {"satisfactionId": "app::CompactBox", "member": "read", "sizeClass": "default", "target": "$target", "scope": "device", "observationId": "e2", "metrics": {"joules": {"value": 2, "unit": "joules"}}}
           |  ]
           |}""".stripMargin,
        UTF_8
      )

      val exeCompact = dir.resolve("app_compact")
      val (code2, out2, err2) = captureOut {
        Commands.run(
          Array(
            "ship",
            file.toString,
            "-o",
            exeCompact.toString,
            s"--lock=$lockPath",
            s"--profile=$profEnergy",
            "--objective=energy",
            "--explain-selection",
            "--format",
            "json"
          )
        )
      }
      assertEquals(code2, 0, s"ship compact failed:\n$err2")
      val json2 = LinkerJson.parse(out2).fold(e => fail(s"bad json: $e\n$out2"), identity)
      val cpJson = json2.asObj.toOption.get("choicePoints").asArr.toOption.get.head.asObj.toOption.get
      assertEquals(cpJson("chosenType").asStr.toOption, Some("CompactBox"))
      assertEquals(cpJson("differsFromLock").asBool.toOption, Some(true))
      assertEquals(cpJson("objectiveExcludedPrior").asBool.toOption, Some(true))
      val runCompact = Process(Seq(exeCompact.toString)).!!.trim
      assertEquals(runCompact, "207")

      /** 3. CLI probe: compile --explain-selection (text). */
      val (code3, out3, err3) = captureOut {
        Commands.run(Array("compile", file.toString, "--explain-selection", s"--lock=$lockPath"))
      }
      assertEquals(code3, 0, s"compile --explain-selection failed:\n$err3")
      assert(out3.contains("choice point app::buildBox::result"))
      assert(!out3.contains("claims:"), s"no cost is inferred, so none may be reported:\n$out3")

      /** 4. CLI probe: bad profile file -> exit 17 (class 17 link error). */
      val badProf = dir.resolve("bad-profile.json")
      val _ = Files.writeString(badProf, "{not valid json", UTF_8)
      val (code4, _, _) = captureOut {
        Commands.run(Array("link", file.toString, s"--lock=$lockPath", s"--profile=$badProf"))
      }
      assertEquals(code4, 17)

      /** 5. CLI probe: empty flag value -> exit 2 (usage error). */
      val (code5, _, _) = captureOut {
        Commands.run(Array("link", file.toString, "--objective="))
      }
      assertEquals(code5, 2)

      /** 6. CLI probe: space-separated flags (--lock <path> --cost-fn <preset>) and duplicate flag rejection (exit 2). */
      val (code6, _, err6) = captureOut {
        Commands.run(Array("link", file.toString, "--lock", lockPath.toString, "--cost-fn", "cycles"))
      }
      assertEquals(code6, 0, s"space-separated flags failed:\n$err6")
      val (code7, _, _) = captureOut {
        Commands.run(Array("link", file.toString, "--objective", "cycles", "--cost-fn", "energy"))
      }
      assertEquals(code7, 2)
    }

  test("PackageReader ingests exact fixed-package-interface v1 schema from issue22-packages without body.json"):
    val pkgJson =
      """{
        |  "format": "fixed-package-interface",
        |  "version": 1,
        |  "name": "shop.money",
        |  "versionLabel": "0.1.0",
        |  "shipBodies": false,
        |  "exports": {
        |    "dataTypes": [
        |      {
        |        "name": "Money",
        |        "representation": "imm8",
        |        "witnessSymbol": "shop.money::Money$witness",
        |        "cardinality": "18446744073709551616",
        |        "props": [{"name": "nonNeg", "assumed": true, "status": "assumed"}]
        |      }
        |    ],
        |    "caps": [
        |      {"name": "Currency", "extendsCaps": [], "members": [{"name": "code", "kind": "method"}]}
        |    ],
        |    "satisfies": [
        |      {
        |        "identity": "shop.money::Money::Currency",
        |        "typeName": "Money",
        |        "capName": "Currency",
        |        "tableSymbol": "shop.money::table$Money$Currency",
        |        "propStatuses": {}
        |      }
        |    ]
        |  },
        |  "choicePoints": [
        |    {
        |      "id": "shop.money::make#result",
        |      "pkg": "shop.money",
        |      "decl": "make",
        |      "position": "result",
        |      "bounds": ["Currency"],
        |      "escapes": true,
        |      "undefinedSymbols": ["shop.money$cp$make$result$witness"]
        |    }
        |  ],
        |  "usageSummaries": {
        |    "choicePoints": [{"id": "shop.money::make#result", "methods": {"code": 5}, "ctorArgTypes": []}],
        |    "fnParams": [{"fnName": "fmt", "paramIndex": 0, "methods": {"code": 2}, "edges": [{"toPkg": "other", "toFn": "g", "toParam": 0, "weight": 3}]}]
        |  },
        |  "referenceCosts": []
        |}""".stripMargin
    val art = PackageReader.parseInterface(pkgJson, isRoot = true).fold(e => fail(e), identity)
    assertEquals(art.name, "shop.money")
    assertEquals(art.choicePoints.size, 1)
    assertEquals(art.candidates.size, 1)
    assertEquals(art.paramSummaries.size, 1)
    val sel = Selector.select(List(art), "x86_64-unknown-linux-gnu").fold(ds => fail(s"$ds"), identity)
    assertEquals(sel.decisions.head.chosen.dataType, "Money")
    assertEquals(sel.assumedProps, List("nonNeg"))
    val ir = PackageReader.emitBindingIr(sel.decisions)
    assert(ir.contains("@\"shop.money$cp$make$result$witness\" = alias ptr, ptr @\"shop.money::Money$witness\""))

  test("a package exports release even when only its downstream client constructs the resource"):
    withTempDir("fixed-release-link") { dir =>
      def build(name: String, deps: String, source: String): Path =
        val src = Files.createDirectory(dir.resolve(name + "-src"))
        val out = dir.resolve(name)
        val _ = Files.writeString(
          src.resolve("fixed.json"),
          s"""{"format":"fixed-package-manifest","version":1,"name":"$name","sources":["src.fixed"],"ship-bodies":false,"dependencies":$deps}"""
        )
        val _ = Files.writeString(src.resolve("src.fixed"), source)
        val (status, _, errors) = captureOut(Commands.run(Array("compile", src.toString, "-o", out.toString)))
        assertEquals(status, 0, errors)
        assert(!Files.exists(out.resolve("body.json")))
        out
      val lib = build(
        "res.lib",
        "{}",
        """use std.io.Console
          |pub data Handle:
          |    Handle(n: u64)
          |pub Handle satisfies Resource of Console:
          |    fn release = Console.printLine(self.n.show())
          |""".stripMargin
      )
      val app = build(
        "app",
        """{"res.lib":"../res.lib"}""",
        """use std.io.Console
          |use res.lib.Handle
          |fn main() -> () with Console =
          |    let _h = Handle.Handle(42)
          |    Handle.Handle(7).release()
          |    Console.printLine("body")
          |""".stripMargin
      )
      val exe = dir.resolve("client")
      val (status, _, errors) = captureOut {
        Commands.run(Array(
          "link",
          app.toString,
          lib.toString,
          "-o",
          exe.toString,
          "--lock",
          dir.resolve("fixed.lock").toString
        ))
      }
      assertEquals(status, 0, errors)
      assertEquals(Process(Seq(exe.toString)).!!.trim, "7\nbody\n42")
    }

  test("Multi-package LLVM artifact link resolves pkg::fn exports and keeps internal private symbols isolated"):
    withTempDir("fixed-multipkg-link") { dir =>
      val appDir = dir.resolve("app")
      val libDir = dir.resolve("lib")
      val _ = Files.createDirectories(appDir)
      val _ = Files.createDirectories(libDir)

      val libSrc = Files.createDirectory(dir.resolve("lib-src"))
      val appSrc = Files.createDirectory(dir.resolve("app-src"))
      val _ = Files.writeString(
        libSrc.resolve("fixed.json"),
        """{"format":"fixed-package-manifest","version":1,"name":"math.lib","sources":["ops.fixed"],"ship-bodies":false}"""
      )
      val _ = Files.writeString(
        appSrc.resolve("fixed.json"),
        """{"format":"fixed-package-manifest","version":1,"name":"app","sources":["app.fixed"],"dependencies":{"math.lib":"../lib"}}"""
      )
      val _ = Files.writeString(
        libSrc.resolve("ops.fixed"),
        "fn helper(x: i64) -> i64 = x\npub fn get(x: i64) -> i64 = helper(x)\n"
      )
      val _ = Files.writeString(
        appSrc.resolve("app.fixed"),
        """use std.io.Console
          |use math.lib.get
          |fn helper() -> i64 = 42
          |fn main() -> () with Console = Console.printLine(get(helper()).show())
          |""".stripMargin
      )
      def compile(src: Path, out: Path): Unit =
        val (status, _, errors) = captureOut(Commands.run(Array("compile", src.toString, "-o", out.toString)))
        assertEquals(status, 0, errors)
      compile(libSrc, libDir)
      assert(!Files.exists(libDir.resolve("body.json")))
      compile(appSrc, appDir)

      val exe = dir.resolve("multi_app")
      val lock = dir.resolve("fixed.lock")
      val (code, _, stderr) = captureOut {
        Commands.run(Array("link", appDir.toString, libDir.toString, "-o", exe.toString, "--lock", lock.toString))
      }
      assertEquals(code, 0, s"multi-package link failed:\n$stderr")
      assert(Files.isExecutable(exe), "linked multi-package binary must exist and be executable")
      assertEquals(Process(Seq(exe.toString)).!!.trim, "42")
      val args = Array("link", appDir.toString, libDir.toString, "--explain-selection", "--lock", lock.toString)
      val _ = Files.writeString(libSrc.resolve("ops.fixed"), "pub fn get(x: i64) -> bool = true\n")
      compile(libSrc, libDir)
      assertEquals(captureOut(Commands.run(args))._1, 17)
      val iface = libDir.resolve("interface.json")
      val _ = Files.writeString(iface, Files.readString(iface).replace("math.lib", "other.lib"))
      assert(PackageReader.readPackage(libDir).isLeft)
    }
