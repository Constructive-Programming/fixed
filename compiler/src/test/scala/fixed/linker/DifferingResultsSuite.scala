package fixed.linker

import fixed.diagnostics.DiagCode
import fixed.linker.AppLock.ScoringMode
import fixed.linker.LinkModel.*

/** Selection at link among candidates that give different results (`spec/type_system.md` Rule 6.5.5.a). */
class DifferingResultsSuite extends munit.FunSuite:

  test("Rule 6.5.5.a: candidates of Decimal that give different results are E064 (class 16) until a pin chooses"):
    def cp(bounds: List[String]) = ChoicePoint(
      id = "app::price::result",
      packageName = "app",
      declaration = "price",
      position = "result",
      writtenBounds = bounds.take(1),
      canonicalBounds = bounds,
      capabilityMembers = Map("Decimal" -> List("parse"))
    )
    def cand(name: String, order: Int, bounds: Set[String], rounded: Set[String] = Set.empty) =
      Candidate(
        s"stdlib::$name",
        name,
        "stdlib",
        "stdlib",
        order,
        isBuiltin = true,
        satisfiedBounds = bounds,
        roundedBounds = rounded
      )
    val big = cand("BigDecimal", 0, Set("Decimal", "ExactDecimal", "Show"))
    val small = cand("Decimal64", 1, Set("Decimal", "Show"), rounded = Set("Decimal"))
    def select(
        bounds: List[String],
        lock: AppLock.LockFile = AppLock.Empty,
        cands: List[Candidate] = List(big, small)
    ) =
      val pkg = PackageArtifact("app", isRoot = true, choicePoints = List(cp(bounds)), candidates = cands)
      Selector.select(List(pkg), "x86_64-unknown-linux-gnu", lock)
    select(List("Decimal")) match
      case Left(List(d)) =>
        assertEquals((d.code, d.code.errorClass), (DiagCode.E064, 16))
        assert(d.message.contains("BigDecimal, Decimal64"), d.message)
      case other => fail(s"expected single E064 diagnostic, got $other")
    assert(select(List("Show")).isRight, "neither rounds in a member of Show")
    assert(select(List("Decimal"), cands = List(big, small.copy(roundedBounds = Set.empty))).isRight, "neither rounds")
    val pin = AppLock.Entry(
      "app::price::result",
      "stdlib::Decimal64",
      "Decimal64",
      0,
      "",
      ScoringMode.StaticFallback,
      pin = Some("Decimal64")
    )
    val pinned = select(List("Decimal"), AppLock.LockFile("x86_64-unknown-linux-gnu", Map(pin.choicePointId -> pin)))
    assertEquals(pinned.map(_.decisions.map(_.chosen.dataType)), Right(List("Decimal64")))
    assertEquals(
      select(List("Decimal", "ExactDecimal"), cands = List(big)).map(_.decisions.map(_.chosen.dataType)),
      Right(List("BigDecimal"))
    )
    assertEquals(
      select(List("Decimal"), cands = List(small)).map(_.decisions.map(_.chosen.dataType)),
      Right(List("Decimal64"))
    )
