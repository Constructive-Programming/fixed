package fixed.linker

import java.nio.file.Path

/** Core data model for application linking and representation selection
  * (`spec/compilation_model.md` §8, `spec/cost.md` §8, `spec/type_system.md` §6.5).
  */
object LinkModel:

  /** Asymptotic cost class (`spec/cost.md` Rule CT4.2 & Rule CT8.3). */
  enum CostClass(val label: String, val rawValue: Double, val rank: Int):
    case O1 extends CostClass("O(1)", 10.0, 0)
    case OLogN extends CostClass("O(log N)", 8.0, 1)
    case ON extends CostClass("O(N)", 5.0, 2)
    case ONLogN extends CostClass("O(N log N)", 3.0, 3)
    case ON2 extends CostClass("O(N^2)", 1.0, 4)
    case Other extends CostClass("other", 0.0, 5)

    /** True if `this` class is at least as tight as `required`. */
    def satisfies(required: CostClass): Boolean = rank <= required.rank

  object CostClass:
    def parse(text: String): CostClass = text.trim.replace("²", "^2").toLowerCase match
      case "o(1)" | "1"              => O1
      case "o(log n)" | "o(log(n))"  => OLogN
      case "o(n)"                    => ON
      case "o(n log n)" | "o(nlogn)" => ONLogN
      case "o(n^2)" | "o(n2)"        => ON2
      case _                         => Other

  /** Lifetime placement class (`spec/cost.md` Rule CT8.2 provisional `class_score` values). */
  enum LifetimeClass(val label: String, val baseScore: Double):
    case Inline extends LifetimeClass("Inline", 10.0)
    case Static extends LifetimeClass("Static", 9.0)
    case Frame extends LifetimeClass("Frame", 8.0)
    case Dest extends LifetimeClass("Dest", 8.0)
    case Region extends LifetimeClass("Region", 5.0)
    case Heap extends LifetimeClass("Heap", 3.0)

  object LifetimeClass:
    def parse(text: String): Either[String, LifetimeClass] = text.trim.toLowerCase match
      case "inline" => Right(Inline)
      case "static" => Right(Static)
      case "frame"  => Right(Frame)
      case "dest"   => Right(Dest)
      case "region" => Right(Region)
      case "heap"   => Right(Heap)
      case other    => Left(s"unknown lifetime class '$other'")

  /** Demand-side usage source priority (`spec/cost.md` Rule CT8.2, `spec/compilation_model.md` Rule CM8.6). */
  enum UsageSource(val label: String, val priority: Int):
    case Production extends UsageSource("production", 0)
    case Bench extends UsageSource("bench", 1)
    case Test extends UsageSource("test", 2)
    case Static extends UsageSource("static", 3)

  object UsageSource:
    def parse(text: String): Either[String, UsageSource] = text.trim.toLowerCase match
      case "production" => Right(Production)
      case "bench"      => Right(Bench)
      case "test"       => Right(Test)
      case "static"     => Right(Static)
      case other        => Left(s"unknown usage source '$other'")

  /** One capability member's cost requirement (`spec/cost.md` §4.4). */
  final case class CostRequirement(
      capability: String,
      member: String,
      steps: Option[CostClass] = None,
      netCells: Option[CostClass] = None,
      rawBound: Option[String] = None
  )

  /** One candidate satisfaction's cost claim for a member (`spec/cost.md` §4.4, §6.2). */
  final case class CostClaim(
      member: String,
      steps: CostClass = CostClass.Other,
      netCells: CostClass = CostClass.Other,
      status: String = "open",
      rawBound: Option[String] = None
  )

  /** A cross-package usage summary edge (`spec/compilation_model.md` Rule CM8.3):
    * values flow to `targetPackage`'s `targetFn` at parameter `paramIndex`.
    */
  final case class UsageEdge(
      targetPackage: String,
      targetFn: String,
      paramIndex: Int,
      multiplier: Double = 1.0
  )

  /** A choice point to be bound at application link (`spec/compilation_model.md` Rule CM8.1). */
  final case class ChoicePoint(
      id: String,
      packageName: String,
      declaration: String,
      position: String,
      writtenBounds: List[String],
      canonicalBounds: List[String],
      capabilityMembers: Map[String, List[String]],
      capabilityPackages: Map[String, String] = Map.empty,
      localUsage: Map[String, Double] = Map.empty,
      edges: List[UsageEdge] = Nil,
      constructorArgTypes: List[List[String]] = Nil,
      lifetimeClass: LifetimeClass = LifetimeClass.Heap,
      sizeClass: String = "default",
      requiredCostProps: List[CostRequirement] = Nil,
      undefinedSymbols: List[String] = Nil,
      ambiguousTypes: Set[String] = Set.empty
  )

  /** One candidate satisfaction in a choice point's pool (`spec/type_system.md` §6.5.2, Rule CT8.1). */
  final case class Candidate(
      satisfactionId: String,
      dataType: String,
      packageName: String,
      satisfactionPackage: String,
      declarationOrder: Int,
      isBuiltin: Boolean = false,
      satisfiedBounds: Set[String] = Set.empty,
      roundedBounds: Set[String] = Set.empty,
      refinementProps: List[(String, String)] = Nil,
      costClaims: List[CostClaim] = Nil,
      failedContracts: List[String] = Nil,
      refinedFieldTypes: Option[List[String]] = None,
      footprintBytes: Double = 16.0,
      localityScore: Double = 5.0,
      packedCopyOutCharge: Double = 0.0,
      cardinality: String = "unknown",
      cardinalityCoeffs: Option[(String, String, String, String)] = None,
      witnessSymbol: String = "",
      tableSymbols: Map[String, String] = Map.empty,
      assumedProps: List[String] = Nil
  )

  /** One metric measurement with its unit. */
  final case class MetricSample(value: BigDecimal, unit: String)

  /** One supply-side measurement record (`spec/compilation_model.md` Rule CM8.6, `spec/cost.md` Rule CT8.2). */
  final case class SupplyRecord(
      satisfactionId: String,
      member: String,
      sizeClass: String,
      target: String,
      source: String,
      scope: String,
      observationId: String,
      metrics: Map[String, MetricSample]
  )

  /** One demand-side usage vector record from a profile file (`spec/reports.md` Rule RP3.3, CM8.6). */
  final case class DemandRecord(
      choicePointId: String,
      source: UsageSource,
      usage: Map[String, Double]
  )

  /** Parameter usage summary exported by a package (`spec/compilation_model.md` Rule CM8.3). */
  final case class ParamUsageSummary(
      fnName: String,
      paramIndex: Int,
      usage: Map[String, Double],
      edges: List[UsageEdge] = Nil
  )

  /** One package's link-time interface artifact (`spec/compilation_model.md` §7.1, §8.3).
    * Bodies are optional and never required for selection or symbol binding.
    */
  final case class PackageArtifact(
      name: String,
      versionLabel: String = "0.1.0",
      isRoot: Boolean = false,
      shipBodies: Boolean = false,
      choicePoints: List[ChoicePoint] = Nil,
      paramSummaries: List[ParamUsageSummary] = Nil,
      candidates: List[Candidate] = Nil,
      referenceCosts: List[SupplyRecord] = Nil,
      assumedProps: List[String] = Nil,
      llvmIrPath: Option[Path] = None,
      bodyPath: Option[Path] = None,
      declarations: Map[String, String] = Map.empty,
      dependencyHashes: Map[String, Map[String, String]] = Map.empty
  )

  /** Default target triple string used when `--target` is not explicitly supplied. */
  def hostTarget: String =
    val arch = sys.props.getOrElse("os.arch", "unknown") match
      case "amd64" | "x86_64"  => "x86_64"
      case "aarch64" | "arm64" => "aarch64"
      case other               => other
    val os = sys.props.getOrElse("os.name", "unknown").toLowerCase match
      case s if s.contains("linux")   => "unknown-linux-gnu"
      case s if s.contains("mac")     => "apple-darwin"
      case s if s.contains("windows") => "pc-windows-msvc"
      case other                      => other.replace(' ', '-')
    s"$arch-$os"
