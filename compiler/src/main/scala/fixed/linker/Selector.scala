package fixed.linker

import java.math.{MathContext, RoundingMode}

import scala.collection.mutable

import fixed.linker.AppLock.{Entry, LockFile, ScoringMode}
import fixed.linker.LinkModel.*
import fixed.linker.Objective.{CandidateRow, EvalResult}
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** Whole-program representation selector for application linking
  * (`spec/compilation_model.md` Rules CM8.3–CM8.5, `spec/cost.md` Rules CT8.1–CT8.3,
  * `spec/type_system.md` §6.5).
  */
object Selector:

  /** Provisional tie/hysteresis threshold (`spec/type_system.md` Rule 6.5.4). */
  val TieThreshold: Double = 0.5
  private val mc: MathContext = MathContext.DECIMAL128

  final private case class ScoreBundle(
      mode: ScoringMode,
      fallbackReason: Option[String],
      scores: Map[String, BigDecimal],
      measured: Map[String, MeasuredBreakdown],
      staticDims: Map[String, StaticDimensions]
  )

  final case class StaticDimensions(
      allocationCost: Double,
      classScore: Double,
      contractCells: Double,
      accessFit: Double,
      memoryFootprint: Double,
      locality: Double
  )

  final case class MeasuredBreakdown(
      objectiveValue: BigDecimal,
      outputUnit: String,
      rows: List[CandidateRow]
  )

  final case class CandidateEvaluation(
      candidate: Candidate,
      viable: Boolean,
      failedContracts: List[String],
      score: Option[BigDecimal],
      measured: Option[MeasuredBreakdown],
      staticDims: Option[StaticDimensions]
  )

  final case class ChoiceDecision(
      choicePoint: ChoicePoint,
      usageVector: List[(String, Double, UsageSource)],
      objectiveId: String,
      objectiveName: String,
      outputUnit: String,
      mode: ScoringMode,
      fallbackReason: Option[String],
      evaluations: List[CandidateEvaluation],
      chosen: Candidate,
      chosenScore: BigDecimal,
      decidingRule: String,
      objectiveExcludedPrior: Boolean,
      nonViablePin: Option[String],
      differsFromLock: Boolean,
      priorChoice: Option[String],
      assumedProps: List[String]
  )

  final case class LinkSelection(
      target: String,
      decisions: List[ChoiceDecision],
      updatedLock: LockFile,
      assumedProps: List[String]
  )

  /** Run whole-program representation selection across `packages` for `target`. */
  def select(
      packages: List[PackageArtifact],
      target: String,
      priorLock: LockFile = AppLock.Empty,
      profile: Option[Profile.Data] = None,
      objective: Objective.Spec = Objective.DefaultCycles
  ): Either[List[Diagnostic], LinkSelection] =
    val matchingProfile = profile.flatMap(_.forTarget(target))
    val rootPackages = packages.filter(_.isRoot).map(_.name).toSet
    val allCandidates = packages.flatMap(_.candidates)
    val allRefCosts = packages.flatMap(_.referenceCosts).filter(_.target == target)
    val paramIndex: Map[(String, String, Int), ParamUsageSummary] =
      packages.flatMap(p => p.paramSummaries.map(s => (p.name, s.fnName, s.paramIndex) -> s)).toMap
    val pkgAssumedProps = packages.flatMap(_.assumedProps).distinct.sorted

    val allChoicePoints = packages.flatMap(_.choicePoints).sortBy(_.id)
    val decisions = mutable.ListBuffer.empty[ChoiceDecision]
    val errors = mutable.ListBuffer.empty[Diagnostic]

    allChoicePoints.foreach { cp =>
      selectOne(
        cp = cp,
        rootPackages = rootPackages,
        allCandidates = allCandidates,
        paramIndex = paramIndex,
        profile = matchingProfile,
        refCosts = allRefCosts,
        priorEntry = priorLock.entries.get(cp.id),
        objective = objective,
        pkgAssumedProps = pkgAssumedProps
      ) match
        case Left(diag) => errors += diag
        case Right(dec) => decisions += dec
    }

    if errors.nonEmpty then Left(errors.toList)
    else
      val decList = decisions.toList
      val nextEntries = decList.map { d =>
        val priorPin = priorLock.entries.get(d.choicePoint.id).flatMap(_.pin)
        d.choicePoint.id -> Entry(
          choicePointId = d.choicePoint.id,
          chosenSatisfaction = d.chosen.satisfactionId,
          chosenType = d.chosen.dataType,
          score = roundForLock(d.chosenScore),
          objectiveId = d.objectiveId,
          mode = d.mode,
          fallbackReason = d.fallbackReason,
          pin = priorPin
        )
      }.toMap
      val allAssumed = (pkgAssumedProps ++ decList.flatMap(_.assumedProps)).distinct.sorted
      Right(LinkSelection(target, decList, LockFile(target, nextEntries), allAssumed))

  private def selectOne(
      cp: ChoicePoint,
      rootPackages: Set[String],
      allCandidates: List[Candidate],
      paramIndex: Map[(String, String, Int), ParamUsageSummary],
      profile: Option[Profile.Data],
      refCosts: List[SupplyRecord],
      priorEntry: Option[Entry],
      objective: Objective.Spec,
      pkgAssumedProps: List[String]
  ): Either[Diagnostic, ChoiceDecision] =
    val propagatedStatic = propagateUsage(cp, paramIndex)
    val (usageMap, usageSource) = resolveDemand(cp.id, propagatedStatic, profile)
    val usageVector = usageMap.toList.sortBy(_._1).map((m, w) => (m, w, usageSource))

    val pool = buildPool(cp, allCandidates)
    val checked = pool.map(c => (c, checkViability(cp, c)))
    val viable = checked.collect { case (c, Nil) => c }

    if viable.isEmpty then
      val details = checked.map { (c, reasons) =>
        s"  - ${c.satisfactionId} (${c.dataType}): ${reasons.mkString("; ")}"
      }.mkString("\n")
      val suffix = if details.isEmpty then " (no candidates in link unit)" else s"\n$details"
      Left(
        Diagnostic(
          Severity.Error,
          DiagCode.E060,
          Span.NoSpan,
          s"no viable representation satisfies ${cp.canonicalBounds.mkString(" + ")} at choice point '${cp.id}'$suffix"
        )
      )
    else if differing(cp, viable) &&
      !priorEntry.flatMap(_.pin).exists(p => viable.exists(c => c.satisfactionId == p || c.dataType == p))
    then
      Left(
        Diagnostic(
          Severity.Error,
          DiagCode.E064,
          Span.NoSpan,
          s"the candidates of ${cp.canonicalBounds.mkString(" + ")} at choice point '${cp.id}' give different results " +
            s"(${viable.map(_.dataType).mkString(", ")}), and the program does not choose one: pin one in the lock file"
        )
      )
    else
      scoreCandidates(cp, viable, usageMap, profile, refCosts, objective).map { bundle =>
        val evaluations = checked.map { (c, reasons) =>
          val isViable = reasons.isEmpty
          CandidateEvaluation(
            candidate = c,
            viable = isViable,
            failedContracts = reasons,
            score = bundle.scores.get(c.satisfactionId),
            measured = bundle.measured.get(c.satisfactionId),
            staticDims = bundle.staticDims.get(c.satisfactionId)
          )
        }

        val (chosen, rule, objExcludedPrior, nonViablePin) =
          disambiguate(cp, viable, bundle.scores, priorEntry, objective, rootPackages)

        val chosenScore = bundle.scores(chosen.satisfactionId)
        val priorSat = priorEntry.map(_.chosenSatisfaction)
        val differs = priorSat.forall(_ != chosen.satisfactionId)
        val assumed = (pkgAssumedProps ++ chosen.assumedProps).distinct.sorted

        ChoiceDecision(
          choicePoint = cp,
          usageVector = usageVector,
          objectiveId = objective.id,
          objectiveName = objective.name,
          outputUnit = objective.outputUnit,
          mode = bundle.mode,
          fallbackReason = bundle.fallbackReason,
          evaluations = evaluations,
          chosen = chosen,
          chosenScore = chosenScore,
          decidingRule = rule,
          objectiveExcludedPrior = objExcludedPrior,
          nonViablePin = nonViablePin,
          differsFromLock = differs,
          priorChoice = priorSat,
          assumedProps = assumed
        )
      }

  /** Whole-program static usage propagation along cross-package summary edges (`Rule CM8.3`). */
  private[linker] def propagateUsage(
      cp: ChoicePoint,
      paramIndex: Map[(String, String, Int), ParamUsageSummary]
  ): Map[String, Double] =
    val totals = mutable.HashMap.empty[String, Double]
    def accumulate(m: Map[String, Double], scale: Double): Unit =
      m.foreach((k, w) => totals.update(k, totals.getOrElse(k, 0.0) + w * scale))
    accumulate(cp.localUsage, 1.0)

    val visited = mutable.HashSet.empty[(String, String, Int)]
    def walk(edges: List[UsageEdge], scale: Double): Unit =
      edges.foreach { edge =>
        val key = (edge.targetPackage, edge.targetFn, edge.paramIndex)
        if visited.add(key) then
          paramIndex.get(key).foreach { summary =>
            val nextScale = scale * edge.multiplier
            accumulate(summary.usage, nextScale)
            walk(summary.edges, nextScale)
          }
      }

    walk(cp.edges, 1.0)
    totals.toMap

  /** Resolve demand priority (`Rule CT8.2`): production > bench > test > static.
    * An observed all-zero vector is present and is NOT replaced by a lower-priority source.
    */
  private[linker] def resolveDemand(
      choicePointId: String,
      staticUsage: Map[String, Double],
      profile: Option[Profile.Data]
  ): (Map[String, Double], UsageSource) =
    val matching = profile.toList.flatMap(_.demand.filter(_.choicePointId == choicePointId))
    matching.sortBy(_.source.priority).headOption match
      case Some(rec) => (rec.usage, rec.source)
      case None      => (staticUsage, UsageSource.Static)

  /** Candidate pool (`Rule 6.5.2`, `Rule CM8.4`): at most one satisfaction per data type;
    * data types with ambiguous satisfactions at the creating site are excluded.
    */
  private def buildPool(cp: ChoicePoint, allCandidates: List[Candidate]): List[Candidate] =
    val eligible = allCandidates.filterNot(c => cp.ambiguousTypes.contains(c.dataType))
    val byType = mutable.LinkedHashMap.empty[String, Candidate]
    eligible.foreach { c =>
      val key = s"${c.packageName}::${c.dataType}"
      if !byType.contains(key) then byType(key) = c
    }
    byType.values.toList

  /** Viability filter (`Rule 6.5.3`, `Rule CT8.1`, `Rule CM8.4`). Empty list means viable. */
  private[linker] def checkViability(cp: ChoicePoint, c: Candidate): List[String] =
    val reasons = mutable.ListBuffer.empty[String]
    val missingBounds = cp.canonicalBounds.filterNot(c.satisfiedBounds.contains)
    if missingBounds.nonEmpty then
      reasons += s"missing bounds: ${missingBounds.mkString(", ")}"

    c.failedContracts.foreach(fc => reasons += fc)

    c.refinementProps.foreach { (prop, status) =>
      if status != "proved" && status != "assumed" then
        reasons += s"refinement prop '$prop' is $status (must be proved or assumed)"
    }

    val claimsByMember = c.costClaims.map(cl => cl.member -> cl).toMap
    c.costClaims.filter(_.status == "failed").foreach { cl =>
      reasons += s"cost prop for '${cl.member}' failed"
    }
    cp.requiredCostProps.foreach { req =>
      claimsByMember.get(req.member).foreach { claim =>
        req.steps.foreach { reqSteps =>
          if !claim.steps.satisfies(reqSteps) then
            reasons +=
              s"${req.capability}.${req.member} steps claim ${claim.steps.label} exceeds required ${reqSteps.label}"
        }
        req.netCells.foreach { reqCells =>
          if !claim.netCells.satisfies(reqCells) then
            reasons +=
              s"${req.capability}.${req.member} netCells claim ${claim.netCells.label} exceeds required ${reqCells.label}"
        }
      }
    }

    c.refinedFieldTypes.foreach { expected =>
      cp.constructorArgTypes.foreach { actual =>
        if actual.size != expected.size || actual.zip(expected).exists((a, e) => a != e) then
          reasons +=
            s"constructor argument types (${actual.mkString(", ")}) do not satisfy refined fields (${expected.mkString(", ")})"
      }
    }

    reasons.toList

  /** Score all viable candidates using either measured objective (`Rule CT8.2.b`) or static fallback (`Rule 6.5.4`).
    * Never mixes measured and fallback within one choice point.
    */
  private def fallbackBundle(
      cp: ChoicePoint,
      viable: List[Candidate],
      usage: Map[String, Double],
      reason: String
  ): Either[Diagnostic, ScoreBundle] =
    val (scores, dims) = staticFallbackScores(cp, viable, usage)
    Right(ScoreBundle(ScoringMode.StaticFallback, Some(reason), scores, Map.empty, dims))

  private def orFallback(
      reasonOpt: Option[String],
      cp: ChoicePoint,
      viable: List[Candidate],
      usage: Map[String, Double]
  )(onPresent: => Either[Diagnostic, ScoreBundle]): Either[Diagnostic, ScoreBundle] =
    reasonOpt match
      case Some(reason) => fallbackBundle(cp, viable, usage, reason)
      case None         => onPresent

  private def scoreCandidates(
      cp: ChoicePoint,
      viable: List[Candidate],
      usage: Map[String, Double],
      profile: Option[Profile.Data],
      refCosts: List[SupplyRecord],
      objective: Objective.Spec
  ): Either[Diagnostic, ScoreBundle] =
    val usedMembers = usage.filter(_._2 > 0.0).keys.toList.sorted
    if usedMembers.isEmpty then fallbackBundle(cp, viable, usage, "no positive usage")
    else
      val profileSupply = profile.map(_.supply).getOrElse(Nil)
      val rowsPerCandidate = viable.map { c =>
        c.satisfactionId -> buildCandidateRows(cp, c, usedMembers, usage, profileSupply, refCosts, objective)
      }
      val missingReason = rowsPerCandidate.collectFirst { case (sat, Left(why)) => s"$sat: $why" }
      orFallback(missingReason, cp, viable, usage) {
        val rowsMap = rowsPerCandidate.collect { case (sat, Right(rows)) => sat -> rows }.toMap
        evaluateMeasured(cp, viable, rowsMap, usage, objective)
      }

  /** Find a complete, compatible supply record for each used member (`Rule CT8.2`).
    * Paired measurements for an objective must come from the same `observationId` and matching scope/units.
    */
  private def buildCandidateRows(
      cp: ChoicePoint,
      c: Candidate,
      usedMembers: List[String],
      usage: Map[String, Double],
      profileSupply: List[SupplyRecord],
      refCosts: List[SupplyRecord],
      objective: Objective.Spec
  ): Either[String, List[CandidateRow]] =
    val required = objective.requirements
    usedMembers.foldLeft[Either[String, List[CandidateRow]]](Right(Nil)) { (acc, member) =>
      acc.flatMap { rows =>
        findCompatibleSupply(c.satisfactionId, member, cp.sizeClass, required, profileSupply)
          .orElse(findCompatibleSupply(c.satisfactionId, member, cp.sizeClass, required, refCosts)) match
          case Some(rec) =>
            val selectedMetrics = required.map(r => r.metric -> rec.metrics(r.metric)).toMap
            val row = CandidateRow(
              member = member,
              sizeClass = cp.sizeClass,
              usage = BigDecimal(usage(member)),
              metrics = selectedMetrics,
              source = rec.source,
              observationId = rec.observationId
            )
            Right(rows :+ row)
          case None =>
            Left(s"missing or incompatible measurement for member '$member' (sizeClass '${cp.sizeClass}')")
      }
    }

  private def findCompatibleSupply(
      satisfactionId: String,
      member: String,
      sizeClass: String,
      required: List[Objective.MetricRequirement],
      records: List[SupplyRecord]
  ): Option[SupplyRecord] =
    records.find { rec =>
      rec.satisfactionId == satisfactionId &&
      rec.member == member &&
      rec.sizeClass == sizeClass &&
      required.forall { req =>
        rec.scope == req.scope &&
        rec.metrics.get(req.metric).exists(_.unit == req.unit)
      }
    }

  private def evaluateMeasured(
      cp: ChoicePoint,
      viable: List[Candidate],
      rowsMap: Map[String, List[CandidateRow]],
      usage: Map[String, Double],
      objective: Objective.Spec
  ): Either[Diagnostic, ScoreBundle] =
    val evals = viable.map(c => c.satisfactionId -> objective.evaluate(rowsMap(c.satisfactionId)))
    evals.collectFirst { case (sat, EvalResult.Invalid(why)) => (sat, why) } match
      case Some((sat, why)) =>
        Left(
          Diagnostic(
            Severity.Error,
            DiagCode.L001,
            Span.NoSpan,
            s"invalid cost function result for objective '${objective.name}' (${objective.id}) on candidate '$sat' at choice point '${cp.id}': $why"
          )
        )
      case None =>
        val unavail = evals.collectFirst { case (sat, EvalResult.Unavailable(why)) =>
          s"objective unavailable ($sat: $why)"
        }
        orFallback(unavail, cp, viable, usage) {
          val costs = evals.collect { case (sat, EvalResult.Cost(v)) => sat -> v }.toMap
          val minCost = costs.values.min
          val scores = costs.map { (sat, cost) =>
            val sc =
              if minCost == 0 then if cost == 0 then BigDecimal(10) else BigDecimal(0)
              else BigDecimal(BigDecimal(10).bigDecimal.multiply(minCost.bigDecimal, mc).divide(cost.bigDecimal, mc))
            sat -> sc
          }
          val measuredMap = costs.map { (sat, cost) =>
            sat -> MeasuredBreakdown(cost, objective.outputUnit, rowsMap(sat))
          }
          Right(ScoreBundle(ScoringMode.Measured, None, scores, measuredMap, Map.empty))
        }

  /** Static fallback scoring (`spec/cost.md` Rule CT8.2 & `spec/type_system.md` Rule 6.5.4).
    * Weights: Allocation cost 0.30, Access fit 0.30, Memory footprint 0.15, Locality 0.15 (max 9.0).
    */
  private[linker] def staticFallbackScores(
      cp: ChoicePoint,
      viable: List[Candidate],
      usage: Map[String, Double]
  ): (Map[String, BigDecimal], Map[String, StaticDimensions]) =
    val footprints = viable.map(_.footprintBytes)
    val minFp = footprints.min
    val maxFp = footprints.max

    val results = viable.map { c =>
      val claims = c.costClaims.map(cl => cl.member -> cl).toMap
      val (stepsPenalty, cellsPenalty) = cp.writtenBounds.foldLeft((0.0, 0.0)) { case ((sp, cpAcc), bound) =>
        val members = cp.capabilityMembers.getOrElse(bound, Nil)
        if members.isEmpty then (sp, cpAcc)
        else
          val stepsFit = weightedFit(members, usage, m => claims.get(m).map(_.steps.rawValue).getOrElse(0.0))
          val cellsFit = weightedFit(members, usage, m => claims.get(m).map(_.netCells.rawValue).getOrElse(0.0))
          (sp + (10.0 - stepsFit) / 10.0, cpAcc + (10.0 - cellsFit) / 10.0)
      }
      val accessFit = math.max(0.0, 10.0 - 0.6 * stepsPenalty)
      val contractCells = math.max(0.0, 10.0 - 0.6 * cellsPenalty)
      val classScore = math.max(0.0, cp.lifetimeClass.baseScore - c.packedCopyOutCharge)
      val allocationCost = math.min(classScore, contractCells)
      val footprintScore =
        if maxFp <= minFp then 10.0
        else math.max(0.0, math.min(10.0, 10.0 * (maxFp - c.footprintBytes) / (maxFp - minFp)))
      val locality = math.max(0.0, math.min(10.0, c.localityScore))
      val total = 0.30 * allocationCost + 0.30 * accessFit + 0.15 * footprintScore + 0.15 * locality
      val dims = StaticDimensions(allocationCost, classScore, contractCells, accessFit, footprintScore, locality)
      (c.satisfactionId, BigDecimal(total), dims)
    }

    (results.map(r => r._1 -> r._2).toMap, results.map(r => r._1 -> r._3).toMap)

  private def weightedFit(members: List[String], usage: Map[String, Double], valueOf: String => Double): Double =
    val positive = members.map(m => (m, usage.getOrElse(m, 0.0))).filter(_._2 > 0.0)
    if positive.nonEmpty then
      val sumW = positive.map(_._2).sum
      positive.map((m, w) => w * valueOf(m)).sum / sumW
    else members.map(valueOf).min

  /** Disambiguation (`spec/type_system.md` Rule 6.5.5). Never halts on a tie. */
  /** Viable candidates that give different results, which no score may choose between (`spec/type_system.md` Rule
    * 6.5.5.a): a bound set with `Decimal` and not `ExactDecimal`, and candidates not all exact.
    */
  private def differing(cp: ChoicePoint, viable: List[Candidate]): Boolean =
    viable.size > 1 && cp.canonicalBounds.contains("Decimal") && !viable.forall(_.satisfiedBounds("ExactDecimal"))

  private def disambiguate(
      cp: ChoicePoint,
      viable: List[Candidate],
      scores: Map[String, BigDecimal],
      priorEntry: Option[Entry],
      objective: Objective.Spec,
      rootPackages: Set[String]
  ): (Candidate, String, Boolean, Option[String]) =
    val bestScore = scores.values.max

    /** Rule 1: user pin in lock file, if viable. */
    val pinResult = priorEntry.flatMap(_.pin).map { pinTarget =>
      viable.find(c => c.satisfactionId == pinTarget || c.dataType == pinTarget) match
        case Some(pinned) => Right(pinned)
        case None         => Left(pinTarget)
    }
    pinResult match
      case Some(Right(pinned)) =>
        (pinned, "rule 1: user pin in lock file", false, None)
      case _ =>
        val nonViablePin = pinResult.collect { case Left(p) => p }
        val objExcluded = priorEntry.exists(e => e.objectiveId != objective.id)
        val retainedPrior =
          if objExcluded then None
          else
            priorEntry
              .flatMap(e => viable.find(_.satisfactionId == e.chosenSatisfaction))
              .filter(prev => (bestScore - scores(prev.satisfactionId)).toDouble <= TieThreshold + 1e-12)
        retainedPrior match
          case Some(prev) =>
            (prev, s"rule 2: previous lock choice retained within hysteresis ε=$TieThreshold", false, nonViablePin)
          case None =>
            /** Rule 3: highest score (exact comparison before display rounding). */
            val topScored = viable.filter(c => scores(c.satisfactionId) == bestScore)
            if topScored.size == 1 then
              (topScored.head, "rule 3: highest score", objExcluded, nonViablePin)
            else
              /** Rule 4: data type declared by root package. */
              val inRoot = topScored.filter(c => rootPackages.contains(c.packageName))
              if inRoot.size == 1 then
                (inRoot.head, "rule 4: root package data type preference", objExcluded, nonViablePin)
              else
                val afterRoot = if inRoot.nonEmpty then inRoot else topScored

                /** Rule 5: satisfaction declared in first canonical capability's own package. */
                val firstCapPkg = cp.canonicalBounds.headOption.flatMap(cp.capabilityPackages.get)
                val inCapPkg = firstCapPkg.map(pkg => afterRoot.filter(_.satisfactionPackage == pkg)).getOrElse(Nil)
                if inCapPkg.size == 1 then
                  (inCapPkg.head, "rule 5: capability's own package preference", objExcluded, nonViablePin)
                else
                  val afterCapPkg = if inCapPkg.nonEmpty then inCapPkg else afterRoot

                  /** Rule 6: declaration order within one package, else qualified name. */
                  val samePkg = afterCapPkg.map(_.packageName).distinct.size == 1
                  val winner =
                    if samePkg then afterCapPkg.minBy(c => (c.declarationOrder, c.satisfactionId))
                    else afterCapPkg.minBy(_.satisfactionId)
                  val rule6 =
                    if samePkg then "rule 6: declaration order"
                    else "rule 6: qualified name order"
                  (winner, rule6, objExcluded, nonViablePin)

  private def roundForLock(n: BigDecimal): BigDecimal =
    BigDecimal(n.bigDecimal.setScale(6, RoundingMode.HALF_UP).stripTrailingZeros())
