package fixed.linker

import java.math.RoundingMode

import fixed.linker.LinkerJson.{Json, arr, obj}
import fixed.linker.Selector.{ChoiceDecision, LinkSelection}

/** `--explain-selection [--format json]` link report (`spec/reports.md` Rule RP5.4).
  * Renders every required field per choice point in both human-readable text and structured JSON.
  */
object SelectionReport:

  def text(selection: LinkSelection): String =
    val sb = new StringBuilder
    val _ = sb.append(s"target: ${selection.target}\n")
    if selection.decisions.isEmpty then
      val _ = sb.append("choice points: none\n")
    else
      selection.decisions.foreach { d =>
        renderDecisionText(d, sb)
      }
    if selection.assumedProps.nonEmpty then
      val _ = sb.append(s"facts-lane assumed props: ${selection.assumedProps.mkString(", ")}\n")
    else
      val _ = sb.append("facts-lane assumed props: none\n")
    sb.result()

  def json(selection: LinkSelection): String =
    val root = obj(
      "format" -> Json.Str("fixed-selection-report"),
      "version" -> Json.Num(1),
      "target" -> Json.Str(selection.target),
      "choicePoints" -> arr(selection.decisions.map(decisionJson)),
      "assumedProps" -> arr(selection.assumedProps.map(Json.Str(_)))
    )
    LinkerJson.renderPretty(root)

  private def renderDecisionText(d: ChoiceDecision, sb: StringBuilder): Unit =
    val cp = d.choicePoint
    val _ = sb.append(s"choice point ${cp.id} (${cp.declaration} @ ${cp.position})\n")
    val _ = sb.append(s"  bounds: ${cp.canonicalBounds.mkString(" + ")}")
    if cp.writtenBounds != cp.canonicalBounds then
      val _ = sb.append(s" (written: ${cp.writtenBounds.mkString(" + ")})")
    val _ = sb.append("\n")
    if d.usageVector.isEmpty then
      val _ = sb.append("  usage: none\n")
    else
      val rendered = d.usageVector.map((m, w, s) => s"$m=${fmtDouble(w)} [${s.label}]").mkString(", ")
      val _ = sb.append(s"  usage: $rendered\n")
    val _ = sb.append(s"  objective: ${d.objectiveName} (${d.objectiveId}), unit: ${d.outputUnit}\n")
    val fb = d.fallbackReason.fold("")(r => s" ($r)")
    val _ = sb.append(s"  scoring mode: ${d.mode.label}$fb\n")
    if cp.requiredCostProps.nonEmpty then
      val reqs = cp.requiredCostProps
        .map(r =>
          s"${r.capability}.${r.member}(steps=${r.steps.fold("-")(_.label)}, netCells=${r.netCells.fold("-")(_.label)})"
        )
        .mkString(", ")
      val _ = sb.append(s"  requirements: $reqs\n")
    val _ = sb.append("  candidates:\n")
    d.evaluations.foreach { ev =>
      val c = ev.candidate
      val status = if ev.viable then "viable" else s"not viable (${ev.failedContracts.mkString("; ")})"
      val scorePart = ev.score.fold("")(s => s", score=${fmtDecimal(s)}")
      val _ = sb.append(s"    - ${c.satisfactionId} [${c.dataType}]: $status$scorePart\n")
      if c.costClaims.nonEmpty then
        val claims = c.costClaims
          .map(cl => s"${cl.member}(steps=${cl.steps.label}, netCells=${cl.netCells.label}, ${cl.status})")
          .mkString(", ")
        val _ = sb.append(s"      claims: $claims\n")
      ev.measured.foreach { mb =>
        val inputs = mb.rows
          .map { r =>
            val ms = r.metrics.toList.sortBy(_._1).map((k, v) => s"$k=${v.value} ${v.unit}").mkString(", ")
            s"${r.member}(u=${r.usage}, $ms, source=${r.source})"
          }
          .mkString("; ")
        val _ = sb.append(s"      measured: ${fmtDecimal(mb.objectiveValue)} ${mb.outputUnit} [$inputs]\n")
      }
      ev.staticDims.foreach { sd =>
        val _ = sb.append(
          s"      static: alloc=${fmtDouble(sd.allocationCost)} (class=${fmtDouble(sd.classScore)}, cells=${fmtDouble(sd.contractCells)}), " +
            s"access=${fmtDouble(sd.accessFit)}, footprint=${fmtDouble(sd.memoryFootprint)}, locality=${fmtDouble(sd.locality)}\n"
        )
      }
    }
    val _ = sb.append(s"  chosen: ${d.chosen.satisfactionId} (${d.chosen.dataType}) via ${d.decidingRule}\n")
    if d.objectiveExcludedPrior then
      val _ = sb.append("  note: objective change excluded previous lock choice from tie preference\n")
    d.nonViablePin.foreach { pin =>
      val _ = sb.append(s"  note: lock pin '$pin' is not viable; fell through to remaining rules\n")
    }
    val diffText =
      if !d.differsFromLock then "unchanged"
      else d.priorChoice.fold("new (no prior lock entry)")(p => s"changed from $p")
    val _ = sb.append(s"  lock diff: $diffText\n")
    val _ = sb.append(s"  chosen cardinality: ${d.chosen.cardinality}\n")
    if d.assumedProps.nonEmpty then
      val _ = sb.append(s"  assumed props: ${d.assumedProps.mkString(", ")}\n")

  private def decisionJson(d: ChoiceDecision): Json =
    val cp = d.choicePoint
    val cardObj = d.chosen.cardinalityCoeffs match
      case Some((e0, wn, w, f)) =>
        obj(
          "rendered" -> Json.Str(d.chosen.cardinality),
          "eps0" -> Json.Str(e0),
          "omegaN" -> Json.Str(wn),
          "omega" -> Json.Str(w),
          "finite" -> Json.Str(f)
        )
      case None =>
        obj("rendered" -> Json.Str(d.chosen.cardinality))

    obj(
      "id" -> Json.Str(cp.id),
      "package" -> Json.Str(cp.packageName),
      "declaration" -> Json.Str(cp.declaration),
      "position" -> Json.Str(cp.position),
      "writtenBounds" -> arr(cp.writtenBounds.map(Json.Str(_))),
      "canonicalBounds" -> arr(cp.canonicalBounds.map(Json.Str(_))),
      "usage" -> arr(
        d.usageVector.map((m, w, s) =>
          obj("member" -> Json.Str(m), "weight" -> Json.Num(BigDecimal(w)), "source" -> Json.Str(s.label))
        )
      ),
      "objective" -> obj(
        "id" -> Json.Str(d.objectiveId),
        "name" -> Json.Str(d.objectiveName),
        "outputUnit" -> Json.Str(d.outputUnit)
      ),
      "scoringMode" -> Json.Str(d.mode.label),
      "fallbackReason" -> d.fallbackReason.fold[Json](Json.Null)(Json.Str(_)),
      "requirements" -> arr(
        cp.requiredCostProps.map(r =>
          obj(
            "capability" -> Json.Str(r.capability),
            "member" -> Json.Str(r.member),
            "steps" -> r.steps.fold[Json](Json.Null)(c => Json.Str(c.label)),
            "netCells" -> r.netCells.fold[Json](Json.Null)(c => Json.Str(c.label))
          )
        )
      ),
      "candidates" -> arr(d.evaluations.map(evalJson)),
      "chosenSatisfaction" -> Json.Str(d.chosen.satisfactionId),
      "chosenType" -> Json.Str(d.chosen.dataType),
      "chosenScore" -> Json.Num(roundDisplay(d.chosenScore)),
      "decidingRule" -> Json.Str(d.decidingRule),
      "objectiveExcludedPrior" -> Json.Bool(d.objectiveExcludedPrior),
      "nonViablePin" -> d.nonViablePin.fold[Json](Json.Null)(Json.Str(_)),
      "differsFromLock" -> Json.Bool(d.differsFromLock),
      "priorChoice" -> d.priorChoice.fold[Json](Json.Null)(Json.Str(_)),
      "chosenCardinality" -> cardObj,
      "assumedProps" -> arr(d.assumedProps.map(Json.Str(_)))
    )

  private def evalJson(ev: Selector.CandidateEvaluation): Json =
    val c = ev.candidate
    val measuredJson: Json = ev.measured match
      case None     => Json.Null
      case Some(mb) =>
        obj(
          "value" -> Json.Num(roundDisplay(mb.objectiveValue)),
          "unit" -> Json.Str(mb.outputUnit),
          "inputs" -> arr(
            mb.rows.map(r =>
              obj(
                "member" -> Json.Str(r.member),
                "sizeClass" -> Json.Str(r.sizeClass),
                "usage" -> Json.Num(r.usage),
                "source" -> Json.Str(r.source),
                "observationId" -> Json.Str(r.observationId),
                "metrics" -> Json.Obj(
                  r.metrics.toVector.sortBy(_._1).map { (k, v) =>
                    k -> obj("value" -> Json.Num(v.value), "unit" -> Json.Str(v.unit))
                  }
                )
              )
            )
          )
        )
    val staticJson: Json = ev.staticDims match
      case None     => Json.Null
      case Some(sd) =>
        obj(
          "allocationCost" -> Json.Num(roundDouble(sd.allocationCost)),
          "classScore" -> Json.Num(roundDouble(sd.classScore)),
          "contractCells" -> Json.Num(roundDouble(sd.contractCells)),
          "accessFit" -> Json.Num(roundDouble(sd.accessFit)),
          "memoryFootprint" -> Json.Num(roundDouble(sd.memoryFootprint)),
          "locality" -> Json.Num(roundDouble(sd.locality))
        )
    obj(
      "satisfactionId" -> Json.Str(c.satisfactionId),
      "dataType" -> Json.Str(c.dataType),
      "package" -> Json.Str(c.packageName),
      "viable" -> Json.Bool(ev.viable),
      "failedContracts" -> arr(ev.failedContracts.map(Json.Str(_))),
      "costClaims" -> arr(
        c.costClaims.map(cl =>
          obj(
            "member" -> Json.Str(cl.member),
            "steps" -> Json.Str(cl.steps.label),
            "netCells" -> Json.Str(cl.netCells.label),
            "status" -> Json.Str(cl.status)
          )
        )
      ),
      "score" -> ev.score.fold[Json](Json.Null)(s => Json.Num(roundDisplay(s))),
      "measured" -> measuredJson,
      "staticDimensions" -> staticJson
    )

  private def roundDisplay(n: BigDecimal): BigDecimal =
    BigDecimal(n.bigDecimal.setScale(4, RoundingMode.HALF_UP).stripTrailingZeros())

  private def roundDouble(d: Double): BigDecimal =
    roundDisplay(BigDecimal(d))

  private def fmtDecimal(n: BigDecimal): String =
    roundDisplay(n).bigDecimal.toPlainString

  private def fmtDouble(d: Double): String =
    fmtDecimal(BigDecimal(d))
