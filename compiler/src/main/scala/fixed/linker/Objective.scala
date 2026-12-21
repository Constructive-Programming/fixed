package fixed.linker

import java.math.MathContext
import java.nio.file.{Files, Path}

import fixed.linker.LinkModel.MetricSample
import fixed.linker.LinkerJson.{Json, arr, decodeMap, decodeObjList, obj, parseVersioned, reqField}

/** Linker cost objectives (`spec/cost.md` Rules CT8.2 and CT8.2.a):
  * the default target CPU cycles objective and deterministic, pure, total application-supplied
  * declarative objectives. No arbitrary code is ever executed from untrusted inputs.
  */
object Objective:

  private val mc: MathContext = MathContext.DECIMAL128
  val FormatTag: String = "fixed-linker-objective"
  val FormatVersion: Int = 1

  /** One required per-call measurement, its unit, and its measurement scope. */
  final case class MetricRequirement(metric: String, unit: String, scope: String)

  enum BinOp(val tag: String):
    case Add extends BinOp("add")
    case Sub extends BinOp("sub")
    case Mul extends BinOp("mul")
    case Div extends BinOp("div")
    case Min extends BinOp("min")
    case Max extends BinOp("max")

  object BinOp:
    def parse(tag: String): Option[BinOp] = values.find(_.tag == tag)

  /** Pure row-level expression evaluated per used member row `(usage, metrics, config)`. */
  enum RowExpr:
    case Const(value: BigDecimal)
    case Config(key: String)
    case Usage
    case Metric(name: String)
    case Bin(op: BinOp, left: RowExpr, right: RowExpr)
    case Abs(inner: RowExpr)

  /** Pure candidate-level expression evaluated over the candidate's canonical rows. */
  enum CandidateExpr:
    case Const(value: BigDecimal)
    case Config(key: String)
    case Sum(row: RowExpr)
    case Bin(op: BinOp, left: CandidateExpr, right: CandidateExpr)
    case Abs(inner: CandidateExpr)

  /** One row passed to an objective for a single used member (`spec/cost.md` Rule CT8.2.a). */
  final case class CandidateRow(
      member: String,
      sizeClass: String,
      usage: BigDecimal,
      metrics: Map[String, MetricSample],
      source: String,
      observationId: String
  )

  /** Result of evaluating an objective on one viable candidate. */
  enum EvalResult:
    case Cost(value: BigDecimal)
    case Unavailable(reason: String)
    case Invalid(reason: String)

  /** A validated linker cost objective with a deterministic content identity (`Rule CM8.5`). */
  final case class Spec(
      id: String,
      name: String,
      outputUnit: String,
      requirements: List[MetricRequirement],
      config: Map[String, BigDecimal],
      expr: CandidateExpr,
      isDefault: Boolean
  ):
    /** Evaluate this objective purely and deterministically on `rows` (assumed in canonical member order). */
    def evaluate(rows: List[CandidateRow]): EvalResult =
      evalCandidate(expr, rows) match
        case EvalResult.Cost(v) =>
          val d = v.toDouble
          if d.isNaN || d.isInfinite then EvalResult.Invalid(s"objective '$name' produced non-finite cost")
          else if v < 0 then EvalResult.Invalid(s"objective '$name' produced negative cost $v $outputUnit")
          else EvalResult.Cost(v)
        case other => other

    private def evalConfig(k: String): EvalResult =
      config.get(k).fold[EvalResult](EvalResult.Invalid(s"objective '$name' references missing config key '$k'"))(
        EvalResult.Cost(_)
      )

    private def evalCandidate(e: CandidateExpr, rows: List[CandidateRow]): EvalResult = e match
      case CandidateExpr.Const(v)     => EvalResult.Cost(v)
      case CandidateExpr.Config(k)    => evalConfig(k)
      case CandidateExpr.Sum(rowExpr) =>
        rows.foldLeft[EvalResult](EvalResult.Cost(BigDecimal(0))) { (acc, row) =>
          applyBin(BinOp.Add, acc, evalRow(rowExpr, row), "")
        }
      case CandidateExpr.Bin(op, l, r) =>
        applyBin(op, evalCandidate(l, rows), evalCandidate(r, rows), s"division by zero in objective '$name'")
      case CandidateExpr.Abs(in) =>
        evalCandidate(in, rows) match
          case EvalResult.Cost(v) => EvalResult.Cost(v.abs)
          case other              => other

    private def evalRow(e: RowExpr, row: CandidateRow): EvalResult = e match
      case RowExpr.Const(v)  => EvalResult.Cost(v)
      case RowExpr.Config(k) => evalConfig(k)
      case RowExpr.Usage     => EvalResult.Cost(row.usage)
      case RowExpr.Metric(m) =>
        row.metrics.get(m) match
          case Some(sample) =>
            val d = sample.value.toDouble
            if d.isNaN || d.isInfinite then EvalResult.Invalid(s"non-finite measurement '$m' on member '${row.member}'")
            else if sample.value < 0 then
              EvalResult.Invalid(s"negative measurement '$m' (${sample.value}) on member '${row.member}'")
            else EvalResult.Cost(sample.value)
          case None => EvalResult.Unavailable(s"missing measurement '$m' on member '${row.member}'")
      case RowExpr.Bin(op, l, r) =>
        applyBin(op, evalRow(l, row), evalRow(r, row), s"division by zero on member '${row.member}'")
      case RowExpr.Abs(in) =>
        evalRow(in, row) match
          case EvalResult.Cost(v) => EvalResult.Cost(v.abs)
          case other              => other

    private def applyBin(op: BinOp, a: EvalResult, b: EvalResult, zeroMsg: String): EvalResult =
      (a, b) match
        case (EvalResult.Invalid(m), _)                                            => EvalResult.Invalid(m)
        case (_, EvalResult.Invalid(m))                                            => EvalResult.Invalid(m)
        case (EvalResult.Unavailable(m), _)                                        => EvalResult.Unavailable(m)
        case (_, EvalResult.Unavailable(m))                                        => EvalResult.Unavailable(m)
        case (EvalResult.Cost(_), EvalResult.Cost(y)) if op == BinOp.Div && y == 0 =>
          EvalResult.Unavailable(zeroMsg)
        case (EvalResult.Cost(x), EvalResult.Cost(y)) =>
          val res = op match
            case BinOp.Add => x + y
            case BinOp.Sub => x - y
            case BinOp.Mul => x * y
            case BinOp.Div => BigDecimal(x.bigDecimal.divide(y.bigDecimal, mc))
            case BinOp.Min => x min y
            case BinOp.Max => x max y
          EvalResult.Cost(res)

  private def weightedSum(metric: String): CandidateExpr =
    CandidateExpr.Sum(RowExpr.Bin(BinOp.Mul, RowExpr.Usage, RowExpr.Metric(metric)))

  private def singleMetricPreset(name: String, unit: String, metric: String, scope: String): Spec =
    custom(name, unit, List(MetricRequirement(metric, unit, scope)), Map.empty, weightedSum(metric))

  /** Default target CPU cycles objective (`spec/cost.md` Rule CT8.2). */
  val DefaultCycles: Spec = Spec(
    id = "default:cpu-cycles:v1",
    name = "cpu-cycles",
    outputUnit = "cycles",
    requirements = List(MetricRequirement("cycles", "cycles", "call")),
    config = Map.empty,
    expr = weightedSum("cycles"),
    isDefault = true
  )

  /** Built-in safe presets corresponding to the examples in `spec/cost.md` Rule CT8.2.a. */
  val ElapsedTime: Spec = singleMetricPreset("elapsed-time", "seconds", "elapsed_seconds", "call")
  val Energy: Spec = singleMetricPreset("energy", "joules", "joules", "device")

  val AveragePower: Spec = custom(
    "average-power",
    "watts",
    List(MetricRequirement("joules", "joules", "device"), MetricRequirement("elapsed_seconds", "seconds", "device")),
    Map.empty,
    CandidateExpr.Bin(BinOp.Div, weightedSum("joules"), weightedSum("elapsed_seconds"))
  )

  /** Construct a custom objective with a deterministic SHA-256 content identity (`Rule CM8.5`). */
  def custom(
      label: String,
      unit: String,
      reqs: List[MetricRequirement],
      cfg: Map[String, BigDecimal],
      formula: CandidateExpr
  ): Spec =
    val canonical = LinkerJson.renderCanonical(
      obj(
        "format" -> Json.Str(FormatTag),
        "version" -> Json.Num(FormatVersion),
        "name" -> Json.Str(label),
        "outputUnit" -> Json.Str(unit),
        "requirements" -> arr(
          reqs
            .sortBy(r => (r.metric, r.unit, r.scope))
            .map(r => obj("metric" -> Json.Str(r.metric), "unit" -> Json.Str(r.unit), "scope" -> Json.Str(r.scope)))
        ),
        "config" -> Json.Obj(cfg.toVector.sortBy(_._1).map((k, v) => k -> Json.Num(v))),
        "expr" -> encodeCandidateExpr(formula)
      )
    )
    Spec(s"custom:${LinkerJson.sha256Hex(canonical)}", label, unit, reqs, cfg, formula, isDefault = false)

  /** Load an objective from a preset name (`cycles`, `elapsed-time`, `energy`, `average-power`)
    * or a JSON file path. Invalid files or specs return `Left(message)` (class 17 link error).
    */
  def load(specOrPath: String): Either[String, Spec] = specOrPath.trim match
    case "cycles" | "default" => Right(DefaultCycles)
    case "elapsed-time"       => Right(ElapsedTime)
    case "energy"             => Right(Energy)
    case "average-power"      => Right(AveragePower)
    case pathStr              =>
      val path = Path.of(pathStr)
      if !Files.isRegularFile(path) then Left(s"cannot read objective file '$pathStr'")
      else
        try parseJson(Files.readString(path))
        catch case e: Exception => Left(s"cannot read objective file '$pathStr': ${e.getMessage}")

  /** Parse and validate a declarative custom objective JSON document. */
  def parseJson(text: String): Either[String, Spec] =
    for
      fields <- parseVersioned(text, "objective", FormatTag, FormatVersion)
      name <- reqField(fields, "name").flatMap(_.asStr).filterOrElse(_.nonEmpty, "objective 'name' must be non-empty")
      unit <- reqField(
        fields,
        "outputUnit"
      ).flatMap(_.asStr).filterOrElse(_.nonEmpty, "objective 'outputUnit' must be non-empty")
      reqs <- parseRequirements(fields)
      cfg <- decodeMap(fields.get("config"))((_, jv) => jv.asDouble.flatMap(_ => jv.asNum))
      exprJson <- reqField(fields, "expr")
      expr <- decodeCandidateExpr(exprJson)
      _ <- validateExpr(expr, reqs.map(_.metric).toSet, cfg.keySet)
    yield custom(name, unit, reqs, cfg, expr)

  private def parseRequirements(fields: Map[String, Json]): Either[String, List[MetricRequirement]] =
    reqField(fields, "requirements").flatMap { raw =>
      decodeObjList(Some(raw)) { (m, _) =>
        for
          metric <-
            reqField(m, "metric").flatMap(_.asStr).filterOrElse(_.nonEmpty, "requirement 'metric' must be non-empty")
          unit <- reqField(m, "unit").flatMap(_.asStr).filterOrElse(_.nonEmpty, "requirement 'unit' must be non-empty")
          scope <-
            reqField(m, "scope").flatMap(_.asStr).filterOrElse(_.nonEmpty, "requirement 'scope' must be non-empty")
        yield MetricRequirement(metric, unit, scope)
      }.filterOrElse(_.nonEmpty, "objective 'requirements' must declare at least one measurement")
    }

  private def validateExpr(expr: CandidateExpr, metrics: Set[String], configs: Set[String]): Either[String, Unit] =
    def checkCfg(k: String) = Either.cond(configs(k), (), s"undeclared config key '$k'")
    def checkRow(r: RowExpr): Either[String, Unit] = r match
      case RowExpr.Const(_) | RowExpr.Usage => Right(())
      case RowExpr.Config(k)                => checkCfg(k)
      case RowExpr.Metric(m)                => Either.cond(metrics(m), (), s"undeclared measurement '$m'")
      case RowExpr.Abs(in)                  => checkRow(in)
      case RowExpr.Bin(_, a, b)             => checkRow(a).flatMap(_ => checkRow(b))

    expr match
      case CandidateExpr.Const(_)     => Right(())
      case CandidateExpr.Config(k)    => checkCfg(k)
      case CandidateExpr.Sum(r)       => checkRow(r)
      case CandidateExpr.Abs(in)      => validateExpr(in, metrics, configs)
      case CandidateExpr.Bin(_, a, b) =>
        validateExpr(a, metrics, configs).flatMap(_ => validateExpr(b, metrics, configs))

  private def decodeExpr[E](j: Json)(
      onConst: BigDecimal => E,
      onConfig: String => E,
      onAbs: E => E,
      onBin: (BinOp, E, E) => E,
      onSpecial: (String, Map[String, Json]) => Either[String, E]
  ): Either[String, E] =
    def rec(node: Json): Either[String, E] = node.asObj.flatMap { m =>
      reqField(m, "op").flatMap(_.asStr).flatMap {
        case "const"  => reqField(m, "value").flatMap(_.asNum).map(onConst)
        case "config" => reqField(m, "key").flatMap(_.asStr).map(onConfig)
        case "abs"    => reqField(m, "arg").flatMap(rec).map(onAbs)
        case tag      =>
          BinOp.parse(tag) match
            case Some(op) =>
              for l <- reqField(m, "left").flatMap(rec); r <- reqField(m, "right").flatMap(rec)
              yield onBin(op, l, r)
            case None => onSpecial(tag, m)
      }
    }
    rec(j)

  private def decodeCandidateExpr(j: Json): Either[String, CandidateExpr] =
    decodeExpr[CandidateExpr](j)(
      CandidateExpr.Const(_),
      CandidateExpr.Config(_),
      CandidateExpr.Abs(_),
      CandidateExpr.Bin(_, _, _),
      {
        case ("sum", m) => reqField(m, "row").flatMap(decodeRowExpr).map(CandidateExpr.Sum(_))
        case (other, _) => Left(s"unknown candidate expression op '$other'")
      }
    )

  private def decodeRowExpr(j: Json): Either[String, RowExpr] =
    decodeExpr[RowExpr](j)(
      RowExpr.Const(_),
      RowExpr.Config(_),
      RowExpr.Abs(_),
      RowExpr.Bin(_, _, _),
      {
        case ("usage", _)  => Right(RowExpr.Usage)
        case ("metric", m) => reqField(m, "name").flatMap(_.asStr).map(RowExpr.Metric(_))
        case (other, _)    => Left(s"unknown row expression op '$other'")
      }
    )

  private def jsonOp(tag: String, args: (String, Json)*): Json =
    Json.Obj((("op" -> Json.Str(tag)) +: args).toVector)

  private def encodeCandidateExpr(e: CandidateExpr): Json = e match
    case CandidateExpr.Const(v)      => jsonOp("const", "value" -> Json.Num(v))
    case CandidateExpr.Config(k)     => jsonOp("config", "key" -> Json.Str(k))
    case CandidateExpr.Sum(r)        => jsonOp("sum", "row" -> encodeRowExpr(r))
    case CandidateExpr.Abs(in)       => jsonOp("abs", "arg" -> encodeCandidateExpr(in))
    case CandidateExpr.Bin(op, l, r) =>
      jsonOp(op.tag, "left" -> encodeCandidateExpr(l), "right" -> encodeCandidateExpr(r))

  private def encodeRowExpr(e: RowExpr): Json = e match
    case RowExpr.Const(v)      => jsonOp("const", "value" -> Json.Num(v))
    case RowExpr.Config(k)     => jsonOp("config", "key" -> Json.Str(k))
    case RowExpr.Usage         => jsonOp("usage")
    case RowExpr.Metric(m)     => jsonOp("metric", "name" -> Json.Str(m))
    case RowExpr.Abs(in)       => jsonOp("abs", "arg" -> encodeRowExpr(in))
    case RowExpr.Bin(op, l, r) => jsonOp(op.tag, "left" -> encodeRowExpr(l), "right" -> encodeRowExpr(r))
