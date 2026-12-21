package fixed.linker

import java.nio.file.{Files, Path}

import fixed.linker.LinkModel.{DemandRecord, MetricSample, SupplyRecord, UsageSource}
import fixed.linker.LinkerJson.{Json, decodeMap, decodeObjList, optStr, parseVersioned, reqField}

/** Target-labelled profile file (`spec/compilation_model.md` Rule CM8.6, `spec/reports.md` Rule RP5.3):
  * holds demand-side usage counters (production, bench, test) and supply-side per-call measurements.
  * Profiles for a different target are ignored (`Rule RP5.3`).
  */
object Profile:

  val FormatTag: String = "fixed-profile"
  val FormatVersion: Int = 1

  final case class Data(
      target: String,
      demand: List[DemandRecord],
      supply: List[SupplyRecord]
  ):
    /** Filter to records matching `buildTarget`. If the profile's own target differs, returns empty. */
    def forTarget(buildTarget: String): Option[Data] =
      Option.when(target == buildTarget)(
        Data(target, demand, supply.filter(_.target == buildTarget))
      )

  val Empty: Data = Data("", Nil, Nil)

  def read(path: Path): Either[String, Data] =
    if !Files.isRegularFile(path) then Left(s"cannot read profile file '$path'")
    else
      try parse(Files.readString(path))
      catch case e: Exception => Left(s"cannot read profile file '$path': ${e.getMessage}")

  def parse(text: String): Either[String, Data] =
    for
      fields <- parseVersioned(text, "profile", FormatTag, FormatVersion)
      target <-
        reqField(fields, "target").flatMap(_.asStr).filterOrElse(_.nonEmpty, "profile 'target' must be non-empty")
      demand <- parseDemandList(fields.get("demand"))
      supply <- parseSupplyList(fields.get("supply"), target)
    yield Data(target, demand, supply)

  private def parseDemandList(raw: Option[Json]): Either[String, List[DemandRecord]] =
    decodeObjList(raw) { (m, _) =>
      for
        cpId <- reqField(m, "choicePointId").flatMap(_.asStr)
        srcStr <- reqField(m, "source").flatMap(_.asStr)
        src <- UsageSource.parse(srcStr)
        usageVal <- reqField(m, "usage")
        usage <- decodeMap(Some(usageVal)) { (member, jv) =>
          jv.asDouble.filterOrElse(_ >= 0.0, s"negative usage weight for member '$member'")
        }
      yield DemandRecord(cpId, src, usage)
    }

  def parseSupplyList(raw: Option[Json], defaultTarget: String): Either[String, List[SupplyRecord]] =
    decodeObjList(raw) { (m, _) =>
      for
        satId <- reqField(m, "satisfactionId").flatMap(_.asStr)
        member <- reqField(m, "member").flatMap(_.asStr)
        sizeClass <- optStr(m, "sizeClass").map(_.getOrElse("default"))
        recTarget <- optStr(m, "target").map(_.getOrElse(defaultTarget))
        source <- optStr(m, "source").map(_.getOrElse("bench"))
        scope <- optStr(m, "scope").map(_.getOrElse("call"))
        obsId <- optStr(m, "observationId").map(_.getOrElse("obs-0"))
        metricsVal <- reqField(m, "metrics")
        metrics <- decodeMap(Some(metricsVal)) { (metric, jv) =>
          for
            mo <- jv.asObj
            v <- reqField(mo, "value").flatMap(_.asNum)
            _ <- reqField(mo, "value").flatMap(_.asDouble)
            u <- reqField(mo, "unit").flatMap(_.asStr).filterOrElse(_.nonEmpty, s"empty unit for metric '$metric'")
          yield MetricSample(v, u)
        }
      yield SupplyRecord(satId, member, sizeClass, recTarget, source, scope, obsId, metrics)
    }
