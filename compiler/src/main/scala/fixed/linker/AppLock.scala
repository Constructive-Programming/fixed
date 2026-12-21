package fixed.linker

import java.nio.charset.StandardCharsets
import java.nio.file.{AtomicMoveNotSupportedException, Files, Path, StandardCopyOption}

import fixed.linker.LinkerJson.{Json, arr, decodeObjList, obj, optNum, optStr, reqField}

/** Application representation-selection lock file (`spec/compilation_model.md` Rule CM8.5,
  * `spec/reports.md` Rule RP5.3). Distinct from `props.lock`: default filename is `fixed.lock`.
  * Records chosen satisfactions, scores, objective identities, scoring modes, fallback reasons,
  * and user pins. Records no satisfaction site (`spec/type_system.md` Rule 8.4.b).
  */
object AppLock:

  val DefaultFileName: String = "fixed.lock"
  val FormatTag: String = "fixed-application-lock"
  val FormatVersion: Int = 1

  enum ScoringMode(val label: String):
    case Measured extends ScoringMode("measured")
    case StaticFallback extends ScoringMode("static-fallback")

  object ScoringMode:
    def parse(text: String): Either[String, ScoringMode] = text match
      case "measured"        => Right(Measured)
      case "static-fallback" => Right(StaticFallback)
      case other             => Left(s"unknown scoring mode '$other'")

  final case class Entry(
      choicePointId: String,
      chosenSatisfaction: String,
      chosenType: String,
      score: BigDecimal,
      objectiveId: String,
      mode: ScoringMode,
      fallbackReason: Option[String] = None,
      pin: Option[String] = None
  )

  final case class LockFile(target: String, entries: Map[String, Entry])

  val Empty: LockFile = LockFile("", Map.empty)

  def readIfExists(path: Path): Either[String, LockFile] =
    if !Files.exists(path) then Right(Empty) else read(path)

  def read(path: Path): Either[String, LockFile] =
    if !Files.isRegularFile(path) then Left(s"cannot read application lock file '$path'")
    else
      try parse(Files.readString(path, StandardCharsets.UTF_8))
      catch case e: Exception => Left(s"cannot read application lock file '$path': ${e.getMessage}")

  def parse(text: String): Either[String, LockFile] =
    for
      root <- LinkerJson.parse(text).left.map(e => s"malformed application lock JSON: $e")
      fields <- root.asObj
      fmt <- reqField(fields, "format").flatMap(_.asStr)
      _ <- Either.cond(fmt == FormatTag, (), s"unsupported application lock format '$fmt'")
      ver <- optNum(fields, "version")
      _ <- Either.cond(
        ver.contains(BigDecimal(FormatVersion)),
        (),
        s"unsupported application lock version '${ver.getOrElse("")}'"
      )
      target <- optStr(fields, "target").map(_.getOrElse(""))
      rawChoices <- reqField(fields, "choices")
      list <- decodeObjList(Some(rawChoices)) { (ef, _) =>
        for
          cpId <- reqField(ef, "choicePointId").flatMap(_.asStr)
          sat <- reqField(ef, "chosenSatisfaction").flatMap(_.asStr)
          dt <- reqField(ef, "chosenType").flatMap(_.asStr)
          sc <- reqField(ef, "score").flatMap(_.asNum)
          _ <- reqField(ef, "score").flatMap(_.asDouble)
          objId <- reqField(ef, "objectiveId").flatMap(_.asStr)
          modeStr <- reqField(ef, "mode").flatMap(_.asStr)
          mode <- ScoringMode.parse(modeStr)
          fb <- optStr(ef, "fallbackReason")
          pin <- optStr(ef, "pin")
        yield Entry(cpId, sat, dt, sc, objId, mode, fb, pin)
      }
      entries <- list.foldLeft[Either[String, Map[String, Entry]]](Right(Map.empty)) { (acc, e) =>
        acc.flatMap { m =>
          if m.contains(e.choicePointId) then Left(s"duplicate choicePointId '${e.choicePointId}' in application lock")
          else Right(m + (e.choicePointId -> e))
        }
      }
    yield LockFile(target, entries)

  def render(lock: LockFile): String =
    val sorted = lock.entries.values.toList.sortBy(_.choicePointId).map { e =>
      val fields = List(
        "choicePointId" -> Json.Str(e.choicePointId),
        "chosenSatisfaction" -> Json.Str(e.chosenSatisfaction),
        "chosenType" -> Json.Str(e.chosenType),
        "score" -> Json.Num(e.score),
        "objectiveId" -> Json.Str(e.objectiveId),
        "mode" -> Json.Str(e.mode.label)
      ) ++ e.fallbackReason.map(r => "fallbackReason" -> Json.Str(r)) ++
        e.pin.map(p => "pin" -> Json.Str(p))
      Json.Obj(fields.toVector)
    }
    LinkerJson.renderPretty(
      obj(
        "format" -> Json.Str(FormatTag),
        "version" -> Json.Num(FormatVersion),
        "target" -> Json.Str(lock.target),
        "choices" -> arr(sorted)
      )
    ) + "\n"

  /** Atomically write `lock` to `path` via a temporary sibling file. */
  def write(path: Path, lock: LockFile): Either[String, Unit] =
    try
      val parent = Option(path.toAbsolutePath.getParent).getOrElse(Path.of("."))
      val _ = Files.createDirectories(parent)
      val tmp = Files.createTempFile(parent, ".fixed-lock-", ".tmp")
      try
        val _ = Files.writeString(tmp, render(lock), StandardCharsets.UTF_8)
        try
          val _ = Files.move(tmp, path, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING)
        catch
          case _: AtomicMoveNotSupportedException =>
            val _ = Files.move(tmp, path, StandardCopyOption.REPLACE_EXISTING)
        Right(())
      finally
        val _ = Files.deleteIfExists(tmp)
    catch case e: Exception => Left(s"cannot write application lock file '$path': ${e.getMessage}")
