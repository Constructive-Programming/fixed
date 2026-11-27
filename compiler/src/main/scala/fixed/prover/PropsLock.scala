package fixed.prover

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path}
import java.security.MessageDigest
import java.util.HexFormat

import scala.jdk.CollectionConverters.*
import scala.util.control.NonFatal

import fixed.CompilationUnit
import fixed.util.SourceFile

/** The record of statuses, `props.lock` (`spec/properties.md` Rule P7.1.b), beside the source file.
  *
  * One line per prop, sorted by name: the source file and the prop's qualified name, its status (`proved`, `assumed`,
  * `open` or `failed`), the steps used, its key, the prover's version, the budget, and the reason of an open result
  * or the counterexample of a failed one, an `assume prop`'s included (`counterexample: x = 255`);
  * a prop proved from premises (Rule P7.2) has `rests on` and their names instead, whatever its status after
  * weakening; a reason that would read as `rests on`, or that begins with `\`, is written behind `\`. Where every prop of the file in the
  * fragment has a line under its key, the prover's version and the budget, and none is `failed`, every line is taken,
  * with the premises it rests on, and is final; otherwise every prop is proved again, so a failed prop's `E102` is
  * reported on each compile, in the same rounds as without the lock. Today a package is one source file, and several may share
  * a directory, so one `props.lock` holds the lines of every file beside it, each name prefixed by its file.
  *
  * The key of a prop in the fragment is a hash of its name and of every prop of its file: each one's name, whether it
  * is written with `assume`, and its obligation (the binders with their types, the body, every
  * candidate premise and the data types' shapes, which is everything the prover sees) or the reason it is outside the
  * fragment (`Props.lockKeys`); the prover's version (which also names the version of the translation in `Prover`) and
  * the budget are compared beside it. The fragment references no declaration's body, so no other hash enters. A prop
  * outside the fragment has the key `-`: no prover call is saved for it. Lines this compile does not own, including ones it cannot read, are kept as they are.
  *
  * Two more sections follow (`spec/effects.md` Rule E3.6.e). One line per range goal of the file, by key: `goal`, the
  * source file, the key of its obligation, its status (`proved`, `refuted` or `open`), the steps used, the prover's
  * version, and for an open goal the reason. A proof or a refutation is taken from the lock where it used no more steps
  * than the budget, and an obligation outside the fragment always, so that the result is the one the prover would give;
  * any other open goal, one whose budget ran out above all, has failed: it is recorded, never taken, and proved again. And one line per file, `budget`, the source
  * file and the budget the compile used, which a later compile uses when no flag sets one (Rule P7.1.a).
  */
object PropsLock:
  /** A recorded line. */
  final case class Entry(
      name: String,
      status: PropStatus,
      result: Result,
      key: String,
      prover: String,
      budget: Long,
      used: List[String] = Nil,
      counterexample: Option[String] = None
  ):
    def line: String =
      val found = normalised(result) match
        case _ if used.nonEmpty  => used.mkString(s" $restsOn", ", ", "")
        case _: Result.Refuted   => counterexample.filter(_.nonEmpty).fold("")(c => s" counterexample: $c")
        case Result.Open(why, _) => if why.startsWith(restsOn) || why.startsWith("\\") then s" \\$why" else s" $why"
        case _                   => ""
      s"$name ${status.word} ${result.steps} $key $prover $budget$found"

  /** The reason column of a prop proved from premises, before their names. */
  private val restsOn = "rests on "

  /** `r` as a line records it, and as `Props` reports it: an open result's reason with its white space as one space. */
  def normalised(r: Result): Result = r match
    case Result.Open(why, n) => Result.Open(why.replaceAll("\\s+", " "), n)
    case other               => other

  /** The key of an obligation: its text hashed. */
  def key(ob: Obligation): String = hash(ob.toString)

  /** `text` hashed with SHA-256, cut to 128 bits. */
  def hash(text: String): String =
    HexFormat.of.formatHex(MessageDigest.getInstance("SHA-256").digest(text.getBytes(UTF_8))).take(32)

  /** The recorded results of `unit`'s props, by qualified name, for the prover's version and `budget`. */
  def recorded(unit: CompilationUnit): Map[String, Entry] =
    val prefix = s"${fileOf(unit.source)}:"
    lines(unit.source).flatMap(parse).collect {
      case e if e.name.startsWith(prefix) && e.prover == Prover.version && e.budget == unit.proverSteps =>
        e.name.stripPrefix(prefix) -> e
    }.toMap

  /** The results of `source`'s range goals the lock records and a compile may take, by key. */
  def recordedGoals(source: SourceFile): Map[String, Result] =
    val file = fileOf(source)
    lines(source).map(_.split(" ", 7).toList).flatMap {
      case "goal" :: `file` :: key :: status :: steps :: Prover.version :: reason =>
        steps.toLongOption.flatMap(goalResult(status, _, reason.mkString)).map(key -> _)
      case _ => None
    }.toMap

  /** A recorded result: a proof or a refutation, which holds within a budget no smaller than its steps, or an
    * obligation outside the fragment (no step, not out of budget). Any other open goal has failed.
    */
  private def goalResult(status: String, steps: Long, reason: String): Option[Result] = status match
    case "proved"                                           => Some(Result.Proved(steps))
    case "refuted"                                          => Some(Result.Refuted(Map.empty, steps))
    case "open" if steps == 0 && reason != Prover.exhausted => Some(Result.Open(reason, steps))
    case _                                                  => None

  /** The budget of a compile of `source` (Rule P7.1.a): the `flag`'s, else the one the lock records, else the default.
    * A package manifest, whose `prover-steps` would come second, does not exist yet.
    */
  def budget(source: SourceFile, flag: Option[Long]): Long =
    flag.orElse(recordedBudget(source)).getOrElse(Prover.defaultBudget)

  /** The budget the lock records for `source`. */
  def recordedBudget(source: SourceFile): Option[Long] =
    val file = fileOf(source)
    lines(source).map(_.split(" ").toList).collectFirst { case "budget" :: `file` :: n :: Nil => n }
      .flatMap(_.toLongOption).filter(_ >= 0)

  /** `unit`, after rewriting the lock with its statuses, its range goals and its budget, and keeping every other line.
    * Nothing is written when the prover did not run (an earlier phase failed), or when there is no lock, no prop and
    * no range goal. A lock that cannot be written is a warning on the standard error, not a failure of the compile.
    */
  def record(unit: CompilationUnit): CompilationUnit =
    path(unit.source).filter(_ => !unit.hasErrors || unit.props.nonEmpty).foreach { p =>
      val file = fileOf(unit.source)
      val props =
        unit.props.map(v =>
          Entry(
            s"$file:${v.name}",
            v.status,
            v.result,
            v.key,
            Prover.version,
            unit.proverSteps,
            v.premises,
            v.counterexample
          ).line
        )
      val goals = unit.goals.map((key, r) => goal(file, key, r))
      val kept = lines(unit.source).filterNot(l => headers.contains(l) || owned(file, l))
      val (keptGoals, rest) = kept.partition(_.startsWith("goal "))
      val (keptBudgets, keptProps) = rest.partition(_.startsWith("budget "))
      val sections = List(props ++ keptProps, goals ++ keptGoals, s"budget $file ${unit.proverSteps}" :: keptBudgets)
      if props.nonEmpty || goals.nonEmpty || Files.exists(p) then
        try
          val text = headers.zip(sections).flatMap((h, ls) => h :: ls.sorted)
          val _ = Files.writeString(p, text.mkString("", "\n", "\n"), UTF_8)
        catch case NonFatal(e) => Console.err.println(s"warning: cannot write $p: $e")
    }
    unit

  private val headers = List(
    "# props.lock: name status steps key prover budget [reason] (spec/properties.md Rule P7.1.b)",
    "# range goals: goal file key status steps prover [reason] (spec/effects.md Rule E3.6.e)",
    "# budgets: budget file steps (spec/properties.md Rule P7.1.a)"
  )

  /** Whether `line` belongs to `file`: one of its props, range goals or its budget. */
  private def owned(file: String, line: String): Boolean =
    line.startsWith(s"$file:") || line.startsWith(s"goal $file ") || line.startsWith(s"budget $file ")

  private def goal(file: String, key: String, r: Result): String =
    val (status, reason) = normalised(r) match
      case Result.Proved(_)     => ("proved", "")
      case Result.Open(why, _)  => ("open", s" $why")
      case Result.Refuted(_, _) => ("refuted", "")
    s"goal $file $key $status ${r.steps} ${Prover.version}$reason"

  private def fileOf(source: SourceFile): String = Path.of(source.path).getFileName.toString

  /** The lock beside `source`, when the source is a file. */
  private def path(source: SourceFile): Option[Path] =
    Some(Path.of(source.path).toAbsolutePath).filter(Files.isRegularFile(_)).map(_.resolveSibling("props.lock"))

  /** The lock's lines; none when it does not exist or cannot be read. */
  private def lines(source: SourceFile): List[String] =
    path(source).filter(Files.exists(_)).toList.flatMap { p =>
      try Files.readAllLines(p, UTF_8).asScala.toList
      catch case NonFatal(_) => Nil
    }

  private[prover] def parse(line: String): Option[Entry] =
    line.split(" ", 7).toList match
      case name :: status :: steps :: key :: prover :: budget :: rest if !line.startsWith("#") =>
        for
          n <- steps.toLongOption
          b <- budget.toLongOption
          reason = rest.mkString
          (r, used) <- status match
            case "failed"                        => None
            case _ if reason.startsWith(restsOn) =>
              Some((Result.Proved(n), reason.stripPrefix(restsOn).split(", ").toList))
            case "proved"           => Some((Result.Proved(n), Nil))
            case "open" | "assumed" => Some((Result.Open(reason.stripPrefix("\\"), n), Nil))
            case _                  => None
        yield Entry(name, PropStatus.of(r, assumed = status == "assumed"), r, key, prover, b, used)
      case _ => None
