package fixed.prover

import java.nio.channels.FileChannel
import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{
  AtomicMoveNotSupportedException,
  Files,
  Path,
  StandardCopyOption,
  StandardOpenOption
}
import java.util.concurrent.ConcurrentHashMap
import java.util.concurrent.locks.ReentrantLock

import scala.jdk.CollectionConverters.*
import scala.util.control.NonFatal

import fixed.CompilationUnit
import fixed.parsing.Scanner
import fixed.util.{Reporter, SourceFile}

import PropsLockJson.Value

/** The record of statuses, `props.lock` (`spec/properties.md` Rule P7.1.b), beside the source file.
  *
  * The format is versioned UTF-8 JSON Lines: a header record, then one `prop` record per prop sorted by file and
  * qualified name, one `goal` record per range goal of the file sorted by file and key, and one `budget` record per
  * file sorted by file. `file` and `name` are separate JSON strings, so spaces, colons, quotes, backslashes and
  * control characters in a filename and delimiters in a qualified name or property survive unchanged and no file can
  * claim another's prefix. A proof from premises carries `dependencies`, an array of names; an open or assumed result
  * carries `reason`; the two are separate fields, so neither needs an escape convention. A prop record holds its
  * status (`proved`, `assumed`, `open` or `failed`), steps used, key, prover's version and budget; a goal record holds
  * its status (`proved`, `refuted` or `open`), steps, prover's version and, when open, its reason; a budget record
  * holds the budget of its last compile.
  *
  * The key of a prop in the fragment is a hash of its name and of every prop of its file: each one's name, whether it
  * is written with `assume`, and its obligation (the binders with their types, the body, every candidate premise and
  * the data types' shapes, which is everything the prover sees) or the reason it is outside the fragment
  * (`Props.lockKeys`); the prover's version (which also names the version of the translation in `Prover`) and the
  * budget are compared beside it. The fragment references no declaration's body, so no other hash enters. A prop
  * outside the fragment has the key `-`: no prover call is saved for it.
  *
  * Where every prop of the file in the fragment has a line under its key, the prover's version and the budget, and
  * none is `failed`, every line is taken, with the premises it rests on, and is final; otherwise every prop is proved
  * again, so a failed prop's `E102` is reported on each compile, in the same rounds as without the lock. Today a
  * package is one source file, and several may share a directory, so one `props.lock` holds the records of every file
  * beside it, each under its own exact `file`.
  *
  * A `counterexample` record keeps the inputs with which `fixed falsify` broke a prop, at most one per prop, sorted by
  * file and name: `inputs`, an object from each binder to its value as Fixed source, and `code`, the hash of the
  * file's tokens ([[codeOf]]) they were found on. The prover cannot find such an input again, so while `code` matches,
  * the prop is refuted by the record itself; afterwards the record blocks nothing, and stays for the falsifier to try
  * first. A compile never adds one, and drops one only with its prop.
  *
  * A valid older text-format lock is read and migrated on the next write: its `name` field (`file:qualified`, split at
  * its last colon), `rests on` dependencies, escaped reasons, `goal` lines and `budget` lines. A malformed record, a
  * record with an invalid field or value, a duplicate identity or an unsupported format version is never used for
  * reuse; the next write replaces malformed content with canonical records. Records of other files are kept. The
  * whole read-modify-write is serialized by the sibling `props.lock.lock` (an OS file lock under an in-JVM mutex),
  * and the file is replaced atomically through a temporary sibling that is deleted on failure.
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
      file: String = ""
  ):
    def line: String =
      val (recordFile, recordName) =
        if file.nonEmpty || !name.contains(':') then file -> name
        else
          val cut = name.lastIndexOf(':')
          name.substring(0, cut) -> name.substring(cut + 1)
      PropsLock.renderProp(
        PropRecord(recordFile, recordName, status.word, normalised(result), key, prover, budget, used)
      )

  sealed private trait Record:
    def file: String

  final private case class PropRecord(
      file: String,
      name: String,
      status: String,
      result: Result,
      key: String,
      prover: String,
      budget: Long,
      used: List[String]
  ) extends Record

  final private case class GoalRecord(
      file: String,
      key: String,
      status: String,
      steps: Long,
      prover: String,
      reason: Option[String]
  ) extends Record

  final private case class BudgetRecord(file: String, budget: Long) extends Record

  /** Inputs that break the prop `name`, by binder, found by the falsifier on the code hashed `code`. */
  final private case class CounterexampleRecord(
      file: String,
      name: String,
      inputs: List[(String, String)],
      code: String
  ) extends Record

  final private case class Snapshot(records: List[Record], writable: Boolean)

  private val formatName = "fixed-props-lock"
  private val formatVersion = 1L
  private val headerLine = s"""{"kind":"header","format":"$formatName","version":$formatVersion}"""

  /** The reason column of a prop proved from premises in the older text format, and in `Entry.line`. */
  private val restsOn = "rests on "

  /** `r` as a line records it, and as `Props` reports it: an open result's reason with its white space as one space. */
  def normalised(r: Result): Result = r match
    case Result.Open(why, n) => Result.Open(why.replaceAll("\\s+", " "), n)
    case other               => other

  /** The key of an obligation: its text hashed. */
  def key(ob: Obligation): String = hash(ob.toString)

  /** `text` hashed with SHA-256, cut to 128 bits. */
  def hash(text: String): String = fixed.util.ArtifactJson.sha256(text)

  /** The recorded results of `unit`'s props, by qualified name, for the prover's version and `budget`. */
  def recorded(unit: CompilationUnit): Map[String, Entry] =
    val file = fileOf(unit.source)
    path(unit.source).fold(Map.empty) { p =>
      readSnapshot(p).records.collect {
        case r: PropRecord
            if r.file == file && r.prover == Prover.version && r.budget == unit.proverSteps &&
              r.status != "failed" =>
          r.name -> entry(r)
      }.toMap
    }

  /** The hash of what `unit` says: the tokens of each of its source files, so that a comment or the spacing inside a
    * line does not change it. A dependency's code is not in it.
    */
  def codeOf(unit: CompilationUnit): String =
    val sources = (unit.source :: unit.items.flatMap(_.span.file)).distinctBy(_.path).sortBy(_.path)
    val tokens = sources.flatMap(s => Scanner(s, Reporter(s)).tokenize())
    hash(tokens.map(t => s"${t.kind} ${t.lexeme.length} ${t.lexeme}").mkString("\n"))

  /** The counterexamples the falsifier recorded on the code `unit` still has, by the prop's qualified name, each as
    * `E102` shows it.
    */
  def refuted(unit: CompilationUnit): Map[String, String] =
    val file = fileOf(unit.source)
    val found = path(unit.source).toList.flatMap(readSnapshot(_).records).collect {
      case c: CounterexampleRecord if c.file == file => c
    }
    if found.isEmpty then Map.empty
    else
      val code = codeOf(unit)
      found.filter(_.code == code).map(c => c.name -> c.inputs.map((n, v) => s"$n = $v").mkString(", ")).toMap

  /** The results of `source`'s range goals the lock records and a compile may take, by key. */
  def recordedGoals(source: SourceFile): Map[String, Result] =
    val file = fileOf(source)
    path(source).fold(Map.empty) { p =>
      readSnapshot(p).records.flatMap {
        case g: GoalRecord if g.file == file && g.prover == Prover.version =>
          goalResult(g.status, g.steps, g.reason.getOrElse("")).map(g.key -> _)
        case _ => None
      }.toMap
    }

  /** A recorded result: a proof or a refutation, which holds within a budget no smaller than its steps, or an
    * obligation outside the fragment (no step, not out of budget). Any other open goal has failed.
    */
  private def goalResult(status: String, steps: Long, reason: String): Option[Result] = status match
    case "proved"                                           => Some(Result.Proved(steps))
    case "refuted"                                          => Some(Result.Refuted(Map.empty, steps))
    case "open" if steps == 0 && reason != Prover.exhausted => Some(Result.Open(reason, steps))
    case _                                                  => None

  /** The budget of a compile of `source` (`spec/properties.md` Rule P7.1.a):
    * CLI `--prover-steps=N`, else package manifest `prover-steps`, else the value recorded in `props.lock`,
    * else the default (`Prover.defaultBudget`).
    *
    * TODO (implementation plan item 50): lock-wide content hashing and optional cryptographic signing
    * of `props.lock` remain deferred; v1 JSONL stays unsigned by default.
    */
  def budget(source: SourceFile, flag: Option[Long], manifestBudget: Option[Long] = None): Long =
    flag.orElse(manifestBudget).orElse(recordedBudget(source)).getOrElse(Prover.defaultBudget)

  /** The budget the lock records for `source`. */
  def recordedBudget(source: SourceFile): Option[Long] =
    val file = fileOf(source)
    path(source).flatMap(p =>
      readSnapshot(p).records.collectFirst { case b: BudgetRecord if b.file == file => b.budget }
    )

  /** `unit`, after rewriting the lock with its statuses, its range goals and its budget, and keeping every other
    * valid record. Nothing is written when the prover did not run (an earlier phase failed), or when there is no lock,
    * no prop and no range goal. A lock that cannot be written is a warning on the standard error, not a failure of the
    * compile.
    */
  def record(unit: CompilationUnit): CompilationUnit =
    path(unit.source).filter(_ => !unit.hasErrors || unit.props.nonEmpty).foreach { target =>
      val file = fileOf(unit.source)
      val props = unit.props.map { v =>
        val status = v.status.word
        val result = normalised(v.result)
        PropRecord(
          file,
          v.name,
          status,
          result,
          v.key,
          Prover.version,
          unit.proverSteps,
          if status == "failed" then Nil else v.premises
        )
      }
      val goals = unit.goals.map { (key, raw) =>
        val result = normalised(raw)
        val (status, reason) = result match
          case _: Result.Proved    => ("proved", None)
          case _: Result.Refuted   => ("refuted", None)
          case Result.Open(why, _) => ("open", Some(why))
        GoalRecord(file, key, status, result.steps, Prover.version, reason)
      }
      val budget = BudgetRecord(file, unit.proverSteps)
      try
        withLock(target) {
          val snapshot = readSnapshot(target)
          if snapshot.writable then
            val names = props.map(_.name).toSet
            val kept = snapshot.records.filter {
              case c: CounterexampleRecord if c.file == file => names(c.name)
              case r                                         => r.file != file
            }
            val merged = (kept ++ props ++ goals ++ List(budget)).reverse.distinctBy(recordKey).reverse
            if props.nonEmpty || goals.nonEmpty || Files.exists(target) then
              atomicWrite(target, render(merged))
        }
      catch case NonFatal(e) => Console.err.println(s"warning: cannot write $target: $e")
    }
    unit

  /** The record's identity: kind, file and name, key or budget. */
  private def recordKey(r: Record): (String, String, String) = r match
    case p: PropRecord           => ("prop", p.file, p.name)
    case g: GoalRecord           => ("goal", g.file, g.key)
    case b: BudgetRecord         => ("budget", b.file, "")
    case c: CounterexampleRecord => ("counterexample", c.file, c.name)

  /** The lock beside `source`, when the source is a file. */
  private def path(source: SourceFile): Option[Path] =
    Some(
      Path.of(source.path).toAbsolutePath.normalize
    ).filter(Files.isRegularFile(_)).map(_.resolveSibling("props.lock"))

  private def fileOf(source: SourceFile): String = Path.of(source.path).getFileName.toString

  /** The sibling lock file; its path is stable across replacements of `props.lock`. */
  private def lockPath(target: Path): Path =
    target.toAbsolutePath.normalize.resolveSibling("props.lock.lock")

  private val jvmLocks = ConcurrentHashMap[Path, ReentrantLock]()

  /** Run `body` with both the JVM's lock for the sibling lock path and its OS file lock held. */
  private def withLock[A](target: Path)(body: => A): A =
    val lp = lockPath(target)
    val mutex = jvmLocks.computeIfAbsent(lp, _ => ReentrantLock())
    mutex.lock()
    try
      val channel = FileChannel.open(lp, StandardOpenOption.CREATE, StandardOpenOption.WRITE)
      try
        val fileLock = channel.lock()
        try body
        finally fileLock.release()
      finally channel.close()
    finally mutex.unlock()

  /** Write `text` to a temporary sibling and atomically rename it over `target`; the temporary is always removed. */
  private def atomicWrite(target: Path, text: String): Unit =
    val temp = Files.createTempFile(target.toAbsolutePath.normalize.getParent, "props.lock.", ".tmp")
    try
      val _ = Files.writeString(temp, text, UTF_8)
      copyPermissions(target, temp)
      try
        val _ = Files.move(temp, target, StandardCopyOption.ATOMIC_MOVE, StandardCopyOption.REPLACE_EXISTING)
      catch
        case _: AtomicMoveNotSupportedException =>
          val _ = Files.move(temp, target, StandardCopyOption.REPLACE_EXISTING)
    finally
      try
        val _ = Files.deleteIfExists(temp)
      catch case NonFatal(_) => ()

  private def copyPermissions(from: Path, to: Path): Unit =
    if Files.exists(from) then
      try
        val permissions = Files.getPosixFilePermissions(from)
        val _ = Files.setPosixFilePermissions(to, permissions)
      catch case NonFatal(_) => ()

  private def entry(r: PropRecord): Entry =
    Entry(r.name, statusOf(r.status), r.result, r.key, r.prover, r.budget, r.used, r.file)

  private def statusOf(word: String): PropStatus = word match
    case "proved"  => PropStatus.Proved
    case "assumed" => PropStatus.Assumed
    case "open"    => PropStatus.Open
    case _         => PropStatus.Failed

  /** The canonical JSON Lines text for `records`, sorted deterministically. */
  private def render(records: List[Record]): String =
    val props = records.collect { case p: PropRecord => p }.sortBy(p => (p.file, p.name))
    val goals = records
      .collect { case g: GoalRecord => g }
      .sortBy(g => (g.file, g.key, g.status, g.steps, g.reason.getOrElse("")))
    val budgets = records.collect { case b: BudgetRecord => b }.sortBy(_.file)
    val broken = records.collect { case c: CounterexampleRecord => c }.sortBy(c => (c.file, c.name))
    val lines = headerLine ::
      (props.map(renderProp) ++ goals.map(renderGoal) ++ budgets.map(renderBudget) ++
        broken.map(renderCounterexample))
    lines.mkString("", "\n", "\n")

  private def renderProp(p: PropRecord): String =
    val base = List(
      "kind" -> Value.Str("prop"),
      "file" -> Value.Str(p.file),
      "name" -> Value.Str(p.name),
      "status" -> Value.Str(p.status),
      "steps" -> Value.Num(p.result.steps),
      "key" -> Value.Str(p.key),
      "prover" -> Value.Str(p.prover),
      "budget" -> Value.Num(p.budget)
    )
    val extra =
      if p.used.nonEmpty then List("dependencies" -> Value.Arr(p.used.map(Value.Str(_))))
      else if p.status != "failed" then
        p.result match
          case Result.Open(why, _) => List("reason" -> Value.Str(why))
          case _                   => Nil
      else Nil
    PropsLockJson.render(Value.Obj(base ++ extra))

  private def renderGoal(g: GoalRecord): String =
    val base = List(
      "kind" -> Value.Str("goal"),
      "file" -> Value.Str(g.file),
      "key" -> Value.Str(g.key),
      "status" -> Value.Str(g.status),
      "steps" -> Value.Num(g.steps),
      "prover" -> Value.Str(g.prover)
    )
    val extra =
      if g.status == "open" then List("reason" -> Value.Str(g.reason.getOrElse(""))) else Nil
    PropsLockJson.render(Value.Obj(base ++ extra))

  private def renderBudget(b: BudgetRecord): String =
    PropsLockJson.render(
      Value.Obj(List("kind" -> Value.Str("budget"), "file" -> Value.Str(b.file), "budget" -> Value.Num(b.budget)))
    )

  private def renderCounterexample(c: CounterexampleRecord): String =
    PropsLockJson.render(Value.Obj(List(
      "kind" -> Value.Str("counterexample"),
      "file" -> Value.Str(c.file),
      "name" -> Value.Str(c.name),
      "inputs" -> Value.Obj(c.inputs.map((n, v) => n -> Value.Str(v))),
      "code" -> Value.Str(c.code)
    )))

  /** The lock's snapshot: valid records, and whether a write may replace it. */
  private def readSnapshot(p: Path): Snapshot =
    try
      if !Files.isRegularFile(p) then Snapshot(Nil, writable = true)
      else
        val lines = Files.readAllLines(p, UTF_8).asScala.toList
        val nonEmpty = lines.filterNot(_.trim.isEmpty)
        nonEmpty match
          case Nil                                      => Snapshot(Nil, writable = true)
          case first :: _ if first.trim.startsWith("{") => readJson(nonEmpty)
          case _                                        => Snapshot(dedupe(lines.flatMap(parseLegacy)), writable = true)
    catch case NonFatal(_) => Snapshot(Nil, writable = true)

  /** Parse a version-1 JSON Lines lock; a newer version is left intact and never reused. */
  private def readJson(lines: List[String]): Snapshot =
    PropsLockJson.parse(lines.head) match
      case Some(Value.Obj(fields)) =>
        val map = fields.toMap
        if allowed(map, Set("kind", "format", "version"), Set.empty) then
          (map.get("kind"), map.get("format"), map.get("version")) match
            case (Some(Value.Str("header")), Some(Value.Str(`formatName`)), Some(Value.Num(v))) if v >= 1 =>
              if v == formatVersion then Snapshot(dedupe(lines.tail.flatMap(parseJsonRecord)), writable = true)
              else Snapshot(Nil, writable = false)
            case _ => Snapshot(Nil, writable = true)
        else Snapshot(Nil, writable = true)
      case _ => Snapshot(Nil, writable = true)

  private def parseJsonRecord(line: String): Option[Record] =
    PropsLockJson.parse(line.trim).flatMap {
      case Value.Obj(fields) =>
        val map = fields.toMap
        map.get("kind") match
          case Some(Value.Str("prop"))           => parseProp(map)
          case Some(Value.Str("goal"))           => parseGoal(map)
          case Some(Value.Str("budget"))         => parseBudget(map)
          case Some(Value.Str("counterexample")) => parseCounterexample(map)
          case _                                 => None
      case _ => None
    }

  private def allowed(fields: Map[String, Value], required: Set[String], optional: Set[String]): Boolean =
    required.subsetOf(fields.keySet) && fields.keySet.subsetOf(required ++ optional)

  private def nonEmpty(fields: Map[String, Value], name: String): Option[String] =
    fields.get(name) match
      case Some(Value.Str(s)) if s.nonEmpty => Some(s)
      case _                                => None

  private def nonNegative(fields: Map[String, Value], name: String): Option[Long] =
    fields.get(name) match
      case Some(Value.Num(n)) if n >= 0 => Some(n)
      case _                            => None

  private def strings(v: Value): Option[List[String]] =
    v match
      case Value.Arr(items) =>
        items
          .foldLeft(Option(List.empty[String])) { (acc, item) =>
            for
              soFar <- acc
              s <- item match
                case Value.Str(x) if x.nonEmpty => Some(x)
                case _                          => None
            yield s :: soFar
          }
          .map(_.reverse)
      case _ => None

  private def enumField(fields: Map[String, Value], name: String, allowed: Set[String]): Option[String] =
    nonEmpty(fields, name).filter(allowed)

  private def parseProp(fields: Map[String, Value]): Option[PropRecord] =
    val required = Set("kind", "file", "name", "status", "steps", "key", "prover", "budget")
    val optional = Set("reason", "dependencies")
    if !allowed(fields, required, optional) then None
    else
      for
        file <- nonEmpty(fields, "file")
        name <- nonEmpty(fields, "name")
        status <- enumField(fields, "status", Set("proved", "assumed", "open", "failed"))
        steps <- nonNegative(fields, "steps")
        key <- nonEmpty(fields, "key")
        prover <- nonEmpty(fields, "prover")
        budget <- nonNegative(fields, "budget")
        dependencies <- fields.get("dependencies") match
          case None                                     => Some(Nil)
          case Some(Value.Arr(items)) if items.nonEmpty => strings(Value.Arr(items))
          case _                                        => None
        reason <- fields.get("reason") match
          case None               => Some(None)
          case Some(Value.Str(s)) => Some(Some(s))
          case _                  => None
        result <- propResult(status, steps, dependencies, reason)
      yield PropRecord(file, name, status, result, key, prover, budget, dependencies)

  private def propResult(
      status: String,
      steps: Long,
      dependencies: List[String],
      reason: Option[String]
  ): Option[Result] =
    if dependencies.nonEmpty && reason.nonEmpty then None
    else if status == "failed" && (dependencies.nonEmpty || reason.nonEmpty) then None
    else if dependencies.nonEmpty then Some(Result.Proved(steps))
    else
      status match
        case "proved"           => if reason.nonEmpty then None else Some(Result.Proved(steps))
        case "failed"           => Some(Result.Refuted(Map.empty, steps))
        case "open" | "assumed" =>
          reason.map(why => Result.Open(why, steps))

  private def parseGoal(fields: Map[String, Value]): Option[GoalRecord] =
    val required = Set("kind", "file", "key", "status", "steps", "prover")
    val optional = Set("reason")
    if !allowed(fields, required, optional) then None
    else
      for
        file <- nonEmpty(fields, "file")
        key <- nonEmpty(fields, "key")
        status <- enumField(fields, "status", Set("proved", "refuted", "open"))
        steps <- nonNegative(fields, "steps")
        prover <- nonEmpty(fields, "prover")
        reason <- fields.get("reason") match
          case None if status != "open"               => Some(None)
          case Some(Value.Str(s)) if status == "open" => Some(Some(s))
          case _                                      => None
      yield GoalRecord(file, key, status, steps, prover, reason)

  private def parseBudget(fields: Map[String, Value]): Option[BudgetRecord] =
    if !allowed(fields, Set("kind", "file", "budget"), Set.empty) then None
    else
      for
        file <- nonEmpty(fields, "file")
        budget <- nonNegative(fields, "budget")
      yield BudgetRecord(file, budget)

  private def parseCounterexample(fields: Map[String, Value]): Option[CounterexampleRecord] =
    if !allowed(fields, Set("kind", "file", "name", "inputs", "code"), Set.empty) then None
    else
      for
        file <- nonEmpty(fields, "file")
        name <- nonEmpty(fields, "name")
        inputs <- fields.get("inputs").collect { case Value.Obj(vs) => vs }
        shown = inputs.collect { case (n, Value.Str(v)) if v.nonEmpty => n -> v }
        if shown.size == inputs.size
        code <- nonEmpty(fields, "code")
      yield CounterexampleRecord(file, name, shown, code)

  /** Parse one older text-format record. Ambiguous names and malformed fields are rejected, so they are never reused
    * or attributed to the wrong file.
    */
  private def parseLegacy(line: String): Option[Record] =
    if line.isEmpty || line.startsWith("#") then None
    else if line.startsWith("goal ") then parseLegacyGoal(line)
    else if line.startsWith("budget ") then parseLegacyBudget(line)
    else parseLegacyProp(line)

  private def nonNegativeLong(text: String): Option[Long] =
    text.toLongOption.filter(_ >= 0)

  private def splitLegacyName(text: String): Option[(String, String)] =
    val cut = text.lastIndexOf(':')
    if cut > 0 && cut < text.length - 1 && !text.exists(_.isWhitespace) then
      Some((text.substring(0, cut), text.substring(cut + 1)))
    else None

  private def parseLegacyProp(line: String): Option[PropRecord] =
    val parts = line.split(" ", 7).toList
    val fields = parts match
      case full :: status :: steps :: key :: prover :: budget :: Nil =>
        Some((full, status, steps, key, prover, budget, ""))
      case full :: status :: steps :: key :: prover :: budget :: rest :: Nil =>
        Some((full, status, steps, key, prover, budget, rest))
      case _ => None
    fields.flatMap { (full, status, stepsText, key, prover, budgetText, rest) =>
      for
        (file, name) <- splitLegacyName(full)
        steps <- nonNegativeLong(stepsText)
        budget <- nonNegativeLong(budgetText)
        if key.nonEmpty && prover.nonEmpty
        result <- legacyPropResult(status, steps, rest)
      yield PropRecord(file, name, status, result._1, key, prover, budget, result._2)
    }

  private def legacyPropResult(status: String, steps: Long, rest: String): Option[(Result, List[String])] =
    if status == "failed" then
      if rest.isEmpty then Some((Result.Refuted(Map.empty, steps), Nil)) else None
    else if rest.startsWith(restsOn) then
      if status != "proved" && status != "assumed" then None
      else
        val names = rest.stripPrefix(restsOn).split(", ").toList
        if names.nonEmpty && names.forall(_.nonEmpty) then Some((Result.Proved(steps), names)) else None
    else
      status match
        case "proved"           => if rest.nonEmpty then None else Some((Result.Proved(steps), Nil))
        case "open" | "assumed" =>
          val why = if rest.startsWith("\\") then rest.drop(1) else rest
          Some((Result.Open(why, steps), Nil))
        case _ => None

  private def parseLegacyGoal(line: String): Option[GoalRecord] =
    val parts = line.split(" ", 7).toList
    val fields = parts match
      case "goal" :: file :: key :: status :: steps :: prover :: Nil =>
        Some((file, key, status, steps, prover, ""))
      case "goal" :: file :: key :: status :: steps :: prover :: reason :: Nil =>
        Some((file, key, status, steps, prover, reason))
      case _ => None
    fields.flatMap { (file, key, status, stepsText, prover, reason) =>
      for
        steps <- nonNegativeLong(stepsText)
        if file.nonEmpty && key.nonEmpty && prover.nonEmpty
        record <- status match
          case "proved" if reason.isEmpty  => Some(GoalRecord(file, key, status, steps, prover, None))
          case "refuted" if reason.isEmpty => Some(GoalRecord(file, key, status, steps, prover, None))
          case "open"                      => Some(GoalRecord(file, key, status, steps, prover, Some(reason)))
          case _                           => None
      yield record
    }

  private def parseLegacyBudget(line: String): Option[BudgetRecord] =
    line.split(" ").toList match
      case "budget" :: file :: stepsText :: Nil if file.nonEmpty =>
        nonNegativeLong(stepsText).map(BudgetRecord(file, _))
      case _ => None

  /** Drop every record whose identity is duplicated: a malformed or ambiguous lock reuses neither copy. */
  private def dedupe(records: List[Record]): List[Record] =
    val counts = records.groupMapReduce(recordKey)(_ => 1)(_ + _)
    records.filter(r => counts(recordKey(r)) == 1)

  /** One record from a JSON line or an older text line. */
  private[prover] def parse(line: String): Option[Entry] =
    val parsed =
      if line.trim.startsWith("{") then parseJsonRecord(line)
      else parseLegacyProp(line)
    parsed.collect { case p: PropRecord => entry(p) }
