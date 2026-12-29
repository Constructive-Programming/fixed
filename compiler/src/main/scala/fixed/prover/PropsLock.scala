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
  * Every record ends with `check`, the hash of its other fields in canonical form. A record whose `check` does not
  * fit is not taken, and the next write drops it; a counterexample, which only ever refuses a prop, then blocks
  * whatever `code` says, and keeps its `check`, so that no compile vouches for it. The hash has no key: it finds an
  * edit or a bad merge, not a forgery, against which `--no-prop-cache` proves everything again
  * (`CompilationUnit.noPropCache`). One hash per record rather than per file lets branches merge.
  *
  * Of a version 1 lock and of the older text format, neither of which has a `check`, only the budgets are taken. A
  * malformed record, a record with an invalid field or value, a duplicate identity or an unsupported format version
  * is never used for reuse; the next write replaces malformed content with canonical records. Records of other files
  * are kept. The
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
      PropsLock.renderRecord(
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

  /** Inputs that break the prop `name`, by binder, found by the falsifier on the code hashed `code`; `misfit`, the
    * `check` it was read with where that is not its own.
    */
  final private case class CounterexampleRecord(
      file: String,
      name: String,
      inputs: List[(String, String)],
      code: String,
      misfit: Option[String] = None
  ) extends Record

  /** A prop refuted by a `counterexample` record: the inputs as `E102` shows them, and its hint. */
  final case class Broken(inputs: String, hint: String)

  /** A lock as the compile of one file reads it: that file's valid `records` and its `own` lines, the lines of the
    * `others` as they are, the `text` it was read from, and whether a write may replace it.
    */
  final class Snapshot private[PropsLock] (
      private[PropsLock] val records: List[Record],
      private[PropsLock] val own: List[String] = Nil,
      private[PropsLock] val others: List[String] = Nil,
      private[PropsLock] val text: String = "",
      private[PropsLock] val writable: Boolean = true
  )

  private val formatName = "fixed-props-lock"
  private val formatVersion = 2L
  private val headerLine = s"""{"kind":"header","format":"$formatName","version":$formatVersion}"""

  /** `r` as a line records it, and as `Props` reports it: an open result's reason with its white space as one space. */
  def normalised(r: Result): Result = r match
    case Result.Open(why, n) => Result.Open(why.replaceAll("\\s+", " "), n)
    case other               => other

  /** The key of an obligation: its text hashed. */
  def key(ob: Obligation): String = hash(ob.toString)

  /** `text` hashed with SHA-256, cut to 128 bits. */
  def hash(text: String): String = fixed.util.ArtifactJson.sha256(text)

  /** The lock beside `source`, read for it. A compile reads it once, into [[CompilationUnit.lock]]. */
  def read(source: SourceFile): Snapshot = path(source).fold(Snapshot(Nil))(readSnapshot(_, fileOf(source), None))

  private def recordsOf(unit: CompilationUnit): List[Record] = unit.lock.getOrElse(read(unit.source)).records

  /** The records of `unit`'s file whose results a compile may take: none under `--no-prop-cache`. */
  private def reusable(unit: CompilationUnit): List[Record] = if unit.noPropCache then Nil else recordsOf(unit)

  /** The recorded results of `unit`'s props, by qualified name, for the prover's version and `budget`. */
  def recorded(unit: CompilationUnit): Map[String, Entry] =
    reusable(unit).collect {
      case r: PropRecord
          if r.prover == Prover.version && r.budget == unit.proverSteps &&
            r.status != "failed" =>
        r.name -> entry(r)
    }.toMap

  /** The hash of what `unit` says: the tokens of each of its source files, so that a comment or the spacing inside a
    * line does not change it. A dependency's code is not in it.
    */
  def codeOf(unit: CompilationUnit): String =
    val sources = (unit.source :: unit.items.flatMap(_.span.file)).distinctBy(_.path).sortBy(_.path)
    val tokens = sources.flatMap(s => Scanner(s, Reporter(s)).tokenize())
    hash(tokens.map(t => s"${t.kind} ${t.lexeme.length} ${t.lexeme}").mkString("\n"))

  /** The counterexamples the falsifier recorded on the code `unit` still has, and those whose record was changed since,
    * by the prop's qualified name; under `--no-prop-cache` too, since they only refuse.
    */
  def refuted(unit: CompilationUnit): Map[String, Broken] =
    val found = recordsOf(unit).collect { case c: CounterexampleRecord => c }
    if found.isEmpty then Map.empty
    else
      val code = codeOf(unit)
      found.filter(c => c.misfit.nonEmpty || c.code == code).map { c =>
        val hint =
          if c.misfit.isEmpty then
            "`fixed falsify` found this input and `props.lock` records it: fix the prop or the code it calls"
          else "this `counterexample` record of `props.lock` was changed after it was written: restore it"
        c.name -> Broken(c.inputs.map((n, v) => s"$n = $v").mkString(", "), hint)
      }.toMap

  /** The results of `unit`'s range goals the lock records and a compile may take, by key. */
  def recordedGoals(unit: CompilationUnit): Map[String, Result] = results(reusable(unit))

  /** The results of the range goals that `text`, written by [[goalsText]], records. */
  def goalsIn(text: String): Map[String, Result] = results(readJson(text, text.linesIterator.toList, None).records)

  /** The goals `decided` of `file` alone, as a lock has them. */
  def goalsText(file: String, decided: List[(String, Result)]): String =
    render(sorted(decided.map(goalRecord(file, _, _))), Nil)

  private def results(records: List[Record]): Map[String, Result] =
    records.flatMap {
      case g: GoalRecord if g.prover == Prover.version =>
        goalResult(g.status, g.steps, g.reason.getOrElse("")).map(g.key -> _)
      case _ => None
    }.toMap

  /** A recorded result: a proof, a refutation or a search that ended without either ([[Prover.unchecked]]), which holds
    * within a budget no smaller than its steps, or an obligation outside the fragment (no step, not out of budget). Any
    * other open goal has failed.
    */
  private def goalResult(status: String, steps: Long, reason: String): Option[Result] = (status match
    case "proved"  => Some(Result.Proved(steps))
    case "refuted" => Some(Result.Refuted(Map.empty, steps))
    case "open"    => Some(Result.Open(reason, steps))
    case _         => None
  ).filter(settled)

  /** Whether a compile may take `r` from the lock ([[goalResult]]). */
  private[fixed] def settled(r: Result): Boolean = r match
    case Result.Open(why, steps) => why == Prover.unchecked || steps == 0 && why != Prover.exhausted
    case _                       => true

  /** The budget of a compile of `source` (`spec/properties.md` Rule P7.1.a):
    * CLI `--prover-steps=N`, else package manifest `prover-steps`, else the value recorded in `props.lock`,
    * else the default (`Prover.defaultBudget`).
    */
  def budget(source: SourceFile, flag: Option[Long], manifestBudget: Option[Long] = None): Long =
    budget(read(source), flag, manifestBudget)

  def budget(lock: Snapshot, flag: Option[Long], manifestBudget: Option[Long]): Long =
    flag.orElse(manifestBudget).orElse(recordedBudget(lock)).getOrElse(Prover.defaultBudget)

  /** The budget the lock records for the source of `unit`. */
  def recordedBudget(unit: CompilationUnit): Option[Long] = recordedBudget(unit.lock.getOrElse(read(unit.source)))

  private def recordedBudget(lock: Snapshot): Option[Long] =
    lock.records.collectFirst { case b: BudgetRecord => b.budget }

  /** `unit`, after rewriting the lock with its statuses, its range goals and its budget, and keeping the lines of
    * other files. Nothing is written when the prover did not run (an earlier phase failed), when there is no lock,
    * no prop and no range goal, or when the lock says it already. A lock that cannot be written is a warning on the standard error, not a failure of the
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
      val goals = unit.goals.map(goalRecord(file, _, _))
      val budget = BudgetRecord(file, unit.proverSteps)
      try
        withLock(target) {
          val snapshot = readSnapshot(target, file, unit.lock)
          if snapshot.writable then
            val names = props.map(_.name).toSet
            val kept = snapshot.records.collect { case c: CounterexampleRecord if names(c.name) => c }
            val merged = (kept ++ props ++ goals ++ List(budget)).reverse.distinctBy(recordKey).reverse
            val lines = sorted(merged)
            if (props.nonEmpty || goals.nonEmpty || Files.exists(target)) && lines != snapshot.own then
              atomicWrite(target, render(lines, snapshot.others))
        }
      catch case NonFatal(e) => Console.err.println(s"warning: cannot write $target: $e")
    }
    unit

  private def goalRecord(file: String, key: String, raw: Result): GoalRecord =
    val result = normalised(raw)
    val (status, reason) = result match
      case _: Result.Proved    => ("proved", None)
      case _: Result.Refuted   => ("refuted", None)
      case Result.Open(why, _) => ("open", Some(why))
    GoalRecord(file, key, status, result.steps, Prover.version, reason)

  /** The record's identity: kind, file and name, key or budget; a counterexample's code too, so that those two
    * branches found for one prop both stay.
    */
  private def recordKey(r: Record): (String, String, String) = r match
    case p: PropRecord           => ("prop", p.file, p.name)
    case g: GoalRecord           => ("goal", g.file, g.key)
    case b: BudgetRecord         => ("budget", b.file, "")
    case c: CounterexampleRecord => ("counterexample", c.file, s"${c.name} ${c.code}")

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

  /** The canonical lines of `records`, in a deterministic order. */
  private def sorted(records: List[Record]): List[String] =
    val props = records.collect { case p: PropRecord => p }.sortBy(p => (p.file, p.name))
    val goals = records
      .collect { case g: GoalRecord => g }
      .sortBy(g => (g.file, g.key, g.status, g.steps, g.reason.getOrElse("")))
    val budgets = records.collect { case b: BudgetRecord => b }.sortBy(_.file)
    val broken = records.collect { case c: CounterexampleRecord => c }.sortBy(c => (c.file, c.name, c.code))
    (props ++ goals ++ budgets ++ broken).map(renderRecord)

  /** The text of a lock with the canonical `lines` of one file among the lines of the `others`, each made canonical
    * where it has another form.
    */
  private def render(lines: List[String], others: List[String]): String =
    val all = lines ++ others.flatMap(l => if place(l).isEmpty then parseJsonRecord(l).map(renderRecord) else Some(l))
    (headerLine :: all.sortBy(place)).mkString("", "\n", "\n")

  private val placed = """\{"kind":"(\w++)","file":("(?:[^"\\]|\\.)*+"),.*""".r
  private val kinds = List("prop", "goal", "budget", "counterexample")

  /** Where a canonical line stands in a lock: by the kind of its record, then by its file. */
  private def place(line: String): Option[(Int, String)] = line match
    case placed(kind, quoted) if kinds.contains(kind) =>
      PropsLockJson.parse(quoted).collect { case Value.Str(file) => kinds.indexOf(kind) -> file }
    case _ => None

  /** `r`'s line: its fields, then its `check`. */
  private def renderRecord(r: Record): String =
    val check = r match
      case CounterexampleRecord(misfit = Some(read)) => read
      case _                                         => checkOf(r)
    PropsLockJson.render(Value.Obj(fieldsOf(r) :+ ("check" -> Value.Str(check))))

  /** The hash of `r`'s fields in canonical form. */
  private def checkOf(r: Record): String = hash(PropsLockJson.render(Value.Obj(fieldsOf(r))))

  private def fieldsOf(r: Record): List[(String, Value)] = r match
    case p: PropRecord   => propFields(p)
    case g: GoalRecord   => goalFields(g)
    case b: BudgetRecord =>
      List("kind" -> Value.Str("budget"), "file" -> Value.Str(b.file), "budget" -> Value.Num(b.budget))
    case c: CounterexampleRecord =>
      List(
        "kind" -> Value.Str("counterexample"),
        "file" -> Value.Str(c.file),
        "name" -> Value.Str(c.name),
        "inputs" -> Value.Obj(c.inputs.map((n, v) => n -> Value.Str(v))),
        "code" -> Value.Str(c.code)
      )

  private def propFields(p: PropRecord): List[(String, Value)] =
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
    base ++ extra

  private def goalFields(g: GoalRecord): List[(String, Value)] =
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
    base ++ extra

  /** The lock at `p` for the source `file`; `had` where it still has that text. */
  private def readSnapshot(p: Path, file: String, had: Option[Snapshot]): Snapshot =
    try
      if !Files.isRegularFile(p) then Snapshot(Nil)
      else
        val text = Files.readString(p, UTF_8)
        had.filter(_.text == text).getOrElse {
          val lines = text.linesIterator.filterNot(_.trim.isEmpty).toList
          lines match
            case Nil                                      => Snapshot(Nil, text = text)
            case first :: _ if first.trim.startsWith("{") => readJson(text, lines, Some(file))
            case _                                        => split(lines.flatMap(parseLegacyBudget), file, text)
        }
    catch case NonFatal(_) => Snapshot(Nil)

  /** Parse a JSON Lines lock: of version 1 the budgets only; a newer version is left intact and never reused. For one
    * `file`, a line that cannot be a record of it is kept as it is.
    */
  private def readJson(text: String, lines: List[String], file: Option[String]): Snapshot =
    PropsLockJson.parse(lines.head) match
      case Some(Value.Obj(fields)) =>
        val map = fields.toMap
        if allowed(map, Set("kind", "format", "version"), Set.empty) then
          (map.get("kind"), map.get("format"), map.get("version")) match
            case (Some(Value.Str("header")), Some(Value.Str(`formatName`)), Some(Value.Num(v))) if v >= 1 =>
              if v == formatVersion then current(text, lines.tail, file)
              else if v < formatVersion then
                val budgets = lines.tail.flatMap(fieldMap(_).flatMap(parseBudget))
                file.fold(Snapshot(dedupe(budgets), text = text))(split(budgets, _, text))
              else Snapshot(Nil, text = text, writable = false)
            case _ => Snapshot(Nil, text = text)
        else Snapshot(Nil, text = text)
      case _ => Snapshot(Nil, text = text)

  private def current(text: String, lines: List[String], file: Option[String]): Snapshot =
    file.fold(Snapshot(dedupe(lines.flatMap(parseJsonRecord)), text = text)) { own =>
      val name = PropsLockJson.quote(own)
      val (near, far) = lines.partition(l => l.contains(name) || l.contains('\\'))
      val (others, mine) = near.map(l => l -> parseJsonRecord(l)).partition(_._2.exists(_.file != own))
      Snapshot(dedupe(mine.flatMap(_._2)), mine.map(_._1), far ++ others.map(_._1), text)
    }

  /** The valid `records` of `file`, and the lines of the others. */
  private def split(records: List[Record], file: String, text: String): Snapshot =
    val (own, others) = records.partition(_.file == file)
    Snapshot(dedupe(own), Nil, dedupe(others).map(renderRecord), text)

  private def fieldMap(line: String): Option[Map[String, Value]] =
    PropsLockJson.parse(line.trim).collect { case Value.Obj(fs) => fs.toMap }

  /** The record of a line, if its `check` fits; a counterexample in any case, with the `check` that does not. */
  private def parseJsonRecord(line: String): Option[Record] =
    fieldMap(line).flatMap { all =>
      val map = all - "check"
      val read = all.get("check").collect { case Value.Str(c) => c }
      val record = map.get("kind") match
        case Some(Value.Str("prop"))           => parseProp(map)
        case Some(Value.Str("goal"))           => parseGoal(map)
        case Some(Value.Str("budget"))         => parseBudget(map)
        case Some(Value.Str("counterexample")) => parseCounterexample(map)
        case _                                 => None
      record.flatMap {
        case r if read.contains(checkOf(r)) => Some(r)
        case c: CounterexampleRecord        => Some(c.copy(misfit = Some(read.getOrElse(""))))
        case _                              => None
      }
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

  private def nonNegativeLong(text: String): Option[Long] =
    text.toLongOption.filter(_ >= 0)

  /** The budget a line of the older text format records. */
  private def parseLegacyBudget(line: String): Option[BudgetRecord] =
    line.split(" ").toList match
      case "budget" :: file :: stepsText :: Nil if file.nonEmpty =>
        nonNegativeLong(stepsText).map(BudgetRecord(file, _))
      case _ => None

  /** Drop every record whose identity is duplicated: a malformed or ambiguous lock reuses neither copy. A
    * counterexample stays, since dropping it would let its prop pass.
    */
  private def dedupe(records: List[Record]): List[Record] =
    val counts = records.groupMapReduce(recordKey)(_ => 1)(_ + _)
    records.filter {
      case _: CounterexampleRecord => true
      case r                       => counts(recordKey(r)) == 1
    }

  /** One prop's record from its line. */
  private[prover] def parse(line: String): Option[Entry] =
    parseJsonRecord(line).collect { case p: PropRecord => entry(p) }
