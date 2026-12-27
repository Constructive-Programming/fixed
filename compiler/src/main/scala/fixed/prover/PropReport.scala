package fixed.prover

import fixed.CompilationUnit
import fixed.typer.DataEquality
import fixed.util.{Diagnostic, Json, SourceFile, Span}

/** JSON property verdict report (`spec/properties.md` Rule P7.7.b).
  *
  * Single-file (`compile -o`, `ship`, or single-file check) and multi-file (`fixed <file>...`)
  * runs share one schema: top-level aggregate `counts` across files whose verdicts ran, and a
  * `files` array preserving input order. Each file distinguishes unavailable verdicts (an earlier
  * phase failed before [[Props]] ran: `available: false`, `counts: null`, `props: null`) from a
  * checked file with zero props (`available: true`, zeroed `counts`, `props: []`).
  */
object PropReport:

  /** Render the JSON property verdict report for a single compiled unit. */
  def json(unit: CompilationUnit): String = json(Seq(unit))

  /** Render the JSON property verdict report for one or more compiled units. */
  def json(units: Seq[CompilationUnit]): String =
    val entries = units.toList
    val availableVerdicts = entries.filter(verdictsAvailable).flatMap(_.props)
    val doc = Json.obj(
      "counts" -> counts(availableVerdicts),
      "files" -> Json.arr(entries.map(fileEntry))
    )
    Json.render(doc)

  /** Whether the static prover phase ran for `unit` (as opposed to stopping in an earlier phase). */
  private[prover] def verdictsAvailable(unit: CompilationUnit): Boolean =
    !unit.hasErrors || unit.props.nonEmpty || unit.quantities.isDefined

  private def counts(verdicts: Seq[PropVerdict]): Json.Value =
    Json.objList(PropStatus.values.toList.map(st => st.word -> Json.num(verdicts.count(_.status == st).toLong)))

  private def fileEntry(unit: CompilationUnit): Json.Value =
    val available = verdictsAvailable(unit)
    val orderedProps = unit.props.sortBy(v => spanKey(v.span, v.name))
    val orderedErrors = unit.diagnostics
      .filter(_.isError)
      .sortBy(d => (spanKey(d.span, d.code.toString), d.code.errorClass, d.message))
    Json.obj(
      "file" -> Json.str(unit.source.path),
      "available" -> Json.bool(available),
      "require_proved" -> Json.bool(unit.requireProved),
      "counts" -> (if available then counts(orderedProps) else Json.Null),
      "props" -> (if available then Json.arr(orderedProps.map(propEntry(unit.source, _))) else Json.Null),
      "derived" -> (if available then Json.arr(derived(unit)) else Json.Null),
      "errors" -> Json.arr(orderedErrors.map(errorEntry(unit.source, _)))
    )

  private def propEntry(source: SourceFile, v: PropVerdict): Json.Value =
    val base = List(
      "name" -> Json.str(v.name),
      "location" -> Json.location(source, v.span),
      "status" -> Json.str(v.status.word),
      "steps" -> Json.num(v.result.steps)
    )
    val deps =
      val sorted = v.premises.distinct.sorted
      if sorted.isEmpty then Nil else List("dependencies" -> Json.arr(sorted.map(Json.str)))
    val reason = v.result match
      case Result.Open(why, _) if why.nonEmpty => List("reason" -> Json.str(why))
      case _                                   => Nil
    val counterexample = v.counterexample.filter(_.nonEmpty).map(cx => "counterexample" -> Json.str(cx)).toList
    Json.objList(base ++ deps ++ reason ++ counterexample)

  /** What the derived `==` of each data type of the program states (`spec/properties.md` Rule P3.2.b), a variant at a time:
    * nothing is to be proved, so the counts leave it out.
    */
  private def derived(unit: CompilationUnit): List[Json.Value] =
    unit.typing.toList.flatMap(DataEquality.stated(_, unit.items)).map((d, variant, fields) =>
      Json.obj(
        "name" -> Json.str(s"${d.name}.=="),
        "location" -> Json.location(unit.source, d.span),
        "variant" -> Json.str(variant),
        "states" -> Json.str(s"a == b implies ${fields.map(f => s"a.$f == b.$f").mkString(" && ")}")
      )
    )

  private def errorEntry(source: SourceFile, d: Diagnostic): Json.Value =
    Json.obj(
      "code" -> Json.str(d.code.toString),
      "class" -> Json.num(d.code.errorClass.toLong),
      "location" -> Json.location(source, d.span),
      "message" -> Json.str(d.message)
    )

  private def spanKey(span: Span, tieBreak: String): (String, Int, Int, String) =
    (span.file.fold("")(_.path), span.start, span.end, tieBreak)
