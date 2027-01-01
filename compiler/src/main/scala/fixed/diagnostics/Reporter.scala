package fixed.diagnostics

import fixed.source.{SourceFile, Span}

/** Severity of a diagnostic. */
enum Severity:
  case Error, Warning

object Diagnostic:
  /** The exit code of a run that reported `diagnostics` (`spec/reports.md` Rule RP5.5): the smallest class among its
    * errors, or 0 when it has none.
    */
  def exitCode(diagnostics: Seq[Diagnostic]): Int =
    diagnostics.filter(_.isError).map(_.code.errorClass).minOption.getOrElse(0)

/** Diagnostic codes. The case name is the rendered code. `E*`: lexical (scanner) and a few later
  * checks (`E064`, a choice point whose candidates give different results and that the program does not choose
  * between; `E066`, a satisfaction of a pair that already has one; `E067`, a name several members answer to
  * that the arguments do not decide; `E068`, two bodies for one restated member not shown equivalent; `E069`, a merge item or an equivalence that
  * cannot hold; `E108`, a type passed to a merging bound without a proof of the equivalence; `E072`; `E083`, a declared linear effect's
  * contract not met; `E080`, an undeclared effect; `E085`,
  * a closure that keeps a borrowed resource or payload past its owner; `E100`,
  * an effect performed in a prop body or a prop outside a prop's home; `E103`, an integer operation of a prop body not
  * proved free of `Overflow` or `DivideByZero`; `E102`, a prop the static prover refutes; `E106`, an
  * assumed or open prop under `--require-proved`; `E107`, an integer refinement not proved where it is established;
  * `E111`, a data invariant not proved where a value is built; `E112`, a law of a declared order neither proved nor
  * refuted nor assumed; `E110`; `E113`, a lane of a `par` that cannot run in one; `E114`, a constant that
  * has to be computed and cannot be); `P*`:
  * syntactic (parser); `T*`: typer; `B*`: backend; `W*`: the warnings, and only they (`spec/reports.md` Rule RP5.5)
  * (`docs/plans/phase-4.0-backend-slice.md` §5).
  */
enum DiagCode:
  case E001, E002, E003, E004, E005, E006, E007, E008, E009, E060, E063, E064, E066, E067, E068, E069, E072, E080, E083,
    E085,
    E090, E095,
    E097,
    E098, E099,
    E100,
    E102, E103,
    E091, E093, E096,
    E106, E107, E108, E109, E110, E111, E112, E113, E114, E115
  case L001
  case P001, P002, P003, P004, P005, P006, P007, P008, P010, P011, P012, P013, P014, P016, P017, P018, P019, P020, P099
  case T001, T002, T003, T004, T005, T006, T007, T008, T009, T010, T011, T014, T016, T019,
    T022, T023, T024, T025, T027, T028, T029, T031, T032, T033, T034, T035, T036
  case B002, B003, B004, B005
  case W021, W060, W061, W062, W063, W069, W070, W081, W092, W108, W111, W112, W113, W114, W115, W116, W117, W118, W119

  /** The error class of `spec/reports.md` Rule RP5.5, which is the exit code of a run whose errors
    * have no smaller class. `0` for a `W` code.
    */
  def errorClass: Int = this match
    case E001 | E002 | E003 | E004 | E005 | E006 | E007 | E008 | E009 => 3
    case P001 | P002 | P003 | P004 | P005 | P006 | P007 | P008 | P010 | P011 | P012 | P013 | P014 | P016 |
        P017 | P018 | P019 | P020 | P099 => 4
    case T001 | T003 | T004 | E063 | E067 => 5
    case T002 | T006 | T007 | T008 | T010 | T014 | T022 | T023 | T024 | T025 | T027 | T028 | T029 | T031 |
        T032 | T033 | T034 | T035 | T036 | E066 | E068 | E069 => 6
    case T011                                           => 7
    case T009 | E080 | T016 | E093 | E096 | T019 | E115 => 8
    case E091 | E090 | E095 | E097 | E098 | E099        => 9
    case E100 | E103                                    => 10
    case E102 | E107 | E108 | E109 | E111 | E112        => 11
    case E072 | E083                                    => 12
    case E085 | E110 | E113                             => 14
    case E114                                           => 8
    case E060 | E064                                    => 16
    case L001                                           => 17
    case B004                                           => 18
    case E106                                           => 20
    case T005 | B002 | B003 | B005                      => 99
    case W021 | W060 | W061 | W062 | W063 | W069 | W070 | W081 | W092 | W108 | W111 | W112 | W113 |
        W114 | W115 | W116 | W117 | W118 | W119 => 0

/** A source-text replacement attached to a diagnostic for editors and automated tools. */
final case class TextEdit(span: Span, replacement: String)

/** A diagnostic: code, source span, explanation, optional suggestion and optional machine-readable edits. */
final case class Diagnostic(
    severity: Severity,
    code: DiagCode,
    span: Span,
    message: String,
    suggestion: Option[String] = None,
    edits: List[TextEdit] = Nil
):
  require(code.errorClass != 0 || severity == Severity.Warning, s"$code is a warning code")
  def isError: Boolean = severity == Severity.Error

/** Accumulates the diagnostics of one compilation; single-threaded. */
final class Reporter(val source: SourceFile):
  private val buf = scala.collection.mutable.ArrayBuffer.empty[Diagnostic]

  def error(code: DiagCode, span: Span, message: String, suggestion: Option[String] = None): Unit =
    buf += Diagnostic(Severity.Error, code, span, message, suggestion)

  /** Append a pre-built diagnostic, e.g. one folded in from a phase's functional result. */
  def add(d: Diagnostic): Unit =
    buf += d

  def diagnostics: Seq[Diagnostic] = buf.toSeq

  def errorCount: Int = buf.count(_.isError)

  /** Format a diagnostic as a single multi-line block suitable for terminals, at its span's file
    * (`Span.file`, a library file) or else this unit's; a span past the end of that file, which
    * only a fault makes, without a position. Each line of a hint of several lines stands under the first.
    */
  def format(d: Diagnostic): String =
    val file = d.span.file.getOrElse(source)
    val at =
      if d.span.start > file.length then ""
      else
        val (line, col) = file.lineColumn(d.span.start)
        s":$line:$col"
    val sevTag = d.severity match
      case Severity.Error   => "error"
      case Severity.Warning => "warning"
    val head = s"${file.path}$at: $sevTag[${d.code}]: ${d.message}"
    d.suggestion match
      case Some(s) => s"$head\n  hint: ${s.replace("\n", "\n        ")}"
      case None    => head

  /** All diagnostics, formatted, joined by newlines. */
  def formatAll: String = diagnostics.map(format).mkString("\n")
