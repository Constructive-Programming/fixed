package fixed.props

import fixed.compileCode
import fixed.prover.{PropStatus, PropVerdict}

/** Tests of what the prover makes of the props of a program. */
abstract class PropVerdicts extends fixed.SlowTests:
  protected def verdicts(code: String): Map[String, PropVerdict] =
    val unit = compileCode(s"$code\nfn main() -> () = ()\n")
    val errors = unit.diagnostics.filter(_.isError).map(_.message)
    assertEquals(errors.filterNot(_.startsWith("prop failed")), Nil)
    unit.props.map(v => v.name -> v).toMap

  /** The props of `code` by status: those proved, refuted and open. */
  protected def are(code: String)(proved: String*)(failed: String*)(open: String*): Unit =
    val found = verdicts(code).view.mapValues(_.status).toMap
    val expected = List(PropStatus.Proved -> proved, PropStatus.Failed -> failed, PropStatus.Open -> open)
    expected.foreach((s, ns) => ns.foreach(n => assertEquals(found.get(n), Some(s), n)))
