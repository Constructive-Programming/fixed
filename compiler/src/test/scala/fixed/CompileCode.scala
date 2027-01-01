package fixed

import fixed.driver.{CompilationUnit, Compiler}
import fixed.source.SourceFile

/** `code` through every phase: the suites' one way to compile a snippet. */
def compileCode(
    code: String,
    proverSteps: Long = prover.Prover.defaultBudget,
    requireProved: Boolean = false
): CompilationUnit =
  Compiler.compile(
    CompilationUnit(SourceFile.fromString("<unit>", code), proverSteps = proverSteps, requireProved = requireProved)
  )

/** The satisfaction of `Numeric` by the program's type `name`: `of` gives the row and the body of a member; another's
  * body is `self`.
  */
def numericOf(name: String)(of: PartialFunction[String, String]): String =
  val ops = List("add", "sub", "mul", "div", "rem", "negate")
  val kept = ops.map(m => s"wrapping${m.capitalize}") ++ ops.filter(_ != "rem").map(m => s"saturating${m.capitalize}")
  val members = (ops ++ kept).map(m => m -> s"fn $m${if m.toLowerCase.endsWith("negate") then "" else "(other: Self)"}")
  (("fromI64" -> "Self.fn fromI64(n: i64)") :: members)
    .map((m, sig) => s"    $sig -> Self ${of.applyOrElse(m, _ => "= self")}\n")
    .mkString(s"$name satisfies Numeric:\n", "", "")

/** That of the type `name` by the numbers in its one field `field`; `from`: the field's value for the `i64` `n`. */
def numericOver(name: String, field: String, from: String): String =
  def by(row: String, m: String) =
    val args = if m.toLowerCase.endsWith("negate") then "" else s"other.$field"
    s"$row= $name.$name(self.$field.$m($args))"
  numericOf(name) {
    case "fromI64"                                             => s"with Overflow = $name.$name($from)"
    case m @ ("add" | "sub" | "mul" | "negate")                => by("with Overflow ", m)
    case m @ ("div" | "rem")                                   => by("with Arithmetic ", m)
    case m @ ("wrappingDiv" | "wrappingRem" | "saturatingDiv") => by("with DivideByZero ", m)
    case m                                                     => by("", m)
  }
