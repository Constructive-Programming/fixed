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
