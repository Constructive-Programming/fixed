package fixed

import fixed.util.SourceFile

/** The entry point of `sbt nativeImage`, which makes this object: what an empty program prepares is in the image. */
object NativeMain:
  private val prepared = Compiler.compile(CompilationUnit(SourceFile.fromString("empty.fixed", "")))

  def main(args: Array[String]): Unit =
    assert(!prepared.hasErrors)
    Main.main(args)
