package fixed

import fixed.driver.Compiler

/** The entry point of `sbt nativeImage`, which makes this object: what an empty program prepares is in the image. */
object NativeMain:
  private val prepared = Compiler.prepared

  def main(args: Array[String]): Unit =
    assert(prepared)
    Main.main(args)
