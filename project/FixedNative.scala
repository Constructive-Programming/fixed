package fixed.build

import java.io.File
import java.net.URLClassLoader
import java.util.jar.JarFile

import scala.collection.JavaConverters._
import scala.util.Try

/** What `native-image` must be told of a class path. */
object FixedNative {

  /** The classes in `jars` that keep the offset of a field in a static field, as older versions of Scala do for a `lazy val`.
    * The offset differs between the JVM and the image, so `native-image` must not take the one found while it runs.
    */
  def withOffsets(jars: Seq[File]): Seq[String] = {
    val loader = new URLClassLoader(jars.map(_.toURI.toURL).toArray, ClassLoader.getSystemClassLoader.getParent)
    // A class whose own dependencies are not on the class path is of no use in the image either.
    def keepsOffset(name: String): Boolean =
      Try(Class.forName(name, false, loader).getDeclaredFields.exists(_.getName.startsWith("OFFSET$"))).getOrElse(false)
    try jars.flatMap(classes).filter(keepsOffset)
    finally loader.close()
  }

  private def classes(jar: File): List[String] = {
    val file = new JarFile(jar)
    try
      file.entries.asScala.map(_.getName).filter(n => n.endsWith(".class") && !n.startsWith("META-INF"))
        .map(_.stripSuffix(".class").replace('/', '.')).toList
    finally file.close()
  }
}
