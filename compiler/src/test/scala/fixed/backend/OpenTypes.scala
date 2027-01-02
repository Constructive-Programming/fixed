package fixed.backend

import fixed.driver.CompilationUnit
import fixed.source.SourceFile
import fixed.stack.Deep
import fixed.typer.TyperPhase

/** What is known of types in a program of packages `parts` ([[Early.linked]]). */
private[fixed] object OpenTypes:
  private def linked(parts: List[Early], see: Map[String, Shape] => Unit = _ => ()): (List[Fn], Lower) =
    val unit = CompilationUnit(SourceFile("link", ""), typing = Some(TyperPhase.prelude))
    val made = Early.linked(
      parts,
      (shapes, first) =>
        see(shapes)
        Lower(unit, flat = true, known = shapes, firstId = first)
    )
    made.fold(sys.error, p => (p.fns, p.lower))

  /** The variables whose type still has a type parameter in its name although their function is not generic. */
  def apply(parts: List[Early]): List[String] = Deep.run {
    val (fns, lower) = linked(parts)
    for
      f <- fns if !f.params.exists(p => p.ctype.slot || p.ctype == CType.Witness)
      x <- f.params ++ Core.lets(f.body).map(_._1)
      t <- lower.types.get(x.name) if !lower.known(t)
    yield s"${f.name}: ${x.name}: $t"
  }

  def shape(parts: List[Early], name: String): Option[Shape] =
    val seen = collection.mutable.HashMap.empty[String, Shape]
    Deep.run(linked(parts, seen ++= _)): Unit
    seen.get(name)
