package fixed.build

import java.io.File

import sbt.io.IO

/** The packages of the compiler as Wiremap has them (`wiremap/`): a node for each, an edge for each use, and the rules
  * that say what each may use. The uses are those of the compiled classes, so an inferred type counts too.
  */
object FixedArchitecture {

  /** A rule of the one form read here: `rule no call from <packages> except to <packages>`, or without exception. */
  final private case class Rule(from: Set[String], to: Set[String])

  private val sources = "compiler/src/main/scala/fixed"
  private val rule = """rule no call from ([\w, ]+?)(?: except to ([\w, ]+))?""".r
  private val anchor = """  (.+) at (\S+) \| (.+)""".r
  private val block = """service (\w+) \{""".r
  private val service = """service (\w+) on scala.*""".r
  private val call = """  call (\w+)""".r
  private val row = """\| `(\w+)` \| (.+) \|""".r

  /** What is wrong with the uses of `classes`, each by the names of the two classes, for the rules in `root`'s model; and
    * the files of the model as the uses make them, where they differ.
    */
  def apply(root: File, classes: Iterable[(String, String)]): (Seq[String], Seq[(File, String)]) = {
    val (model, evidence) = (root / "wiremap" / "model.txt", root / "wiremap" / "evidence.txt")
    val uses = classes.map { case (a, b) => (packageOf(a), packageOf(b)) -> s"$a uses $b" }
      .filter { case ((a, b), _) => a != b }.toSeq.sortBy(_._2).groupBy(_._1).map { case (e, ws) => e -> ws.head._2 }
    val packages = classes.flatMap { case (a, b) => Seq(a, b) }.map(packageOf).toSeq.distinct.sorted
    val written = lines(model).filter(_.startsWith("rule "))
    val rules = written.collect { case rule(from, to) => Rule(names(from), Option(to).fold(Set.empty[String])(names)) }
    val unread = written.filter(rule.unapplySeq(_).isEmpty).map(r => s"not a rule of the form that is read: $r")
    val free = packages.filterNot(p => rules.exists(_.from(p))).map(p => s"no rule says what package $p may use")
    val broken =
      for {
        ((from, to), example) <- uses.toSeq.sortBy(_._1)
        if rules.exists(r => r.from(from) && !r.to(to))
      } yield s"package $from may not use package $to: $example"
    val targets = packages.map(p => p -> packages.filter(q => uses.contains(p -> q))).toMap
    val nodes = packages.map(p => blockOf(s"service $p on scala", targets(p).map(q => s"call $q")))
    val files = Seq(
      model -> ((nodes :+ "") ++ written.sorted),
      evidence -> packages.map(p => blockOf(s"service $p", anchors(root, p, targets(p), held(evidence))))
    ).map { case (f, ls) => f -> ls.mkString("", "\n", "\n") }
    (unread ++ free ++ broken ++ cycle(targets), files.filter { case (f, text) => lines(f) != text.split("\n").toSeq })
  }

  /** Puts the packages where `page`, a page of the site, has `<!-- packages -->`: a diagram without the uses that others
    * bring, and a table of all. What each package is comes from the table in `docs/plans/architecture.md`; one that it
    * leaves out fails the build.
    */
  def fill(page: File, root: File): Unit = {
    val (uses, _) = lines(root / "wiremap" / "model.txt").foldLeft((Map.empty[String, Seq[String]], "")) {
      case ((found, _), service(p)) => (found.updated(p, Nil), p)
      case ((found, p), call(q))    => (found.updated(p, found(p) :+ q), p)
      case (state, _)               => state
    }
    cycle(uses).foreach(sys.error(_))
    def below(p: String): Set[String] = uses(p).toSet.flatMap((q: String) => below(q) + q)
    val told = lines(root / "docs" / "plans" / "architecture.md").collect { case row(p, what) => p -> what }.toMap
    val missing = uses.keySet -- told.keySet
    if (missing.nonEmpty)
      sys.error(s"docs/plans/architecture.md does not say what these are: ${missing.mkString(", ")}")
    val all = uses.toSeq.sortBy { case (p, qs) => (-below(p).size, p) }
    val arrows = for ((p, qs) <- all; q <- qs if !qs.exists(below(_).contains(q))) yield s"$p --> $q"
    val rows = all.map { case (p, qs) =>
      s"| `$p` | ${told(p)} | ${if (qs.isEmpty) "nothing" else qs.map(q => s"`$q`").mkString(", ")} |"
    }
    val table = Seq("```", "", "| Package | What it is | Uses |", "|---|---|---|") ++ rows
    val shown = (Seq("```mermaid", "graph TD") ++ arrows ++ table).mkString("\n")
    IO.write(page, IO.read(page).replace("<!-- packages -->", shown))
  }

  /** The package of the compiler that `name` is in; `fixed` for the entry points. */
  private def packageOf(name: String): String =
    name.split('.').toList match {
      case _ :: p :: _ :: _ if p.head.isLower => p
      case _                                  => "fixed"
    }

  private def names(list: String): Set[String] = list.split(", ").toSet

  private def lines(f: File): Seq[String] = if (f.exists) IO.readLines(f) else Nil

  private def blockOf(head: String, items: Seq[String]): String =
    if (items.isEmpty) head else items.map("  " + _).mkString(s"$head {\n", "\n", "\n}")

  /** The packages that use one another in a circle, which no rule may allow. */
  private def cycle(targets: Map[String, Seq[String]]): Option[String] = {
    @scala.annotation.tailrec
    def left(ps: Map[String, Seq[String]]): Set[String] = {
      val used = ps.values.flatten.toSet
      val next = ps.filter { case (p, to) => used(p) && to.exists(ps.contains) }
      if (next.size == ps.size) ps.keySet else left(next)
    }
    Some(left(targets)).filter(_.nonEmpty).map(ps =>
      s"packages use one another in a circle: ${ps.toSeq.sorted.mkString(", ")}"
    )
  }

  /** The anchors in `evidence`, by package and what they prove. */
  private def held(evidence: File): Map[(String, String), (String, String)] =
    lines(evidence).foldLeft((Map.empty[(String, String), (String, String)], "")) {
      case ((found, _), block(p))                    => (found, p)
      case ((found, p), anchor(what, path, snippet)) => (found.updated(p -> what, path -> snippet), p)
      case (state, _)                                => state
    }._1

  /** The lines that prove package `p` and its uses: those of `had` that still hold, else of the first file that has one. */
  private def anchors(root: File, p: String, uses: Seq[String], had: Map[(String, String), (String, String)]) = {
    val folder = if (p == "fixed") root / sources else root / sources / p
    val files = folder.listFiles.filter(_.getName.endsWith(".scala")).sortBy(_.getName).toSeq
    def shown(what: String, snippets: String*) = {
      val kept = had.get(p -> what).filter { case (path, s) =>
        (root / path).isFile && IO.read(root / path).contains(s)
      }
      val found =
        snippets.toStream.flatMap(s => files.find(IO.read(_).contains(s)).map(f => IO.relativize(root, f).get -> s))
      val note = s"known | no file of $p names it: the compiler infers the type"
      s"$what ${kept.orElse(found.headOption).fold(note) { case (path, s) => s"at $path | $s" }}".trim
    }
    Seq(
      shown("", if (p == "fixed") "package fixed" else s"package fixed.$p"),
      "on scala at build.sbt | ThisBuild / scalaVersion"
    ) ++
      uses.map(q => shown(s"call $q", s"import fixed.$q.", s"fixed.$q."))
  }

  implicit private class Below(val dir: File) extends AnyVal {
    def /(name: String): File = new File(dir, name)
  }
}
