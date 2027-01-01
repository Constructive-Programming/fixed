package fixed.build

import laika.ast.Path.Root
import laika.helium.config.{TextLink, ThemeNavigationSection}
import sbt._

/** Sidebar groups and reading order for the Fixed site.
  *
  * The auto-generated tree is limited to the landing pages (see
  * `site/docs/directory.conf`); every other page is listed here so the
  * navigation carries the site's information architecture rather than the
  * order of the source directories. `readingOrder` is the same sequence,
  * flattened, and drives the previous/next links appended by
  * [[FixedSpecSplit]]. Spec pages keep their root URLs, because `spec/` is
  * served directly by Laika.
  *
  * The lists are written by hand, so [[verify]] fails the site build when a
  * page under `site/docs/` or a spec under `spec/` is missing from them, or
  * when they name a file that does not exist.
  */
object FixedSite {

  final case class Page(path: String, title: String) {
    def link: TextLink = TextLink.internal(Root / path, title)
  }

  private val landing: Seq[Page] =
    Seq(
      Page("index.md", "Fixed"),
      Page("getting-started.md", "Getting started"),
      Page("playground.md", "Playground"),
      Page("tour.md", "Tour"),
      Page("manifesto.md", "Design Manifesto"),
      Page("contributing.md", "Contributing")
    )

  private val languageSpecifications: Seq[Page] = Seq(
    Page("type_system.md", "Type system"),
    Page("effects.md", "Effects"),
    Page("pattern_matching.md", "Pattern matching"),
    Page("properties.md", "Properties"),
    Page("quantities.md", "Quantities (QTT)"),
    Page("memory_management.md", "Memory management")
  )

  private val compilerDetails: Seq[Page] = Seq(
    Page("compilation_model.md", "Compilation model"),
    Page("compiler/architecture.md", "Architecture"),
    Page("compiler/compilation-targets.md", "Compilation targets"),
    Page("compiler/runtime.md", "Runtime and parallelism"),
    Page("cost.md", "Cost contracts"),
    Page("diagnostics.md", "Diagnostics"),
    Page("reports.md", "Reports"),
    Page("benchmarks.md", "Benchmarks"),
    Page("proofs.md", "Lean proofs")
  )

  private val ecosystem: Seq[Page] =
    Seq(Page("stdlib.md", "Standard library"), Page("editors.md", "Editor support"))

  private val cookbook: Seq[Page] = Seq(
    Page("cookbook/README.md", "Overview"),
    Page("cookbook/capabilities-not-data.md", "Capabilities, not data"),
    Page("cookbook/error-handling.md", "Error handling without data"),
    Page("cookbook/recursion-schemes.md", "Recursion schemes"),
    Page("cookbook/working-with-json.md", "Working with JSON"),
    Page("cookbook/phantom-types.md", "Phantom types"),
    Page("cookbook/effects-and-handlers.md", "Effects and handlers"),
    Page("cookbook/properties.md", "Properties"),
    Page("cookbook/text.md", "Text and interpolation")
  )

  private val references: Seq[Page] = Seq(
    Page("references/README.md", "Overview"),
    Page("references/constructive.md", "Constructive"),
    Page("references/eo.md", "eo"),
    Page("references/assumptions.md", "Assumptions and limits"),
    Page("references/bibliography.md", "Bibliography")
  )

  /** The spec documents the tree processor splits into section pages. */
  val specIndexes: Seq[String] = Seq(
    "compilation_model.md",
    "cost.md",
    "diagnostics.md",
    "effects.md",
    "memory_management.md",
    "pattern_matching.md",
    "properties.md",
    "quantities.md",
    "reports.md",
    "stdlib.md",
    "type_system.md"
  )

  /** The linear order used by the previous/next links at the end of each page. */
  val readingOrder: Seq[Page] =
    landing ++ cookbook ++ languageSpecifications ++ compilerDetails ++ ecosystem ++ references

  private val grammar: TextLink =
    TextLink.external("https://fixed.constructive.dev/syntax_grammar.ebnf", "Syntax grammar (EBNF)")

  private def section(title: String, links: Seq[TextLink]): ThemeNavigationSection =
    ThemeNavigationSection(title, links.head, links.tail: _*)

  val navigation: Seq[ThemeNavigationSection] = Seq(
    section("Cookbook", cookbook.map(_.link)),
    section(
      "Language Specifications",
      languageSpecifications.head.link +: grammar +: languageSpecifications.tail.map(_.link)
    ),
    section("Compiler Details", compilerDetails.map(_.link)),
    section("Ecosystem", ecosystem.map(_.link)),
    section("References", references.map(_.link))
  )

  /** Fails the build when the lists and the markdown files of `specDir` and
    * `docsDir` (recursively) disagree.
    */
  def verify(specDir: File, docsDir: File): Unit = {
    val specs = (specDir * "*.md").get.map(_.getName).toSet
    val pages = (docsDir ** "*.md").get.flatMap(IO.relativize(docsDir, _)).toSet
    val listed = readingOrder.map(_.path).toSet
    val split = specIndexes.toSet
    def report(files: Set[String], what: String): Seq[String] =
      files.toSeq.sorted.map(file => s"$file $what")
    val found = report(specs -- split, "is in spec/ but not in FixedSite.specIndexes") ++
      report(split -- specs, "is in FixedSite.specIndexes but not in spec/") ++
      report(specs ++ pages -- listed, "is not in the FixedSite sidebar lists") ++
      report(listed -- specs -- pages, "is in the FixedSite sidebar lists but not in spec/ or site/docs/")
    if (found.nonEmpty)
      throw new MessageOnlyException(
        found.mkString("project/FixedSite.scala does not match the site sources:\n  ", "\n  ", "")
      )
  }
}
