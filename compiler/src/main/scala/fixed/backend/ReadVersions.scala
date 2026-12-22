package fixed.backend

import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.typer.{ReadEntry, ReadGoal, ReadTables}

/** Versions of a function without the bounds tests its caller proved (`spec/stdlib.md` Rule S4.16.g). The typer gives
  * each call the entries for reads of its callee's table with what it proves of each ([[ReadTables]]); the entries that
  * hold where the call is lowered are `granted` to the callee, which is then lowered under a name of its own, its reads
  * at those entries without a test. A call that grants nothing, a function used as a value, a recursive call and a call
  * of a baseline version keep the version with every test.
  */
private[backend] trait ReadVersions:
  this: Lower =>

  /** ponytail: calls past these many different grants of one callee take the tested version. */
  private val maxVersions = 2

  /** The entries granted to the function being lowered. */
  private val granted = scala.util.DynamicVariable(List.empty[ReadEntry])

  /** The grants each callee has a version for, by the callee's name. */
  private val versions = mutable.Map.empty[String, List[List[Int]]]

  /** `body` lowered for a function its caller grants `entries`; any other function has none. */
  protected def granting[A](entries: List[ReadEntry])(body: => A): A = granted.withValue(entries)(body)

  /** Whether goal `g`, of read or call `site` (`of`: [[ReadEntry.of]]), holds in the code being lowered in `sc`: it is
    * proved, or granted, and the calls its proof relies on build the built-in array here.
    */
  private def holds(g: ReadGoal, site: Tree, of: Int, sc: Scope): Boolean =
    (g.left.isEmpty || granted.value.exists(e => (e.site eq site) && e.of == of)) &&
      g.relied.forall(c => arrayElement(typeOf(c, sc)).isDefined)

  /** Whether read `m` needs no test: the prover showed its index in range (`spec/stdlib.md` Rule S4.16.e), in its own
    * body or at the call this version is for.
    */
  protected def inRange(m: Trees.MethodCall, sc: Scope): Boolean =
    unit.typing.flatMap(_.types.readOf(m)).exists(holds(_, m, ReadTables.own, sc))

  /** The entries of the callee's table, by index, that call `t` of function `name` in `sc` grants. */
  protected def grants(name: String, t: Tree, sc: Scope): List[(ReadEntry, Int)] =
    val (id, decl) = decls(name)
    unit.typing.toList.flatMap { s =>
      val entries = s.tables.get(id).fold(Nil)(_.reads)
      val goals = s.types.callReads(t)
      if decl.fip.isDefined || goals.size != entries.size then Nil
      else entries.zip(goals).zipWithIndex.collect { case ((e, g), i) if holds(g, t, i, sc) => e -> i }
    }

  /** The name of `callee`'s version for the entries `of`, and those entries: `callee`'s own and none without an entry, or
    * where it has versions enough.
    */
  protected def versionFor(callee: String, of: List[(ReadEntry, Int)]): (String, List[ReadEntry]) =
    val (entries, key) = of.unzip
    val made = versions.getOrElse(callee, Nil)
    if key.isEmpty || !made.contains(key) && made.sizeIs >= maxVersions then (callee, Nil)
    else
      if !made.contains(key) then versions(callee) = key :: made
      (key.mkString(s"$callee!", ",", ""), entries)

private[backend] object ReadVersions:
  private val made = """![0-9,]+$""".r

  /** What the name of a version without the tests its calls proved adds to its callee's; empty for another function. */
  def suffix(name: String): String = made.findFirstIn(name).getOrElse("")
