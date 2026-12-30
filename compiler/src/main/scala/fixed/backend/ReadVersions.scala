package fixed.backend

import scala.collection.mutable

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, Type}
import fixed.prover.{Formula, Obligation}
import fixed.typer.{ReadEntry, ReadGoal, ReadTables}

/** Versions of a function, or of the body of a member, without the tests its caller proved (`spec/stdlib.md` Rule S4.16.g). The entries of
  * the callee's table ([[ReadTables]]) that hold at a call are `granted` to the callee, lowered under a name of its own.
  * A call that grants nothing, a function value, a recursive call and a baseline version keep every test.
  */
private[backend] trait ReadVersions:
  this: Lower =>

  /** ponytail: calls past these many different grants of one callee take a version with more tests. */
  private val maxVersions = 2

  /** The entries granted to the function being lowered. */
  private val granted = scala.util.DynamicVariable(List.empty[ReadEntry])

  /** The grants each callee has a version for, by the callee's name. */
  private val versions = mutable.Map.empty[String, List[List[Int]]]

  /** `body` lowered for a function its caller grants `entries`; any other function has none. */
  protected def granting[A](entries: List[ReadEntry])(body: => A): A = granted.withValue(entries)(body)

  /** Whether goal `g` of `site` is proved or granted, and the calls it relies on build an array or a `Raster` in `sc`. */
  private def holds(g: ReadGoal, site: Tree, of: Int, sc: Scope): Boolean =
    (g.left.isEmpty || granted.value.exists(e => (e.site eq site) && e.of == of)) &&
      g.relied.forall(c => arrayElement(typeOf(c, sc)).isDefined || isRaster(typeOf(c, sc)))

  /** Whether `t` is the prelude's `Raster`, whose `tabulate`, `set` and `at` keep the laws of `Grid`. */
  protected def isRaster(t: Type): Boolean = dataOf(t).exists((d, _) => symbols.prelude.get("Raster").contains(d))

  /** Whether read or operation `m` is proved in its body or at this version's call (Rules S4.16.e, E3.6.e.6). */
  protected def inRange(m: Tree, sc: Scope): Boolean =
    unit.typing.flatMap(_.types.readOf(m)).exists(holds(_, m, ReadTables.own, sc))

  /** Whether the conditions known at `m`, a truncation, show that it fits (Rule E3.6.e.7). */
  protected def bounded(m: Tree): Boolean = unit.typing.exists(_.types.readOf(m).isDefined)

  /** `op`, the conversion `m`: the signed one where its `u64` is proved below 2^63 (Rule E3.6.e.10). */
  protected def belowSign(op: PrimOp, m: Trees.MethodCall, sc: Scope): PrimOp =
    if inRange(m, sc) && (op == PrimOp.ToFloat || m.method == "truncateToU64") then PrimOp.Exact(op) else op

  protected def taken(i: Trees.IfExpr): Boolean = granted.value.exists(_.site eq i)

  /** The entries of the callee's table, by index, that call `t` of function `name` in `sc` grants. */
  protected def grants(name: String, t: Tree, sc: Scope): List[(ReadEntry, Int)] =
    val (id, decl) = decls(name)
    if decl.fip.isDefined then Nil else grantsOf(id, t, sc)

  /** The same for call `t` of `member` on a value of type `on`: of the table of the body it runs
    * ([[fixed.typer.MemberBodies]]), or the `if` of `Raster.at` with both coordinates proved (Rule S4.16.f).
    */
  protected def grants(member: SymbolId, on: Type, t: Tree, sc: Scope): List[(ReadEntry, Int)] =
    if isRaster(on) && inRange(t, sc) then
      val test = dataOf(on).flatMap((d, _) => bodyOf(Type.TypeRef(d, Nil), member)).flatMap(_.fn.body).toList
        .flatMap(Trees.subtrees).collectFirst { case i: Trees.IfExpr => i }
      val always = Obligation(Nil, Nil, Formula.Lit(true))
      test.map(i => ReadEntry(i.span, ReadTables.own, always)(i) -> 0).toList
    else unit.typing.flatMap(s => s.bodies.of(s, on, member)).toList.flatMap(grantsOf(_, t, sc))

  private def grantsOf(id: SymbolId, t: Tree, sc: Scope): List[(ReadEntry, Int)] =
    unit.typing.toList.flatMap { s =>
      val entries = s.tables.get(id).fold(Nil)(_.reads)
      val goals = s.types.callReads(t)
      if goals.size != entries.size then Nil
      else entries.zip(goals).zipWithIndex.collect { case ((e, g), i) if holds(g, t, i, sc) => e -> i }
    }

  /** `callee`'s version for the entries `of`, and those; where it has enough versions, the one for the most of them, and
    * itself where there is none.
    */
  protected def versionFor(callee: String, of: List[(ReadEntry, Int)]): (String, List[ReadEntry]) =
    val made = versions.getOrElse(callee, Nil)
    val all = of.map(_._2)
    val key =
      if made.contains(all) || made.sizeIs < maxVersions then all
      else made.filter(_.forall(all.contains)).maxByOption(_.size).getOrElse(Nil)
    if key.isEmpty then (callee, Nil)
    else
      if !made.contains(key) then versions(callee) = key :: made
      (key.mkString(s"$callee!", ",", ""), of.collect { case (e, i) if key.contains(i) => e })

private[backend] object ReadVersions:
  private val made = """![0-9,]+$""".r

  /** What the name of a version without the tests its calls proved adds to its callee's; empty for another function. */
  def suffix(name: String): String = made.findFirstIn(name).getOrElse("")
