package fixed.backend

import fixed.compileCode
import fixed.matrix.{CheckMatrixSuite, MatrixTests}

/** The cut of `docs/feature-matrix.md` about parallel lanes: which work of a step may run in lanes, by the form that
  * runs it and by what is known of its types; and that a program prints the same in lanes and in order.
  */
class LanesMatrixSuite extends munit.FunSuite, EmitHarness, MatrixTests:

  List("lanes", "forks", "authored-lanes").foreach(rows(_) { (keys, src) =>
    val unit = compileCode(src)
    if unit.hasErrors then CheckMatrixSuite.codes(unit.diagnostics)
    else
      val mode = if keys.get("mode").contains("shared") then Mode.NoSpecialise else Mode.Default
      Backend.compile(unit, mode) match
        case Left(ds) => CheckMatrixSuite.codes(ds)
        case Right(_) =>
          val a =
            Backend.analyse(unit, mode.budget, steps = mode.steps).fold(ds => fail(s"lowering failed: $ds"), identity)
          val p = Lending(a, frames = true, Backend.rc)
          val sites = List(Forks.calls(p), Lanes.calls(p), Forks.lanes(p)).flatMap(_.values.flatten)
          val name = src.hashCode.abs.toString
          val builds = List(mode, mode.copy(parallel = false)).map(_ -> false)
          runs(name, src, "", builds).map((code, out, _) => (code, out)).distinct match
            case List((0, _)) => verdict(sites, keys.getOrElse("site", "run"))
            case other        => s"differs $other"
  })

  /** What the report says of function `site` in `all`, the sites of one cell: of its clone, if it has one; and of members
    * so named.
    */
  private def verdict(all: List[Lanes.Site], site: String): String =
    val of = (name: String) =>
      all.filter(s => List(s.caller, s.loop).exists(n => n.startsWith(name) || n.contains(s": $name")))
    val sites = if of(s"$site[").nonEmpty then of(s"$site[") else of(site)
    if sites.isEmpty then "silent"
    else if sites.exists(_.refused.isDefined) then "in order"
    else if sites.exists(_.open.isDefined) then "tested"
    else "lanes"
