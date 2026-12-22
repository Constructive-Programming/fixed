package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, SymbolId}
import fixed.prover.Obligation
import fixed.util.Span

/** What is `left` to prove of a read (none: proved), if the calls `relied` on are members of the built-in array. */
final case class ReadGoal(left: Option[Obligation], relied: List[Tree])

/** An entry for reads (`spec/effects.md` Rule E3.6.e.5): what a call must prove for the read at `at` ([[ReadTables.own]])
  * or for entry `of` of the callee there. Rounds compare tables by equality, which leaves out `site`.
  */
final case class ReadEntry(at: Span, of: Int, ob: Obligation)(val site: Tree)

/** The entries for reads of [[EffectTables]]: each read a `fn` does not prove in range and each entry a call in it
  * leaves, where a parameter is mentioned. A call that proves one may use a version without that test
  * ([[fixed.backend.ReadVersions]]); the row keeps `OutOfBounds`.
  */
object ReadTables:
  /** [[ReadEntry.of]] of a read. */
  val own: Int = -1

  /** ponytail: reads past `limit`, and entries longer than `longest`, keep their test; raise it where a kernel needs it. */
  private val limit = 32

  private val longest = 400

  def call(s: TyperState, t: Tree, call: Option[EffectTables.Call])(using ctx: Context): Unit =
    val goals = call.filterNot(_ => ctx.erased).toList.flatMap(c => c.table.reads.map(e => Ranges.readAt(s, c, e.ob)))
    s.types.recordCallReads(t, goals)

  def found(s: TyperState, fn: SymbolId, body: Tree): List[ReadEntry] =
    val params = Ranges.valueParams(s, fn).map(Ranges.spelled(s, _))
    def ofParam(ob: Obligation) =
      Obligation.mentioned(ob).exists(v => params.exists(p => v == p || v.startsWith(p + "."))) &&
        (ob.goal :: ob.hypotheses).map(Obligation.comparisons).sum <= longest
    sites(body).flatMap { t =>
      val goals = s.types.readOf(t).map(own -> _).toList ++ s.types.callReads(t).zipWithIndex.map(_.swap)
      goals.flatMap((of, g) => g.left.filter(ofParam).map(ReadEntry(t.span, of, _)(t)))
    }.take(limit)

  /** `t` and the trees below it, without its nested `fn`s, whose calls the caller does not see. */
  private def sites(t: Tree): List[Tree] = t match
    case _: Trees.FnDecl => Nil
    case _               => t :: Trees.children(t).flatMap(sites)
