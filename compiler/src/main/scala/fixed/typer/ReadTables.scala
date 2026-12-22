package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Context, SymbolId}
import fixed.prover.Obligation
import fixed.util.Span

/** What the prover finds of a read, or of an entry of the callee at a call: `left`, the obligation not proved there
  * (none: proved), and the calls the proof takes for members of the built-in array (`relied`): it counts only in code
  * where they are.
  */
final case class ReadGoal(left: Option[Obligation], relied: List[Tree])

/** An entry of a `fn`'s table for reads (`spec/effects.md` Rule E3.6.e.5): the obligation whose proof at a call shows
  * that a read is in range. The read is the one at `at` ([[ReadTables.own]]), or entry `of` of the callee's table at the
  * call there. `site`, the read or the call itself, is no part of the entry's equality, by which rounds compare tables.
  */
final case class ReadEntry(at: Span, of: Int, ob: Obligation)(val site: Tree)

/** The entries for reads of the effect summary tables ([[EffectTables]]). A `fn`'s table has one for each read of the
  * built-in array its body does not prove in range, and for each entry a call in it leaves, where the obligation says
  * something of a parameter. The calls that prove an entry may call a version of the `fn` without that test
  * ([[fixed.backend.ReadVersions]]); the row keeps `OutOfBounds` and every other call keeps the test.
  */
object ReadTables:
  /** [[ReadEntry.of]] of a read. */
  val own: Int = -1

  /** ponytail: reads past these keep their test at every call; raise it where a kernel needs it. */
  private val limit = 32

  /** ponytail: an entry longer than this keeps its test, as a caller repeats what its callees' entries say. */
  private val longest = 400

  /** Call `t` of a `fn` by name, whose table is `call`'s: what the caller proves of each entry for reads. */
  def call(s: TyperState, t: Tree, call: Option[EffectTables.Call])(using ctx: Context): Unit =
    val goals = call.filterNot(_ => ctx.erased).toList.flatMap(c => c.table.reads.map(e => Ranges.readAt(s, c, e.ob)))
    s.types.recordCallReads(t, goals)

  /** The entries for reads of `fn`, whose body is `body`. */
  def found(s: TyperState, fn: SymbolId, body: Tree): List[ReadEntry] =
    val params = Ranges.valueParams(s, fn).map(Ranges.spelled(s, _))
    def ofParam(ob: Obligation) =
      Obligation.mentioned(ob).exists(v => params.exists(p => v == p || v.startsWith(p + "."))) &&
        (ob.goal :: ob.hypotheses).map(Obligation.comparisons).sum <= longest
    sites(body).flatMap { t =>
      val goals = s.types.readOf(t).map(own -> _).toList ++ s.types.callReads(t).zipWithIndex.map(_.swap)
      goals.flatMap((of, g) => g.left.filter(ofParam).map(ReadEntry(t.span, of, _)(t)))
    }.take(limit)

  /** `t` and the trees below it, without the `fn`s declared in it, whose own calls the caller does not see. */
  private def sites(t: Tree): List[Tree] = t match
    case _: Trees.FnDecl => Nil
    case _               => t :: Trees.children(t).flatMap(sites)
