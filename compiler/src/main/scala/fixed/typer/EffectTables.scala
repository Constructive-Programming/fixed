package fixed.typer

import fixed.ast.Tree
import fixed.core.{EffectBound, EffectRow, SymKind, SymbolId}
import fixed.prover.{CmpOp, Formula, Obligation, Term, VarType}
import fixed.source.Span

/** An entry of an [[EffectTable]]: the obligation whose proof shows that the site at `at` performs nothing. */
final case class Entry(at: Span, ob: Obligation)

/** A call of `callee` in `caller` that may take a premise: the summary and the table it took. */
final case class Took(caller: SymbolId, callee: SymbolId, summary: Option[Summary], table: Option[EffectTable]):
  private def outside(learnt: BuilderFacts) = !learnt.reaches(callee, caller)

  /** Whether it took the table (and summary: `held`) `learnt` holds for its callee, none within a cycle. */
  def tableHeld(learnt: BuilderFacts): Boolean = table == learnt.tables.get(callee).filter(_ => outside(learnt))

  def held(learnt: BuilderFacts): Boolean =
    summary == learnt.summaries.get(callee).filter(_ => outside(learnt)) && tableHeld(learnt)

  /** Whether it took a premise within a cycle. */
  def cyclic(learnt: BuilderFacts): Boolean = (summary.isDefined || table.isDefined) && !outside(learnt)

/** A `fn`'s effect summary table ([[EffectTables]]): entries per effect (`None`: never removable), parameters' names,
  * the result where it is known, the entries for reads ([[ReadTables]]), and the size of a result that is an array or the
  * sides of one that is a grid, by name ([[Ranges.resultSizes]]), and the data type of each parameter that has one.
  */
final case class EffectTable(
    params: Map[SymbolId, String],
    entries: Map[SymbolId, Option[List[Entry]]],
    returned: Option[Returned],
    reads: List[ReadEntry] = Nil,
    sizes: List[(String, Returned)] = Nil,
    data: Map[SymbolId, SymbolId] = Map.empty
):
  /** Whether it says nothing. */
  def isEmpty: Boolean = entries.isEmpty && returned.isEmpty && reads.isEmpty && sizes.isEmpty

  /** The table once `removed` are no effects of the `fn`; none that says nothing. */
  def without(removed: List[EffectBound]): Option[EffectTable] =
    Some(copy(entries = entries -- removed.map(_.sym))).filterNot(_.isEmpty)

/** The result of a `fn` as the term `value` over its parameters, with the variables and premises true at its return. */
final case class Returned(vars: List[(String, VarType)], hyps: List[Formula], value: Term):

  /** That variable `name` is this result, as a message shows it. */
  def shown(name: String): String =
    Obligation.show(Obligation(Nil, hyps, Formula.Cmp(CmpOp.Eq, Term.Var(name), value)))

object Returned:

  /** The result `v` with those of `vars` that it or a premise names, as a branch left has others; none if it is
    * [[unknown]].
    */
  def of(v: Term, vars: List[(String, VarType)], hyps: List[Formula]): Option[Returned] =
    val used = hyps.flatMap(Obligation.names).toSet ++ Obligation.names(Formula.Cmp(CmpOp.Eq, v, v))
    Option.unless(unknown(v, hyps))(Returned(vars.filter((n, _) => used(n)), hyps, v))

  /** A variable no premise of `hyps` says anything of. */
  def unknown(v: Term, hyps: List[Formula]): Boolean = v match
    case Term.Var(n) => n.startsWith("#") && !hyps.exists(Obligation.names(_)(n))
    case _           => false

/** The effect summary table (`spec/effects.md` Rule E3.6.e.4): for each `fn`, and each body of a member
  * ([[MemberBodies]]), and arithmetic effect it performs, an entry per site, over the `fn`'s parameters; a site without
  * one (a closure, a capability member, a cycle, a lambda) makes the effect never removable. A call proves the callee's
  * entries ([[Ranges.instance]]); those left are the call's entries in the caller's table. The callee keeps its checks.
  */
object EffectTables:
  /** The table of what call `t` runs ([[Ranges.run]]), outside a cycle, and its parameters with their arguments; none in
    * a prop body for a `fn` with a refined parameter, which its table takes as true and nothing establishes there.
    */
  def at(s: TyperState, t: Tree)(using ctx: Context): Option[(EffectTable, List[Argument])] =
    for
      (id, args) <- Ranges.run(s, t) if !s.known.reaches(id, ctx.caller)
      if !ctx.erased || args.forall((p, _, _) => s.symbols.refinementsOf(p).isEmpty)
      tb <- s.known.tables.get(id).orElse(s.tables.get(id))
    yield tb -> args

  /** The effects a table covers. */
  val arithmetic: List[String] = List("Overflow", "DivideByZero", "Rounding")

  /** ponytail: more entries for one effect make it never removable, as composed tables grow; raise where needed. */
  private val limit = 32

  /** ponytail: a longer result is not stated, since each caller's result repeats its callees' (twice in each of its
    * branches, so without a bound it doubles at each level of calls); raise it where a program needs it.
    */
  private val longest = 200

  private def short(r: Returned): Boolean =
    r.hyps.sizeIs <= limit && r.hyps.map(Obligation.comparisons).sum <= longest

  /** `s` where the site at `at` has the entries `obs` of effect `e`; none: no entry. */
  def enter(s: TyperState, at: Span, e: SymbolId, obs: List[Obligation]): TyperState =
    if obs.isEmpty then s else s.copy(entries = s.entries.updated(at -> e, obs))

  /** A call at `at` of a `fn` whose table is `table` and whose parameters equal `args`. */
  final case class Call(at: Span, table: EffectTable, args: List[(SymbolId, Tree, Map[String, SymbolId])])

  /** The call at `at`, outside a cycle: an effect whose entries the caller proves leaves the call's row; the entries left
    * are the call's. An effect without entries in the callee's table, or of a `fn` without a body, which has no table, is
    * performed wherever the call is reached.
    */
  def call(s: TyperState, at: Span, call: Option[Call])(using Context): TyperState =
    val performed = s.row.collect { case (e, `at`) => e.sym }.distinct
    performed.filter(arithmetic.flatMap(s.symbols.prelude.get).contains).foldLeft(s) { (si, e) =>
      call.flatMap(c => c.table.entries.get(e).flatten.map(c -> _)) match
        case None               => enter(si, at, e, Ranges.unreached(si, at))
        case Some((c, entries)) =>
          val left = entries.flatMap(en => Ranges.instance(si, c, en.ob, si.symbols(e).name))
          if left.isEmpty then si.copy(row = si.row.filterNot((b, sp) => sp == at && b.sym == e))
          else enter(si, at, e, left)
    }

  /** `s` with the table of `fn`, whose body `body` performs `row` (row variables expanded), and its result; none
    * without an arithmetic effect, a known result or an entry for a read. `declared` is the row a call of `fn` has: that
    * of a member's signature, which each body has, and that of a `fn` that is not public. An effect of it that this body
    * does not perform has no entry to prove, so that a caller learns it in this round. The body does not show what a
    * `release` performs, so an effect of one has no entries.
    */
  def found(
      s: TyperState,
      fn: SymbolId,
      row: List[(EffectBound, Span)],
      body: Tree,
      declared: EffectRow
  )(using Context): TyperState =
    val performed = Effects.performed(s, row).map((e, at) => e.sym -> at).distinct
    val effects = arithmetic.flatMap(s.symbols.prelude.get).filter(e => performed.exists(_._1 == e))
    val silent = if performed.exists((e, _) => s.symbols(e).kind == SymKind.TypeParam) then Nil
    else
      arithmetic.flatMap(s.symbols.prelude.get).filter(e => declared.effects.exists(_.sym == e)).filterNot(e =>
        effects.contains(e) || s.released(e)
      )
    val entries = silent.map(_ -> Some(Nil)) ++ effects.map { e =>
      val sites = performed.collect { case (`e`, at) => s.entries.get(at -> e).map(_.map(Entry(at, _))) }
      e -> Option.when(sites.forall(_.isDefined) && !s.released(e))(sites.flatten.flatten).filter(_.size <= limit)
    }
    val returned = Ranges.result(s, body).filter(short)
    val reads = if ofUnit(s, fn) then ReadTables.found(s, fn, body) else Nil
    val sizes = Ranges.resultSizes(s, fn, body).filter((_, r) => short(r))
    val table = EffectTable(Map.empty, entries.toMap, returned, reads, sizes)
    if table.isEmpty then s
    else
      val data = Ranges.valueParams(s, fn).flatMap(p => Ranges.dataType(s, s.symbols(p).info).map(p -> _)).toMap
      s.copy(tables = s.tables.updated(fn, table.copy(params = Ranges.paramVars(s, fn), data = data)))

  /** Whether `fn` is the unit's own: a span of the prelude or a library names its file. */
  private def ofUnit(s: TyperState, fn: SymbolId): Boolean = s.symbols(fn).span.file.isEmpty

  /** The tables of the unit's own `fn`s, in source order (`fixed compile <file> --explain-effects`). */
  def report(s: TyperState, source: fixed.source.SourceFile): String =
    def at(sp: Span) =
      val (line, column) = source.lineColumn(sp.start)
      s"${source.path}:$line:$column"
    val own = s.tables.toList.filter((fn, _) => ofUnit(s, fn))
      .sortBy((fn, _) => s.symbols(fn).span.start)
    own.flatMap { (fn, tb) =>
      val effects = tb.entries.toList.sortBy(e => s.symbols(e._1).name).flatMap { (e, entries) =>
        entries.fold(List(s"  ${s.symbols(e).name}: never removable")) { es =>
          s"  ${s.symbols(e).name}: ${es.size} ${if es.size == 1 then "entry" else "entries"}" ::
            es.map(en => s"    ${at(en.at)}: ${Obligation.show(en.ob)}")
        }
      }
      val result = tb.returned.map(r => s"  result: ${r.shown("result")}")
      val reads = tb.reads.map(r => s"    ${at(r.at)}: ${Obligation.show(r.ob)}")
      val size = tb.sizes.map((m, r) => s"  ${m.stripSuffix("()")}: ${r.shown(s"result.$m")}")
      s"fn ${s.symbols(fn).name}" :: effects ++ result ++ (if reads.isEmpty then Nil else "  tests:" :: reads) ++ size
    }.mkString("\n")
