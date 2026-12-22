package fixed.typer

import fixed.CompilationUnit
import fixed.core.SymbolId
import fixed.prover.{CmpOp, Formula, Obligation, Term}
import fixed.util.{Json, SourceFile}

/** JSON effect summary table report (`spec/effects.md` Rule E3.6.e.4).
  *
  * Mirrors [[EffectTables.report]] for the unit's own functions in deterministic source order:
  * each function carries its declaration location, its arithmetic effect entries (sorted by effect
  * name, with `removable: false` and `entries: null` when never removable, or `removable: true`
  * with location-sorted `{location, obligation}` entries), and its `result` formula when known.
  * Returns an empty string when typing did not run (`unit.typing.isEmpty`), preserving empty stdout
  * on early-phase failures.
  */
object EffectReport:

  /** Render the JSON effect report for `unit`, or an empty string when typing is absent. */
  def json(unit: CompilationUnit): String =
    unit.typing.fold("")(json(_, unit.source))

  /** Render the JSON effect report for a finished typer state and its source file. */
  def json(state: TyperState, source: SourceFile): String =
    val own = state.tables.toList
      .filter((fn, _) => state.symbols(fn).span.file.isEmpty)
      .sortBy { (fn, _) =>
        val sym = state.symbols(fn)
        (sym.span.start, sym.span.end, sym.name, fn.toInt)
      }
    val doc = Json.obj(
      "file" -> Json.str(source.path),
      "functions" -> Json.arr(own.map((fn, table) => functionEntry(state, source, fn, table)))
    )
    Json.render(doc)

  private def functionEntry(state: TyperState, source: SourceFile, fn: SymbolId, table: EffectTable): Json.Value =
    val sym = state.symbols(fn)
    val effects = table.entries.toList
      .sortBy((eff, _) => (state.symbols(eff).name, eff.toInt))
      .map((eff, maybeEntries) => effectEntry(state, source, eff, maybeEntries))
    val base = List(
      "function" -> Json.str(sym.name),
      "location" -> Json.location(source, sym.span),
      "effects" -> Json.arr(effects)
    )
    val result = table.returned.map { ret =>
      val shown = Obligation.show(Obligation(Nil, ret.hyps, Formula.Cmp(CmpOp.Eq, Term.Var("result"), ret.value)))
      "result" -> Json.str(shown)
    }.toList
    val reads = Option.when(table.reads.nonEmpty)("reads" -> Json.arr(table.reads.map { r =>
      Json.obj("location" -> Json.location(source, r.at), "obligation" -> Json.str(Obligation.show(r.ob)))
    })).toList
    val sizes = table.sizes.map { (m, z) =>
      val eq = Formula.Cmp(CmpOp.Eq, Term.Var(s"result.$m"), z.value)
      m.stripSuffix("()") -> Json.str(Obligation.show(Obligation(Nil, z.hyps, eq)))
    }
    Json.objList(base ++ result ++ reads ++ sizes)

  private def effectEntry(
      state: TyperState,
      source: SourceFile,
      eff: SymbolId,
      maybeEntries: Option[List[Entry]]
  ): Json.Value =
    val effName = state.symbols(eff).name
    maybeEntries match
      case None =>
        Json.obj(
          "effect" -> Json.str(effName),
          "removable" -> Json.bool(false),
          "entries" -> Json.Null
        )
      case Some(entries) =>
        val rendered = entries
          .map(en => (en.at, Obligation.show(en.ob)))
          .sortBy((sp, text) => (sp.file.fold("")(_.path), sp.start, sp.end, text))
          .map { (sp, text) =>
            Json.obj(
              "location" -> Json.location(source, sp),
              "obligation" -> Json.str(text)
            )
          }
        Json.obj(
          "effect" -> Json.str(effName),
          "removable" -> Json.bool(true),
          "entries" -> Json.arr(rendered)
        )
