package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Argument, Context, Met, SymKind, SymbolId, SymbolicTerm, render}
import fixed.typer.Ranges.{establish, passed, unproved, valueParams}
import fixed.util.Span

/** Refinements on the parameters of a function type, `f: (u64 is below(n)) -> f64`, of a parameter of a top-level `fn` or
  * of a capability's member (`spec/effects.md` Rule E3.6.e): who calls `f` establishes them, and what is passed for `f`
  * may use them.
  */
object Callbacks:

  /** The context of the arguments `args` of a call: a lambda or a name passed for a parameter whose function type has
    * refinements meets them.
    */
  def passing(s: TyperState, args: List[Argument])(using ctx: Context): Context =
    val taking = args.collect { case (p, f @ (_: Trees.LambdaExpr | _: Trees.Ident), _) =>
      (f: Tree) -> valueParams(s, p).map(q => q -> Met(s.symbols.refinementsOf(q), args))
    }.filter(_._2.nonEmpty)
    if taking.isEmpty then ctx else ctx.copy(passing = taking)

  /** `id`, a function with refined parameters, named at `span` as an argument that [[passing]] knows, stands for a lambda
    * that calls it: what the function type states of each parameter shows what `id` asks of it, or `E107`.
    */
  def handed(s: TyperState, id: SymbolId, span: Span)(using ctx: Context): Option[TyperState] =
    val own = valueParams(s, id)
    ctx.passing.collectFirst { case (f: Trees.Ident, ms) if f.span == span && ms.sizeCompare(own) == 0 => ms }.map {
      ms =>
        val names = own.map(o => s.symbols(o).name -> s.symbols(o).info)
        val (entered, inner) = s.enterLocals(ctx, names, span)
        val values = names.map((n, _) => Trees.Ident(n, span))
        val typed = values.zip(names).foldLeft(entered) { case (si, (v, (_, t))) => si.record(v, t) }
        val stated = passed(ms.map(_._1), values)(using inner)
        val met = names.zip(ms).flatMap { case ((n, _), (_, m)) =>
          inner.local.get(n).map(_ -> m.copy(args = stated ++ m.args))
        }
        val asked = passed(own, values)(using inner)
        asked.foldLeft(typed) { case (si, (o, v, _)) =>
          establish(si, Met(si.symbols.refinementsOf(o), asked), si.symbols(o).info, v)(using
            inner.copy(met = inner.met ++ met)
          )
        }
    }

  /** `s` where the parameters of the body `fn` of a capability's member with parameters `params`, in the scope `inner`,
    * have the refinements that the member states of their function types, over the body's own names: its calls establish
    * them, as those of a top-level `fn` do.
    */
  def implementing(s: TyperState, params: List[SymbolId], self: List[SymbolId], fn: Trees.FnLike, inner: Context)
      : TyperState =
    val locals = params.zip(fn.params).flatMap((p, a) => inner.local.get(a.name).map(p -> _)).toMap ++
      self.zip(inner.local.get("self"))
    locals.toList.filter((p, f) => valueParams(s, p).nonEmpty && valueParams(s, f).isEmpty).foldLeft(s) {
      case (si, (p, f)) =>
        val types = Members.paramTypes(si.symbols(f).info)
        valueParams(si, p).zip(types).foldLeft((si, locals)) { case ((sj, known), (q, t)) =>
          val (table, id) = sj.symbols.enter(sj.symbols(q).name, f, SymKind.ValueParam, t, fn.span)
          val rs = table.refinementsOf(q).map(r =>
            r.copy(valueArgs = r.valueArgs.map {
              case SymbolicTerm.BoundVar(b) => SymbolicTerm.BoundVar(known.getOrElse(b, b))
              case literal                  => literal
            })
          )
          (sj.copy(symbols = table.refined(id, rs)), known.updated(q, id))
        }._1
    }

  /** The parameters `params`, and those of the function type of each. */
  def withInputs(s: TyperState, params: List[SymbolId]): List[SymbolId] = params ++ params.flatMap(valueParams(s, _))

  /** `E107` at `span`, where a constructor stands for the capability's member `member`: it keeps a function, and a call of
    * the field that holds it would not establish what the member states of its parameters; nor does it have a body that
    * proves what the member states of its result.
    */
  def kept(s: TyperState, restated: SymbolId, span: Span): TyperState =
    val member = s.members.identity(restated)
    val name = s.symbols(member).name
    val taken = valueParams(s, member).flatMap(valueParams(s, _)).flatMap(s.symbols.refinementsOf).map((
      _,
      s"a function that $name takes",
      "a constructor keeps the function, and a call of a field does not establish it",
      " that calls the function"
    ))
    val returned =
      s.symbols.refinementsOf(member).map((_, s"the result of $name", "a constructor has no body to prove it", ""))
    (taken ++ returned).headOption.fold(s) { (r, of, why, how) =>
      val message = s"refinement ${s.symbols.render(r)} of $of is not proved here: $why"
      unproved(s, span, message, Some(s"write a body for `$name`$how"))
    }
