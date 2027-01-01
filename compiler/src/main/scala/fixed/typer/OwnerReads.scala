package fixed.typer

import fixed.core.*
import fixed.diagnostics.DiagCode
import fixed.source.Span

/** To read a resource is an effect (`docs/decisions/P15-reading-an-owner.md`): the row of a function that reads the
  * owner `h` from outside it has the entry `h`, the symbol that binds it. So the entry is in every type that such a
  * function is part of, and goes where the value goes.
  */
private[fixed] object OwnerReads:

  /** The name of `d` at `span` is used: it is read where its type carries an obligation. */
  def performed(s: TyperState, d: Denotation, span: Span): TyperState =
    if !s.members.owed.any || !s.members.owed.concrete(s.unifier.zonk(d.info)) then s
    else Effects.perform(s.copy(reads = true), EffectRow(List(EffectBound(d.id, Nil))), span)

  /** The row of a lambda that performs `row`: without its reads of what is bound in it, from symbol `first` on. */
  def outer(s: TyperState, row: Performed, first: Int): Performed =
    if !s.reads then row
    else
      row.flatMap((e, at) => Effects.expand(s, List(e)).map(_ -> at))
        .filterNot((e, _) => s.symbols.isRead(e.sym) && e.sym.toInt >= first)

  /** The row of the nested function `id`, whose body `names` what is bound outside it. */
  def nested(s: TyperState, table: SymbolTable, id: SymbolId, names: List[SymbolId]): SymbolTable =
    val read = names.distinct.filter(n =>
      table.isRead(n) && s.members.owed.any && s.members.owed.concrete(s.unifier.zonk(table(n).info))
    ).map(EffectBound(_, Nil))
    table(id).info match
      case Type.ArrowType(l, r, fx) if read.nonEmpty =>
        table.refine(id, Type.ArrowType(l, r, EffectRow(fx.effects ++ read)))
      case _ => table

  /** The owners that functions in `t` read. */
  def in(symbols: SymbolTable, t: Type): Set[SymbolId] =
    val here = t match
      case Type.ArrowType(_, _, fx) => fx.effects.map(_.sym).filter(symbols.isRead(_)).toSet
      case Type.TypeRef(x, Nil)     => Set(x).filter(symbols.isRead(_))
      case _                        => Set.empty
    t.children.foldLeft(here)(_ ++ in(symbols, _))

  /** `E085` where one of `types`, which do not agree, has a function that reads an owner. */
  def escaped(s: TyperState, types: List[Type], at: Span): Option[TyperState] =
    if !s.reads then None
    else
      types.map(t => in(s.symbols, s.unifier.zonk(t))).distinct match
        case List(_) => None
        case all     => all.flatten.headOption.map(refused(s, _, at))

  /** `E085` for a function that takes the read of `owner` out of its scope, once for each owner. */
  def refused(s: TyperState, owner: SymbolId, at: Span): TyperState =
    val said = message(s.symbols(owner).name)
    if s.diags.exists(d => d.code == DiagCode.E085 && d.message == said) then s else s.error(DiagCode.E085, at, said)

  def message(name: String): String = s"a closure that captures borrowed `$name` escapes its owner"

  /** `t` without the owners that functions in it read: for the backend, which has no use for them. */
  def erased(symbols: SymbolTable)(t: Type): Type = t match
    case Type.ArrowType(l, r, fx) =>
      val row = fx.effects.filterNot(e => symbols.isRead(e.sym))
        .map(e => EffectBound(e.sym, e.args.map(erased(symbols))))
      Type.ArrowType(erased(symbols)(l), erased(symbols)(r), EffectRow(row))
    case Type.TypeRef(x, Nil) if symbols.isRead(x) => Type.UnitType
    case Type.TupleType(ts) if ts.exists { case Type.TypeRef(x, Nil) => symbols.isRead(x); case _ => false } =>
      ts.filter { case Type.TypeRef(x, Nil) => !symbols.isRead(x); case _ => true }.map(erased(symbols)) match
        case Nil  => Type.UnitType
        case rest => Type.TupleType(rest)
    case other => other.mapChildren(erased(symbols))

  /** `s` as the backend reads it. */
  def erased(s: TyperState): TyperState =
    if !s.reads then s
    else
      val go = erased(s.symbols)
      s.copy(
        unifier = s.unifier.copy(bindings = s.unifier.bindings.map(go)),
        symbols = s.symbols.copy(entries = s.symbols.entries.map(d => d.copy(info = go(d.info)))),
        types = s.types.mapped(go),
        reads = false
      )
