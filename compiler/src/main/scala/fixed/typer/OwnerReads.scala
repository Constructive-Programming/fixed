package fixed.typer

import fixed.core.*
import fixed.diagnostics.DiagCode
import fixed.source.Span

/** To read a resource is an effect (`docs/decisions/P15-reading-an-owner.md`): the row of a function that reads the
  * owner `h` from outside it has the entry `h`, the symbol that binds it. So the entry is in every type that such a
  * function is part of, and goes where the value goes.
  */
private[fixed] object OwnerReads:

  /** Whether a value of type `t` has an obligation, or may have one: a type parameter stands for a resource too. */
  private def owned(s: TyperState, t: Type): Boolean =
    val owes = s.members.owed.of(s.unifier.zonk(t))
    owes.affine || owes.release || owes.params.nonEmpty

  /** Whether `sym` is an owner that is a resource in some uses of its function only. Such a use is refused where a
    * closure takes the read out of the scope (`lost`), and not the function.
    */
  def generic(s: TyperState, sym: SymbolId): Boolean =
    s.symbols.isRead(sym) && !s.members.owed.concrete(s.unifier.zonk(s.symbols(sym).info))

  /** The name of `d` at `span` is used: it is read where its type carries an obligation. */
  def performed(s: TyperState, d: Denotation, span: Span): TyperState =
    if !owned(s, d.info) then s else Effects.perform(s, EffectRow(List(EffectBound(d.id, Nil))), span)

  /** The row of a lambda or a `handle` that performs `row`: without its reads of what is bound in it, from symbol
    * `first` on, and without the effects on a type parameter that is bound in it (`Cleanup of T`), which no caller of
    * it can name.
    */
  def outer(s: TyperState, row: Performed, first: Int): Performed =
    def inside(x: SymbolId) =
      x.toInt >= first && (s.symbols.isRead(x) || s.symbols(x).kind == SymKind.TypeParam)
    def names(t: Type): Boolean = s.unifier.resolve(t) match
      case Type.TypeRef(x, _) if inside(x) => true
      case other                           => other.children.exists(names)
    row.flatMap((e, at) => Effects.expand(s, List(e)).map(_ -> at))
      .filterNot((e, _) => inside(e.sym) || e.args.exists(names))

  /** The row of the nested function `id`, whose body `names` what is bound outside it. */
  def nested(s: TyperState, table: SymbolTable, id: SymbolId, names: List[SymbolId]): SymbolTable =
    val read = names.distinct.filter(n =>
      table.isRead(n) && owned(s, table(n).info)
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
    types.map(t => in(s.symbols, s.unifier.zonk(t)).filterNot(generic(s, _))).distinct match
      case List(_) => None
      case all     => all.flatten.headOption.map(refused(s, _, at))

  /** `E085` for a function that takes the read of `owner` out of its scope, once for each owner. */
  def refused(s: TyperState, owner: SymbolId, at: Span): TyperState =
    val said = message(s.symbols(owner).name)
    if generic(s, owner) then s.copy(unifier = s.unifier.copy(lost = s.unifier.lost + owner))
    else if s.diags.exists(d => d.code == DiagCode.E085 && d.message == said) then s
    else s.error(DiagCode.E085, at, said)

  def message(name: String): String = s"a closure that captures borrowed `$name` escapes its owner"

  /** `t` without the owners that functions in it read: for the backend, which has no use for them, and for messages. A
    * table keeps types of a typing that was given up, whose symbols are not in `symbols`.
    */
  def erased(symbols: SymbolTable)(t: Type): Type =
    def read(x: SymbolId) = x.toInt < symbols.nextId && symbols.isRead(x)
    def isEntry(t: Type) = t match
      case Type.TypeRef(x, Nil) => read(x)
      case _                    => false

    /** Most types have no read, and stay as they are. */
    def reads(t: Type): Boolean = t match
      case Type.ArrowType(l, r, fx) =>
        reads(l) || reads(r) || fx.effects.exists(e => read(e.sym) || e.args.exists(reads))
      case Type.TypeRef(x, Nil) => read(x)
      case Type.TypeRef(_, as)  => as.exists(reads)
      case other                => other.children.exists(reads)
    def go(t: Type): Type = t match
      case Type.ArrowType(l, r, fx) =>
        val row = fx.effects.filterNot(e => read(e.sym)).map(e => EffectBound(e.sym, e.args.map(go)))
        Type.ArrowType(go(l), go(r), EffectRow(row))
      case _ if isEntry(t)                          => Type.UnitType
      case Type.TupleType(ts) if ts.exists(isEntry) =>
        ts.filterNot(isEntry).map(go) match
          case Nil  => Type.UnitType
          case rest => Type.TupleType(rest)
      case other => other.mapChildren(go)
    if reads(t) then go(t) else t

  /** `s` as the backend reads it. */
  def erased(s: TyperState): TyperState =
    val go = erased(s.symbols)
    s.copy(
      unifier = s.unifier.copy(bindings = s.unifier.bindings.map(go)),
      symbols = s.symbols.copy(entries = s.symbols.entries.map(d => d.copy(info = go(d.info)))),
      types = s.types.mapped(go)
    )
