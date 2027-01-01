package fixed.typer

import fixed.ast.Trees
import fixed.core.{SymKind, SymbolId, SymbolicTerm, Type}
import fixed.diagnostics.DiagCode
import fixed.prover.{CmpOp, Formula, Obligation, Prover, Term, VarType}
import fixed.typer.Invariants.Value

/** What a refinement claims of a value (`spec/effects.md` Rule E3.6.e, "Where a refinement is established"): `u64 is
  * between(0, 9)` with `fn between(min: N is Ord, max: N) -> cap of N = prop inRange: min <= Self && Self <= max` claims
  * `0 <= x && x <= 9` of a value `x`. The fragment is that of the invariants of a data type ([[Invariants]]), over
  * `Self` and the generator's parameters.
  */
object Refinements:

  /** The argument `t` of a refinement or a type as a value; one that names a parameter is what `bound` gives. */
  def value(t: SymbolicTerm, bound: SymbolId => Value): Value = t match
    case SymbolicTerm.LitInt(v)    => Value.Num(Term.Const(v))
    case SymbolicTerm.LitBool(b)   => Value.Bool(Formula.Lit(b))
    case SymbolicTerm.BoundVar(p)  => bound(p)
    case SymbolicTerm.Op(op, l, r) => (value(l, bound), value(r, bound)) match
        case (Value.Num(x), Value.Num(y)) => Value.Num(Conditions.term(op)(x, y))
        case _                            => Value.Unknown
    case _ => Value.Unknown

  /** The claim of `r` on the value `self`: every prop of its generator and of those that it is made from; `Left` with why
    * it is outside the fragment. An argument that names a parameter is what `bound` gives. `accepted` keeps only the props a facts-lane decision may
    * use (`spec/properties.md` Rule P7.8).
    */
  def claim(
      s: TyperState,
      r: Type.RefinementType,
      self: Value,
      bound: SymbolId => Value = _ => Value.Unknown,
      accepted: fixed.source.Span => Boolean = _ => true,
      within: Set[SymbolId] = Set.empty
  ): Either[String, Formula] =
    val symbols = s.symbols
    val name = symbols(r.generator).name
    val params = symbols.membersOf(r.generator).filter(_.kind == SymKind.ValueParam).map(_.name).toList
    val args = r.valueArgs.map(value(_, bound))
    val props = s.generators.getOrElse(r.generator, Nil).filter(p => accepted(p.span))
    val from = symbols.madeFrom(r.generator)
    for
      _ <- Either.cond(!r.elements, (), s"$name is said of the elements")
      _ <- Either.cond(!within(r.generator), (), s"$name is made from itself")
      _ <- Either.cond(props.nonEmpty || from.nonEmpty, (), s"$name is not a cap-generating function with a prop")
      _ <- Either.cond(params.size == args.size, (), s"$name takes ${params.size} argument(s)")
      env = params.zip(args).toMap + ("Self" -> self)
      fs <-
        Prover.all(props.map(p => Invariants.read(symbols, p.body, env).left.map(why => s"in a prop of $name, $why")))
      of = (p: SymbolId) => env.getOrElse(symbols(p).name, Value.Unknown)
      gs <- Prover.all(from.map(claim(s, _, self, of, accepted, within + r.generator)))
    yield (fs ++ gs).reduce(Formula.And(_, _))

  /** `fn`, a cap-generating function named `id`, with its own props alone for a body, the sum that ends it checked: each
    * call is one of a generator, and none of them states `id` itself (`T002`).
    */
  def composed(s: TyperState, id: SymbolId, fn: Trees.FnDecl): (TyperState, Trees.FnDecl) =
    val from = s.symbols.madeFrom(id).map(_.generator)

    @scala.annotation.tailrec
    def reached(seen: Set[SymbolId], next: List[SymbolId]): Set[SymbolId] = next.filterNot(seen) match
      case Nil  => seen
      case more => reached(seen ++ more, more.flatMap(s.symbols.madeFrom(_).map(_.generator)))
    val plain = from.filterNot(g =>
      s.symbols(g).info match
        case Type.ArrowType(_, _: Type.CapType, _) => true
        case _                                     => false
    )
    val name = fn.name
    val why = plain.headOption.map(g => s"${s.symbols(g).name} makes no capability")
      .orElse(Option.when(reached(Set.empty, from)(id))(s"$name is made from itself, so it states nothing"))
    val own = s.generators.getOrElse(id, Nil)
    if from.isEmpty then (s, fn)
    else
      (
        why.fold(s)(s.error(DiagCode.T002, fn.span, _)),
        fn.copy(sig = fn.sig.copy(body = Option.when(own.nonEmpty)(Trees.Block(own, fn.span))))
      )

  /** `known here: <premises>; ` for the premises `used` that [[shown]] keeps, or nothing. */
  def knownHere(used: List[Formula]): String = shown(used).map(f => s"known here: $f; ").getOrElse("")

  /** The premises `used` as Fixed-like text, but those that only state a value's type's range; `None` if none is left. */
  private def shown(used: List[Formula]): Option[String] =
    val ranges = VarType.values.map(t => (t.lo, t.hi)).toSet
    val kept = used.filter {
      case Formula.And(Formula.Cmp(CmpOp.Ge, _, Term.Const(lo)), Formula.Cmp(CmpOp.Le, _, Term.Const(hi))) =>
        !ranges((lo, hi))
      case _ => true
    }
    Option.when(kept.nonEmpty)(kept.map(show).mkString(", "))

  /** `f` as Fixed-like text, each variable by the binding it stands for (`n#12~3` as `n`, `v#4.width` as `v.width`, a
    * fresh one as `_`).
    */
  private def show(f: Formula): String = Obligation.show(f, binding)

  private def binding(n: String): String =
    val base = n.replaceAll("[#~][0-9]+", "")
    if base.isEmpty || base.startsWith(".") then s"_$base" else base

  /** The type of the value that `r` refines, as its generator writes it, where that is a bound with a size or sides:
    * `Self.width` is then the member. Of a data type it is a field, which need not be the side of that name.
    */
  def sized(s: TyperState, r: Type.RefinementType): Option[Type] = s.symbols(r.generator).info match
    case Type.ArrowType(_, Type.CapType(Some(t)), _) =>
      Some(t).filter(t => Ranges.dataType(s, t).isEmpty && Ranges.measuresOf(s, t).nonEmpty)
    case _ =>
      s.symbols.madeFrom(r.generator).flatMap(sized(s, _)).headOption

  /** What a refinement of `m` that names `p` may read of it: its size or its sides, where the parameter of the
    * generator has a bound with one; else nothing.
    */
  def measuredAs(s: TyperState, m: Met, p: SymbolId): List[String] =
    m.refinements.flatMap(r => Ranges.valueParams(s, r.generator).zip(r.valueArgs)).collectFirst {
      case (q, SymbolicTerm.BoundVar(`p`)) =>
        Ranges.measuresOf(s, s.symbols(q).info)
    }.getOrElse(Nil)
