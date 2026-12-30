package fixed.typer

import fixed.core.{Met, SymKind, SymbolId, SymbolTable, SymbolicTerm, Type}
import fixed.prover.{CmpOp, Formula, Obligation, Props, Prover, Term, VarType}
import fixed.typer.Invariants.Value

/** What a refinement claims of a value (`spec/effects.md` Rule E3.6.e, "Where a refinement is established"): `u64 is
  * between(0, 9)` with `fn between(min: N is Ord, max: N) -> cap of N = prop inRange: min <= Self && Self <= max` claims
  * `0 <= x && x <= 9` of a value `x`. The fragment is that of the invariants of a data type ([[Invariants]]), over
  * `Self` and the generator's parameters.
  */
object Refinements:

  /** The claim of `r` on the value `self`: every prop of its generator; `Left` with why it is outside the fragment. An
    * argument that names a parameter is what `bound` gives. `accepted` keeps only the props a facts-lane decision may
    * use (`spec/properties.md` Rule P7.8).
    */
  def claim(
      symbols: SymbolTable,
      r: Type.RefinementType,
      self: Value,
      bound: SymbolId => Value = _ => Value.Unknown,
      accepted: fixed.util.Span => Boolean = _ => true
  ): Either[String, Formula] =
    val name = symbols(r.generator).name
    val params = symbols.membersOf(r.generator).filter(_.kind == SymKind.ValueParam).map(_.name).toList
    def value(t: SymbolicTerm): Value = t match
      case SymbolicTerm.LitInt(v)    => Value.Num(Term.Const(v))
      case SymbolicTerm.LitBool(b)   => Value.Bool(Formula.Lit(b))
      case SymbolicTerm.BoundVar(p)  => bound(p)
      case SymbolicTerm.Op(op, l, r) => (value(l), value(r)) match
          case (Value.Num(x), Value.Num(y)) => Value.Num(Props.arithmetic(op)(x, y))
          case _                            => Value.Unknown
      case _ => Value.Unknown
    val args = r.valueArgs.map(value)
    val props = symbols.propsOf(r.generator).filter(p => accepted(p.span))
    for
      _ <- Either.cond(!r.elements, (), s"$name is said of the elements")
      _ <- Either.cond(props.nonEmpty, (), s"$name is not a cap-generating function with a prop")
      _ <- Either.cond(params.size == args.size, (), s"$name takes ${params.size} argument(s)")
      env = params.zip(args).toMap + ("Self" -> self)
      fs <-
        Prover.all(props.map(p => Invariants.read(symbols, p.body, env).left.map(why => s"in a prop of $name, $why")))
    yield fs.reduce(Formula.And(_, _))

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
    case _ => None

  /** What a refinement of `m` that names `p` may read of it: its size or its sides, where the parameter of the
    * generator has a bound with one; else nothing.
    */
  def measuredAs(s: TyperState, m: Met, p: SymbolId): List[String] =
    m.refinements.flatMap(r => Ranges.valueParams(s, r.generator).zip(r.valueArgs)).collectFirst {
      case (q, SymbolicTerm.BoundVar(`p`)) =>
        Ranges.measuresOf(s, s.symbols(q).info)
    }.getOrElse(Nil)
