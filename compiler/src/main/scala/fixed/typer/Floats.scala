package fixed.typer

import fixed.ast.Trees
import fixed.core.{SymbolId, Type, render}
import fixed.diagnostics.DiagCode

/** A plain float is compared by name; the subset `Ordered` is built by `ordered()` alone (`spec/stdlib.md` Rules
  * S4.9.f, S4.9.g, `spec/pattern_matching.md` §3).
  */
object Floats:

  private val members = "compare a float by name: `a.ieeeEq(b)`, `a.ieeeLt(b)`, `a.ieeeLe(b)`, `a.isNaN()`; " +
    "`a.ordered()` enters the subset that has `Eq` and `Ord`"

  /** The operators a float has only from a program's `Eq` or `PartialOrd` (`spec/stdlib.md` Rule S4.9.f). */
  val operators = Set("==", "!=", "<=", ">=")

  /** `T010` at the comparison `c` on the float type `f`, which no satisfaction of the program gives its capability,
    * with the members to use.
    */
  def byName(s: TyperState, c: BoundCheck, f: String): TyperState =
    s.error(DiagCode.T010, c.span, s"`${c.op}` on $f: $f does not satisfy ${s.symbols(c.cap).name}", Some(members))

  /** `T033` at a use of `Ordered`'s constructor outside the prelude: a call, a value, a `satisfies` mapping. */
  def built(s: TyperState, at: fixed.source.Span, data: Option[SymbolId]): TyperState =
    if s.inPrelude || !data.exists(isOrdered(s, _)) then s
    else s.error(DiagCode.T033, at, "an Ordered is built by `ordered()` alone, which excludes NaN and -0.0")

  private def isOrdered(s: TyperState, id: SymbolId): Boolean = s.symbols.prelude.get("Ordered").contains(id)

  /** `E098` at each float literal of the bound `match` case pattern `pat` not inside an `Ordered` pattern. */
  def patterns(s: TyperState, pat: fixed.ast.Tree, inSubset: Boolean): TyperState =
    def ordered = Patterns.dataOf(s, s.typeOf(pat).getOrElse(Type.NeverType)).exists(isOrdered(s, _))
    pat match
      case Trees.LiteralPat(_: Trees.FloatLit, span) if !inSubset =>
        s.typeOf(pat).map(s.symbols.render).fold(s) { shown =>
          s.error(DiagCode.E098, span, s"a float literal pattern on a plain $shown: match the value of `ordered()`")
        }
      case p: Trees.DataVariantPat                 => p.fields.getOrElse(Nil).foldLeft(s)(patterns(_, _, ordered))
      case Trees.StructDestructurePat(_, fs, _, _) => fs.foldLeft(s)((si, f) => patterns(si, f._2, ordered))
      case Trees.TuplePat(ps, _)                   => ps.foldLeft(s)(patterns(_, _, false))
      case Trees.OrPat(l, r, _)                    => patterns(patterns(s, l, inSubset), r, inSubset)
      case _                                       => s
