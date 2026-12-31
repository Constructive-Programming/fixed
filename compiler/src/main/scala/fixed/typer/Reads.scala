package fixed.typer

import fixed.ast.*
import fixed.core.*
import fixed.prover.VarType
import fixed.typer.Ranges.*

/** The calls of a capability's member that a goal of the prover makes safe: reads of a position, and conversions. */
object Reads:

  /** `t`, a call of capability member `member`: for `a.at(i)` with `a` a binding, whether the prover shows
    * `0 <= i < a.size()` (`spec/stdlib.md` Rule S4.16.e), and for `g.at(x, y)` on a grid that `x` is below its width
    * and `y` below its height (Rule S4.16.f). For `a.u16Le(i)` and `a.f32Le(i)` it is asked of the value's last byte: an
    * element has a byte or more, so `a.size()` is at most the bytes of the storage. The proof may take the size of what
    * the built-in array's `tabulate` and `set` build, and the positions its `tabulate` passes, which nothing proves of a
    * program's own type; so it is recorded with those calls, for the backend to read where every type is known. A read of a proved
    * position performs no `OutOfBounds`, whatever the type: each has a value there ([[OwnSizes]]). It keeps the effect
    * where the proof takes what is true of the built-in types alone and a call may be of another; and `u16Le` and
    * `f32Le`, which have no law, keep it on any type but these.
    */
  def read(s: TyperState, member: SymbolId, t: Trees.MethodCall)(using ctx: Context): TyperState =
    def own(a: Tree) = OpenTypes.of(s, a).exists(of => isArray(s, of) || isOwn(s, of, "Raster"))
    def in(bounds: List[String], last: Int = 0) =
      val g = RangeGoal(s, ctx, t.span, arrays = true)
      val found = g.positionIn(t.receiver, t.args.toList.flatten.zip(bounds), last)
      s.types.recordRead(t, found)
      val sure = found.exists(_.left.isEmpty) && g.onCalls.forall(own) && (last == 0 || own(t.receiver))
      if sure then dropped(s, t.span, List("OutOfBounds")) else s
    def noted(goal: Option[ReadGoal]) =
      s.types.recordRead(t, goal)
      s
    if ctx.erased then s
    else
      (s.symbols.preludeName(s.symbols(member).owner), s.symbols(member).name) match
        case ("DenseIndexed", "at")     => in(List(sizeOf))
        case ("LittleEndian", "u16Le")  => in(List(sizeOf), last = 1)
        case ("LittleEndian", "f32Le")  => in(List(sizeOf), last = 3)
        case ("Grid", "at")             => in(sides)
        case ("Float", "truncateToI64") => noted(truncation(s, t, VarType.I64))
        case ("Float", "truncateToU64") =>
          noted(truncation(s, t, VarType.U64).map(_ => SignBit.ofTruncation(s, t)))
        case ("ToFloat", "toF64" | "toF32") => noted(SignBit.ofConversion(s, t))
        case ("Float", "truncateToU8")      => noted(truncation(s, t, VarType.U8))
        case _                              => s

  /** `t` and the values that it is made of by `set`, each in its scope. */
  def made(s: TyperState, t: Tree, scope: Map[String, SymbolId]): List[(Tree, Map[String, SymbolId])] =
    val from = t match
      case m: Trees.MethodCall if s.memberOf(m).exists(Set("Updating" -> "set", "Grid" -> "set")) =>
        made(s, m.receiver, scope)
      case Trees.Ascribed(a, _, _) => made(s, a, scope)
      case _                       => s.letOf(t, scope).toList.flatMap(made(s, _, _))
    (t, scope) :: from

  /** For `t`, the truncation of a float to a `vt`: whether the conditions known there show that it fits (Rule
    * E3.6.e.7). The row keeps `Overflow`.
    */
  private def truncation(s: TyperState, t: Trees.MethodCall, vt: VarType)(using ctx: Context): Option[ReadGoal] =
    val fits = FloatBound.isFloat(s, t.receiver) && RangeGoal(s, ctx, t.span).floats.truncates(t.receiver, vt)
    Option.when(fits)(ReadGoal(None, Nil))
