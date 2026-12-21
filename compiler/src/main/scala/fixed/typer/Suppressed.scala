package fixed.typer

import fixed.ast.Trees
import fixed.core.{Context, Proto, Type}
import fixed.util.DiagCode

/** The suppressed-failure lookup (`docs/plans/resource-ownership.md`, "Failure precedence and suppression"): compiler
  * intrinsics with no syntax of their own. `Fail.suppressed()`, on the prelude's `Fail` only, is typed inside the
  * `Fail.fail` clause that received the failure, as the `List of SuppressedFailure` of that failure's suppressed
  * entries in occurrence order; it performs no effect. On an entry, `e.effectName()` is its effect instance's name and
  * `e.payload()` its payload at the `E` of the expected `Maybe of E`: `Just` where the entry is a failure of `Fail of
  * E`, else `Nothing`. A program's own `Fail` effect, or its own members on `SuppressedFailure`, are never these.
  */
private[typer] object Suppressed:

  /** The resolution a clause gets when a lookup reads its failure ([[ClauseInfo.receives]]). */
  val receiver = "receiver"

  private def prelude(s: TyperState, name: String): Option[fixed.core.SymbolId] = s.symbols.prelude.get(name)

  /** Whether a clause of `effect`'s operation `op` is the prelude's `Fail.fail`. */
  def failClause(s: TyperState, effect: fixed.core.SymbolId, op: String): Boolean =
    prelude(s, "Fail").contains(effect) && op == "fail"

  /** Whether `t` is `Fail.suppressed()`, `Fail` naming the prelude's effect where `t` is written. */
  def lookup(s: TyperState, t: Trees.StaticCall)(using ctx: Context): Boolean =
    t.method == "suppressed" && ctx.lookup(t.qualifier).exists(prelude(s, "Fail").contains)

  private def entry(s: TyperState): Type = Type.TypeRef(s.symbols.prelude("SuppressedFailure"), Nil)

  def typedLookup(s: TyperState, t: Trees.StaticCall)(using ctx: Context): (TyperState, Type) =
    val list = Type.TypeRef(s.symbols.prelude("List"), List(entry(s)))
    val clause = "`Fail.suppressed()` reads the failures suppressed on the failure a `Fail.fail` clause received"
    if t.args.exists(_.nonEmpty) then
      val message = "`Fail.suppressed()` takes no argument"
      (s.error(DiagCode.T006, t.span, message), list)
    else
      ctx.receiving match
        case Some((c, true)) =>
          val types =
            s.types.resolved(t, Resolution.Intrinsic("suppressed")).resolved(c, Resolution.Intrinsic(receiver))
          (s.copy(types = types), list)
        case Some(_) => (s.error(DiagCode.T009, t.span, s"$clause; this clause is not one"), list)
        case None    => (s.error(DiagCode.T009, t.span, s"$clause, outside one (a nested `fn` is outside)"), list)

  /** Whether `t` calls an entry intrinsic on `recv`, a `SuppressedFailure` (the program declares no such member). */
  def entryMethod(s: TyperState, recv: Type, t: Trees.MethodCall): Boolean =
    recv == entry(s) && (t.method == "payload" || t.method == "effectName")

  def typedEntry(s: TyperState, t: Trees.MethodCall, pt: Proto): (TyperState, Type) =
    def intrinsic(name: String) = s.copy(types = s.types.resolved(t, Resolution.Intrinsic(name)))
    def unknown(u: Type): Boolean = u match
      case _: (Type.TypeVar | Type.IsBound | Type.CapRef | Type.AppliedVar) => true
      case other                                                            => other.children.exists(unknown)
    if t.args.exists(_.nonEmpty) then
      (s.error(DiagCode.T006, t.span, s"`${t.method}()` of a suppressed failure takes no argument"), Type.NeverType)
    else if t.method == "effectName" then (intrinsic("effectName"), Type.TypeRef(s.symbols.prelude("String"), Nil))
    else
      pt.expected.map(s.unifier.zonk) match
        case Some(m @ Type.TypeRef(maybe, List(e))) if prelude(s, "Maybe").contains(maybe) && !unknown(e) =>
          (intrinsic("payload"), m)
        case _ =>
          val msg = "`payload()` gives the payload of a suppressed `Fail of E` as a `Maybe of E`, which its expected " +
            "type names: `fn asIO(e: SuppressedFailure) -> Maybe of IOError = e.payload()`"
          (s.error(DiagCode.T002, t.span, msg), Type.NeverType)
