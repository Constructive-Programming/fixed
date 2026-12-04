package fixed.typer

import fixed.ast.Trees
import fixed.core.{Context, Proto, SymKind, Type}
import fixed.util.DiagCode

/** `e is T` (`spec/type_system.md` Rule 5.11): `e` is checked against `T`, and `e is T` has the type `T`. It is not a
  * conversion: it generates no code, and later phases read `e` through it.
  */
private[typer] object Ascriptions:

  def typed(s: TyperState, t: Trees.Ascribed)(using ctx: Context): (TyperState, Type) =
    val written = Trees.subtrees(t.tpe)
    val unknown = written.collectFirst {
      case Trees.TypeRef(name, _, span) if name != "Part" && ctx.lookup(name).isEmpty                    => (name, span)
      case Trees.PrimitiveType(name, span) if !Satisfaction.primitives(name) && ctx.lookup(name).isEmpty =>
        (name, span)
    }
    def bound(si: TyperState) = alone(si.error(DiagCode.T024, t.tpe.span, "an ascription names a type, not a bound"), t)
    if written.exists { case _: (Trees.IsBound | Trees.NamedAlias | Trees.CapType) => true; case _ => false } then
      bound(s)
    else
      unknown match
        case Some((name, span)) => alone(s.error(DiagCode.T001, span, s"not found: type $name"), t)
        case None               =>
          val (table, ty, diags) = Namer.translate(s.symbols, ctx.frames, ctx.owner, t.tpe)
          val s1 = s.copy(symbols = table).report(diags)
          if capabilities(s1, ty) then bound(s1) else (Typer.typedExpr(s1, t.expr, Proto.ExpectedType(ty))._1, ty)

  /** Whether `t` holds a capability, a bound or an alias of capabilities anywhere in it. */
  private def capabilities(s: TyperState, t: Type): Boolean = t match
    case _: (Type.IsBound | Type.CapRef | Type.CapType)                 => true
    case Type.TypeRef(id, _) if s.symbols(id).kind == SymKind.TypeAlias => capabilities(s, s.symbols(id).info)
    case _                                                              => t.children.exists(capabilities(s, _))

  /** `e` typed on its own where `T` is in error, so that its own errors are reported. */
  private def alone(s: TyperState, t: Trees.Ascribed)(using Context): (TyperState, Type) =
    (Typer.typedExpr(s, t.expr, Proto.Wildcard)._1, Type.NeverType)
