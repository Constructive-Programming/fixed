package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymKind, SymbolId, SymbolTable, Type}
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** `E063` (`spec/type_system.md` Rule 8.6.a): a `pub` declaration must not expose a private declaration
  * of its package in its signature, variant fields, or bounds. A `pub` satisfaction of a private data
  * type is allowed (the type enters choice-point pools without being named by importers).
  */
object Visibility:

  def check(s: TyperState, items: List[Tree]): TyperState =
    val diags = items.flatMap(checkItem(s.symbols, _))
    if diags.isEmpty then s else s.copy(diags = s.diags ++ diags)

  private def checkItem(table: SymbolTable, item: Tree): List[Diagnostic] =
    item match
      case f: Trees.FnDecl if f.isPublic =>
        table.scope.get(f.name).filter(table(_).kind == SymKind.Fn).toList.flatMap { id =>
          val types = table(id).info :: table.typeParamsOf(id).map(table(_).info)
          leaked(table, types, f.name, f.span)
        }
      case d: Trees.DataDecl if d.isPublic =>
        table.scope.get(d.name).filter(table(_).kind == SymKind.Data).toList.flatMap { id =>
          val paramTypes = table.typeParamsOf(id).map(table(_).info)
          val fieldTypes = table.variantsOf(id).flatMap(v => table.fieldsOf(v.id).map(_.info)).toList
          leaked(table, paramTypes ++ fieldTypes, d.name, d.span)
        }
      case c: Trees.CapDecl if c.isPublic =>
        table.scope.get(c.name).filter(table(_).kind == SymKind.Cap).toList.flatMap { id =>
          val own = table(id).info :: table.typeParamsOf(id).map(table(_).info)
          val memberTypes = table.membersOf(id).map(_.info).toList
          leaked(table, own ++ memberTypes, c.name, c.span)
        }
      case e: Trees.EffectDecl if e.isPublic =>
        table.scope.get(e.name).filter(table(_).kind == SymKind.Effect).toList.flatMap { id =>
          val own = table.typeParamsOf(id).map(table(_).info)
          val opTypes = table.membersOf(id).map(_.info).toList
          leaked(table, own ++ opTypes, e.name, e.span)
        }
      case a: Trees.TypeAlias if a.isPublic =>
        table.scope.get(a.name).filter(table(_).kind == SymKind.TypeAlias).toList.flatMap { id =>
          leaked(table, List(table(id).info), a.name, a.span)
        }
      case sat: Trees.SatisfiesDecl if sat.isPublic =>
        /** Rule 8.6.a: a `pub` satisfaction of a private data type is allowed, but its capability must be public. */
        val params = table.dataNamed(sat.typeName).toList.flatMap(table.typeParamsOf).map(Type.TypeRef(_, Nil))
        val (resolved, capOpt) = Declarations.clauseOf(table, sat, params)
        leaked(resolved, capOpt.toList, s"${sat.typeName} satisfies", sat.span)

      /** Who owns a value of a `pub data` cleans it, so the effects of its cleanup are public, whether its satisfaction is or not. */
      case sat: Trees.SatisfiesDecl =>
        val row =
          for
            data <- table.dataNamed(sat.typeName).filter(table.isPublic)
            cap <- Resources.resourceCap(table)
            args <- Resources.satisfied(table, data, cap)
          yield args
        leaked(table, row.getOrElse(Nil), s"${sat.typeName} satisfies", sat.span)
      case _ => Nil

  private def leaked(table: SymbolTable, types: List[Type], ownerName: String, span: Span): List[Diagnostic] =
    val bad = types.flatMap(referencedSymbols).distinct.filter(isLocalPrivate(table))
    bad.map { sym =>
      val den = table(sym)
      val what = den.kind match
        case SymKind.TypeAlias => "type alias"
        case SymKind.Data      => "data type"
        case other             => other.toString.toLowerCase
      Diagnostic(
        Severity.Error,
        DiagCode.E063,
        span,
        s"public declaration `$ownerName` exposes private $what `${den.name}`",
        Some(s"mark `${den.name}` as `pub`, or return an abstract capability bound `-> is <Cap>`")
      )
    }

  private def isLocalPrivate(table: SymbolTable)(id: SymbolId): Boolean =
    val d = table(id)
    d.owner == SymbolId.Root &&
    table.ownerPackage(id).isEmpty &&
    !table.isPublic(id) &&
    Set(SymKind.Data, SymKind.Cap, SymKind.Effect, SymKind.TypeAlias, SymKind.Fn)(d.kind)

  private def referencedSymbols(t: Type): List[SymbolId] =
    val direct = t match
      case Type.TypeRef(sym, _)           => List(sym)
      case Type.CapRef(sym, _, _)         => List(sym)
      case Type.ArrowType(_, _, fx)       => fx.effects.map(_.sym)
      case Type.RefinementType(gen, _, _) => List(gen)
      case Type.Layer(data, _, _)         => List(data)
      case _                              => Nil
    direct ++ t.children.flatMap(referencedSymbols)
