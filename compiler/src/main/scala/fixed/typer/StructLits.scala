package fixed.typer

import fixed.ast.Tree
import fixed.ast.Trees.*
import fixed.core.{SymKind, Type}
import fixed.diagnostics.DiagCode.{E099, T001, T006}

/** Typing and expansion of struct literals (`T { f1: e1, f2: e2 }`). */
private[typer] object StructLits:

  /** `T { f1: e1, f2: e2 }` — named construction of a single-variant `data` type whose variant
    * shares its name (`data Point of N(x: N, y: N)`). Expands to `T.T(...)` in field order (binding
    * out-of-order sequential fields in written order so left-to-right evaluation is preserved, Rule Q9.2).
    */
  def typed(s: TyperState, lit: StructLit, pt: Proto)(using ctx: Context): (TyperState, Type) =
    ctx.lookup(lit.typeName).filter(s.symbols(_).kind == SymKind.Data) match
      case None =>
        val (s1, _) = Typer.typedAll(
          s.error(T001, lit.span, s"not found: data ${lit.typeName}"),
          lit.fields.map(_._2)
        )
        (s1, Type.NeverType)
      case Some(data) =>
        s.symbols.variantsOf(data).toList match
          case v :: Nil if v.name == lit.typeName =>
            val known = s.symbols.fieldsOf(v.id).toList
            val knownNames = known.map(_.name).toSet
            val unknown = lit.fields.filterNot((n, _) => knownNames(n))
            val s1 = unknown.foldLeft(s) { case (si, (n, e)) =>
              si.error(T001, e.span, s"not found: field $n of ${lit.typeName}")
            }
            val again = lit.fields.zipWithIndex.collect {
              case ((n, e), i) if knownNames(n) && lit.fields.take(i).count(_._1 == n) == 1 => n -> e
            }
            val s2 = again.foldLeft(s1) { case (si, (n, e)) =>
              si.error(E099, e.span, s"field $n is named twice in ${lit.typeName}")
            }
            val missing = known.map(_.name).filterNot(n => lit.fields.exists(_._1 == n))
            val s3 =
              if missing.isEmpty then s2
              else
                s2.error(T006, lit.span, missing.mkString("missing field(s) ", ", ", s" of ${lit.typeName}"))
            if unknown.nonEmpty || again.nonEmpty || missing.nonEmpty then
              val (s4, _) = Typer.typedAll(s3, lit.fields.map(_._2))
              (s4, Type.NeverType)
            else
              val byName = lit.fields.toMap
              val inOrder = lit.fields.map(_._1) == known.map(_.name)
              val hasLanes = lit.fields.exists {
                case (_, Ascribed(_, _: Lane, _)) => true
                case _                            => false
              }
              val expanded: Tree =
                if inOrder || hasLanes then
                  StaticCall(
                    lit.typeName,
                    Selection(lit.typeName, Some(known.map(f => byName(f.name)))),
                    lit.span
                  )
                else
                  val temps = lit.fields.zipWithIndex.map { case ((n, e), i) => (n, s"$$struct$$$i", e) }
                  val lets = temps.map { case (_, tmp, e) =>
                    LetExpr(BinderPat(tmp, e.span), e, e.span)
                  }
                  val tmpOf = temps.map { case (n, tmp, e) => n -> Ident(tmp, e.span) }.toMap
                  val call = StaticCall(
                    lit.typeName,
                    Selection(lit.typeName, Some(known.map(f => tmpOf(f.name)))),
                    lit.span
                  )
                  Block(lets :+ call, lit.span)
              Typer.typedExpr(s3.copy(types = s3.types.expand(lit, expanded)), expanded, pt)
          case _ =>
            val msg =
              s"not found: ${lit.typeName}.${lit.typeName} as the one variant of ${lit.typeName}, which a struct literal needs"
            val (s1, _) = Typer.typedAll(s.error(T001, lit.span, msg), lit.fields.map(_._2))
            (s1, Type.NeverType)
