package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{SymbolId, Type}
import fixed.util.{DiagCode, Diagnostic, Severity, Span}

/** The check of a declared `Substitutive` (`spec/stdlib.md` Rule S4.7.b; owner's decision of 2026-11-27, "Equality",
  * items 3 and 4): a data type whose `eq` a satisfaction writes may satisfy `Substitutive` in its own package, where
  * every reader of its structure has an empty row and carries the prop of its substitution, `forall (a: T, b: T) -> a
  * == b implies f(a) == f(b)`, `proved` or `assumed`. `pub` is not built, so every reader counts *(author's choice)*:
  * a function with a parameter of the type that matches on it or reads a field, a member a satisfaction of the type
  * writes that does so (its `eq` aside), and its derived `show`. A prop states one argument's substitution, so an
  * order, whose `compare` takes two, is refused on such a type *(author's choice)*; such a type derives none, so the
  * order is one it writes. Read after the prover (`E109`).
  */
object Substitution:

  /** `E109` for each reader of a declared `Substitutive` type without an empty row or a counted prop. */
  def unproved(s: TyperState, items: List[Tree], counts: Span => Boolean): List[Diagnostic] =
    declared(s, items).flatMap { (data, at) =>
      val props = congruences(s, items, data)
      ordered(s, data, at).toList ++ readers(s, items, data).flatMap { (name, effects) =>
        lazy val typeName = s.symbols(data).name
        val form =
          s"`prop …: forall (a: $typeName, b: $typeName) -> a == b implies $name(a) == $name(b)` (or `a.$name()`)"
        val why =
          if effects then Some(s"$name reads the structure of $typeName and performs effects")
          else if !props.get(name).exists(_.exists(counts)) then
            Some(s"$name reads the structure of $typeName without a proved or assumed prop of its substitution")
          else None
        why.map(w => Diagnostic(Severity.Error, DiagCode.E109, at, s"$typeName is not Substitutive: $w", Some(form)))
      }
    }

  /** `E109` where `data` has an order, which it writes (a type that declares its `Eq` derives none): the substitution
    * of `compare` is not stated by a prop.
    */
  private def ordered(s: TyperState, data: SymbolId, at: Span): Option[Diagnostic] =
    val name = s.symbols(data).name
    Option.when(has(s, data, "PartialOrd"))(
      Diagnostic(
        Severity.Error,
        DiagCode.E109,
        at,
        s"$name is not Substitutive: it has an order, whose substitution no prop states",
        Some(s"drop the satisfaction of PartialOrd or Ord of $name, or keep its Eq derived")
      )
    )

  /** The data types with a declared `eq` that a `satisfies Substitutive` of `items` names, with that block's span. */
  private def declared(s: TyperState, items: List[Tree]): List[(SymbolId, Span)] =
    val cap = s.symbols.prelude.get("Substitutive")
    def reaches(c: SymbolId) = cap.exists(sub => s.members.closure(c).contains(sub.toInt))
    items.collect { case d: Trees.SatisfiesDecl if Merges.capOf(s, d).exists(reaches) => d }.flatMap { d =>
      s.symbols.dataNamed(d.typeName).filter(id => s.declaredEq(Type.TypeRef(id, Nil))).map(_ -> d.span)
    }

  /** The readers of `data`'s structure by name, each with whether its row performs an effect. */
  private def readers(s: TyperState, items: List[Tree], data: SymbolId): List[(String, Boolean)] =
    val name = s.symbols(data).name
    val fns = items.collect { case f: Trees.FnDecl if f.body.exists(reads(s, _, data)) => f.name }.flatMap { f =>
      s.symbols.scope.get(f).map(s.symbols(_).info)
        .filter(info =>
          Members.paramTypes(info).exists(t => fixed.core.Cardinality.dataRefs(s.symbols, t).contains(data))
        )
        .map(info => f -> effects(info))
    }
    val written = items.collect { case d: Trees.SatisfiesDecl if d.typeName == name => d }.flatMap(_.mappings).collect {
      case m: Trees.InstanceMethod if m.body.isDefined => m
    }
    val members = written.collect { case m if m.name != "eq" && m.body.exists(reads(s, _, data)) => m.name -> false }
    val derived = Option.when(has(s, data, "Show") && !written.exists(_.name == "show"))("show" -> false).toList
    (fns ++ members ++ derived).distinctBy(_._1)

  /** Whether `data` has the prelude capability `cap`, derived or declared. */
  private def has(s: TyperState, data: SymbolId, cap: String): Boolean =
    s.symbols.prelude.get(cap).exists(c => Satisfaction.holds(s, Type.TypeRef(data, Nil), c, Nil).isDefined)

  private def effects(info: Type): Boolean = info match
    case Type.ArrowType(_, _, fx) => fx.effects.nonEmpty
    case _                        => false

  private def isData(s: TyperState, t: Tree, data: SymbolId): Boolean = s.typeOf(t).exists(isData(_, data))

  private def isData(t: Type, data: SymbolId): Boolean = t match
    case Type.TypeRef(id, _) => id == data
    case _                   => false

  /** Whether `body` reads the structure of a value of `data`: matches on it, binds a pattern of it, reads a field or
    * folds it by its derived `fold`.
    */
  private def reads(s: TyperState, body: Tree, data: SymbolId): Boolean = Trees.subtrees(body).exists {
    case m: Trees.MatchExpr                      => isData(s, m.scrutinee, data)
    case Trees.LetExpr(_: Trees.BinderPat, _, _) => false
    case l: Trees.LetExpr                        => isData(s, l.init, data)
    case c: Trees.MethodCall                     =>
      isData(s, c.receiver, data) && s.types.resolution(c).exists {
        case _: Resolution.Field | _: Resolution.DerivedFold => true
        case _                                               => false
      }
    case _ => false
  }

  /** The props of `items` that state the substitution of one function on `data`, by that function's name: their spans.
    */
  private def congruences(s: TyperState, items: List[Tree], data: SymbolId): Map[String, List[Span]] =
    fixed.prover.Props.declared(items).flatMap((_, p) => congruence(s, p, data).map(_ -> p.span))
      .groupMap(_._1)(_._2)

  /** `f` where `p` is `forall (a: T, b: T) -> a == b implies f(a) == f(b)` (or `a.f() == b.f()`), `T` being `data`. */
  private def congruence(s: TyperState, p: Trees.PropDecl, data: SymbolId): Option[String] =
    import Trees.BinOperator.Eq
    p.body match
      case Trees.ForallExpr(List(x, y), None, Trees.Implies(Trees.BinOp(Eq, l, r, _), Trees.BinOp(Eq, fa, fb, _), _), _)
          if List(x, y).forall(isData(s, _, data)) && named(l, x.name) && named(r, y.name) =>
        applied(fa, x.name).filter(f => applied(fb, y.name).contains(f))
      case _ => None

  private def named(t: Tree, name: String): Boolean = t match
    case Trees.Ident(n, _) => n == name
    case _                 => false

  /** The function `t` applies to the binder `arg` alone: `f(arg)` or `arg.f()`. */
  private def applied(t: Tree, arg: String): Option[String] = t match
    case Trees.Apply(Trees.Ident(f, _), List(a), _) if named(a, arg)                => Some(f)
    case Trees.MethodCall(r, m, args, _) if named(r, arg) && args.forall(_.isEmpty) => Some(m)
    case _                                                                          => None
