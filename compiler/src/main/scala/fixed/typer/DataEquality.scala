package fixed.typer

import fixed.CompilationUnit
import fixed.ast.*
import fixed.core.{Context, Denotation, SymbolId, Type}
import fixed.prover.{CmpOp, Formula, Props}
import fixed.typer.Invariants.Value
import fixed.util.Span

/** What the derived `==` of a data type states (`spec/properties.md` Rule P3.2.b): two values that are equal are of one
  * variant, and each field of one is equal to the same of the other by the `==` of the field's type. A type whose `eq`
  * the program writes states what its own props say of it.
  */
object DataEquality:

  /** A proved or assumed `prop` at the top level, `forall (a: T, b: T) -> a == b implies says`, of a data type of one
    * variant whose `eq` the program writes. `within`: the names of what that `eq` may run, where no proof rests on the
    * prop.
    */
  final case class Written(data: SymbolId, prop: Span, a: String, b: String, says: Tree, within: Set[String])

  /** Those among `items`, after a round that typed them to `s`. */
  def written(s: TyperState, unit: CompilationUnit, items: List[Tree]): List[Written] =
    val found = shaped(s, items)
    lazy val within = MemberLaws.reached(MemberLaws.mentions(items), Set("eq"))
    val counted = if found.isEmpty then Set.empty else Props.counted(unit.copy(typing = Some(s)), found.map(_._1).toSet)
    found.collect { case (p, e) if counted(p.name) => e.copy(within = within) }

  /** The props of that form, proved or not. */
  def shaped(s: TyperState, items: List[Tree]): List[(Trees.PropDecl, Written)] =
    Props.declaredIn(items).flatMap { p =>
      Trees.bare(p.body) match
        case Trees.ForallExpr(List(a, b), None, Trees.Implies(c, says, _), _) =>
          for
            case Trees.TypeRef(n, None, _) <- Some(a.typeAnn)
            data <- s.symbols.dataNamed(n)
            t = Type.TypeRef(data, Nil)
            if PropTyper.declaresEq(s, t) && variantsOf(s, t).sizeIs == 1 && named(b.typeAnn, n)
            case Trees.BinOp(Trees.BinOperator.Eq, Trees.Ident(x, _), Trees.Ident(y, _), _) <- Some(c)
            if (x, y) == (a.name, b.name)
          yield p -> Written(data, p.span, a.name, b.name, says, Set.empty)
        case _ => None
    }

  private def named(t: Tree, n: String): Boolean = t match
    case Trees.TypeRef(`n`, None, _) => true
    case _                           => false

  /** The props of `==` on `t` that a goal in `ctx` may use. */
  def written(s: TyperState, ctx: Context, t: Type): List[Written] =
    s.known.equalities.filter(e =>
      Ranges.dataType(s, t).contains(e.data) && !e.within(s.symbols(ctx.caller).name.split('.').last)
    )

  /** The operands of an equality that is true where `t` is. */
  def operands(s: TyperState, t: Tree): Option[(Tree, Tree)] =
    import Trees.BinOperator.*
    Trees.bare(t) match
      case Trees.BinOp(Eq, a, Trees.BoolLit(true, _), _)                                        => operands(s, a)
      case Trees.BinOp(Eq, a, b, _)                                                             => Some((a, b))
      case Trees.UnaryOp(Trees.UnaryOperator.Not, Trees.BinOp(Neq, a, b, _), _)                 => Some((a, b))
      case m @ Trees.MethodCall(a, _, Some(List(b)), _) if s.memberOf(m).contains("Eq" -> "eq") => Some((a, b))
      case _                                                                                    => None

  /** The variants of the data type `t`, where its `==` is derived. */
  def variants(s: TyperState, t: Type): List[Denotation] =
    if PropTyper.declaresEq(s, s.unifier.resolve(t)) then Nil else variantsOf(s, t)

  /** The variants with fields of each data type among `items` that has a derived `==`, each with its fields. A type
    * parameter counts as a type with `==`.
    */
  def stated(s: TyperState, items: List[Tree]): List[(Trees.DataDecl, String, List[String])] =
    for
      case d: Trees.DataDecl <- items
      data <- s.symbols.scope.get(d.name).toList
      t = Type.TypeRef(data, s.symbols.parametersOf(data).map(_ => Type.NeverType))
      if s.symbols.prelude.get("Eq").exists(Satisfaction.holds(s, t, _, Nil).isDefined)
      v <- variants(s, t)
      fields = s.symbols.fieldsOf(v.id).map(_.name).toList if fields.nonEmpty
    yield (d, v.name, fields)

  private def variantsOf(s: TyperState, t: Type): List[Denotation] =
    Ranges.dataType(s, t).toList.flatMap(s.symbols.variantsOf)

  /** Whether `T.name(…)` builds a value of the data type `t`, and does not call a static member of its own. */
  def builds(s: TyperState, t: Type, name: String): Boolean = variantsOf(s, t).exists(_.name == name)

  /** What the equality of `x` and `y` says of what is known of them. */
  def same(x: Value, y: Value): List[Formula] = (x, y) match
    case (Value.Num(a), Value.Num(b))                           => List(Formula.Cmp(CmpOp.Eq, a, b))
    case (Value.Sized(a, _), Value.Sized(b, _))                 => List(Formula.Cmp(CmpOp.Eq, a, b))
    case (Value.Bool(a), Value.Bool(b))                         => List(Formula.Iff(a, b))
    case (Value.Data(v, fs, _), Value.Data(w, gs, _)) if v == w => fs.zip(gs).flatMap((f, g) => same(f._2, g._2))
    case _                                                      => Nil
