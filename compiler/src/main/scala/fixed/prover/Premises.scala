package fixed.prover

import fixed.CompilationUnit
import fixed.ast.Trees
import fixed.core.{SymKind, SymbolId, Type}
import fixed.typer.Members

/** The premises of a prop (`spec/properties.md` Rule P7.2) and the weakening of statuses (Rule P7.7).
  *
  * A prop's premises are the other props of its declaration, the props of the capabilities that bound its `Self` and
  * their `extends` closure, and the invariants of the data types its `Self` or its binders name, each with `Self` read
  * as the prop's own. A candidate is taken only when its body names a call, a constructor or a data value, and the
  * prover can translate it; anything else is left out, never approximated. A premise is a hypothesis
  * (`Formula.All`): its finite and opaque binders are quantified, its data binders instantiated at the data values the
  * goal names (`Prover`).
  */
private[prover] object Premises:

  /** A declaration that holds props: its qualified name, its props, what `Self` is in them, the capabilities that bound
    * it (their closure), and the capability or data type it declares.
    */
  final case class Home(
      name: String,
      props: List[Trees.PropDecl],
      self: Option[Type],
      caps: List[SymbolId],
      declares: Option[SymbolId]
  )

  /** The homes of `unit`'s props, in source order, named as [[Props.declared]] names them. */
  def homes(unit: CompilationUnit): List[Home] =
    val symbols = unit.symbols
    def closure(cap: SymbolId) = unit.typing.fold(List(cap))(_.members.closure(cap).toList.map(SymbolId(_)))
    def selfOf(data: SymbolId) = Members.declaredSelf(symbols, data)
    def capsOf(t: Type) = symbols.satisfactionsOf(t).collect { case Type.CapRef(c, _) => c }.flatMap(closure)
    def capNamed(name: String) = symbols.scope.get(name).filter(symbols(_).kind == SymKind.Cap)
    val items = unit.tree.collect { case Trees.CompilationUnit(ds, _) => ds }.getOrElse(Nil)
    Props.homes(items).flatMap { (owner, name, props) =>
      owner match
        case d: Trees.DataDecl =>
          symbols.dataNamed(d.name).map(id => Home(name, props, Some(selfOf(id)), capsOf(selfOf(id)), Some(id)))
        case c: Trees.CapDecl =>
          capNamed(c.name).map { cap =>
            val self = Type.IsBound(List(Type.CapRef(cap, symbols.typeParamsOf(cap).map(Type.TypeRef(_, Nil)))))
            Home(name, props, Some(self), closure(cap), Some(cap))
          }
        case s: Trees.SatisfiesDecl =>
          val self = symbols.dataNamed(s.typeName).map(selfOf).getOrElse(Type.PrimType(s.typeName))
          val cap = s.capRef match
            case r: Trees.NamedRef => capNamed(r.name)
            case _                 => None
          Some(Home(name, props, Some(self), cap.toList.flatMap(closure), None))
        case f: Trees.FnDecl =>
          val self = unit.typeOf(f).collect { case Type.ArrowType(_, Type.CapType(Some(r)), _) => r }
          val caps = self.toList.flatMap {
            case Type.IsBound(bs) => bs.collect { case Type.CapRef(c, _) => c }.flatMap(closure)
            case other            => capsOf(other)
          }
          Some(Home(name, props, self, caps, None))
        case _ => None
    }

  /** A candidate premise: the qualified name of the prop, its body as a hypothesis, and the shapes of its data types. */
  final case class Premise(name: String, formula: Formula, data: List[DataSort])

  /** The premises `p` of `own` may use, each translated. */
  def of(
      unit: CompilationUnit,
      own: Home,
      p: Trees.PropDecl,
      all: List[Home]
  ): List[Premise] =
    if !useful(unit, p) then Nil
    else
      val named = (own.self.toList ++ binderTypes(unit, p)).flatMap(PropData.dataTypesOf(unit, _)).toSet
      val related = all.filter(h => h.declares.exists(d => own.caps.contains(d) || named.contains(d)))
      (related :+ own).distinct.flatMap(h => h.props.map(h -> _)).filter((_, q) =>
        !(q eq p) && useful(unit, q)
      ).flatMap {
        (h, q) =>
          val ambient = Ambient(h.self, if h.declares.exists(own.caps.contains) then own.self else h.self)
          val premise =
            for
              body <- PropBody.lowered(unit, q.body, ambient)
              shapes <- PropData.shapes(unit, q.body, ambient)
              formula = Formula.All(body.vars, body.value)
              data = shapes.values.toList.sortBy(_.name)
              _ <- Prover.translates(Obligation(Nil, List(formula), Formula.Lit(true), data))
            yield Premise(s"${h.name}.${q.name}", formula, data)
          premise.toOption
      }

  /** The types of the binders of every `forall` in `p`'s body. */
  private def binderTypes(unit: CompilationUnit, p: Trees.PropDecl): List[Type] =
    Trees.subtrees(p.body).collect { case f: Trees.ForallExpr => f.binders }.flatten.flatMap(unit.typeOf)

  /** Whether `p` can say anything about another prop's values: its body names a call, a constructor or a data value. */
  private def useful(unit: CompilationUnit, p: Trees.PropDecl): Boolean =
    Trees.subtrees(p.body).exists {
      case _: Trees.Apply | _: Trees.MethodCall | _: Trees.StaticCall => true
      case t => unit.typeOf(t).exists(PropData.dataTypesOf(unit, _).nonEmpty)
    }

  /** The status of each prop by name (Rule P7.7): the weakest of its own result and of every premise its proof rests
    * on, in the order open < `assumed` < `proved`; an `assume prop` is never below `assumed` unless it is refuted
    * (`failed`). The least fixed point, so that props that would rest on each other prove nothing of each other.
    */
  def weaken(props: List[(String, Boolean, Result, List[String])]): Map[String, PropStatus] =
    val own = props.map((n, assumed, r, _) => n -> PropStatus.of(r, assumed)).toMap
    val floor = props.map {
      case (n, assumed, _: Result.Proved, used) if used.nonEmpty => n -> bottom(assumed)
      case (n, _, _, _)                                          => n -> own(n)
    }.toMap
    def step(st: Map[String, PropStatus]): Map[String, PropStatus] =
      props.foldLeft(st) {
        case (acc, (n, assumed, _: Result.Proved, used)) if used.nonEmpty =>
          val weakest = used.map(u => acc.get(u).fold(0)(rank)).minOption.getOrElse(rank(PropStatus.Proved))
          acc.updated(n, unrank(if assumed then weakest max rank(PropStatus.Assumed) else weakest))
        case (acc, _) => acc
      }
    @annotation.tailrec
    def fix(st: Map[String, PropStatus]): Map[String, PropStatus] =
      val next = step(st)
      if next == st then st else fix(next)
    fix(floor)

  private def bottom(assumed: Boolean): PropStatus = if assumed then PropStatus.Assumed else PropStatus.Open

  /** The order of statuses, weakest first; a failed prop is as weak as an open one. */
  private val order = List(PropStatus.Open, PropStatus.Assumed, PropStatus.Proved)

  private def rank(s: PropStatus): Int = order.indexOf(s) max 0

  private def unrank(r: Int): PropStatus = order(r)
