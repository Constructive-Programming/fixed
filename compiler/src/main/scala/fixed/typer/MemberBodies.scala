package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.*
import fixed.source.Span

/** The bodies of the program's members as `fn`s that a call may know (`spec/effects.md` Rule E3.6.e.4): each body that a
  * satisfaction writes, and each default body of a capability, has a symbol whose parameters are the member's, `self`
  * first. `symbols`: by the place and the name of the body's declaration, since the members made for one satisfaction
  * stand at one place; `runs`: the one body of the program that a member, by its identity, runs on a type.
  */
final case class MemberBodies(symbols: Map[(Span, String), SymbolId], runs: Map[(Type, SymbolId), SymbolId]):

  def symbolOf(fn: Trees.FnLike): Option[SymbolId] = symbols.get(fn.span -> fn.name)

  /** The body that `member` runs on a value of type `t`; none for a type known by its bounds, for a member the compiler
    * gives, and where two bodies or another package's may run.
    */
  def of(s: TyperState, t: Type, member: SymbolId): Option[SymbolId] =
    val self = s.unifier.resolve(t) match
      case Type.TypeRef(d, _) => Type.TypeRef(d, Nil)
      case other              => other
    runs.get(self -> s.members.identity(member))

  /** The body that operator or integer literal `t` runs on a value of type `on`, with its arguments: a member of
    * `Numeric` (`a + b` its `add`, `-a` its `negate`), or the one that the literal calls.
    */
  def ran(s: TyperState, t: Tree, on: Type): Option[(SymbolId, List[Tree])] =
    val called = MemberBodies.literal(t).map(l => (l.cap, l.member, l.args)).orElse(t match
      case Trees.BinOp(op, l, r, _) => MemberBodies.operators.get(op).map(("Numeric", _, List(l, r)))
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, e, _) => Some(("Numeric", "negate", List(e)))
      case _                                            => None)
    for
      (cap, name, args) <- called
      member <- s.symbols.preludeMember(cap, name)
      body <- of(s, on, member.id)
    yield body -> args

  /** These bodies, the prelude's, with `more`, a program's. */
  def ++(more: MemberBodies): MemberBodies = MemberBodies(symbols ++ more.symbols, runs ++ more.runs)

object MemberBodies:
  val empty: MemberBodies = MemberBodies(Map.empty, Map.empty)

  /** The static member of the prelude's capability `cap` that a numeric literal calls at a type other than a primitive
    * one (`spec/stdlib.md` §4.9), and its arguments. The sign before a literal is a part of it, but before zero it is
    * a negation, whose result is `-0.0` at a type that has it.
    */
  final case class Literal(cap: String, member: String, args: List[Trees.IntLit | Trees.StringLit])

  def literal(t: Tree): Option[Literal] = Number.unapply(t).map(called(_, _))

  /** [[literal]] of the literal `l` whose value with its sign is `v`. */
  def called(v: BigDecimal, l: Trees.IntLit | Trees.FloatLit): Literal = l match
    case Trees.IntLit(_, at) if v.isValidLong =>
      Literal("FromInteger", "fromI64", List(Trees.IntLit(v.toBigInt, at)))
    case _ => decimal(v, l.span)

  /** A numeric literal with its sign, as its value and the literal without the sign. */
  object Number:
    def unapply(t: Tree): Option[(BigDecimal, Trees.IntLit | Trees.FloatLit)] = t match
      case l: Trees.IntLit   => Some(BigDecimal(l.value) -> l)
      case l: Trees.FloatLit => Some(l.value -> l)
      case Trees.UnaryOp(Trees.UnaryOperator.Neg, l: (Trees.IntLit | Trees.FloatLit), _) =>
        unapply(l).collect { case (v, _) if v != 0 => -v -> l }
      case _ => None

  /** `v` by its digits and its power of ten, or where an `i64` does not hold its digits, by its text, and by the first 17
    * of them and a 1 for the others, the last of which is not 0.
    */
  private def decimal(v: BigDecimal, at: Span): Literal =
    val d = v.bigDecimal.stripTrailingZeros
    val (digits, power) = (BigInt(d.unscaledValue), -BigInt(d.scale))
    def integers(ns: BigInt*) = ns.toList.map(Trees.IntLit(_, at))
    if digits.isValidLong then Literal("FromDecimal", "fromDecimal", integers(digits, power))
    else
      val cut = digits.abs.toString.length - 17
      val first = digits / BigInt(10).pow(cut) * 10 + digits.signum
      Literal("FromDecimal", "fromText", Trees.StringLit(s"${digits}e$power", at) :: integers(first, power + cut - 1))

  /** The member of `Numeric` that each arithmetic operator runs. */
  val operators: Map[Trees.BinOperator, String] =
    import Trees.BinOperator.*
    Map(Add -> "add", Sub -> "sub", Mul -> "mul", Div -> "div", Mod -> "rem")

  /** `symbols` with a symbol for each body among the program's `items`, before a round types them. The prelude's own
    * bodies (`prelude`) are the only ones that may run where they run: no program satisfies a prelude capability for a
    * prelude type.
    */
  def enter(symbols: SymbolTable, items: List[Tree], prelude: Boolean = false): (SymbolTable, MemberBodies) =
    val members = MemberTables(symbols)
    val satisfactions =
      for
        case d: Trees.SatisfiesDecl <- items
        case r: Trees.CapRef <- List(d.capRef)
        cap <- symbols.scope.get(r.name).flatMap(symbols.capability)
      yield (d, cap)
    val written =
      for
        (d, cap) <- satisfactions
        fn <- bodies(d.mappings)
        case List(e) <- List(members.definedBy(cap, MemberTables.kindOf(fn), fn.name))
      yield (d.typeName, e.member, fn)
    val defaults =
      for
        case c: Trees.CapDecl <- items
        cap <- symbols.scope.get(c.name).toList
        fn <- bodies(c.body)
        m <- MemberTables.defined(symbols, cap, fn)
      yield (c.name, m, fn)
    val (table, symbolOf) = (written ++ defaults).foldLeft((symbols, Map.empty[(Span, String), SymbolId])) {
      case ((t, known), (owner, member, fn)) =>
        val (t1, id) = t.enter(s"$owner.${fn.name}", SymbolId.Root, SymKind.Method, member.info, fn.span)
        val self = if MemberTables.kindOf(fn) == SymKind.Method then List("self" -> fn.span) else Nil
        val t2 = (self ++ fn.params.map(p => p.name -> p.span)).foldLeft(t1) { case (ti, (name, at)) =>
          ti.enter(name, id, SymKind.ValueParam, Type.NeverType, at)._1
        }
        (t2, known.updated(fn.span -> fn.name, id))
    }
    val mine = written.map((name, m, fn) =>
      (Merges.named(symbols, name), members.identity(m.id)) -> symbolOf(fn.span -> fn.name)
    )
    val byDefault = defaults.map((_, m, fn) => m.id -> symbolOf(fn.span -> fn.name)).toMap
    val inherited =
      for
        (d, cap) <- satisfactions
        case (m, Some(from)) <- MemberTables.givenBodies(symbols, members)(cap, d)
      yield (Merges.named(symbols, d.typeName), m.id) -> byDefault.get(from.id)
    val runs = (mine.map((k, b) => k -> Some(b)) ++ inherited).groupMap(_._1)(_._2).collect {
      case (key, bs) if (prelude || own(symbols, key)) && bs.distinct.sizeIs == 1 => key -> bs.head
    }
    (table, MemberBodies(symbolOf, runs.collect { case (key, Some(b)) => key -> b }))

  /** Whether no body but the program's own may run: the type or the capability that declares the member is its own. */
  private def own(symbols: SymbolTable, key: (Type, SymbolId)): Boolean =
    def here(id: SymbolId) = symbols(id).owner == SymbolId.Root && symbols.ownerPackage(id).isEmpty
    here(symbols(key._2).owner) ||
    (key._1 match
      case Type.TypeRef(d, _) => here(d)
      case _                  => false)

  private def bodies(items: List[Tree]): List[Trees.FnLike] =
    items.collect { case fn: Trees.FnLike if fn.body.isDefined => fn }
