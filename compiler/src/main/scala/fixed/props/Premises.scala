package fixed.props

import fixed.ast.*
import fixed.core.{Denotation, SymKind, SymbolId, Type}
import fixed.diagnostics.*
import fixed.prover.{CmpOp, DataSort, Formula, IntSort, Law, Obligation, PropStatus, Prover, Result, Sort, Term}
import fixed.typer.{MemberTables, Members, Merges, Program, PropTyper, TyperState}

/** The premises of a prop (`spec/properties.md` Rule P7.2) and the weakening of statuses (Rule P7.7).
  *
  * A prop's premises are the other props of its declaration, the props of the capabilities that bound its `Self` and
  * their `extends` closure, and the invariants of the data types its `Self` or its binders name, each with `Self` read
  * as the prop's own. A candidate is taken only when its body names a call, a constructor or a data value, and the
  * prover can translate it; anything else is left out, never approximated. A premise is a hypothesis
  * (`Formula.All`): its finite and opaque binders are quantified, its data binders instantiated at the data values the
  * goal names (`Prover`).
  */
private[fixed] object Premises:

  /** A declaration that holds props: its qualified name, its props, what `Self` is in them, the capabilities that bound
    * it (their closure), and the capability or data type it declares. A satisfaction's laws ([[discharges]]) are typed
    * with `Self` their capability's (`typed`); those of a tag (`tag`) may rest on the laws of `==` and the order.
    */
  final case class Home(
      name: String,
      props: List[Trees.PropDecl],
      self: Option[Type],
      caps: List[SymbolId],
      declares: Option[SymbolId],
      typed: Option[Type] = None,
      runtime: Option[String] = None,
      requireDischarge: Boolean = true,
      shown: Set[String] = Set.empty,
      tag: Boolean = false
  ):
    /** What `Self` is in its props' typed trees. */
    def typedSelf: Option[Type] = typed.orElse(self)

    /** Whether its props are a satisfaction's laws ([[discharges]]). */
    def law: Boolean = typed.nonEmpty

  /** Whether `p`, a prop of a cap-generating function, is a condition on the values of its refinement, proved where one
    * is established, and no claim of its own (`spec/properties.md` Rule P3.4.a).
    */
  private def condition(p: Trees.PropDecl): Boolean = Trees.subtrees(p.body).exists {
    case Trees.Ident("Self", _) | Trees.StaticCall("Self", _, _, _) => true
    case _                                                          => false
  }

  /** The homes of `unit`'s props, in source order, named as [[PropDecls.declared]] names them. */
  def homes(unit: Program): List[Home] =
    val symbols = unit.symbols
    def closure(cap: SymbolId) = unit.typing.fold(List(cap))(_.members.closure(cap).toList.map(SymbolId(_)))
    def selfOf(data: SymbolId) = Members.declaredSelf(symbols, data)
    def capsOf(t: Type) = symbols.satisfactionsOf(t).collect { case Type.CapRef(c, _, _) => c }.flatMap(closure)
    def capNamed(name: String) = symbols.scope.get(name).flatMap(symbols.capability)
    val laws = unit.typing.toList.flatMap(_.known.laws)
    PropDecls.homes(unit.items).flatMap { (owner, name, written) =>
      val props = written.filterNot(isLawRef)
      owner match
        case d: Trees.DataDecl =>
          symbols.dataNamed(d.name).map(id => Home(name, props, Some(selfOf(id)), capsOf(selfOf(id)), Some(id)))
        case c: Trees.CapDecl =>
          val held = laws.filter(_.everywhere).map(l => l.prop -> l.shown.exists(_.status == PropStatus.Assumed)).toMap
          val shown = props.filter(p => !p.assumed && held.get(p.span).contains(false)).map(_.name).toSet

          /** One that a satisfaction trusts and no other leaves open is `assumed`. */
          val stated = props.map(p => p.copy(assumed = p.assumed || held.get(p.span).contains(true)))
          capNamed(c.name).map(cap =>
            Home(name, stated, Some(PropTyper.capSelf(unit.symbols, cap)), closure(cap), Some(cap), shown = shown)
          )
        case s: Trees.SatisfiesDecl =>
          val self = symbols.dataNamed(s.typeName).map(selfOf).getOrElse(Type.PrimType(s.typeName))
          val cap = s.capRef match
            case r: Trees.NamedRef => capNamed(r.name)
            case _                 => None
          Some(Home(name, props, Some(self), cap.toList.flatMap(closure), None))
        case f: Trees.FnDecl =>
          val self = unit.typeOf(f).collect { case Type.ArrowType(_, Type.CapType(Some(r)), _) => r }
          val caps = self.toList.flatMap {
            case Type.IsBound(bs) => bs.collect { case Type.CapRef(c, _, _) => c }.flatMap(closure)
            case other            => capsOf(other)
          }
          Some(Home(name, props.filterNot(condition), self, caps, None))
        case _: Trees.PropDecl => Some(Home(name, props, None, Nil, None))
        case _                 => None
    }

  /** The capabilities whose laws a satisfaction must discharge: the laws of `Integral` (`spec/stdlib.md` Rule S4.9.k),
    * those of `Monoid` (Rule S4.18.b), and those of a size and of a position, which the typer shows of bodies (Rule S4.16.i,
    * `fixed.typer.OwnSizes`).
    */
  private val required = Set("Integral", "DenseIndexed", "Updating", "Grid", "Monoid")

  /** Every capability of the prelude that states laws, but for `==` and the orders ([[discharges]]), each with whether
    * a satisfaction must discharge them. The laws of another may stay open (`spec/properties.md` Rule P3.1.b).
    */
  private lazy val tags: Map[String, Boolean] =
    val ordered = fixed.typer.MemberTables.ladder.map(_._1).toSet
    fixed.typer.TyperPhase.preludeLaws.map(_.name).filterNot(ordered).map(n => n -> required(n)).toMap

  /** The laws of the [[tags]] and of the capabilities of other packages are ordinary obligations per satisfaction,
    * including through extends. Keep them out of the order laws, which are offered as proved on abstract bounds.
    */
  def tagged(unit: Program): List[Home] =
    val ofPrelude = tags.toList.flatMap { (tag, required) =>
      for
        cap <- unit.symbols.prelude.get(tag).toList
        d <- fixed.typer.TyperPhase.preludeLaws.find(_.name == tag).toList
        home <- tagged(unit, cap, tag, PropDecls.declaredIn(d.body), required)
      yield home
    }
    val ofPackages = unit.typing.toList.flatMap(_.imported).flatMap { l =>
      val (unread, read) = l.props.partition(p => l.unread(p.name))
      tagged(unit, l.cap, l.decl.name, read, required = false) ++
        tagged(unit, l.cap, l.decl.name, unread, required = false).map(
          _.copy(runtime = Some(s"it names something that package ${l.pkg} does not export"))
        )
    }
    ofPrelude ++ ofPackages.filter(_.props.nonEmpty)

  /** The laws `stated` by `cap`, named `tag`, for each satisfaction of `unit` that reaches it. */
  private def tagged(
      unit: Program,
      cap: SymbolId,
      tag: String,
      stated: List[Trees.PropDecl],
      required: Boolean
  ): List[Home] =
    val symbols = unit.symbols
    val blocks = unit.items.collect { case d: Trees.SatisfiesDecl if reaches(unit, d, cap) => d }
    for
      d <- blocks
      s <- unit.typing.toList
      owner <- Merges.capOf(s, d).toList
    yield
      val self =
        symbols.dataNamed(d.typeName).map(Members.declaredSelf(symbols, _)).getOrElse(Type.PrimType(d.typeName))
      val props = stated.map { q =>
        val assumed = PropTyper.assumption(s, d, owner, self, tag -> q.name)
        q.copy(span = assumed.getOrElse(d.span), assumed = assumed.nonEmpty)
      }
      val home =
        if blocks.count(_.typeName == d.typeName) == 1 then tag
        else if owner == cap then PropDecls.written(d.capRef)
        else s"${PropDecls.written(d.capRef)}.$tag"
      Home(
        s"${d.typeName}.$home",
        props,
        Some(self),
        Nil,
        None,
        Some(PropTyper.capSelf(unit.symbols, cap)),
        requireDischarge = required,
        shown = props.map(_.name).filter(n => s.shown(d.span -> s"$tag.$n")).toSet,
        tag = true
      )

  /** Whether `d` satisfies a capability that reaches `Eq` or `StrictPartialOrd` (`Ord`, a program's capability that
    * extends one).
    */
  private def reachesLaws(unit: Program, d: Trees.SatisfiesDecl): Boolean =
    reaches(unit, d, "Eq", "StrictPartialOrd")

  /** Whether the capability of `d` reaches one of the prelude's capabilities `roots`. */
  private def reaches(unit: Program, d: Trees.SatisfiesDecl, roots: String*): Boolean =
    roots.flatMap(unit.symbols.prelude.get).exists(reaches(unit, d, _))

  private def reaches(unit: Program, d: Trees.SatisfiesDecl, root: SymbolId): Boolean =
    unit.typing.exists(s => Merges.capOf(s, d).exists(s.members.closure(_).contains(root.toInt)))

  /** The definitions of the written `eq`, `lt` and `le` of each data type among `p`'s `Self` and binders
    * ([[definitions]]): with them the prop of a function's substitution can be proved, not only assumed (owner's
    * decision of 2026-11-27, "Equality", item 3).
    */
  private def equalities(unit: Program, own: Home, p: Trees.PropDecl): List[Premise] =
    (own.self.toList ++ binderTypes(unit, p)).distinct.flatMap(definitions(unit, _))

  /** The definitions of what `==`, `<` and `<=` run on the data type `t`, each named `T.m#body` and `proved` (Rule
    * P7.2; `spec/stdlib.md` §4.8): `forall (self: T, other: T) -> (self == other) == <the body>` for its written
    * `eq`, and the same for `<` and `<=` by its written `lt` and `le`, or, where it writes none of these, by its
    * written `compare` read as `Less` and as not `Greater` (`PropBody.bodyDefinition`). The members are matched by
    * identity in a block of any capability, a program's capability's default among them ([[bodiesGiven]]): a capability's
    * own member of the name is not the operator's; a member two blocks write, or two defaults give, has none. Only a body in the fragment: true, since it is what the operator runs and
    * its row is empty. The functions of the file that such a body calls and that call themselves come with their own
    * ([[PropCalls.definitions]]).
    */
  def definitions(unit: Program, t: Type): List[Premise] =
    val found =
      for
        case Type.TypeRef(id, _) <- List(t) if PropData.isData(unit, id)
        sort <- PropData.sortOf(unit, t).toOption.toList
        name = unit.symbols(id).name
        Body(member, b, formula, defines) <- bodies(unit, name, sort)
        data = PropData.shapes(unit, b.f.body.get, b.ambient).toOption.toList.flatMap(_.values)
        if readable(formula, data).isRight
      yield Premise(s"$name.$member#body", formula, data, law = true, Some(defines)) -> b
    val runs = found.map(_._2).distinct.flatMap(b => PropCalls.definitions(unit, b.f.body.get, b.ambient))
    val named = (found.map(_._1) ++ runs).flatMap(q => Prover.formulaTerms(q.formula)).collect { case a: Term.App =>
      a.fn
    }
    (found.map(_._1) ++ runs.filter(_.defines.exists(named.toSet))).distinctBy(_.name)

  /** A definition by a body: its member, the body, the formula, and the predicate it defines. */
  final private case class Body(member: String, b: MemberBody, formula: Formula, defines: String)

  /** Each member among `eq`, `lt` and `le` that `typeName` gives a body in the fragment, with the body it is read from,
    * and the variants `Less` and `Equal` of its `compare` (`compareLess`, `compareEqual`). A member its blocks give no
    * body ([[bodiesGiven]]) is read as the code runs it: `le` from a given `lt`, else `lt` and `le` from a given `compare`.
    */
  private def bodies(unit: Program, typeName: String, sort: Sort): List[Body] =
    val g = bodiesGiven(unit, typeName)
    def own(member: String) = g.get(member).flatten
    def order(member: String, op: CmpOp) =
      val read =
        if member == "le" && !g.contains("le") && g.contains("lt") then
          own("lt").map(b => b -> Right(PropBody.derivedLe(sort)))
        else
          own(if g.contains(member) then member else "compare").map(b =>
            b -> PropBody.bodyDefinition(unit, b, sort, op)
          )
      read.map((f, definition) => (member, f, definition, PropBody.operator(sort, op)))
    val compares = own("compare").toList.flatMap(b =>
      List("Less", "Equal").map(v =>
        (s"compare$v", b, PropBody.compareDefinition(unit, b, sort, v), PropBody.ordering(sort, v))
      )
    )
    val eq = own("eq").map(b =>
      ("eq", b, PropBody.bodyDefinition(unit, b, sort, CmpOp.Eq), PropBody.operator(sort, CmpOp.Eq))
    )
    (eq.toList ++ order("lt", CmpOp.Lt) ++ order("le", CmpOp.Le) ++ compares).collect {
      case (m, f, Right(formula), defines) => Body(m, f, formula, defines)
    }

  /** Each of `eq`, `lt`, `le` and `compare` the blocks of `typeName` give a body, by the member's identity (Rule 6.2.a,
    * [[MemberTables.orderedBodies]]), with that body and how `Self` reads in it: the one written, else the default of
    * a program's capability; `None` where two blocks write it, or two defaults give it, so that which runs is not known.
    */
  private def bodiesGiven(unit: Program, typeName: String): Map[String, Option[MemberBody]] =
    val found =
      for
        s <- unit.typing.toList
        d <- lawBlocks(unit, typeName)
        c <- Merges.capOf(s, d).toList
        (m, from) <- MemberTables.orderedBodies(unit.symbols, s.members, c, d)
      yield
        val identity =
          (n: String) => s.members.definedBy(c, SymKind.Method, n).map(e => s.members.identity(e.member.id))
        val own = written(d).find(f => identity(f.name).contains(m.id)).map(MemberBody(_, m.name, Ambient(None, None)))
        val ambient = (dm: Denotation) =>
          Ambient(
            Some(fixed.typer.Declarations.defaultSelf(dm.owner, unit.symbols.typeParamsOf(dm.owner))),
            selfOf(unit, typeName),
            capParams(unit, s, d, dm.owner)
          )
        m.name ->
          from.fold(own)(dm => defaultOf(unit, dm).map(MemberBody(_, m.name, ambient(dm)))).map(_ -> from.isEmpty)
    found.groupMap(_._1)(_._2).view.mapValues { bodies =>
      val chosen = if bodies.exists(_.exists(_._2)) then bodies.filter(_.exists(_._2)) else bodies
      chosen.distinct match
        case List(one) => one.map(_._1)
        case _         => None
    }.toMap

  /** The parameters of `cap` at the arguments block `d` gives them, so that a default body reads them as those
    * types (Rule 5.3): a capability's parameter is no sort shared by name with another's.
    */
  private def capParams(unit: Program, s: TyperState, d: Trees.SatisfiesDecl, cap: SymbolId)
      : Map[SymbolId, Type] =
    val recvArgs = selfOf(unit, d.typeName).toList.flatMap(_.children)
    val clause = fixed.typer.Declarations.clauseOf(s.symbols, d, recvArgs)._2
    unit.symbols.argumentsOf(cap, Members.argumentsAt(s, clause, cap, recvArgs)._1)

  /** The default body of the program's capability member `m`. */
  private def defaultOf(unit: Program, m: Denotation): Option[Trees.InstanceMethod] =
    unit.items.collectFirst {
      case d: Trees.CapDecl if unit.symbols.scope.get(d.name).contains(m.owner) =>
        d.body.collectFirst { case f: Trees.InstanceMethod if f.name == m.name && f.body.isDefined => f }
    }.flatten

  /** Whether `h` is a `satisfies` block of a data type among `named`: its props, the substitution of a function among
    * them (`spec/stdlib.md` Rule S4.7.b; owner's decision of 2026-11-27, "Equality", item 3), are premises where a
    * binder has that type (Rule P7.2). A satisfaction's laws ([[discharges]]) are not.
    */
  private def ofNamed(h: Home, named: Set[SymbolId]): Boolean = h.declares.isEmpty && !h.law && h.self.exists {
    case Type.TypeRef(id, _) => named(id)
    case _                   => false
  }

  /** A candidate premise: the qualified name of the prop, its body as a hypothesis, and the shapes of its data types; a
    * law of a bound ([[laws]]) counts as `proved`: a satisfaction that declares its order discharges it ([[discharges]]),
    * one the compiler provides or derives holds it by construction. `matched`: a prop at the top level, of which an
    * obligation takes instances.
    */
  final case class Premise(
      name: String,
      formula: Formula,
      data: List[DataSort],
      law: Boolean = false,
      defines: Option[String] = None,
      matched: Option[Law] = None
  )

  /** The laws of the prelude's capabilities (`Eq`, `StrictPartialOrd`, `PartialOrd`, `Ord`, `spec/stdlib.md` §4.8), each with `Self` its
    * capability's bound, as the typer typed them.
    */
  private def lawHomes(unit: Program): List[Home] =
    val symbols = unit.symbols
    fixed.typer.TyperPhase.preludeLaws.filterNot(d => tags.contains(d.name)).flatMap(d =>
      symbols.prelude.get(d.name).map(cap =>
        Home(d.name, PropDecls.declaredIn(d.body), Some(PropTyper.capSelf(unit.symbols, cap)), Nil, Some(cap))
      )
    )

  /** Whether `t` satisfies `cap`. */
  private def satisfies(unit: Program, t: Type, cap: SymbolId): Boolean =
    unit.typing.exists(fixed.typer.Satisfaction.satisfies(_, t, Type.CapRef(cap, Nil)))

  /** The data types and primitive types of `unit` whose `eq`, `lt`, `le` or `compare` a `satisfies` block of a
    * capability that reaches `Eq` writes (`Ord`, a program's capability that extends them), each as `Self` with its
    * first such block. A float is reached only by a program's own satisfaction, which `W112` marks: its laws
    * are obligations as a data type's are (owner's decision of 2026-12-01, evening, item 10).
    */
  private def declaredOrders(unit: Program): List[(Type, Trees.SatisfiesDecl)] =
    unit.items.collect {
      case d: Trees.SatisfiesDecl if !builtIn(d.typeName) && orderedOf(unit, d).nonEmpty && reachesLaws(unit, d) => d
    }
      .flatMap(d => selfOf(unit, d.typeName).map(_ -> d)).distinctBy(_._1)

  /** Whether the compiler provides `typeName`'s `==` and order, which a program may not restate: a primitive other
    * than a float, or `String`.
    */
  private def builtIn(typeName: String) =
    typeName == "String" || typeName == "Array" || fixed.typer.Satisfaction.primitives(typeName) && !float(typeName)

  /** `Self` of a satisfaction of `typeName`: its data type at its own parameters, or the float it names. */
  private def selfOf(unit: Program, typeName: String): Option[Type] =
    unit.symbols.dataNamed(typeName).map(Members.declaredSelf(unit.symbols, _))
      .orElse(Option.when(float(typeName))(Type.PrimType(typeName)))

  /** Each program's block on a primitive that reaches the laws (`spec/stdlib.md` Rule S4.9.f): on a float `W112`, or
    * `E109` where it reaches `Substitutive`; on another primitive `E066` for a restated `eq`, `lt`, `le` or `compare`.
    */
  def primitive(unit: Program): List[Diagnostic] =
    unit.items.collect {
      case d: Trees.SatisfiesDecl if (builtIn(d.typeName) || float(d.typeName)) && reachesLaws(unit, d) =>
        if builtIn(d.typeName) then
          orderedOf(unit, d).take(1).map((m, from) => error(DiagCode.E066, d, restatement(unit, d.typeName, m, from)))
        else
          val hint = s"for a lawful order use `x.ordered()`, or wrap ${d.typeName} in a `data` type"
          val substitutive = s"${d.typeName} is not Substitutive: the prelude's operations read its structure " +
            "without a prop of their substitution"
          if reaches(unit, d, "Substitutive") then List(error(DiagCode.E109, d, substitutive, Some(hint)))
          else List(Diagnostic(Severity.Warning, DiagCode.W112, d.span, primitiveMessage(d), Some(hint)))
    }.flatten

  /** The members of `==` and the order `d` gives a body, by identity, written or a program's capability's default
    * ([[MemberTables.orderedBodies]]): the order `d` declares.
    */
  private def orderedOf(unit: Program, d: Trees.SatisfiesDecl): List[(Denotation, Option[Denotation])] =
    for
      s <- unit.typing.toList
      c <- Merges.capOf(s, d).toList
      b <- MemberTables.orderedBodies(unit.symbols, s.members, c, d).distinctBy(_._1)
    yield b

  /** The text of `E066` for a primitive given its own `m`, written or by the default `from`. */
  private def restatement(unit: Program, typeName: String, m: Denotation, from: Option[Denotation]) =
    val by =
      from.fold("")(f => s"; the default of `${unit.symbols(f.owner).name}.${f.name}` would restate its `${m.name}`")
    s"$typeName already satisfies ${unit.symbols.preludeName(m.owner)}$by; add `as X`"

  /** An error at the satisfaction `d`. */
  private def error(code: DiagCode, d: Trees.SatisfiesDecl, msg: String, hint: Option[String] = None) =
    Diagnostic(Severity.Error, code, d.span, msg, hint)

  /** The text of `W112`. */
  private def primitiveMessage(d: Trees.SatisfiesDecl): String =
    val cap = d.capRef match
      case r: Trees.NamedRef => r.name
      case _                 => "the capability"
    s"${d.typeName} satisfies $cap in the whole program, not only where this block is seen; IEEE comparison " +
      "breaks these laws at NaN, where an assumed one is false"

  /** Whether `typeName` is `f32` or `f64`. */
  private def float(typeName: String): Boolean = fixed.typer.Unifier.isFloat(Type.PrimType(typeName))

  /** Whether the order of `t` rests on a declared one: a data type it names, at any depth of its arguments and fields,
    * declares its `eq`, `lt`, `le` or `compare` (`Wrap(r: Rev)` compares by `Rev`'s).
    */
  private def restsOnDeclared(unit: Program, t: Type, declared: Set[SymbolId]): Boolean =
    fixed.typer.Substitution.holdsAny(unit.symbols, t, declared)

  /** Whether `p` is `assume prop transitive`, which assumes a law ([[discharges]]) and is no prop of its own. */
  private def isLawRef(p: Trees.PropDecl): Boolean = p.body match
    case _: Trees.LawRef => true
    case _               => false

  /** The laws each data type of `unit` with a declared `eq`, `lt`, `le` or `compare` discharges (`spec/stdlib.md`
    * §4.7, Rule S4.8.a): a home `T.Eq`, `T.StrictPartialOrd`, `T.PartialOrd` or `T.Ord` per capability it satisfies (`Eq` where it declares
    * its `eq`), whose props are the laws read with `Self` as `T`, at the first such `satisfies` block. A law is
    * `assumed` only where a satisfaction of `T` writes `assume prop <law>`, reported there; the prover decides every
    * other one, and the compiler never assumes one.
    */
  def discharges(unit: Program): List[Home] =
    val laws = lawHomes(unit)
    for
      s <- unit.typing.toList
      (self, at) <- declaredOrders(unit)
      assumed = assumptions(unit, s, at.typeName, self)
      construction = byConstruction(unit, at.typeName)
      l <- laws if l.declares.exists(owes(unit, s, self)) &&
        (l.name != "Eq" || PropTyper.declaresEq(s, self))
    yield
      val props = l.props.filterNot(q => construction((l.name, q.name))).map { q =>
        val written = assumed.get((l.name, q.name))
        q.copy(span = written.getOrElse(at.span), assumed = written.nonEmpty)
      }
      Home(s"${at.typeName}.${l.name}", props, Some(self), Nil, None, l.self)

  /** Whether `self` discharges the laws of `cap`: a data type those of every capability it satisfies; a primitive type
    * only those its program's own blocks reach, since the prelude's (a float's `StrictPartialOrd`) are trusted
    * (`spec/stdlib.md` Rule S4.9.f).
    */
  private def owes(unit: Program, s: fixed.typer.TyperState, self: Type)(cap: SymbolId): Boolean = self match
    case Type.PrimType(name) =>
      lawBlocks(unit, name).exists(d => Merges.capOf(s, d).exists(s.members.closure(_).contains(cap.toInt)))
    case _ => satisfies(unit, self, cap)

  /** `W108` at each `assume prop` of a law that holds by construction ([[byConstruction]]): it needs no assumption. */
  def needless(unit: Program): List[Diagnostic] =
    for
      s <- unit.typing.toList
      (self, at) <- declaredOrders(unit)
      construction = byConstruction(unit, at.typeName)
      ((cap, law), span) <- assumptions(unit, s, at.typeName, self).toList
      if construction((cap, law))
    yield
      val msg = s"prop ${at.typeName}.$cap.$law holds by construction; `assume` is unnecessary"
      Diagnostic(Severity.Warning, DiagCode.W108, span, msg)

  /** The laws of `typeName` that hold by construction, by capability and name: `Ord.consistent` where its `lt` and
    * `le` are read from its `compare`, `PartialOrd.nonStrict` where its `le` is derived from its `lt`. None on a
    * primitive type, whose unwritten `lt` and `le` are the compiler's comparisons (`spec/stdlib.md` Rule S4.9.f).
    */
  private def byConstruction(unit: Program, typeName: String): Set[(String, String)] =
    if fixed.typer.Satisfaction.primitives(typeName) then Set.empty
    else
      val has = bodiesGiven(unit, typeName).keySet
      Set(("Ord", "consistent") -> fromCompare(has), ("PartialOrd", "nonStrict") -> derivesLe(has))
        .collect { case (law, true) => law }

  /** Whether `lt` and `le` are read from `compare`, the members given a body, `has` ([[bodiesGiven]]), holding neither, so
    * that `consistent` follows.
    */
  private def fromCompare(has: Set[String]): Boolean = has("compare") && !has("lt") && !has("le")

  /** Whether `has` holds `lt` and not `le`: `le` is `a == b || a < b`, `nonStrict` by construction. */
  private def derivesLe(has: Set[String]): Boolean = has("lt") && !has("le")

  /** The `satisfies` blocks of `typeName` whose capability reaches the laws ([[reachesLaws]]). */
  private def lawBlocks(unit: Program, typeName: String): List[Trees.SatisfiesDecl] =
    unit.items.collect { case d: Trees.SatisfiesDecl if d.typeName == typeName && reachesLaws(unit, d) => d }

  /** The members `d` writes with a body. */
  private def written(d: Trees.SatisfiesDecl): List[Trees.InstanceMethod] =
    d.mappings.collect { case f: Trees.InstanceMethod if f.body.isDefined => f }

  /** The laws the satisfactions of `typeName` assume (`assume prop transitive`), by capability and law, with the span
    * of each assumption.
    */
  private def assumptions(unit: Program, s: fixed.typer.TyperState, typeName: String, self: Type)
      : Map[(String, String), fixed.source.Span] =
    val written =
      for
        d <- unit.items.collect { case d: Trees.SatisfiesDecl if d.typeName == typeName => d }
        cap <- fixed.typer.Merges.capOf(s, d).toList
        p <- PropDecls.declaredIn(d.mappings)
        law <- p.body match
          case l: Trees.LawRef => PropTyper.law(s, l, cap, self).toOption.toList
          case _               => Nil
      yield law -> p.span
    written.toMap

  /** The laws of the bounds of `p`'s `Self` and binders as premises (`spec/properties.md` Rule P7.2): for each such
    * type that satisfies an order and has no `eq`, `lt`, `le` or `compare` of its own (a type parameter, a
    * bound, a data type whose order is derived), the laws read with `Self` as that type, named after it, `proved`. A
    * data type with a declared one discharges its laws as props of its own ([[discharges]]) and offers those, by their
    * names (`T.StrictPartialOrd.transitive`), with the status each has ([[declaredLaws]]), and so does a type whose order
    * is trusted ([[trusted]]); a type whose derived order rests on such a type offers none.
    */
  private def laws(unit: Program, own: Home, p: Trees.PropDecl): List[Premise] =
    val declared = declaredOrders(unit).collect { case (Type.TypeRef(id, _), _) => id }.toSet ++
      unit.symbols.prelude.values.filter(PropData.trustedOrder(unit, _))

    /** Whether `t`'s laws hold by construction: all of them, or `Eq`'s alone where only its order is declared. */
    def lawful(t: Type, rest: Set[SymbolId]) = named(own, t) && !restsOnDeclared(unit, t, rest) &&
      PropData.sortOf(unit, t).exists(opaque)
    val types = (own.self.toList ++ binderTypes(unit, p)).distinct
    val bound =
      for
        t <- types
        all = lawful(t, declared)
        if all || lawful(t, declaredEqs(unit))
        sort <- PropData.sortOf(unit, t).toOption.toList
        premise <- lawsAt(unit, t)((home, q) => s"${home.name}.${q.name}[${sort.spelling}]")
        if all || premise.name.startsWith("Eq.")
      yield premise.copy(law = true)
    bound ++ types.flatMap(declaredLaws(unit, declared, _))

  /** The laws of the capabilities `t` satisfies, read with `Self` as `t`, each named by `name`. */
  private def lawsAt(unit: Program, t: Type)(name: (Home, Trees.PropDecl) => String): List[Premise] =
    for
      home <- lawHomes(unit) if home.declares.exists(satisfies(unit, t, _))
      q <- home.props
      premise <- translated(unit, name(home, q), q, Ambient(home.self, Some(t)))
    yield premise

  /** The laws `t` discharges where it is a data type with a declared order or one the runtime provides: each read
    * with `Self` as `t` and named as its prop, so that it is offered with that prop's status (Rule P7.2) and a proof
    * that uses an `assumed` one is `assumed`.
    */
  private def declaredLaws(unit: Program, declared: Set[SymbolId], t: Type): List[Premise] = t match
    case Type.TypeRef(id, _) if declared(id) =>
      val eq = unit.typing.exists(PropTyper.declaresEq(_, t))
      lawsAt(unit, t)((home, q) => s"${unit.symbols(id).name}.${home.name}.${q.name}")
        .filter(q => eq || !q.name.startsWith(s"${unit.symbols(id).name}.Eq."))
    case _ => Nil

  /** The substitution of each `Substitutive` type among `p`'s `Self` and binders as a premise (`spec/stdlib.md`
    * §4.7.a; owner's decision of 2026-11-27, "Equality", items 3 to 5): `forall (a: T, b: T) -> a == b implies` `a`
    * and `b` are one value, so that every function agrees on them. Offered at a data type that has it and rests on no
    * declared `Eq`, at any depth: a declared one holds for the functions that carry its prop,
    * not for a field read in the package (item 5). At every type parameter or bound that has it (owner's decision of
    * 2026-12-01, evening, item 6): the check of the readers (`E109`) covers the derived ones too, but for a unit where
    * a declared one lets generic code reach its structure through a derived member taking a function, which no prop
    * states (`Substitution.unchecked`); there the premise is withheld *(author's choice)*.
    */
  private def substitution(unit: Program, own: Home, p: Trees.PropDecl): List[Premise] =
    val generic = !unit.typing.exists(fixed.typer.Substitution.unchecked(_, unit.items))
    for
      t <- (own.self.toList ++ binderTypes(unit, p)).distinct
      if named(own, t) && (generic || concrete(unit, t))
      premise <- substitutive(unit, t)
    yield premise

  /** The types whose `eq` a satisfaction writes. */
  private def declaredEqs(unit: Program): Set[SymbolId] =
    unit.typing.toList.flatMap(_.declaredEq).collect { case Type.TypeRef(id, _) => id }.toSet

  /** The substitution of `t` as a premise, where `t` has `Substitutive` and rests on no declared `Eq`; at a data type
    * both ways, since its derived `==` compares fields alike: `(a == b) == (a is b)`.
    */
  private def substitutive(unit: Program, t: Type): Option[Premise] =
    for
      cap <- unit.symbols.prelude.get("Substitutive")
      if satisfies(unit, t, cap) && !restsOnDeclared(unit, t, declaredEqs(unit))
      sort <- PropData.sortOf(unit, t).toOption if opaque(sort)
    yield
      val (a, b) = (Term.Var("a"), Term.Var("b"))
      val (same, one) = (PropBody.equal(sort, List(a, b)), Formula.Cmp(CmpOp.Eq, a, b))
      val body = if concrete(unit, t) then Formula.Iff(same, one) else Formula.Implies(same, one)
      val defines = Option.when(concrete(unit, t))(PropBody.operator(sort, CmpOp.Eq))
      Premise(s"Substitutive[${sort.spelling}]", Formula.All(List("a" -> sort, "b" -> sort), body), Nil, true, defines)

  /** Whether `==` on the data type `t` is identity. */
  private[props] def identical(unit: Program, t: Type): Boolean =
    concrete(unit, t) && substitutive(unit, t).nonEmpty

  /** The definitions a law of a declared order of `self` reads its operators by (`spec/stdlib.md` Rule S4.8.a): the
    * bodies of its `eq`, `lt` and `le` ([[definitions]]), and its derived `==` as identity ([[substitutive]]).
    */
  def ofLaw(unit: Program, self: Type): List[Premise] =
    definitions(unit, self) ++ substitutive(unit, self)

  /** The laws of each type whose order is trusted ([[PropData.trustedOrder]]), where a prop of `unit` names the type: a home
    * `BigDecimal.StrictPartialOrd`, `BigDecimal.PartialOrd` or `BigDecimal.Ord` whose laws are `assumed` and never sent
    * to the prover, which does not read these bodies of `compare`. `modes/decimal_laws` checks them against `==` over
    * hostile texts (`spec/stdlib.md` Rule S4.15.d; owner's decision of 2026-12-01, evening, item 7).
    */
  def trusted(unit: Program): List[Home] =
    val named = PropDecls.homes(unit.items).flatMap(_._3).flatMap(p => Trees.subtrees(Props.body(unit, p)))
      .flatMap(unit.typeOf).flatMap(PropData.dataTypesOf(unit, _)).toSet
    for
      id <- named.toList.filter(PropData.trustedOrder(unit, _)).sortBy(_.toInt)
      self = Members.declaredSelf(unit.symbols, id)
      l <- lawHomes(unit) if l.name != "Eq" && l.declares.exists(satisfies(unit, self, _))
    yield
      val name = unit.symbols(id).name
      Home(s"$name.${l.name}", l.props.map(_.copy(assumed = true)), Some(self), Nil, None, l.self, Some(trustedReason))

  /** Why the laws of a trusted order are `assumed`. */
  val trustedReason = "trusted: the prelude's compare and ==, checked by modes/decimal_laws"

  /** Whether `t` is a data type, not a type parameter or a bound. */
  private[props] def concrete(unit: Program, t: Type): Boolean = t match
    case Type.TypeRef(id, _) => PropData.isData(unit, id)
    case _                   => false

  /** A sort of values compared by a predicate: not an integer or `bool`. */
  private[props] def opaque(sort: Sort): Boolean = sort match
    case _: IntSort => false
    case _          => true

  /** Whether `t` is the prop's `Self` or a named type: an anonymous bound's sort is `Self` too. */
  private def named(own: Home, t: Type): Boolean = own.self.contains(t) ||
    (t match
      case _: Type.TypeRef => true
      case _               => false)

  /** `q` read under `ambient` as a hypothesis named `name`, where the prover can translate it, with the functions it
    * binds as `functions`; the variables `free` are quantified with the body's binders.
    */
  private def translated(
      unit: Program,
      name: String,
      q: Trees.PropDecl,
      ambient: Ambient,
      free: List[(String, Sort)] = Nil,
      functions: Map[String, Passed] = Map.empty
  ): Option[Premise] =
    val tree = Props.body(unit, q)
    val premise =
      for
        body <- PropBody.lowered(unit, tree, ambient, free = free, chosen = functions)
        premise <- stated(unit, name, List(tree -> ambient), Formula.All(body.vars, body.value))
      yield premise
    premise.toOption

  /** The premise `name` that `formula` is, read of `trees`, where the prover can translate it. */
  private[props] def stated(unit: Program, name: String, trees: List[(Tree, Ambient)], formula: Formula)
      : Either[String, Premise] =
    for
      shapes <- Prover.all(trees.map(PropData.shapes(unit, _, _)))
      data = shapes.flatMap(_.values).distinctBy(_.name).sortBy(_.name)
      _ <- readable(formula, data)
    yield Premise(name, formula, data)

  /** Whether the prover can translate `formula`, or [[Induction]] read it. */
  private def readable(formula: Formula, data: List[DataSort]): Either[String, Unit] =
    if returnsData(formula) then Right(())
    else Prover.translates(Obligation(Nil, List(formula), Formula.Lit(true), data))

  /** Whether `f` has a call that returns a data value ([[Obligation.returnsData]]). */
  def returnsData(f: Formula): Boolean = Prover.formulaTerms(f).exists(Obligation.returnsData)

  /** The sort of `self` where `q` is an invariant of the data type `h` declares, written with `self` (`prop pos:
    * self.k > 0`): it holds of every value of the type, as `forall (d: Self) -> d.k > 0` does (Rule P3.2), so `self`
    * is quantified in the premise.
    */
  private def invariantSelf(unit: Program, h: Home, q: Trees.PropDecl, at: Ambient): Option[Sort] = q.body match
    case _: Trees.ForallExpr                                                                           => None
    case _ if h.declares.exists(PropData.isData(unit, _)) && fixed.typer.Invariants.ofValue(q, h.name) =>
      at.to.flatMap(PropData.sortOf(unit, _).toOption)
    case _ => None

  /** The premises `p` of `own` may use, each translated. */
  def of(
      unit: Program,
      own: Home,
      p: Trees.PropDecl,
      all: List[Home]
  ): List[Premise] =
    val bound =
      if own.law then if own.tag then laws(unit, own, p) else Nil
      else laws(unit, own, p) ++ substitution(unit, own, p) ++ equalities(unit, own, p)
    if !useful(unit, p) then bound
    else
      val types = (own.self.toList ++ Trees.subtrees(Props.body(unit, p)).flatMap(unit.typeOf))
        .flatMap(PropData.within(unit, _)).distinct
      val named = types.map(_.sym).toSet
      val related =
        all.filter(h => h.declares.exists(d => own.caps.contains(d) || named.contains(d)) || ofNamed(h, named))
      (for
        h <- (related :+ own).distinct
        q <- h.props if !(q eq p) && useful(unit, q)
        at <- places(unit, h, own, types)
        premise <-
          translated(unit, s"${h.name}.${q.name}", q, at, invariantSelf(unit, h, q, at).map("self" -> _).toList)
      yield premise) ++ bound

  /** What `Self` is in the props of `h` as premises of a prop of `own` that names the data types `types`: a data type at
    * each list of arguments that it has there, since an invariant holds at every one (Rule P3.2.a).
    */
  private def places(unit: Program, h: Home, own: Home, types: List[Type.TypeRef]): List[Ambient] =
    types.filter(t => h.declares.contains(t.sym)) match
      case Nil => List(Ambient(h.self, if h.declares.exists(own.caps.contains) then own.self else h.self))
      case at  => at.map(t => Ambient(h.self, Some(t), unit.symbols.argumentsOf(t.sym, t.args)))

  /** The props whose statements a proof of `p` by induction may use beside its premises (Rule P7.2.d): the other laws
    * that the satisfactions of its type, or of the types of its binders, discharge, and the other props at the top
    * level, those that bind functions once for each choice of the functions that the calls of `p` are given (`found`).
    */
  def beside(
      unit: Program,
      all: List[Home],
      own: Home,
      p: Trees.PropDecl,
      found: PropFunctions.Found
  ): List[Premise] =
    val of = if own.law then own.self.toList else binderTypes(unit, p)
    for
      h <- all.filter(h => h.law && h.self.exists(of.contains) || h.name.isEmpty)
      q <- h.props if !(q eq p) && (h != own || q.name != p.name)
      ambient = Ambient(h.typedSelf, h.self)
      (functions, more) <- PropFunctions.choices(Props.body(unit, q), PropBody.Env(unit, ambient, found = found))
      premise <- translated(unit, PropDecls.named(h.name, q), q, ambient, more, functions)
    yield premise

  /** The types of the binders of every `forall` in `p`'s body. */
  private def binderTypes(unit: Program, p: Trees.PropDecl): List[Type] =
    Trees.subtrees(Props.body(unit, p)).collect { case f: Trees.ForallExpr => f.binders }.flatten.flatMap(unit.typeOf)

  /** Whether `p` can say anything about another prop's values: its body names a call, a constructor or a data value. */
  private def useful(unit: Program, p: Trees.PropDecl): Boolean =
    Trees.subtrees(Props.body(unit, p)).exists {
      case _: Trees.Apply | _: Trees.MethodCall | _: Trees.StaticCall => true
      case t => unit.typeOf(t).exists(PropData.dataTypesOf(unit, _).nonEmpty)
    }

  /** The status of each prop by name (Rule P7.7): the weakest of its own result and of every premise its proof rests
    * on, in the order open < `assumed` < `proved`; an `assume prop` is never below `assumed` unless it is refuted
    * (`failed`). The least fixed point, so that props that would rest on each other prove nothing of each other.
    * `known` are the statuses of premises that are no prop of the unit (the laws of bounds).
    */
  def weaken(
      props: List[(String, Boolean, Result, List[String])],
      known: Map[String, PropStatus] = Map.empty
  ): Map[String, PropStatus] =
    val own = known ++ props.map((n, assumed, r, _) => n -> PropStatus.of(r, assumed)).toMap
    val floor = known ++ props.map {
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
