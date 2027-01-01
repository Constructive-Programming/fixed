package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.SymbolId

/** The places where a program reads the structure of a data type `data` that declares its `Eq` and satisfies
  * `Substitutive` (`spec/stdlib.md` Rule S4.7.b; owner's decision of 2026-12-01, evening, item 6, as the coordinator
  * amended it): a field read on a value of the type, a `match` on one, a pattern that takes one apart, a `let` that
  * does, and its derived `fold`, wherever it stands. A read is found by its site, not by the types of a function's
  * parameters, so a read on a call's result, inside a lambda or in generic code is one too.
  */
object ReadSites:

  /** A read: the key of the function or member it stands in (`fn:f`, or `member:<id>` for the member of a capability
    * that a body of the type defines, by its identity, Rule 6.2.a; another owner's reads are all loose) and its name,
    * where, the parameter of that owner it reads, if it reads one of the owner's own parameters outside any lambda,
    * nested function and default, and whether the owner's row performs an effect.
    */
  final case class Site(
      key: String,
      owner: String,
      span: fixed.source.Span,
      param: Option[String],
      effects: Boolean = false
  )

  /** Every read of `data`'s structure in `items` but in the type's own `eq` (the one `==` runs) and, where it
    * satisfies `PartialOrd`, its own `lt`, `le` and `compare` ([[Substitution]]): in a top-level function, a member of
    * any satisfaction (instance or static), and a capability's default body.
    */
  def of(s: TyperState, items: List[Tree], data: SymbolId): List[Site] =
    val name = s.symbols(data).name
    val walked = Walked(s, data)
    val lawful = if Substitution.has(s, data, "PartialOrd") then Set("eq", "lt", "le", "compare") else Set("eq")
    def loose(owner: String, m: Trees.FnLike) = walked(Owner(owner, owner, Set.empty, false), m)
    items.flatMap {
      case f: Trees.FnDecl =>
        walked(Owner(s"fn:${f.name}", f.name, f.params.map(_.name).toSet, rowOf(s, f.name)), f)
      case d: Trees.SatisfiesDecl =>
        val own = if d.typeName == name && ofLadder(s, d) then lawful else Set.empty[String]
        d.mappings.collect { case m: Trees.FnLike if m.body.isDefined && !own(m.name) => m }.flatMap {
          case m: Trees.InstanceMethod if d.typeName == name =>
            Substitution.defined(s, d, m.name).fold(loose(s"${d.typeName}.${m.name}", m)) { member =>
              val params = m.params.map(_.name).toSet + "self"
              walked(Owner(s"member:${member.id}", m.name, params, performs(s, member.info)), m)
            }
          case m => loose(s"${d.typeName}.${m.name}", m)
        }
      case c: Trees.CapDecl =>
        c.body.collect { case m: Trees.FnLike if m.body.isDefined => m }.flatMap(m => loose(s"${c.name}.${m.name}", m))
      case _ => Nil
    }

  /** An owner of reads: its key, its name, the parameters it may read through, and whether its row performs an effect.
    */
  final private case class Owner(key: String, name: String, params: Set[String], effects: Boolean)

  /** The reads of a member's body and its parameters' defaults (always loose), through the owner's parameters that no
    * binder of its body hides.
    */
  final private case class Walked(s: TyperState, data: SymbolId):
    def apply(o: Owner, m: Trees.FnLike): List[Site] =
      val body = m.body.toList
      val walk = Walk(s, data, o, body.foldLeft(o.params)((ps, b) => shadowed(ps, b)))
      (body.flatMap(walk.sites(_, inner = false)) ++ m.params.flatMap(_.default).flatMap(walk.sites(_, inner = true)))
        .map(_.copy(effects = o.effects))

  /** Whether the top-level function `name` performs an effect. */
  private def rowOf(s: TyperState, name: String): Boolean =
    s.symbols.scope.get(name).map(s.symbols(_)).exists(d => d.kind == fixed.core.SymKind.Fn && performs(s, d.info))

  /** Whether a row performs an effect; a row variable counts as one. */
  private def performs(s: TyperState, info: fixed.core.Type): Boolean = info match
    case fixed.core.Type.ArrowType(_, _, fx) => !s.symbols.silent(fx)
    case _                                   => false

  /** Whether `d` is a block of `Eq` or an order of the prelude, whose `eq`, `lt`, `le` and `compare` are what the
    * operators run.
    */
  private def ofLadder(s: TyperState, d: Trees.SatisfiesDecl): Boolean =
    Merges.capOf(s, d).exists(c => MemberTables.ladder.exists(_._1 == s.symbols.preludeName(c)))

  /** `names` without those a binder of `body` (a pattern, a lambda's or a nested function's parameter) takes. */
  private def shadowed(names: Set[String], body: Tree): Set[String] =
    names -- Trees.subtrees(body).flatMap {
      case Trees.BinderPat(n, _)  => List(n)
      case l: Trees.LambdaExpr    => l.params.map(_.name)
      case f: Trees.FnDecl        => f.name :: f.params.map(_.name)
      case Trees.LetExpr(p, _, _) => Trees.subtrees(p).collect { case Trees.BinderPat(n, _) => n }
      case _                      => Nil
    }

  /** The walk of one owner's body, with the parameters it may read through. */
  final private case class Walk(s: TyperState, data: SymbolId, o: Owner, params: Set[String]):
    private def site(span: fixed.source.Span, param: Option[String]) = Site(o.key, o.name, span, param)

    private def typed(t: Tree) = s.typeOf(t).exists(Substitution.isData(_, data))

    /** The parameter `e` is, where it is one and the read is not inside a lambda or nested function. */
    private def param(e: Tree, inner: Boolean): Option[String] = e match
      case Trees.Ident(n, _) if !inner && params(n) => Some(n)
      case _                                        => None

    /** The reads of `t`. A lambda's parameter default is not typed, so the check cannot see what it reads: each is a
      * loose read (narrow and sound).
      */
    def sites(t: Tree, inner: Boolean): List[Site] = t match
      case l: Trees.LambdaExpr =>
        l.params.flatMap(_.default).map(d => site(d.span, None)) ++ sites(l.body, inner = true)
      case f: Trees.FnDecl => (f.params.flatMap(_.default) ++ f.body.toList).flatMap(sites(_, inner = true))
      case c: Trees.MethodCall if typed(c.receiver) && structural(c) =>
        site(c.span, param(c.receiver, inner)) :: Trees.children(t).flatMap(sites(_, inner))
      case m: Trees.MatchExpr if typed(m.scrutinee) =>
        val here = site(m.span, param(m.scrutinee, inner))
        here :: sites(m.scrutinee, inner) ++ m.cases.flatMap(k => taken(k.pattern) ++ caseRest(k, inner))
      case l @ Trees.LetExpr(_: Trees.BinderPat, _, _) => Trees.children(l).flatMap(sites(_, inner))
      case l: Trees.LetExpr if typed(l.init)           =>
        site(l.span, param(l.init, inner)) :: sites(l.init, inner) ++ taken(l.pattern)
      case p if pattern(p) => List(site(p.span, None))
      case _               => Trees.children(t).flatMap(sites(_, inner))

    /** A case of a `match` on the type: its guard and body. */
    private def caseRest(k: Trees.MatchCase, inner: Boolean): List[Site] =
      k.guard.toList.flatMap(sites(_, inner)) ++ sites(k.body, inner)

    /** The pattern of a case of a `match` on the type: the top level takes the scrutinee apart (its own site), a
      * deeper pattern of the type another value.
      */
    private def taken(p: Tree): List[Site] = p match
      case _ if pattern(p)      => Trees.children(p).flatMap(patterns(_))
      case Trees.OrPat(l, r, _) => taken(l) ++ taken(r)
      case _                    => patterns(p)

    private def patterns(p: Tree): List[Site] =
      Trees.subtrees(p).filter(pattern).map(q => site(q.span, None))

    private def pattern(p: Tree): Boolean = p match
      case _: Trees.DataVariantPat | _: Trees.StructDestructurePat => typed(p)
      case _                                                       => false

    private def structural(c: Trees.MethodCall): Boolean = s.types.resolution(c).exists {
      case _: Resolution.Field | _: Resolution.DerivedFold => true
      case _                                               => false
    }
