package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Denotation, SymKind, SymbolId, SymbolTable, Type}
import fixed.util.mapAccum

/** The satisfactions that dependency packages export (`spec/compilation_model.md` Rule CM7.1). In the source an
  * interface stands for, such a satisfaction lists the members the package gives a body, without the bodies.
  */
object Imports:

  /** One of package `pkg`: `self` satisfies `cap`, as `decl` declares it. */
  final case class Satisfied(pkg: String, self: Type, cap: SymbolId, args: List[Type], decl: Trees.SatisfiesDecl):

    /** The members the package gives a body, each with its declaration here. */
    def members(tables: MemberTables): List[(Denotation, Trees.FnLike)] =
      decl.mappings.collect { case f: Trees.FnLike => f }.flatMap { f =>
        tables.definedBy(cap, MemberTables.kindOf(f), f.name).take(1).map(_.member -> f)
      }

  def satisfactions(symbols: SymbolTable, modules: Map[String, List[Tree]]): List[Satisfied] =
    for
      (pkg, items) <- modules.toList
      case d @ Trees.SatisfiesDecl(typeName, Trees.CapRef(capName, _, _), _, _) <- items
      self = symbols.modules.get(pkg).flatMap(_.get(typeName)).orElse(symbols.prelude.get(typeName))
        .fold(Type.PrimType(typeName))(Type.TypeRef(_, Nil))
      (cap, args) <- symbols.satisfactionsOf(self).collectFirst {
        case Type.CapRef(c, as, _) if symbols(c).name.stripPrefix("prelude.") == capName => c -> as
      }.toList
    yield Satisfied(pkg, self, cap, args, d)

  /** The capabilities of dependency packages that a satisfaction among `items` reaches, each with its package and the
    * props it states of every type that satisfies it (`spec/properties.md` Rule P7.7.a). A prop that the capability
    * assumes is none: it is trusted for every type.
    */
  def laws(s: TyperState, modules: Map[String, List[Tree]], items: List[Tree]): List[Laws] =
    lazy val reached = items.collect { case d: Trees.SatisfiesDecl => d }.flatMap(Merges.capOf(s, _))
      .flatMap(s.members.closure(_)).toSet
    for
      (pkg, decls) <- modules.toList
      case d: Trees.CapDecl <- decls
      props = fixed.prover.Props.declaredIn(d.body).filterNot(_.assumed) if props.nonEmpty
      cap <- s.symbols.modules.get(pkg).flatMap(_.get(d.name)).toList if reached(cap.toInt)
    yield Laws(pkg, cap, d, props)

  /** The props that `cap` of package `pkg` states, among them those the importer cannot read (`unread`, by name). */
  final case class Laws(
      pkg: String,
      cap: SymbolId,
      decl: Trees.CapDecl,
      props: List[Trees.PropDecl],
      unread: Set[String] = Set.empty
  )

  /** `s` with the props of `s.imported` typed, in the scope of the package that states them. One that names what its
    * package does not export has an error here, which is dropped, and is `unread`.
    */
  def typed(s: TyperState): TyperState =
    val (done, imported) = mapAccum(s, s.imported) { (si, l) =>
      val scope = si.symbols.prelude ++ si.symbols.modules.getOrElse(l.pkg, Map.empty)
      l.props.foldLeft((si, l)) { case ((sj, lj), p) =>
        val next = PropTyper.capProps(sj.copy(symbols = sj.symbols.copy(scope = scope)), l.decl.copy(body = List(p)))
        if next.errors > sj.errors then (sj, lj.copy(unread = lj.unread + p.name)) else (next, lj)
      }
    }
    done.copy(symbols = done.symbols.copy(scope = s.symbols.scope), imported = imported)

  val memberPrefix = "$member$"

  /** The name under which a package exports the body of `member` for the type named `self`. */
  def exportName(symbols: SymbolTable, self: String, member: Denotation): String =
    val cap = Some(symbols.preludeName(member.owner)).filter(_.nonEmpty).fold(symbols(member.owner).name)("std." + _)
    val static = if member.kind == SymKind.StaticMethod then "Self." else ""
    s"$memberPrefix$self$$$cap$$$static${member.name}"
