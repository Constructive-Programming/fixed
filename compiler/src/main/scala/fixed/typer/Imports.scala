package fixed.typer

import fixed.ast.{Tree, Trees}
import fixed.core.{Denotation, SymKind, SymbolId, SymbolTable, Type}

/** The satisfactions that dependency packages export (`spec/compilation_model.md` Rule CM7.1). In the source an
  * interface stands for, such a satisfaction lists the members the package gives a body, without the bodies.
  */
object Imports:

  /** One of package `pkg`: `self` satisfies `cap`, as `decl` declares it. */
  final case class Satisfied(pkg: String, self: Type, cap: SymbolId, args: List[Type], decl: Trees.SatisfiesDecl):

    /** The members the package gives a body, each with its declaration here. */
    def members(tables: MemberTables): List[(Denotation, Trees.FnLike)] =
      decl.mappings.collect { case f: Trees.FnLike => f }.flatMap { f =>
        val kind = f match
          case _: Trees.StaticMethod => SymKind.StaticMethod
          case _                     => SymKind.Method
        tables.definedBy(cap, kind, f.name).take(1).map(_.member -> f)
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

  val memberPrefix = "$member$"

  /** The name under which a package exports the body of `member` for the type named `self`. */
  def exportName(symbols: SymbolTable, self: String, member: Denotation): String =
    val cap = Some(symbols.preludeName(member.owner)).filter(_.nonEmpty).fold(symbols(member.owner).name)("std." + _)
    val static = if member.kind == SymKind.StaticMethod then "Self." else ""
    s"$memberPrefix$self$$$cap$$$static${member.name}"
