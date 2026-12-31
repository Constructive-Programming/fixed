package fixed.typer

import scala.collection.mutable

import fixed.ast.*
import fixed.core.{SymKind, SymbolId, Type}
import fixed.typer.Totality.{Code, Node}

/** The closed concrete data or primitive types behind values whose static type is an erased
  * capability bound or a type parameter: constructors, function results, branches, blocks, and
  * generic forwarding. `None` when the possible types are not known, so callers keep every body.
  */
final private[typer] class TotalityConcrete(
    s: TyperState,
    codes: mutable.ArrayBuffer[Code],
    matching: (Type, Type) => List[(SymbolId, Type)],
    closed: Type => Boolean
):
  private val symbols = s.symbols

  final private case class Ctx(
      c: Code,
      locals: Map[String, Set[Type]],
      bound: Set[String],
      nested: Map[String, SymbolId],
      sub: Map[SymbolId, Type],
      seen: Set[Node],
      depth: Int
  ):
    def next: Ctx = copy(depth = depth - 1)

  /** The concrete types `x` may be at run time under `c`'s instantiation. */
  def possible(
      c: Code,
      x: Tree,
      locals: Map[String, Set[Type]],
      bound: Set[String]
  ): Option[Set[Type]] =
    possibleTypes(x, Ctx(c, locals, bound, Map.empty, Map.empty, Set.empty, 16))

  /** The concrete data and primitive types `x` may be at run time. */
  def concretePossible(code: Code, expr: Tree, vars: Map[String, Set[Type]], names: Set[String]): List[Type] =
    possible(code, expr, vars, names).toList.flatten.flatMap(concreteType).distinct

  private def typeAtWith(c: Code, x: Tree, sub: Map[SymbolId, Type]): Option[Type] =
    val all = c.at ++ sub
    s.typeOf(x).map(t => if all.isEmpty then t else t.substituted(all))

  /** A closed concrete data or primitive type: a value's runtime type, retaining its arguments. */
  private def concreteType(t: Type): Option[Type] =
    if closed(t) then
      t match
        case p: Type.PrimType                                        => Some(p)
        case Type.TypeRef(id, _) if symbols(id).kind == SymKind.Data => Some(t)
        case _                                                       => None
    else None

  private def mergeTypes(a: Option[Set[Type]], b: Option[Set[Type]]): Option[Set[Type]] =
    (a, b) match
      case (Some(x), Some(y)) => Option(x ++ y).filter(_.nonEmpty)
      case _                  => None

  private def possibleTypes(x: Tree, ctx: Ctx): Option[Set[Type]] =
    if ctx.depth < 0 then None
    else
      val bare = Trees.bare(x)
      val static = typeAtWith(ctx.c, bare, ctx.sub).flatMap(concreteType)
        .orElse(typeAtWith(ctx.c, x, ctx.sub).flatMap(concreteType))
      static match
        case Some(t) => Some(Set(t))
        case None    =>
          bare match
            case Trees.Ident(n, _)       => ctx.locals.get(n).filter(_.nonEmpty)
            case Trees.Apply(f, args, _) => callTypes(f, args, ctx.next)
            case sc: Trees.StaticCall    => staticCallTypes(sc, Nil, ctx.next)
            case m: Trees.MethodCall     => methodTypes(m, ctx.next)
            case Trees.Pipe(lhs, rhs, _) =>
              val (f, args) = rhs match
                case Trees.Apply(f, args, _) => (f, lhs :: args)
                case other                   => (other, List(lhs))
              callTypes(f, args, ctx.next)
            case Trees.Ascribed(e, _, _)  => possibleTypes(e, ctx.next)
            case Trees.Block(stmts, _)    => blockTypes(stmts, ctx.next)
            case Trees.DoExpr(stmts, _)   => blockTypes(stmts, ctx.next)
            case Trees.IfExpr(_, a, b, _) =>
              mergeTypes(possibleTypes(a, ctx.next), possibleTypes(b, ctx.next))
            case Trees.MatchExpr(_, cases, _) =>
              cases
                .foldLeft(Option(Set.empty[Type])) { (acc, k) =>
                  val names = patternNames(k.pattern)
                  val inner = ctx.copy(
                    locals = ctx.locals -- names,
                    bound = ctx.bound ++ names,
                    nested = ctx.nested -- names
                  )
                  mergeTypes(acc, possibleTypes(k.body, inner.next))
                }
                .filter(_.nonEmpty)
            case Trees.ReturnClause(_, body, _) => possibleTypes(body, ctx.next)
            case _                              => None

  private def blockTypes(stmts: List[Tree], ctx: Ctx): Option[Set[Type]] =
    def go(
        rest: List[Tree],
        loc: Map[String, Set[Type]],
        bnd: Set[String],
        nested: Map[String, SymbolId],
        last: Option[Set[Type]]
    ): Option[Set[Type]] =
      rest match
        case Nil        => last
        case st :: tail =>
          val sub = ctx.copy(locals = loc, bound = bnd, nested = nested)
          st match
            case Trees.LetExpr(p, init, _) =>
              val names = patternNames(p)
              val values = possibleTypes(init, sub)
              val loc1 = p match
                case Trees.BinderPat(n, _) => values.filter(_.nonEmpty).fold(loc - n)(ts => loc + (n -> ts))
                case _                     => loc -- names
              go(tail, loc1, bnd ++ names, nested -- names, None)
            case Trees.DoBind(p, init, _) =>
              val names = patternNames(p)
              val _ = possibleTypes(init, sub)
              go(tail, loc -- names, bnd ++ names, nested -- names, None)
            case f: Trees.FnDecl =>
              val nested1 = s.types.resolution(f).collect { case Resolution.NestedFn(id) => id }
                .fold(nested)(id => nested + (f.name -> id))
              go(tail, loc - f.name, bnd + f.name, nested1, None)
            case other =>
              go(tail, loc, bnd, nested, possibleTypes(other, sub))
    go(stmts, ctx.locals, ctx.bound, ctx.nested, None)

  private def functionCode(f: SymbolId): Option[Code] =
    codes
      .find {
        case Code(Node.Fn(id, at), _, _, _, _) => id == f && at.isEmpty
        case _                                 => false
      }
      .orElse(codes.find(_.sig == f))

  private def callTypes(f: Tree, args: List[Tree], ctx: Ctx): Option[Set[Type]] =
    Trees.bare(f) match
      case Trees.Ident(name, _) =>
        val target = ctx.nested.get(name).orElse(
          Option.when(!ctx.bound.contains(name))(
            symbols.scopeFor(ctx.c.prelude).get(name).filter(symbols(_).kind == SymKind.Fn)
          ).flatten
        )
        target.flatMap(id => functionCode(id).flatMap(fn => returnTypes(fn, args, ctx.next)))
      case sc: Trees.StaticCall => staticCallTypes(sc, args, ctx.next)
      case _                    => None

  /** The concrete types a call of `fnCode` with `args` from `caller` may return through its body. */
  private def returnTypes(fnCode: Code, args: List[Tree], caller: Ctx): Option[Set[Type]] =
    if caller.depth < 0 || caller.seen.contains(fnCode.node) then None
    else
      fnCode.fn.body.flatMap { body =>
        val sig = symbols(fnCode.sig)
        val params = Members.paramTypes(sig.info)
        val actualArgs = if sig.kind == SymKind.Method then args.drop(1) else args
        val found = mutable.Map.empty[SymbolId, mutable.Set[Type]]
        val paramLocals = mutable.Map.empty[String, Set[Type]]
        params.zip(actualArgs).foreach { (p, arg) =>
          val inferred = possibleTypes(arg, caller.next)
          val actual = inferred.filter(_.nonEmpty).toList.flatten
          val actuals = if actual.nonEmpty then actual else typeAtWith(caller.c, arg, caller.sub).toList
          actuals.foreach(a => matching(p, a).foreach((q, t) => found.getOrElseUpdate(q, mutable.Set.empty) += t))
        }
        fnCode.params.zip(args).foreach { (name, arg) =>
          possibleTypes(arg, caller.next).filter(_.nonEmpty).foreach(ts => paramLocals(name) = ts)
        }
        val own = found.collect { case (q, ts) if ts.size == 1 && ts.forall(closed) => q -> ts.head }.toMap
        val next = Ctx(
          fnCode,
          paramLocals.toMap,
          fnCode.params.toSet,
          caller.nested,
          fnCode.at ++ own,
          caller.seen + fnCode.node,
          caller.depth - 1
        )
        possibleTypes(body, next)
      }

  private def staticCallTypes(sc: Trees.StaticCall, args: List[Tree], ctx: Ctx): Option[Set[Type]] =
    s.types.qualified(sc).flatMap(m => methodTypes(m, ctx)).orElse(
      s.types.resolution(sc).collect { case Resolution.CapMember(_, m) =>
        methodResults(s.members.identity(m), args ++ sc.args.getOrElse(Nil), ctx)
      }.flatten
    )

  /** The data type that a call `sc` of a member which returns `Self` builds: the type it runs on. */
  def builtBy(sc: Trees.StaticCall): Option[Type] =
    s.types.resolution(sc).collect { case Resolution.CapMember(_, m) => symbols(m).info }.collect {
      case Type.ArrowType(_, _: Type.SelfType, _) => s.typeOf(sc)
    }.flatten.filter {
      case Type.TypeRef(d, _) => symbols(d).kind == SymKind.Data
      case _                  => false
    }

  private def methodTypes(m: Trees.MethodCall, ctx: Ctx): Option[Set[Type]] =
    s.types.resolution(m).collect { case Resolution.CapMember(_, id) =>
      val on = typeAtWith(ctx.c, m.receiver, ctx.sub).collect {
        case Type.TypeRef(d, _) if symbols(d).kind == SymKind.Data => Type.TypeRef(d, Nil)
        case p: Type.PrimType                                      => p
      }
      methodResults(s.members.identity(id), m.receiver :: m.args.getOrElse(Nil), ctx, on)
    }.flatten

  /** What the bodies of member `id` may return: of each type's, or, on a value of a known type, `on`, of its own or else
    * the default. With all of them, the time would grow with the paths through the types that call each other's.
    */
  private def methodResults(id: SymbolId, args: List[Tree], ctx: Ctx, on: Option[Type] = None): Option[Set[Type]] =
    val own = codes.toList.filter { case Code(Node.Body(h, `id`, _), _, _, _, _) => on.forall(_ == h); case _ => false }
    val defaults = codes.toList.filter {
      case Code(Node.Default(m), _, _, _, _) => m == id || s.members.identity(m) == id
      case _                                 => false
    }
    val bodies = if on.isDefined && own.nonEmpty then own else own ++ defaults
    bodies.foldLeft(Option(Set.empty[Type]))((all, b) => all.flatMap(ts => returnTypes(b, args, ctx.next).map(ts ++ _)))
      .filter(_.nonEmpty)

  /** The type of a data constructor call `D.V(...)` in `c`, when `sc` names one. */
  def constructorType(c: Code, sc: Trees.StaticCall): Option[Type] =
    dataType(symbols.scopeFor(c.prelude), sc.qualifier).flatMap {
      case Type.TypeRef(d, _) if symbols.variantsOf(d).exists(_.name == sc.method) =>
        typeAtWith(c, sc, Map.empty).filter {
          case Type.TypeRef(id, _)  => id == d
          case Type.Layer(id, _, _) => id == d
          case _                    => false
        }
      case _ => None
    }

  /** The data type `name` names in `visible`, at no arguments. */
  def dataType(visible: Map[String, SymbolId], name: String): Option[Type] =
    visible.get(name).collect { case id if symbols(id).kind == SymKind.Data => Type.TypeRef(id, Nil) }

  /** Whether the typer left `x` unread: untyped, or holding a struct literal, which it types `Never` (`T005`). */
  def unreadable(x: Tree): Boolean =
    s.typeOf(x).forall(_.contains(Type.NeverType)) ||
      Trees.subtrees(x).exists { case _: Trees.StructLit => true; case _ => false }

  /** The types that write a body for `member`. */
  def bodiesOf(member: SymbolId): List[Type] =
    val id = s.members.identity(member)
    codes.toList.collect { case Code(Node.Body(h, `id`, _), _, _, _, _) => h }

  /** The members named `name` that a call the typer left unresolved may be: a derived one, or one with a body. */
  def membersNamed(name: String): List[SymbolId] =
    derivedNamed(name) ++ codes.toList.collect {
      case Code(Node.Body(_, m, _), _, _, _, _) if symbols(m).name == name => m
      case Code(Node.Default(m), _, _, _, _) if symbols(m).name == name    => m
    }.filter(m => symbols(m).kind != SymKind.Fn)

  /** The derived members (`show`, `eq` and the order's) named among `names`. */
  def derivedNamed(names: String*): List[SymbolId] = (("Show" -> "show") :: MemberTables.ladder)
    .filter(p => names.contains(p._2)).flatMap(preludeMember)

  /** `FromInteger`'s static `fromI64`, which an integer literal calls at its type (through `Numeric`). */
  lazy val fromI64: Option[SymbolId] =
    symbols.prelude.get("FromInteger").flatMap(s.members.lookup(_, SymKind.StaticMethod, "fromI64").headOption)
      .map(_.member.id)

  def preludeMember(cap: String, member: String): Option[SymbolId] =
    symbols.prelude.get(cap).flatMap(c => s.members.lookup(c, SymKind.Method, member).headOption).map(_.member.id)

  /** The names a pattern binds. */
  def patternNames(p: Tree): Set[String] =
    Trees.subtrees(p).flatMap {
      case Trees.BinderPat(n, _) => List(n)
      case _                     => Nil
    }.toSet

  /** The concrete type arguments `t` carries for a `Node.Body` implementing `member`: the data
    * type's own parameters (from `t = D of args`) and the parameters of the capability defining
    * `member` (and any capability `t` satisfies that reaches it, so inherited defaults and
    * `extends`-mapped parameters resolve to concrete types).
    */
  def bodyArgs(t: Type, member: SymbolId): Map[SymbolId, Type] =
    val cap = symbols(member).owner
    val dataMap = t match
      case Type.TypeRef(d, args) if symbols(d).kind == SymKind.Data && args.nonEmpty =>
        symbols.typeParamsOf(d).zip(args).toMap
      case _ => Map.empty[SymbolId, Type]
    val caps = (cap :: symbols.satisfactionsOf(t).collect { case Type.CapRef(c, _, _) => c }).distinct
    val capMap = caps.flatMap { c =>
      val params = symbols.typeParamsOf(c)
      if params.isEmpty then Nil
      else
        Satisfaction.provided(s, t, c).toList match
          case List((_, as)) if as.size == params.size => params.zip(as)
          case _                                       => Nil
    }.toMap
    dataMap ++ capMap
