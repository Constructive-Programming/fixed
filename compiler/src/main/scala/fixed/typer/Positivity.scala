package fixed.typer

import scala.annotation.tailrec

import fixed.core.{Denotation, SymKind, SymbolId, SymbolTable, Type, TypeF}

/** The knots of a program (`spec/type_system.md` Rule 7.4.n): the fields and the effect operations through which a
  * function can be given itself, so that a computation without an end needs no function that calls itself by name. What
  * reads such a field, or calls such an operation, performs `Diverge`.
  *
  * The parameter check is coinductive: a query in progress is assumed positive, which terminates on `List`'s own
  * `tail: List of A`.
  */
object Positivity:

  /** The knots of `symbols`. */
  def knots(symbols: SymbolTable): Set[SymbolId] =
    val graph = Graph(symbols)
    graph.uses.keySet.flatMap(graph.knots)

  /** The parts of data type or effect `id`: its fields, or its operations. */
  private def parts(symbols: SymbolTable, id: SymbolId): List[Denotation] =
    if symbols(id).kind == SymKind.Effect then
      symbols.membersOf(id).filter(_.kind == SymKind.Operation).toList
    else symbols.variantsOf(id).flatMap(v => symbols.fieldsOf(v.id)).toList

  final private class Graph(symbols: SymbolTable):

    /** The data types that satisfy each capability, or one that extends it. */
    private val satisfiers: Map[SymbolId, List[SymbolId]] =
      symbols.denotations.filter(_.kind == SymKind.Data).flatMap(d =>
        symbols.satisfactionsOf(Type.TypeRef(d.id, Nil)).flatMap(Members.ancestors(symbols, _))
          .collect { case Type.CapRef(c, _, _) => c -> d.id }
      ).distinct.groupMap(_._1)(_._2)

    /** What each data type and effect mentions, directly or through arguments and type aliases. */
    val uses: Map[SymbolId, Set[SymbolId]] =
      val scan = Scan(symbols, satisfiers, Set.empty)
      symbols.denotations.filter(d => d.kind == SymKind.Data || d.kind == SymKind.Effect)
        .map(d => d.id -> parts(symbols, d.id).flatMap(f => scan.refs(f.info)).toSet).toMap

    /** `ids` and every declaration reachable from them. */
    @tailrec
    private def closed(ids: Set[SymbolId]): Set[SymbolId] =
      val next = ids ++ ids.flatMap(uses.getOrElse(_, Set.empty))
      if next == ids then ids else closed(next)

    /** The strongly connected component that contains `id`, or nothing where `id` is on no cycle. */
    private def group(id: SymbolId): Set[SymbolId] =
      closed(Set(id)).filter(n => closed(uses.getOrElse(n, Set.empty)).contains(id))

    /** The knots that are parts of `id` itself. */
    def knots(id: SymbolId): List[SymbolId] =
      val recursive = group(id)
      def knot(d: Denotation) =
        if symbols(id).kind == SymKind.Data then Scan(symbols, satisfiers, recursive).negative(d.info)
        else Scan(symbols, satisfiers, recursive.filter(symbols(_).kind == SymKind.Effect)).operation(d.info)
      if recursive.isEmpty then Nil else parts(symbols, id).filter(knot).map(_.id)

  /** One traversal of a field type for occurrences of `targets`: the group's symbols when a field is
    * checked, or one type parameter when its positivity is decided. `assumed` holds the parameter
    * queries in progress (the coinductive hypothesis); `aliases` holds the type aliases expanded so far.
    */
  final private case class Scan(
      symbols: SymbolTable,
      satisfiers: Map[SymbolId, List[SymbolId]],
      targets: Set[SymbolId],
      assumed: Set[(Int, Int)] = Set.empty,
      aliases: Set[SymbolId] = Set.empty
  ):

    /** Whether `t` is not strictly positive. */
    def negative(t: Type): Boolean = t match
      case Type.ArrowType(lhs, rhs, fx) =>
        mentions(lhs) || fx.args.exists(mentions) || fx.effects.exists(e => targets(e.sym)) || negative(rhs)
      case Type.AppliedVar(_, args) => args.exists(mentions)
      case Type.TypeRef(sym, args)  => reference(sym, args)

      /** A value of a capability may be of any data type that satisfies it. */
      case Type.CapRef(cap, args, _) if args.exists(mentions) =>
        satisfiers.getOrElse(cap, Nil).exists(d => !parameters(d).indices.forall(strictlyPositiveIn(d, _))) ||
        args.exists(negative)
      case other => other.children.exists(negative)

    /** Whether an operation of type `t` is a knot, `targets` the effects of its group: its result holds a function that
      * performs one of them, or a parameter does and is no such function itself. A handler that gets one and runs it in a
      * handler again is a function that calls itself.
      */
    def operation(t: Type): Boolean = t match
      case Type.ArrowType(ps, result, _) =>
        mentions(result) || ps.children.exists {
          case Type.ArrowType(l, r, fx) => (l :: r :: fx.args).exists(mentions)
          case p                        => mentions(p)
        }
      case _ => false

    /** A `TypeRef`: aliases expand, a `data` argument that mentions a target needs a strictly positive parameter. */
    private def reference(sym: SymbolId, args: List[Type]): Boolean = symbols(sym).kind match
      case SymKind.TypeAlias => !aliases(sym) && copy(aliases = aliases + sym).negative(symbols(sym).info)
      case SymKind.Data      =>
        args.zipWithIndex.exists((a, i) => mentions(a) && (!strictlyPositiveIn(sym, i) || negative(a)))
      case _ => args.exists(if targets(sym) then negative else mentions)

    /** Whether `data` is strictly positive in parameter `index` of its `of` list, coinductively. */
    private def strictlyPositiveIn(data: SymbolId, index: Int): Boolean =
      val key = (data.toInt, index)
      if assumed(key) then true
      else
        parameters(data).lift(index) match
          case Some(param) if symbols(param).kind == SymKind.TypeParam =>
            val inner = copy(targets = Set(param), assumed = assumed + key, aliases = Set.empty)
            !parts(symbols, data).exists(f => inner.negative(f.info))
          case _ => false

    /** `data`'s `of` parameters in order: the positions an application fills. */
    private def parameters(data: SymbolId): List[SymbolId] =
      symbols
        .membersOf(data)
        .filter(d => d.kind == SymKind.TypeParam || d.kind == SymKind.ValueParam)
        .map(_.id)
        .toList

    /** Whether `t` mentions a target anywhere, expanding type aliases. */
    def mentions(t: Type): Boolean =
      t.any {
        case TypeF.TypeRefF(sym, args) if targets(sym) || symbols(sym).kind == SymKind.TypeAlias && !aliases(sym) =>
          targets(sym) || args.contains(true) || copy(aliases = aliases + sym).mentions(symbols(sym).info)
        case TypeF.CapRefF(cap, args, _) => args.contains(true) || satisfiers.getOrElse(cap, Nil).exists(targets)
        case TypeF.ArrowTypeF(l, r, fx)  => l || r || fx.args.contains(true) || fx.effects.exists(e => targets(e.sym))
      }

    /** The data types and effects `t` mentions anywhere, expanding aliases: the edges of the graph. */
    def refs(t: Type): List[SymbolId] =
      t.folded {
        case TypeF.TypeRefF(id, args) if symbols(id).kind == SymKind.TypeAlias && !aliases(id) =>
          copy(aliases = aliases + id).refs(symbols(id).info) ::: args.flatten
        case TypeF.TypeRefF(id, args) if symbols(id).kind == SymKind.Data => id :: args.flatten
        case TypeF.CapRefF(cap, args, _) => satisfiers.getOrElse(cap, Nil) ::: args.flatten
        case TypeF.ArrowTypeF(l, r, fx)  => l ::: r ::: fx.args.flatten ::: fx.effects.map(_.sym)
      }
