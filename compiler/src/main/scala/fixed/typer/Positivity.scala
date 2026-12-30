package fixed.typer

import scala.annotation.tailrec

import fixed.core.{Denotation, SymKind, SymbolId, SymbolTable, Type, TypeF, render}

/** The knots of a program (`spec/type_system.md` Rule 7.4.n): the fields and the effect operations through which a
  * function can be given itself, so that a computation without an end needs no function that calls itself by name. What
  * reads such a field, or calls such an operation, performs `Diverge`.
  *
  * The group of a data type or an effect is the strongly connected component of the graph of declarations that contains
  * it: a data type leads to what its fields mention, an effect to what its operations do, an arrow to the effects of its
  * row, and a capability to the data types that satisfy it.
  *
  * A field is a knot where its type is not strictly positive: a type of the group may occur in it directly, under a
  * tuple, `cap of` or `is`, in the codomain of an arrow whose domain and effect row do not mention the group
  * (`Branch(children: u64 -> Tree)` is an infinitely branching tree), or as an argument of a `data` type or a capability
  * that is strictly positive in that parameter position (`List of (Rose of A)`, through `List`'s `Cons(head: A, tail:
  * List of A)`). It may not occur in the domain of an arrow at any depth: double negation is positive but not strictly
  * positive (`data Cont: C(k: (Cont -> u64) -> u64)`). Nor may it be an argument of an opaque type constructor (`F of
  * Bad`) or of an applied unifier variable, whose positivity cannot be inferred. The parameter check is coinductive: a
  * query in progress is assumed positive, which terminates on `List`'s own `tail: List of A`.
  */
object Positivity:

  /** One field or operation `id` that is a knot: `owner` is its variant or its effect. */
  final case class Violation(data: SymbolId, owner: String, field: String, id: SymbolId, reason: String)

  /** The knots of `symbols`. */
  def knots(symbols: SymbolTable): Set[SymbolId] =
    val graph = Graph(symbols)
    graph.uses.keySet.flatMap(graph.violations).map(_.id)

  /** The knots of the data type or effect `data` and of its group, in declaration order. */
  def checkData(symbols: SymbolTable, data: SymbolId): List[Violation] =
    val graph = Graph(symbols)
    graph.group(data).toList.sortBy(_.toInt).flatMap(graph.violations)

  /** The parts of data type or effect `id` with their owners' names: its fields, or its operations. */
  private def parts(symbols: SymbolTable, id: SymbolId): List[(String, Denotation)] =
    if symbols(id).kind == SymKind.Effect then
      symbols.membersOf(id).filter(_.kind == SymKind.Operation).map(symbols(id).name -> _).toList
    else symbols.variantsOf(id).flatMap(v => symbols.fieldsOf(v.id).map(v.name -> _)).toList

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
        .map(d => d.id -> parts(symbols, d.id).flatMap((_, f) => scan.refs(f.info)).toSet).toMap

    /** `start` and every declaration reachable from it. */
    private def reachable(start: SymbolId): Set[SymbolId] =
      @tailrec
      def loop(frontier: List[SymbolId], seen: Set[SymbolId]): Set[SymbolId] =
        frontier match
          case Nil                    => seen
          case id :: rest if seen(id) => loop(rest, seen)
          case id :: rest             => loop(uses.getOrElse(id, Set.empty).toList ::: rest, seen + id)
      loop(List(start), Set.empty)

    /** The strongly connected component that contains `id`, or nothing where `id` is on no cycle. */
    def group(id: SymbolId): Set[SymbolId] =
      reachable(id).filter(uses.getOrElse(_, Set.empty).flatMap(reachable).contains(id))

    /** The knots that are parts of `id` itself. */
    def violations(id: SymbolId): List[Violation] =
      val recursive = group(id)
      def of(d: Denotation) =
        if symbols(id).kind == SymKind.Data then Scan(symbols, satisfiers, recursive).violations(d.info)
        else Scan(symbols, satisfiers, recursive.filter(symbols(_).kind == SymKind.Effect)).operation(d.info)
      if recursive.isEmpty then Nil
      else for (owner, d) <- parts(symbols, id); reason <- of(d) yield Violation(id, owner, d.name, d.id, reason)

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

    /** Why `t` is not strictly positive, or `Nil`. */
    def violations(t: Type): List[String] =
      t match
        case Type.ArrowType(lhs, rhs, fx) =>
          val domain =
            if mentions(lhs) then List(s"`${symbols.render(lhs)}` occurs in the domain of an arrow") else Nil
          val row =
            if fx.args.exists(mentions) || fx.effects.exists(e => targets(e.sym)) then
              List("the effect row of an arrow mentions the recursive group")
            else Nil
          domain ::: row ::: violations(rhs)
        case Type.AppliedVar(_, args) =>
          if args.exists(mentions) then
            List(s"`${symbols.render(t)}` passes the group to an abstract type constructor")
          else Nil
        case Type.TypeRef(sym, args) => reference(sym, args)

        /** A value of a capability may be of any data type that satisfies it. */
        case Type.CapRef(cap, args, _) if args.exists(mentions) =>
          val negative = satisfiers.getOrElse(cap, Nil).filter(d =>
            parameters(d).indices.exists(!strictlyPositiveIn(d, _))
          )
          negative.map(d =>
            s"`${symbols(d).name}` satisfies `${symbols(cap).name}` and is not strictly positive in its arguments"
          ) ::: args.flatMap(violations)
        case other => other.children.flatMap(violations)

    /** Why an operation of type `t` is a knot, `targets` the effects of its group: its result holds a function that
      * performs one of them, or a parameter does and is no such function itself. A handler that gets one and runs it in a
      * handler again is a function that calls itself.
      */
    def operation(t: Type): List[String] = t match
      case Type.ArrowType(ps, result, _) =>
        val inside = ps.children.flatMap {
          case Type.ArrowType(l, r, fx) => l :: r :: fx.args
          case p                        => List(p)
        }
        (result :: inside).filter(mentions).map(p =>
          s"`${symbols.render(p)}` holds a function that performs the effect of the operation"
        )
      case _ => Nil

    /** A `TypeRef`: aliases expand, `data` arguments need positive parameters, targets are allowed. */
    private def reference(sym: SymbolId, args: List[Type]): List[String] =
      val kind = symbols(sym).kind
      if kind == SymKind.TypeAlias then
        if aliases(sym) then Nil else copy(aliases = aliases + sym).violations(symbols(sym).info)
      else if kind == SymKind.Data then dataArguments(sym, args)
      else if targets(sym) then args.flatMap(violations)
      else if args.exists(mentions) then
        List(s"`${symbols.render(Type.TypeRef(sym, args))}` passes the group to an opaque type constructor")
      else Nil

    /** A `data` type's arguments: one that mentions a target needs a strictly positive parameter. */
    private def dataArguments(data: SymbolId, args: List[Type]): List[String] =
      args.zipWithIndex.flatMap { (arg, index) =>
        if !mentions(arg) then Nil
        else if strictlyPositiveIn(data, index) then violations(arg)
        else
          val rendered = symbols.render(arg)
          List(s"`$rendered` is argument ${index + 1} of `${symbols(data).name}`, not strictly positive there")
      }

    /** Whether `data` is strictly positive in parameter `index` of its `of` list, coinductively. */
    private def strictlyPositiveIn(data: SymbolId, index: Int): Boolean =
      val key = (data.toInt, index)
      if assumed(key) then true
      else
        parameters(data).lift(index) match
          case Some(param) if symbols(param).kind == SymKind.TypeParam =>
            val inner = copy(targets = Set(param), assumed = assumed + key, aliases = Set.empty)
            parts(symbols, data).flatMap((_, f) => inner.violations(f.info)).isEmpty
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
        case TypeF.ArrowTypeF(l, r, fx) => l || r || fx.args.contains(true) || fx.effects.exists(e => targets(e.sym))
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
