package fixed.typer

import scala.annotation.tailrec

import fixed.core.{SymKind, SymbolId, SymbolTable, Type, render}
import fixed.util.Span

/** Strict positivity of `data` declarations (`docs/decisions/P7-stratified-verification.md` §2, closing
  * `OQ-T5` for proof-relevant types). The group of a `data` type is the strongly connected component of
  * the field-dependency graph among `SymKind.Data` symbols that contains it; a type of the group may occur
  * in a field directly, under a tuple, `cap of` or `is`, in the codomain of an arrow whose domain and
  * effect row do not mention the group (`Branch(children: u64 -> Tree)` is an infinitely branching tree),
  * or as an argument of a `data` type that is strictly positive in that parameter position (`List of
  * (Rose of A)`, through `List`'s `Cons(head: A, tail: List of A)`).
  *
  * It may not occur in the domain of an arrow at any depth — double negation is positive but not strictly
  * positive (`data Cont: C(k: (Cont -> u64) -> u64)`) — in an arrow's effect row, as an argument of a
  * `data` type that is not strictly positive there (`data Neg of X: MkNeg(f: X -> u64)` applied to the
  * group), or as an argument of an opaque type constructor (`F of Bad`) or of an applied unifier
  * variable, whose positivity cannot be inferred. The parameter check is coinductive: a query in progress is
  * assumed positive, which terminates on `List`'s own `tail: List of A`.
  *
  * Not wired into [[TyperPhase]]: the proof kernel and the `prop` verifier call [[checkData]] on the types
  * a proof mentions, so the `OQ-T5` gap of Rule 7.4.h stays as it is.
  */
object Positivity:

  /** One field that breaks strict positivity, with the reason its type is rejected. */
  final case class Violation(data: SymbolId, variant: String, field: String, span: Span, reason: String)

  /** The violations of `data` and its mutually recursive group, in declaration order. */
  def checkData(symbols: SymbolTable, data: SymbolId): List[Violation] =
    if symbols(data).kind != SymKind.Data then Nil
    else
      val recursive = stronglyConnected(symbols, data)
      recursive.toList.sortBy(_.toInt).flatMap(member => checkMember(symbols, recursive, member))

  /** Whether `data` and its mutually recursive group pass [[checkData]]. */
  def isStrictlyPositive(symbols: SymbolTable, data: SymbolId): Boolean =
    checkData(symbols, data).isEmpty

  /** The violations `data`'s own fields contribute to the group `recursive`. */
  private def checkMember(symbols: SymbolTable, recursive: Set[SymbolId], data: SymbolId): List[Violation] =
    val scan = Scan(symbols, recursive)
    for
      variant <- symbols.variantsOf(data).toList
      field <- symbols.fieldsOf(variant.id).toList
      reason <- scan.violations(field.info)
    yield Violation(data, variant.name, field.name, field.span, reason)

  /** Every field type of `data`'s variants, in declaration order. */
  private def fieldTypes(symbols: SymbolTable, data: SymbolId): Iterator[Type] =
    symbols.variantsOf(data).flatMap(variant => symbols.fieldsOf(variant.id)).map(_.info)

  /** The `data` types `data`'s fields mention, directly or through arguments and type aliases. */
  private def dependencies(symbols: SymbolTable, data: SymbolId): Set[SymbolId] =
    val scan = Scan(symbols, Set.empty)
    fieldTypes(symbols, data).flatMap(scan.dataRefs).toSet

  /** `start` and every `data` type reachable from it through field types. */
  private def reachable(symbols: SymbolTable, start: SymbolId): Set[SymbolId] =
    @tailrec
    def loop(frontier: List[SymbolId], seen: Set[SymbolId]): Set[SymbolId] =
      frontier match
        case Nil                        => seen
        case data :: rest if seen(data) => loop(rest, seen)
        case data :: rest               =>
          val next = dependencies(symbols, data).diff(seen)
          loop(next.toList ::: rest, seen + data)
    loop(List(start), Set.empty)

  /** The strongly connected component of the field-dependency graph that contains `data`. */
  private def stronglyConnected(symbols: SymbolTable, data: SymbolId): Set[SymbolId] =
    val nodes = reachable(symbols, data)
    val closed = nodes.map(node => node -> reachable(symbols, node)).toMap
    nodes.filter(node => closed.getOrElse(node, Set.empty).contains(data))

  /** One traversal of a field type for occurrences of `targets`: the group's symbols when a field is
    * checked, or one type parameter when its positivity is decided. `assumed` holds the parameter
    * queries in progress (the coinductive hypothesis); `aliases` holds the type aliases expanded so far.
    */
  final private case class Scan(
      symbols: SymbolTable,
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
            if fx.args.exists(mentions) then List("the effect row of an arrow mentions the recursive group")
            else Nil
          domain ::: row ::: violations(rhs)
        case Type.TupleType(elems)     => elems.flatMap(violations)
        case Type.IsBound(bounds)      => bounds.flatMap(violations)
        case Type.CapType(Some(ret))   => violations(ret)
        case Type.CapType(None)        => Nil
        case Type.CapRef(_, args)      => args.flatMap(violations)
        case Type.SelfType(Some(of))   => violations(of)
        case Type.SelfType(None)       => Nil
        case Type.Layer(_, args, seed) => (args :+ seed).flatMap(violations)
        case Type.AppliedVar(_, args)  =>
          if args.exists(mentions) then
            List(s"`${symbols.render(t)}` passes the group to an abstract type constructor")
          else Nil
        case Type.TypeRef(sym, args)   => reference(sym, args)
        case Type.RefinementType(_, _) => Nil
        case Type.PrimType(_)          => Nil
        case Type.UnitType             => Nil
        case Type.NeverType            => Nil
        case Type.PartType             => Nil
        case Type.TypeVar(_)           => Nil
        case Type.ValueArg(_)          => Nil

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
            fieldTypes(symbols, data).flatMap(inner.violations).isEmpty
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
      t match
        case Type.TypeRef(sym, _) if targets(sym)                                               => true
        case Type.TypeRef(sym, args) if symbols(sym).kind == SymKind.TypeAlias && !aliases(sym) =>
          copy(aliases = aliases + sym).mentions(symbols(sym).info) || args.exists(mentions)
        case other => other.children.exists(mentions)

    /** The `data` symbols `t` mentions anywhere, expanding aliases: the edges of the dependency graph. */
    def dataRefs(t: Type): List[SymbolId] =
      t match
        case Type.TypeRef(sym, args) =>
          val kind = symbols(sym).kind
          val here = if kind == SymKind.Data then List(sym) else Nil
          val expanded =
            if kind == SymKind.TypeAlias && !aliases(sym) then
              copy(aliases = aliases + sym).dataRefs(symbols(sym).info)
            else Nil
          here ::: expanded ::: args.flatMap(dataRefs)
        case other => other.children.flatMap(dataRefs)
