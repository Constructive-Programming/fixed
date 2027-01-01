package fixed.core

import scala.collection.immutable.{BitSet, IntMap}

import fixed.json.ArtifactJson
import fixed.source.Span

/** Identity of a definition; carries no semantic content. */
opaque type SymbolId = Int

object SymbolId:
  /** Owner of top-level declarations. */
  val Root: SymbolId = 0

  /** Owner of the built-in standard-library names. */
  val Prelude: SymbolId = 1

  def apply(i: Int): SymbolId = i

  extension (id: SymbolId) def toInt: Int = id

/** What a symbol denotes. */
enum SymKind:
  case Fn, Method, StaticMethod, Cap, Data, Variant, Effect, Operation, TypeAlias, Import, TypeParam, ValueParam, Field,
    Local

/** A symbol's current view: name, owner, kind, signature type and declaration span. */
final case class Denotation(
    id: SymbolId,
    name: String,
    owner: SymbolId,
    kind: SymKind,
    info: Type,
    span: Span
)

/** A parameter of an `of` clause: a type, or a value with its default (`lo: N = 16`). */
enum OfParam:
  case OfType
  case OfValue(default: Option[SymbolicTerm])

/** Every symbol of a compilation, by id, plus what the Namer learns alongside: each owner's
  * members in entry order, the top-level scope, the prelude's own scope and the `satisfies`
  * declarations by satisfying type (a data type's symbol, not its name, which a program's own
  * declaration may shadow), and the applied types the program writes (`written`, newest first),
  * whose arguments the typer checks against the bounds of the type's parameters. Persistent:
  * entering or refining returns a new table.
  *
  * `scope` is the program's: its declarations shadow the prelude's names. `prelude` is the
  * prelude's, in which the prelude's own code is resolved and through which the compiler finds
  * the entities literals and built-in operations mean (`List`, `Tuple`, `Eq`), whatever the
  * program declares. `modules` holds each stdlib module's declarations (`std.io`), through which
  * the compiler finds the runtime's effects.
  */
final case class SymbolTable(
    entries: Vector[Denotation],
    nextId: Int,
    children: IntMap[Vector[SymbolId]],
    typeParams: IntMap[List[SymbolId]],
    scope: Map[String, SymbolId],
    prelude: Map[String, SymbolId],
    private[core] val satisfies: Map[Type, List[Type]],
    constructors: Map[(Int, String), List[(SymbolId, String)]],
    defaulted: BitSet,
    written: List[(Type, Span)] = Nil,
    modules: Map[String, Map[String, SymbolId]] = Map.empty,
    clauses: IntMap[List[OfParam]] = IntMap.empty,
    refinements: IntMap[List[Type.RefinementType]] = IntMap.empty,
    generators: IntMap[List[Type.RefinementType]] = IntMap.empty,
    publicSymbols: BitSet = BitSet.empty,
    packageOf: IntMap[String] = IntMap.empty,
    trusted: List[(Type.RefinementType, Span)] = Nil
):

  def apply(id: SymbolId): Denotation = entries(id.toInt - SymbolTable.firstId)

  /** Enter a new symbol; returns the table and the fresh id. */
  def enter(name: String, owner: SymbolId, kind: SymKind, info: Type, span: Span): (SymbolTable, SymbolId) =
    val id = SymbolId(nextId)

    /** Locals and top-level / prelude declarations are never looked up as members, so they skip
      * the owner index.
      */
    val indexed =
      if kind == SymKind.Local || owner == SymbolId.Root || owner == SymbolId.Prelude then children
      else children.updated(owner.toInt, children.getOrElse(owner.toInt, Vector.empty) :+ id)
    val params =
      if kind == SymKind.TypeParam then typeParams.updated(owner.toInt, typeParams.getOrElse(owner.toInt, Nil) :+ id)
      else typeParams
    (
      copy(
        entries = entries :+ Denotation(id, name, owner, kind, info, span),
        nextId = nextId + 1,
        children = indexed,
        typeParams = params
      ),
      id
    )

  /** Enter the unnamed row variable of `owner` (`spec/effects.md` Rule E8.5): the effects of the functions its
    * parameters hold. It is a type variable in a row and no type parameter of `owner`: no value depends on it.
    */
  def enterRow(owner: SymbolId, span: Span): (SymbolTable, SymbolId) =
    val (table, id) = enter(SymbolTable.unnamedRow, owner, SymKind.TypeParam, Type.IsBound(Nil), span)
    (table.copy(typeParams = typeParams), id)

  def isUnnamedRow(id: SymbolId): Boolean = apply(id).name == SymbolTable.unnamedRow

  /** The entries of `row` but for an unnamed row variable. */
  def writtenRow(row: EffectRow): List[EffectBound] = row.effects.filterNot(e => isUnnamedRow(e.sym))

  /** The type parameters `ps` of `from` given to `to`, in order. */
  def moved(ps: List[SymbolId], from: SymbolId, to: SymbolId): SymbolTable =
    val left = typeParamsOf(from).filterNot(ps.contains)
    copy(
      entries = ps.foldLeft(entries)((es, p) =>
        es.updated(p.toInt - SymbolTable.firstId, apply(p).copy(owner = to))
      ),
      children = children.updated(from.toInt, children.getOrElse(from.toInt, Vector.empty).filterNot(ps.contains)),
      typeParams = typeParams.updated(from.toInt, left).updated(to.toInt, typeParamsOf(to) ++ ps)
    )

  /** The type variables `owner` declared (`of` parameters, signature variables), in order. */
  def typeParamsOf(owner: SymbolId): List[SymbolId] = typeParams.getOrElse(owner.toInt, Nil)

  /** The type variables that `t` names, each as often as it does. */
  def typeParamsIn(t: Type): List[SymbolId] =
    t.folded { case TypeF.TypeRefF(q, Nil) if apply(q).kind == SymKind.TypeParam => List(q) }

  /** The parameters of `id` in the order of its arguments in a type: a data type's value parameters, then its type
    * parameters, so that the last argument is an element type (`spec/type_system.md` §7.3); any other's type parameters.
    */
  def parametersOf(id: SymbolId): List[SymbolId] = valueParamsOf(id) ++ typeParamsOf(id)

  /** The `of` clause of data type `id`; empty for another declaration. */
  private def clauseOf(id: SymbolId): List[OfParam] =
    clauses.get(id.toInt).filter(_ => apply(id).kind == SymKind.Data).getOrElse(Nil)

  /** The value parameters of the `of` clause of data type `id` (`lo: N = 16`), in order; none of another declaration. */
  def valueParamsOf(id: SymbolId): List[SymbolId] =
    if clauseOf(id).forall(_ == OfParam.OfType) then Nil
    else membersOf(id).filter(_.kind == SymKind.ValueParam).map(_.id).toList

  /** The defaults of [[valueParamsOf]] of `id`. */
  def defaultsOf(id: SymbolId): List[Option[Type]] =
    clauseOf(id).collect { case OfParam.OfValue(d) => d.map(Type.ValueArg(_)) }

  /** What each parameter of `id` stands for in `id of args`. */
  def argumentsOf(id: SymbolId, args: List[Type]): Map[SymbolId, Type] = parametersOf(id).zip(args).toMap

  /** The arguments of `id` in its own declaration: its parameters. */
  def ownArguments(id: SymbolId): List[Type] =
    valueParamsOf(id).map(p => Type.ValueArg(SymbolicTerm.BoundVar(p))) ++ typeParamsOf(id).map(Type.TypeRef(_, Nil))

  /** `args`, written for data type `id`, as the arguments of its type: with the default of each value left out at the end
    * (Rule 7.3.a), in the order of [[parametersOf]]; as they are where their number does not fit or `id` takes no value.
    */
  def arranged(id: SymbolId, args: List[Type]): List[Type] =
    val clause = clauseOf(id)
    val all = args ++ clause.drop(args.size).collect { case OfParam.OfValue(Some(d)) => Type.ValueArg(d) }
    if all.size != clause.size then args
    else
      val (values, types) = all.zip(clause).partition(_._2 != OfParam.OfType)
      (values ++ types).map(_._1)

  /** The arguments of data type `id` in the order they are written, from those of its type ([[arranged]]). */
  private[fixed] def asWritten(id: SymbolId, args: List[Type]): List[Type] =
    if args.size != clauseOf(id).size then args
    else
      val (values, types) = args.splitAt(valueParamsOf(id).size)
      val (vs, ts) = (values.iterator, types.iterator)
      clauseOf(id).map(p => if p == OfParam.OfType then ts.next() else vs.next())

  /** The symbols `owner` declared, in entry order. */
  def membersOf(owner: SymbolId): Iterator[Denotation] =
    children.getOrElse(owner.toInt, Vector.empty).iterator.map(apply)

  /** The member `name` that the prelude's capability `cap` declares. */
  def preludeMember(cap: String, name: String): Option[Denotation] =
    prelude.get(cap).flatMap(membersOf(_).find(_.name == name))

  /** A data type's variants, in declaration order. */
  def variantsOf(data: SymbolId): Iterator[Denotation] = membersOf(data).filter(_.kind == SymKind.Variant)

  /** A variant's fields, in declaration order. */
  def fieldsOf(variant: SymbolId): Iterator[Denotation] = membersOf(variant).filter(_.kind == SymKind.Field)

  /** The declared field types of each variant of `data`, in tag order. */
  def declaredFields(data: SymbolId): List[List[Type]] =
    variantsOf(data).toList.map(v => fieldsOf(v.id).map(_.info).toList)

  /** The type of data type `id` without arguments, if `id` is one. */
  def dataType(id: SymbolId): Option[Type] = Option.when(apply(id).kind == SymKind.Data)(Type.TypeRef(id, Nil))

  /** The types of what a derived member of data type `data` at `args` reads (`spec/type_system.md` Rule 7.4): the
    * fields of every variant, or the elements of the built-in array.
    */
  def partsOf(data: SymbolId, args: List[Type]): List[Type] =
    if prelude.get("Array").contains(data) then args
    else
      val sigma = argumentsOf(data, args)
      variantsOf(data).toList.flatMap(v => fieldsOf(v.id).map(_.info.substituted(sigma)))

  /** Record applied type `t`, written at `span`. */
  def recordWritten(t: Type, span: Span): SymbolTable = copy(written = (t, span) :: written)

  /** Record the parameters of declaration `id`'s `of` clause. */
  def recordClause(id: SymbolId, params: List[OfParam]): SymbolTable = copy(clauses = clauses.updated(id.toInt, params))

  /** The fewest and most arguments declaration `id`'s `of` clause takes, if it is a data type, effect or capability:
    * trailing value parameters with a default may be left out (Rule 7.3.a).
    */
  def arityOf(id: SymbolId): Option[(Int, Int)] = clauses.get(id.toInt).map { ps =>
    val defaulted = ps.reverse.takeWhile { case OfParam.OfValue(Some(_)) => true; case _ => false }.size
    (ps.size - defaulted, ps.size)
  }

  /** Record that symbol `id` is marked `pub` (`spec/compilation_model.md` Rule CM6.2). */
  def markPublic(id: SymbolId): SymbolTable = copy(publicSymbols = publicSymbols.incl(id.toInt))

  /** Whether symbol `id` is marked `pub`. */
  def isPublic(id: SymbolId): Boolean = publicSymbols.contains(id.toInt)

  /** Record that symbol `id` belongs to dependency package `pkg`. */
  def withPackage(id: SymbolId, pkg: String): SymbolTable = copy(packageOf = packageOf.updated(id.toInt, pkg))

  /** The dependency package that owns symbol `id`, if imported from a compiled package. */
  def ownerPackage(id: SymbolId): Option[String] = packageOf.get(id.toInt)

  /** Record that field (or parameter) `id` declares a default value. */
  def markDefaulted(id: SymbolId): SymbolTable = copy(defaulted = defaulted.incl(id.toInt))

  def hasDefault(id: SymbolId): Boolean = defaulted.contains(id.toInt)

  /** Record that parameter `id` of a top-level `fn` has the refinements `rs` of its type (`u64 is between(0, 9)`),
    * which `Ranges` takes as premises in the body and establishes at each call; for a top-level `fn` `id`, those of its
    * result, the other way round.
    */
  def refined(id: SymbolId, rs: List[Type.RefinementType]): SymbolTable =
    copy(refinements = refinements.updated(id.toInt, rs))

  def refinementsOf(id: SymbolId): List[Type.RefinementType] = refinements.getOrElse(id.toInt, Nil)

  /** Record that refinement `r`, written at `span`, stands where nothing establishes it, which the typer reports. */
  def unestablished(r: Type.RefinementType, span: Span): SymbolTable = copy(trusted = (r, span) :: trusted)

  /** Record the generator calls whose sum ends the body of the cap-generating function `id` (`= from(lo) + upto(hi)`). */
  def generator(id: SymbolId, from: List[Type.RefinementType]): SymbolTable =
    copy(generators = generators.updated(id.toInt, from))

  /** The generator calls that `generator` states the sum of. */
  def madeFrom(generator: SymbolId): List[Type.RefinementType] = generators.getOrElse(generator.toInt, Nil)

  /** A direct capability alias (type Map = Indexed) preserves the member identities and argument order. */
  def capability(id: SymbolId): Option[SymbolId] = apply(id).kind match
    case SymKind.Cap       => Some(id)
    case SymKind.TypeAlias => apply(id).info match
        case Type.IsBound(List(r @ Type.CapRef(cap, Nil, _))) if r.names.isEmpty => Some(cap)
        case _                                                                   => None
    case _ => None

  /** The top-level data type called `name`, if any. */
  def dataNamed(name: String): Option[SymbolId] = scope.get(name).filter(apply(_).kind == SymKind.Data)

  /** The top-level scope of the prelude's code, or of the program's. */
  def scopeFor(prelude: Boolean): Map[String, SymbolId] = if prelude then this.prelude else scope

  /** `id`'s name if `id` is the prelude's top-level declaration of that name, else `""`: what the
    * compiler compares where it gives a prelude entity a meaning of its own (`Show.show` on a
    * scalar), so that a program's own `cap Show` never takes it.
    */
  def preludeName(id: SymbolId): String =
    val name = apply(id).name.stripPrefix("prelude.")
    if prelude.get(name).contains(id) then name else ""

  /** Whether code of row `fx` does no more than give its value: the prelude's `Rounding` marks a value, and does nothing
    * (`spec/effects.md` Rule E3.6.k), nor does a read of an owner (Rule E8.8).
    */
  def silent(fx: EffectRow): Boolean = fx.effects.forall(e => silent(e.sym))
  def silent(effect: SymbolId): Boolean = prelude.get("Rounding").contains(effect) || isRead(effect)

  /** Whether the entry `effect` of a row is the read of an owner, which is the variable that binds it. */
  def isRead(effect: SymbolId): Boolean =
    val kind = apply(effect).kind
    kind == SymKind.Local || kind == SymKind.ValueParam

  /** Whether no capability of the program or of its packages has a method `name`, which the prelude has. The prelude's
    * own capabilities do not count: `Decimal.toI64` gives an `Optional`, which no condition on a number can mean.
    */
  def onlyPrelude(name: String): Boolean =
    !entries.exists(d => d.name == name && d.kind == SymKind.Method && preludeName(d.owner).isEmpty)

  /** Whether `id` is one of the prelude's built-in data types, `String` and `Array` (entered by the Namer):
    * data types with no declared variants, whose cells and members the compiler provides.
    */
  def builtinData(id: SymbolId): Boolean = SymbolTable.builtinDataNames.exists(prelude.get(_).contains(id))

  /** Record `data satisfies cap` mapping `variant as ctor` (for constructor resolution). */
  def mapConstructor(cap: SymbolId, ctor: String, data: SymbolId, variant: String): SymbolTable =
    val key = (cap.toInt, ctor)
    copy(constructors = constructors.updated(key, constructors.getOrElse(key, Nil) :+ (data -> variant)))

  /** The data types (with the variant) that implement `cap`'s constructor requirement `ctor`. */
  def constructorsOf(cap: SymbolId, ctor: String): List[(SymbolId, String)] =
    constructors.getOrElse((cap.toInt, ctor), Nil)

  /** The variants of `from` paired with those of `to` that implement the same constructor requirement of one
    * capability, where that capability's constructors pair every variant of each with one of the other, at the same
    * number of fields, and every such capability pairs them alike.
    */
  def counterparts(from: SymbolId, to: SymbolId): Option[Map[String, String]] =
    def names(d: SymbolId) = variantsOf(d).map(v => v.name -> fieldsOf(v.id).size).toMap
    val (ours, theirs) = (names(from), names(to))
    val pairings = constructors.toList.groupMap(_._1._1)(_._2).values.toList.map { ctors =>
      ctors.flatMap(m => m.find(_._1 == from).zip(m.find(_._1 == to)).map((f, t) => f._2 -> t._2))
    }
    pairings.filter { ps =>
      ps.map(_._1).toSet == ours.keySet && ps.map(_._2).toSet == theirs.keySet && ps.size == ours.size &&
      ps.size == theirs.size && ps.forall((v, w) => ours(v) == theirs(w))
    }.map(_.toMap).distinct match
      case List(m) => Some(m)
      case _       => None

  /** Record `t satisfies cap`. A data type is keyed by its symbol, its arguments ignored; any other
    * type (a primitive, or the Namer's `PrimType` for a name that resolves to no data type) by itself.
    */
  def satisfy(t: Type, cap: Type): SymbolTable =
    val key = SymbolTable.satisfier(t)
    copy(satisfies = satisfies.updated(key, satisfies.getOrElse(key, Nil) :+ cap))

  /** The capabilities `t`'s `satisfies` declarations name, in declaration order. */
  def satisfactionsOf(t: Type): List[Type] = satisfies.getOrElse(SymbolTable.satisfier(t), Nil)

  /** Whether any registered satisfaction names this capability, including primitive satisfiers. */
  def hasSatisfaction(cap: SymbolId): Boolean =
    satisfies.valuesIterator.exists(_.exists {
      case Type.CapRef(id, _, _) => id == cap
      case _                     => false
    })

  /** The symbol `std.io` declares as `name`, if any; a program's own declaration of that name is
    * another symbol.
    */
  def stdIo(name: String): Option[SymbolId] = modules.get("std.io").flatMap(_.get(name))

  /** Replace a symbol's name. */
  def rename(id: SymbolId, name: String): SymbolTable = update(id, _.copy(name = name))

  /** This table with the package of each data type that is of one before its name; `pkg` is the one being compiled. */
  def qualified(pkg: String): SymbolTable = copy(entries =
    entries.map(d =>
      ownerPackage(d.id).orElse(Option.when(d.owner == SymbolId.Root)(pkg)).filter(_ => d.kind == SymKind.Data)
        .fold(d)(p => d.copy(name = s"$p::${d.name}"))
    )
  )

  /** Replace a symbol's signature type. */
  def refine(id: SymbolId, info: Type): SymbolTable = update(id, _.copy(info = info))

  private def update(id: SymbolId, f: Denotation => Denotation): SymbolTable =
    copy(entries = entries.updated(id.toInt - SymbolTable.firstId, f(apply(id))))

  /** All denotations in entry order. */
  def denotations: List[Denotation] = entries.toList

object SymbolTable:
  /** Ids 0 and 1 are reserved for the pseudo-owners [[SymbolId.Root]] and [[SymbolId.Prelude]];
    * real symbols are dense from 2, so `entries` is indexed by `id - firstId`.
    */
  val firstId: Int = 2

  /** The name of a row variable that nobody wrote, as `effect ...` in a message goes on. */
  val unnamedRow: String = "of the functions it is given"

  /** The names of the prelude's built-in data types ([[SymbolTable#builtinData]]). */
  val builtinDataNames: List[String] = List("String", "Array")

  /** The key of [[SymbolTable.satisfies]]: a data type without its arguments. */
  private def satisfier(t: Type): Type =
    t match
      case Type.TypeRef(id, _) => Type.TypeRef(id, Nil)
      case other               => other

  val empty: SymbolTable =
    SymbolTable(
      Vector.empty,
      firstId,
      IntMap.empty,
      IntMap.empty,
      Map.empty,
      Map.empty,
      Map.empty,
      Map.empty,
      BitSet.empty
    )

extension (table: SymbolTable)
  /** Source-like rendering of `t`, with symbol names resolved through `table`. */
  def render(t: Type): String =
    def args(as: List[Type]): String =
      as match
        case Nil                       => ""
        case (a: Type.ValueArg) :: Nil => s" of (${render(a)})"
        case a :: Nil                  => s" of ${render(a)}"
        case _                         => as.map(render).mkString(" of (", ", ", ")")
    def operand(st: SymbolicTerm): String = st match
      case _: SymbolicTerm.Op => s"(${term(st)})"
      case _                  => term(st)
    def term(st: SymbolicTerm): String =
      st match
        case SymbolicTerm.BoundVar(sym) => table(sym).name
        case SymbolicTerm.Op(op, l, r)  => s"${operand(l)} ${op.symbol} ${operand(r)}"
        case SymbolicTerm.LitString(v)  => ArtifactJson.quote(v)
        case SymbolicTerm.LitChar('\'') => "'\\''"
        case SymbolicTerm.LitChar(v)    => s"'${ArtifactJson.quote(v.toString).drop(1).dropRight(1)}'"
        case SymbolicTerm.LitInt(v)     => v.toString
        case SymbolicTerm.LitFloat(v)   => v.toString
        case SymbolicTerm.LitBool(v)    => v.toString
    def effect(e: EffectBound): String =
      if table(e.sym).kind == SymKind.TypeParam then render(e.args.head) else table(e.sym).name + args(e.args)
    t match
      case Type.PrimType(name)      => name
      case Type.UnitType            => "()"
      case Type.NeverType           => "!"
      case Type.ArrowType(l, r, fx) =>

        /** What an unnamed row variable stands for is not written; the variable itself is not either. */
        def shown(e: EffectBound): List[String] = e match
          case EffectBound(v, List(at)) if table(v).kind == SymKind.TypeParam && table.isUnnamedRow(v) =>
            at match
              case Type.TypeVar(_) | Type.UnitType               => Nil
              case Type.TypeRef(id, _) if table.isUnnamedRow(id) => Nil
              case Type.TupleType(items)                         => items.flatMap(i => shown(EffectBound(v, List(i))))
              case other                                         => List(render(other))
          case _ => List(effect(e))
        val row = Some(fx.effects.flatMap(shown).distinct).filter(_.nonEmpty).fold("")(_.mkString(" with ", " + ", ""))
        val lhs = l match
          case Type.TupleType(List(p: (Type.ArrowType | Type.TupleType))) => s"(${render(p)})"
          case Type.TupleType(List(p))                                    => render(p)
          case other                                                      => render(other)
        s"$lhs -> ${render(r)}$row"

      /** Each parameter with its bound where it is first written; one made for a bound has that as its name. */
      case g @ Type.Generic(ps, bounds, _) =>
        def mark(p: SymbolId) = s"<${p.toInt}>"
        ps.zip(bounds).foldLeft(ps.foldLeft(table)((tb, p) => tb.rename(p, mark(p))).render(g.writtenFunction)) {
          case (text, (p, bs)) =>
            val name = table(p).name
            val first = if bs.isEmpty || name.startsWith("is ") then name else s"$name ${render(Type.IsBound(bs))}"
            val i = text.indexOf(mark(p))
            if i < 0 then text else (text.take(i) + first + text.drop(i + mark(p).length)).replace(mark(p), name)
        }
      case Type.TupleType(elems)       => elems.map(render).mkString("(", ", ", ")")
      case Type.IsBound(bounds)        => bounds.map(render).mkString("is ", " + ", "")
      case Type.CapType(ret)           => ret.fold("cap")(r => s"cap of ${render(r)}")
      case Type.TypeRef(sym, as)       => table(sym).name + args(table.asWritten(sym, as))
      case c @ Type.CapRef(sym, as, _) =>
        if c.names.isEmpty then table(sym).name + args(as) else s"{${table(sym).name}${args(as)} ${c.names.shown}}"
      case Type.SelfType(of)               => of.fold("Self")(o => s"Self of ${render(o)}")
      case Type.PartType                   => "Part"
      case Type.RefinementType(g, vals, _) => vals.map(term).mkString(s"${table(g).name}(", ", ", ")")
      case Type.ValueArg(v)                => term(v)
      case Type.TypeVar(id)                => s"?$id"
      case Type.AppliedVar(id, as)         => s"?$id${args(as)}"
      case Type.Layer(d, as, seed)         => s"${table(d).name}${args(as)} layer over ${render(seed)}"
