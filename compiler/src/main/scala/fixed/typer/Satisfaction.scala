package fixed.typer

import scala.collection.immutable.{BitSet, IntMap}

import fixed.ast.Trees
import fixed.core.{Denotation, SymKind, SymbolId, Type, TypeF, render}
import fixed.diagnostics.DiagCode
import fixed.source.Span

/** Does a type satisfy a capability? `docs/plans/phase-3.1-capability-closure.md` §3.3–§3.4.
  *
  * `holds` answers for one capability reference `C of args`: through an in-scope `satisfies`
  * declaration whose capability's closure contains `C`, through auto-derivation (Rule 7.4), or
  * through a type variable's or anonymous bound's own capabilities. Capability arguments are
  * unified with what the satisfying type provides: the arguments its `satisfies` declaration
  * writes, or else its element arguments, right-aligned. The returned state carries those
  * bindings.
  */
object Satisfaction:

  val primitives =
    Set("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "bool", "char")

  /** Whether the compiler provides the prelude capability named `cap` on data type `data`: on the built-in `Array` positional
    * access (Rules S4.16.a, S4.16.c), `LittleEndian`, and the sequence and copy that `Bytes` needs (Rule S3.7.a). Its
    * equality, order and text are derived from its elements, as those of a data type from its fields.
    */
  def providedOnData(symbols: fixed.core.SymbolTable, data: Option[SymbolId], cap: String): Boolean =
    data.exists(symbols.prelude.get("Array").contains) && arrayProvides(cap)

  /** The prelude capabilities the built-in `Array` satisfies, every member provided by the compiler. */
  val arrayProvides: Set[String] =
    Set("Indexed", "Sized", "DenseIndexed", "RandomAccess", "Updating", "LittleEndian") ++
      Set("Sequencing", "Clone")

  /** Capabilities `Rule 7.4` derives from a data type's fields. */
  private val fieldDerived = Set("Show", "Eq", "Clone", "Ord", "Substitutive")

  /** The capabilities `Rule 7.4` derives from fields without a request. */
  val fromFields = Set("Show", "Eq", "StrictPartialOrd", "PartialOrd", "Ord")

  private def isArray(s: TyperState, data: SymbolId): Boolean = s.symbols.prelude.get("Array").contains(data)

  /** `Clone` is derived only on request: a data type has it only through `T satisfies Clone`. */
  def onRequest(s: TyperState, cap: SymbolId): Boolean = s.symbols.preludeName(cap) == "Clone"

  /** Some capability in `bounds` reaches `cap` through its `extends` closure. */
  def boundsReach(s: TyperState, bounds: List[Type], cap: SymbolId): Boolean =
    Members.expandAliases(s.symbols, bounds).exists {
      case Type.CapRef(c, _, _) => reaches(s, c, cap)
      case _                    => false
    }

  /** Whether the values that `data` gives as a `cap` may be other than another type's (`spec/type_system.md` Rule
    * 6.5.5.a): a member that `cap` declares makes a `Self` and may perform `Rounding`, and `data`'s body for it does. A
    * body of another package is taken to do so.
    */
  def rounds(s: TyperState, data: SymbolId, cap: SymbolId): Boolean =
    def makes(m: Denotation) = m.info.function match
      case Type.ArrowType(_, r, fx) =>
        fx.effects.exists(e => s.symbols.silent(e.sym)) && r.any { case _: TypeF.SelfTypeF[?] => true }
      case _ => false
    def performs(body: SymbolId) = s.known.tables.get(body).orElse(s.tables.get(body)).exists(
      _.entries.exists((e, sites) => s.symbols.silent(e) && !sites.contains(Nil))
    )
    s.symbols.membersOf(cap).exists(m => makes(m) && s.bodies.of(s, Type.TypeRef(data, Nil), m.id).forall(performs))

  /** `t` satisfies `cap of args`: the state with the capability's arguments unified, if it does.
    * `assumed` are the data types whose derivation of `cap` is being decided: met again inside
    * their own fields, they are taken to have it (recursion, direct or through other types).
    */
  def holds(s: TyperState, t: Type, cap: SymbolId, args: List[Type], assumed: Set[SymbolId] = Set.empty)
      : Option[TyperState] =
    s.unifier.resolve(t) match
      case Type.NeverType                     => Some(s)
      case Type.TupleType(ts) if ts.size == 2 =>
        s.symbols.prelude.get("Tuple").flatMap(tuple => holds(s, Type.TypeRef(tuple, ts), cap, args, assumed))
      case Type.TupleType(ts) if fieldDerived(s.symbols.preludeName(cap)) =>
        Option.when(ts.forall(holds(s, _, cap, Nil, assumed).isDefined))(s)
      case Type.TypeRef(id, _) if assumed(id) => Some(s)
      case r @ Type.TypeRef(id, recvArgs)     =>
        val d = s.symbols(id)
        d.kind match
          case SymKind.TypeParam =>
            /** A member's bounds are read at the satisfying type in its body only (`TyperState.rigidBounds`): a check
              * after it finds the capability's own parameters there.
              */
            val member = Set(SymKind.Method, SymKind.StaticMethod)(s.symbols(d.owner).kind)
            throughBounds(s, Members.boundsOf(s, id), cap, args, member && !s.rigidBounds.contains(id.toInt))
          case SymKind.Data =>
            /** A requested `Clone` holds at an instance whose arguments are `Clone` too. An argument
              * not solved yet is not refused for the bound it was instantiated with, which lists
              * what it must satisfy, not all it may satisfy.
              */
            def element(a: Type) = s.unifier.resolve(a) match
              case Type.TypeVar(_) => true
              case solved          => holds(s, solved, cap, Nil, assumed).isDefined
            val elements = !onRequest(s, cap) || recvArgs.forall(element)
            if declared(s, r, cap) && elements then withDeclared(s, r, cap, args)
            else if !onRequest(s, cap) && derived(s, r, cap, assumed) then withArgs(s, recvArgs, args)
            else None
          case _ => Some(s)
      case p @ Type.PrimType(n) =>
        val numeric = Members.isNumeric(s, p) && s.symbols.prelude.get("Numeric").exists(reaches(s, _, cap))
        val clone = primitives(n) && onRequest(s, cap)
        if numeric || clone then Some(s)
        else if declared(s, p, cap) then withDeclared(s, p, cap, args)
        else None
      case Type.IsBound(bs)                   => throughBounds(s, bs, cap, args)
      case c @ Type.CapRef(_, _, _)           => throughBounds(s, List(c), cap, args)
      case Type.TypeVar(id)                   => unsolved(s, id, cap)
      case Type.AppliedVar(id, _)             => unsolved(s, id, cap)
      case _: (Type.ArrowType | Type.Generic) => None
      case _                                  => Some(s)

  /** Check that `value` satisfies every entry of `bound` (an `is ...` chain or a capability):
    * capabilities through [[holds]], primitives and named types by unification; refinement calls
    * are prop obligations for M9. Failures are `T010`.
    */
  def discharge(s: TyperState, value: Type, bound: Type, span: Span): TyperState =
    entries(s, bound).foldLeft(s) { (si, entry) =>
      entry match
        case r @ Type.CapRef(c, args, _) =>
          holds(si, value, c, args).fold(fail(si, value, entry, span))(Merges.discharge(_, value, r, span))
        case _: Type.RefinementType => si
        case named                  =>
          si.tryUnify(named, value).getOrElse(fail(si, value, entry, span))
    }

  /** `s` with the arguments of each capability in `bound` unified with what `value` provides,
    * where `value` satisfies it; nothing is reported. It runs before literal variables take their
    * defaults, so a satisfying type solves them: `Optional.some(7)` passed as a `Maybe of u64` holds a
    * `u64`, not an `i64`.
    */
  def adopt(s: TyperState, value: Type, bound: Type): TyperState =
    adoptMatching(s, value, bound, rowsOnly = false)

  /** Resolve row arguments, and the rows of function types in arguments, before a surrounding handler computes its
    * residual effects. Keep the obligation for ordinary discharge and diagnostics after inference.
    */
  def adoptRows(s: TyperState, value: Type, bound: Type): TyperState =
    adoptMatching(s, value, bound, true)

  private def adoptMatching(s: TyperState, value: Type, bound: Type, rowsOnly: Boolean): TyperState =
    entries(s, bound).foldLeft(s) {
      case (si, Type.CapRef(c, args, _))
          if !rowsOnly || args.nonEmpty && Resources.rowParams(si.symbols, c).nonEmpty ||
            args.exists(Rows.within(si, _)) =>
        holds(si, value, c, args).getOrElse(si)
      case (si, _) => si
    }

  /** [[discharge]] as a test, which reports nothing and keeps no binding. */
  def satisfies(s: TyperState, value: Type, bound: Type): Boolean =
    entries(s, bound).forall {
      case Type.CapRef(c, args, _) => holds(s, value, c, args).isDefined
      case _: Type.RefinementType  => true
      case named                   => s.tryUnify(named, value).isDefined
    }

  /** `T006`: type `t`, written at `span` as `D of args` (a data type, effect, capability or alias of
    * capabilities), gives `D` a number of arguments it does not take ([[arity]]). Else `T010`: it
    * has an argument that lacks a bound of `D`'s type parameter at its position, with the other
    * parameters in the bound replaced by their arguments. A type parameter as an argument has the
    * bounds it was declared with (`data W of A: W(b: Box of A)` needs `A is Numeric` when `Box`
    * does). Value arguments, literals or value parameters, are skipped.
    */
  def checkWritten(s: TyperState, t: Type, span: Span): TyperState =
    t match
      /** Rule 5.8: an alias's arguments are distributed, each capability taking what it declares. */
      case Type.TypeRef(head, _) if s.symbols(head).kind == SymKind.TypeAlias =>
        Members.expandAliases(s.symbols, List(t)).foldLeft(s)(arguments(_, _, span))
      case Applied(head, args) =>
        arity(s, head, args.size)
          .fold(rowArguments(
            arguments(ValueArguments.check(s, t, span), t, span),
            t,
            span
          ))(s.error(DiagCode.T006, span, _))
      case _ => s

  /** Rule E8.4.a: an argument at a capability parameter that stands for an effect row ([[Resources.rowParams]]) is a
    * row: one effect (`Console`, `State of u64`), several (`(Console + Log)`), `()`, or a row variable. Anything else
    * is `T010` (`Resource of u64`); a name that is no effect, which the Namer took for a new row variable outside
    * any signature, is `T001`.
    */
  private def rowArguments(s: TyperState, t: Type, span: Span): TyperState =
    t match
      case Type.CapRef(head, args, _) =>
        val rows = Resources.rowParams(s.symbols, head)
        val r = s.symbols.render
        def entry(si: TyperState, a: Type, p: SymbolId, single: Boolean): TyperState = a match
          case Type.UnitType if single                                         => si
          case Type.NeverType | _: Type.TypeVar                                => si
          case Type.TypeRef(e, _) if si.symbols(e).kind == SymKind.Effect      => si
          case Type.TypeRef(v, Nil) if si.symbols(v).kind == SymKind.TypeParam =>
            val d = si.symbols(v)
            if d.owner == SymbolId.Root then si.error(DiagCode.T001, span, s"not found: effect ${d.name}")
            else if primitives(d.name) then notRow(si, a, p)
            else si
          case Type.TupleType(items) if single && items.nonEmpty => items.foldLeft(si)(entry(_, _, p, single = false))
          case _                                                 => notRow(si, a, p)
        def notRow(si: TyperState, a: Type, p: SymbolId): TyperState =
          si.error(
            DiagCode.T010,
            span,
            s"${r(t)}: ${r(a)} is not an effect row, which ${s.symbols(head).name}'s parameter ${s.symbols(p).name} " +
              "stands for (an effect, `(A + B)` or `()`)"
          )
        s.symbols.typeParamsOf(head).zip(typeArgs(args)).foldLeft(s) { case (si, (p, a)) =>
          if rows(p) then entry(si, a, p, single = true) else si
        }
      case _ => s

  /** The type arguments among `args`, its value arguments left out. */
  private[fixed] def typeArgs(args: List[Type]): List[Type] = args.filter {
    case _: Type.ValueArg => false
    case _                => true
  }

  /** `D of args`: a data type, effect or capability applied to its arguments. */
  private[typer] object Applied:
    def unapply(t: Type): Option[(SymbolId, List[Type])] = PartialFunction.condOpt(t) {
      case Type.TypeRef(head, args)   => (head, args)
      case Type.CapRef(head, args, _) => (head, args)
    }

  /** Why `count` arguments do not fit `head`'s `of` clause. A data type or effect takes its `of`
    * parameters, type and value, where trailing value parameters with a default may be left out
    * (Rule 7.3.a). A capability takes at most its parameters (Rule 5.4.b), fewer written directly
    * as through an alias (Rule 5.8), and one with no `of` clause its implicit `Part` (Rule 5.3).
    * A type parameter applied to arguments (`F of A`) is not checked.
    */
  private def arity(s: TyperState, head: SymbolId, count: Int): Option[String] =
    val d = s.symbols(head)
    s.symbols.arityOf(head).flatMap { (fewest, declared) =>
      val (least, most) = if d.kind == SymKind.Cap then (0, declared.max(1)) else (fewest, declared)
      lazy val takes = if least == most then s"$most" else if least == 0 then s"at most $most" else s"$least to $most"
      Option.when(count < least || count > most)(s"${d.name} takes $takes argument(s), given $count")
    }

  /** `T010` for each argument of `D of args`, written at `span`, that lacks a bound of `D`'s parameter. */
  private def arguments(s: TyperState, t: Type, span: Span): TyperState =
    t match
      case Applied(head, args) =>
        val params = s.symbols.typeParamsOf(head)
        val types = typeArgs(args)
        val sub = Members.Subst(Members.Subst.of(params, types), Set(head))
        val r = s.symbols.render
        params.zip(types).foldLeft(s) { case (si, (p, a)) =>
          Members.boundsOf(si.symbols, p).foldLeft(si) { (sj, declared) =>
            val (sk, bound) = Members.instantiate(sj, declared, sub)
            lazy val message = s"${r(t)}: ${r(a)} does not satisfy ${r(bound)}, " +
              s"the bound of ${s.symbols(head).name}'s parameter ${s.symbols(p).name}"
            if satisfies(sk, a, bound) then Merges.dischargeBound(sj, a, bound, span)
            else sj.error(DiagCode.T010, span, message)
          }
        }
      case _ => s

  private def entries(s: TyperState, bound: Type): List[Type] =
    bound match
      case Type.IsBound(bs) => Members.expandAliases(s.symbols, bs)
      case other            => List(other)

  private def fail(s: TyperState, value: Type, entry: Type, span: Span): TyperState =
    val r = s.symbols.render
    val hint = entry match
      case Type.CapRef(c, _, _) =>
        Members.notFunctor(s.symbols, s.unifier.zonk(value), c).orElse(noOrder(s, s.unifier.zonk(value), c))
      case _ => None

    /** Arguments not solved yet say nothing: `Ordering`, not `Ordering of ?2` (`Members.static`). */
    val shown = s.unifier.zonk(entry) match
      case Type.CapRef(c, args, _) if args.forall { case _: Type.TypeVar => true; case _ => false } =>
        Type.CapRef(c, Nil)
      case other => other
    s.error(DiagCode.T010, span, s"${r(s.unifier.zonk(value))} does not satisfy ${r(shown)}", hint)

  /** Constructor resolution (spec §8.5, §8.5.1): `Cap.ctor(args)` against the expected type. The
    * candidates are the data types whose `satisfies` maps `ctor`; a candidate fits when it
    * satisfies every capability of the expected bound (refinement calls stripped) or is the
    * expected data type.
    *
    * - **One fits:** the call constructs that variant and is recorded in `constructors`.
    * - **Several fit:** `Parsed` gives way to a type of the program's ([[preferOwn]]); several left
    *   are `T011`.
    * - **None fits, or the expected type is unknown:** `None`, so the call stays abstract until
    *   representation selection. A type the abstract value meets must satisfy the capability
    *   (`Unifier`): `f(Ordering.gt)` where `f` takes a data type without `Ordering` is `T010`. `Parsed` does not fit
    *   a bound in the prelude's code, which is typed once for all programs: it may give way to a program's type.
    */
  def constructor(s: TyperState, cap: SymbolId, call: Trees.StaticCall, pt: Proto)
      : Option[(TyperState, Type)] =
    val expected = pt.expected.map(s.unifier.resolve)

    /** In the prelude's code, only the prelude's data types are candidates (Rule 8.6). */
    val candidates = s.symbols.constructorsOf(cap, call.method)
      .filter((data, _) => !s.inPrelude || s.symbols(data).owner == SymbolId.Prelude)
    def fits(data: SymbolId): Boolean =
      expected match
        case Some(Type.TypeRef(d, _)) if s.symbols(d).kind == SymKind.Data => d == data
        case _ if s.inPrelude && parsed(s, data)                           => false
        case Some(Type.IsBound(bs))                                        =>
          val (s1, args) = Members.freshArgs(s, data)
          Members.expandAliases(s.symbols, bs).forall {
            case Type.CapRef(c, cargs, _) => holds(s1, Type.TypeRef(data, args), c, cargs).isDefined
            case _                        => true
          }
        case Some(Type.CapRef(c, cargs, _)) =>
          val (s1, args) = Members.freshArgs(s, data)
          holds(s1, Type.TypeRef(data, args), c, cargs).isDefined
        case _ => false
    preferOwn(s, candidates.filter((data, _) => fits(data))) match
      case List((data, variant)) =>
        val arity =
          s.members.lookup(cap, SymKind.StaticMethod, call.method).headOption.fold(0)(e => Members.arity(e.member.info))
        Members.static(s.copy(constructors = (call, data, variant) :: s.constructors), data, variant, expected).map {

          /** The call has the requirement's shape: defaulted trailing fields are filled in (Rule 8.1.a). */
          case (s1, Type.ArrowType(lhs, result, fx)) =>
            val fields = Members.params(lhs)
            if arity == 0 then (s1, result)
            else (s1, Type.ArrowType(Type.TupleType(fields.take(arity)), result, fx))
          case other => other
        }
      case Nil     => None
      case several =>
        val names = several.map((d, v) => s"${s.symbols(d).name}.$v").mkString(", ")
        Some((
          s.error(
            DiagCode.T011,
            call.span,
            s"ambiguous satisfaction for ${s.symbols(cap).name}.${call.method}: $names"
          ),
          Type.NeverType
        ))

  /** `fitting` without the prelude's `Parsed` where a type of the program's fits too: `Parsed` gives
    * way to it (`spec/stdlib.md` Rule S4.9.d), as in the backend's `Representation`.
    */
  private def preferOwn(s: TyperState, fitting: List[(SymbolId, String)]): List[(SymbolId, String)] =
    if !fitting.exists((data, _) => s.symbols(data).owner == SymbolId.Root) then fitting
    else fitting.filterNot((data, _) => parsed(s, data))

  private def parsed(s: TyperState, data: SymbolId): Boolean = s.symbols.prelude.get("Parsed").contains(data)

  /** An unsolved variable satisfies what its instantiation bound reaches; an unbounded one, anything. */
  private def unsolved(s: TyperState, id: Int, cap: SymbolId): Option[TyperState] =
    val bounds = s.unifier.boundsOf(id)
    Option.when(bounds.isEmpty || boundsReach(s, bounds, cap))(s)

  /** A `t satisfies C'` with `cap` in `closure(C')`. */
  private[typer] def declared(s: TyperState, t: Type, cap: SymbolId): Boolean =
    boundsReach(s, s.symbols.satisfactionsOf(t), cap)

  /** Data type `data` provides capability member `m` without a body: the derived `fold` (Rule
    * 7.4.a), for a `fold` that takes one function per variant; the accessor of a single-variant
    * data type's field (Rule 7.4.d), for a parameterless member whose result type the field has; a
    * member of `Functor`, `Show`, `Eq`, `Clone` or an order when Rule 7.4 derives that capability.
    */
  def derives(s: TyperState, data: SymbolId, m: Denotation): Boolean =
    val variants = s.symbols.variantsOf(data).toList
    val own = s.symbols.ownArguments(data)
    val sub =
      Members.Subst(Members.Subst.of(Nil, Nil), Set(m.id, m.owner), Some(Type.TypeRef(data, own)), own.lastOption)
    val (s1, sig) = Members.instantiate(s, m.info, sub)
    val result = sig match
      case Type.ArrowType(_, r, _) => r
      case value                   => value
    val params = Members.paramTypes(sig)
    val fold = m.name == "fold" && params.size == variants.size && params.forall {
      case _: Type.ArrowType => true
      case _                 => false
    }
    val accessor = params.isEmpty && variants.sizeIs == 1 &&
      s.symbols.fieldsOf(variants.head.id).exists(f => f.name == m.name && s1.tryUnify(result, f.info).isDefined)

    /** `!` satisfies every capability: the parameters are assumed to have it, so the question is
      * whether some instance derives it.
      */
    val anyInstance = s.symbols.parametersOf(data).map(_ => Type.NeverType)
    fold || accessor ||
    (s.symbols.preludeName(m.owner) != "Folding" && derived(s, Type.TypeRef(data, anyInstance), m.owner, Set.empty))

  /** Rule 7.4: `Folding` for any data with variants, `Functor` over the rightmost type parameter
    * when a derived `map` can rebuild it (`Members.functor`), and `Show` / `Eq` / `Clone` / `Ord`
    * when every field type has it (recursive fields assumed). A capability with `Self.fn`
    * requirements is never derived.
    *
    * A field's type is read at the instance `t`'s arguments, so `List of T` has `Show` only if
    * `T` has it. The shape test alone: it ignores declarations and `Clone`'s request ([[holds]]
    * applies both).
    */
  def derived(s: TyperState, t: Type.TypeRef, cap: SymbolId, assumed: Set[SymbolId]): Boolean =
    val key = (s.unifier.zonk(t), cap, assumed)
    answers.value match
      case _ if !Members.settled(key._1) => derivedOnce(s, t, key)
      case Some(known)                   =>
        known.getOrElse(
          key, {
            val answer = derivedOnce(s, t, key)
            known(key) = answer
            answer
          }
        )
      case None =>
        answers.withValue(Some(scala.collection.mutable.Map.empty))(derived(s, t, cap, assumed))

  /** The answers of [[derived]] within one check, by type, capability and assumptions: a type reached by several paths
    * (two fields of one type, nested) is decided once, so the walk is linear in the types. A type with a variable left
    * open is decided each time: the variable's bounds are another state's.
    */
  private val answers = scala.util.DynamicVariable[Option[scala.collection.mutable.Map[Derivation, Boolean]]](None)

  private type Derivation = (Type, SymbolId, Set[SymbolId])

  private def derivedOnce(s: TyperState, t: Type.TypeRef, key: Derivation): Boolean =
    val Type.TypeRef(data, args) = t
    val (_, cap, assumed) = key
    val capName = s.symbols.preludeName(cap)
    lazy val variants = s.symbols.variantsOf(data).toList
    capName match
      case "Folding" => variants.nonEmpty
      case "Functor" => Members.functor(s.symbols, data)

      /** A type that declares a lower tier of its order apart from `Ord` derives no `compare`, nor a `PartialOrd` it
        * does not declare (`spec/stdlib.md` §4.8): the derived `le` and `compare` would not be its `lt`'s.
        */
      case "PartialOrd" | "Ord"
          if lowerTier(s, data) && (capName == "Ord" || !declared(s, Type.TypeRef(data, Nil), cap)) =>
        false

      /** The derived `lt` and `le` are the derived `compare`'s (Rule 7.4). */
      case "StrictPartialOrd" | "PartialOrd" => s.symbols.prelude.get("Ord").exists(derived(s, t, _, assumed))

      /** Only where `Eq` is derived too (`spec/stdlib.md` §4.7.a, §4.8): an order stands beside the `==` it is
        * written for.
        */
      case "Substitutive" | "Ord" if s.declaredEq(Type.TypeRef(data, Nil)) => false
      case name if fieldDerived(name) && isArray(s, data) => args.forall(holds(s, _, cap, Nil, assumed).isDefined)
      case name if fieldDerived(name)                     =>
        variants.forall { v =>
          val (s1, types) = Members.fieldTypes(s, data, args, v.id)
          types.forall(holds(s1, _, cap, Nil, assumed + data).isDefined)
        }
      case _ => false

  /** Whether `data` declares `StrictPartialOrd` or `PartialOrd` through a capability that does not reach `Ord`: it
    * writes its `lt` (and `le`) itself.
    */
  private def lowerTier(s: TyperState, data: SymbolId): Boolean =
    val Seq(strict, ord) = Seq("StrictPartialOrd", "Ord").map(s.symbols.prelude.get(_).fold(-1)(_.toInt))
    s.symbols.satisfactionsOf(Type.TypeRef(data, Nil)).exists {
      case Type.CapRef(c, _, _) => s.members.closure(c).contains(strict) && !s.members.closure(c).contains(ord)
      case _                    => false
    }

  /** Why `t` lacks the order `cap` (`StrictPartialOrd`, `PartialOrd` or `Ord`, `spec/stdlib.md` §4.8): a data type in it, itself, an
    * argument or a field at any depth (a function's types aside), declares its `Eq` and writes no `cap`, so derives none.
    */
  def noOrder(s: TyperState, t: Type, cap: SymbolId): Option[String] =
    def unordered(d: SymbolId) = s.declaredEq(Type.TypeRef(d, Nil)) && !declared(s, Type.TypeRef(d, Nil), cap)
    def fields(d: SymbolId) = s.symbols.variantsOf(d).toList.flatMap(v => s.symbols.fieldsOf(v.id).map(_.info))
    @annotation.tailrec
    def reach(todo: List[Type], seen: Set[SymbolId]): Option[SymbolId] = todo match
      case Nil                                                                            => None
      case (_: (Type.ArrowType | Type.Generic)) :: rest                                   => reach(rest, seen)
      case Type.TypeRef(d, _) :: _ if unordered(d)                                        => Some(d)
      case Type.TypeRef(d, args) :: rest if s.symbols(d).kind == SymKind.Data && !seen(d) =>
        reach(args ++ fields(d) ++ rest, seen + d)
      case other :: rest => reach(other.children ++ rest, seen)
    val order = s.symbols.preludeName(cap)
    Option.when(Set("StrictPartialOrd", "PartialOrd", "Ord")(order))(reach(List(t), Set.empty)).flatten.map { d =>
      val name = s.symbols(d).name
      val written = List("StrictPartialOrd", "PartialOrd", "Ord").dropWhile(_ != order)
      s"$name declares its `Eq`, so it derives no order: write " +
        written.map(c => s"`$name satisfies $c`").mkString(" or ")
    }

  /** `cap of args` by one of the bounds `bs`, which gives `args` what it writes, through an alias or an inherited bound
    * too ([[Members.ancestors]]): a type (`Updating of (Cell, u64)`), or a rigid row that a forwarding parameter has, a
    * fixed prefix included. `Part` in a bound, the element of a `Self` not known there, gives nothing; where `unread`,
    * no type does.
    */
  private def throughBounds(s: TyperState, bs: List[Type], cap: SymbolId, args: List[Type], unread: Boolean = false)
      : Option[TyperState] =
    if !boundsReach(s, bs, cap) then None
    else if args.isEmpty || unread && Resources.rowParams(s.symbols, cap).isEmpty then Some(s)
    else
      bs.flatMap(Members.ancestors(s.symbols, _)).collect {
        case Type.CapRef(`cap`, as, _) if !as.exists(_.contains(Type.PartType)) => as
      } match
        case Nil  => Some(s)
        case ways => ways.iterator.flatMap(withArgs(s, _, args, Some(cap))).nextOption()

  /** The fixed entries of a row must all occur in the provided row. The open tail receives the set difference,
    * including the empty row. A type variable inside an effect argument is not a row tail.
    */
  private def matchRow(s: TyperState, required: Type, supplied: Type): Option[TyperState] =
    def entriesOf(t: Type): List[Type] = s.unifier.resolve(t) match
      case Type.UnitType         => Nil
      case Type.TupleType(items) => items.flatMap(entriesOf)
      case other                 => List(s.unifier.zonk(other))
    val (tails, fixed) = entriesOf(required).distinct.partition { case Type.TypeVar(_) => true; case _ => false }
    val available = entriesOf(supplied).distinct
    val common = fixed.toSet.intersect(available.toSet)
    val unmatched = fixed.filterNot(common)
    val remaining = available.filterNot(common)
    val matched = unmatched.foldLeft(Option(s -> remaining)) { (state, need) =>
      state.flatMap { (si, rest) =>
        val choices = rest.flatMap(p => si.tryUnify(need, p).map(_ -> p))
        choices match
          case List((next, p)) => Some(next -> rest.filterNot(_ == p))
          case _               => None
      }
    }
    matched.flatMap { (si, rest) =>
      tails match
        case Nil     => Option.when(rest.isEmpty)(si)
        case List(v) =>
          val row = rest match
            case Nil       => Type.UnitType
            case List(one) => one
            case many      => Type.TupleType(many)
          si.tryUnify(v, row)
        case _ => None
    }

  /** Unify the obligation's capability arguments with the satisfying type's element arguments. */
  private def withArgs(s: TyperState, recvArgs: List[Type], capArgs: List[Type], cap: Option[SymbolId] = None)
      : Option[TyperState] =
    if capArgs.isEmpty then Some(s)
    else
      val provided = recvArgs.takeRight(capArgs.size)
      if provided.size < capArgs.size then Some(s)
      else
        val rows = cap.toList.flatMap(Resources.rowParams(s.symbols, _)).toSet
        val params = cap.toList.flatMap(s.symbols.typeParamsOf)
        provided.zip(capArgs).zipWithIndex.foldLeft(Option(s)) { case (acc, ((p, a), i)) =>
          if params.lift(i).exists(rows) then acc.flatMap(matchRow(_, a, p))
          else acc.flatMap(_.tryUnify(a, p))
        }

  /** [[withArgs]] through the declared satisfactions of `t` that reach `cap`. One that writes `cap`'s
    * arguments, on its `satisfies` clause or on the `extends` clauses through which it reaches
    * `cap`, provides those: `Bytes satisfies Sized of (u8, u16)` does not satisfy `Sized of (u8,
    * u64)`. One that writes none provides `t`'s own arguments. The obligation holds if it holds
    * through one of them.
    */
  private def withDeclared(s: TyperState, t: Type, cap: SymbolId, capArgs: List[Type]): Option[TyperState] =
    if capArgs.isEmpty then Some(s) else fits(s, t, cap, capArgs).nextOption()

  /** The states in which a declared satisfaction of `t` reaches `cap of capArgs`, one for each that does. */
  def fits(s: TyperState, t: Type, cap: SymbolId, capArgs: List[Type]): Iterator[TyperState] =
    provided(s, t, cap).flatMap((si, args) => withArgs(si, args, capArgs, Some(cap)))

  /** The arguments each declared satisfaction of `t` that reaches `cap` provides it, as [[withDeclared]] reads them. */
  def provided(s: TyperState, t: Type, cap: SymbolId): Iterator[(TyperState, List[Type])] =
    val (dataParams, recvArgs) = t match
      case Type.TypeRef(d, args) => (s.symbols.parametersOf(d).map(s.symbols(_).name).zip(args).toMap, typeArgs(args))
      case _                     => (Map.empty[String, Type], Nil)
    def introduced(ty: Type): List[SymbolId] =
      ty.folded { case TypeF.TypeRefF(id, as) if s.symbols(id).kind == SymKind.TypeParam => id :: as.flatten }

    /** The arguments `c of args` gives `cap`, itself or through the `extends` clauses of
      * capabilities not in `seen`, if they are written. Where `c`'s arguments are not, they are
      * `recvArgs` (right-aligned), or fresh where it has too few.
      */
    def reaching(si: TyperState, c: SymbolId, args: List[Type], seen: BitSet): Option[(TyperState, List[Type])] =
      if c == cap then Option.when(args.nonEmpty)((si, args))
      else
        val params = si.symbols.typeParamsOf(c)
        val filled = if args.nonEmpty || recvArgs.size < params.size then args else recvArgs.takeRight(params.size)
        val sub = Members.Subst(Members.Subst.of(params, filled), Set(c), part = recvArgs.lastOption)
        val supers = si.symbols(c).info match
          case Type.IsBound(bs) => Members.expandAliases(si.symbols, bs)
          case _                => Nil
        supers.iterator
          .collect { case sup @ Type.CapRef(id, _, _) if reaches(si, id, cap) && !seen(id.toInt) => sup }
          .flatMap { sup =>
            val (s1, at) = Members.instantiate(si, sup, sub)
            reaching(s1, sup.sym, at.children, seen + c.toInt)
          }
          .nextOption()

    /** The Namer owns a `satisfies` clause's type variables at the root (or the prelude): each is
      * the data type's parameter of the same name, or else fresh.
      */
    def from(clause: Type.CapRef): (TyperState, List[Type]) =
      val named = introduced(clause).flatMap(p => dataParams.get(s.symbols(p).name).map(p.toInt -> _))
      val sub = Members.Subst(IntMap.from(named), Set(SymbolId.Root, SymbolId.Prelude), part = recvArgs.lastOption)
      val (s1, at) = Members.instantiate(s, clause, sub)
      reaching(s1, clause.sym, at.children, BitSet.empty).getOrElse((s, recvArgs))
    Members.expandAliases(s.symbols, s.symbols.satisfactionsOf(t)).iterator
      .collect { case clause @ Type.CapRef(c, _, _) if reaches(s, c, cap) => from(clause) }

  /** `c`'s `extends` closure contains `cap`. */
  private def reaches(s: TyperState, c: SymbolId, cap: SymbolId): Boolean = s.members.closure(c).contains(cap.toInt)
