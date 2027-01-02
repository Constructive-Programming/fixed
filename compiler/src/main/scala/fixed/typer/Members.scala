package fixed.typer

import scala.collection.immutable.{BitSet, IntMap}

import cats.Traverse
import fixed.ast.Tree
import fixed.core.{
  Denotation, EffectBound, EffectRow, SymKind, SymbolId, SymbolTable, SymbolicTerm, Type, TypeF, render
}

/** Signature lookup for the typer: instantiation of generic signatures, instance members (data
  * fields, capability methods reached through `satisfies` or a type variable's bound, and the
  * derived `fold`), and static members (effect operations, data constructors, derived `unfold`).
  *
  * Every result is an instantiated type: type variables the signature introduced become fresh
  * unification variables, `Self` becomes the receiver and `Part` its element type.
  */
object Members:

  /** Whether operation `op` of effect `effect` is abortive: its result is `!` (Rule E3.3). */
  def abortive(symbols: SymbolTable, effect: SymbolId, op: String): Boolean =
    symbols.membersOf(effect).find(_.name == op).exists(_.info match
      case Type.ArrowType(_, Type.NeverType, _) => true
      case _                                    => false)

  /** A member found by lookup, instantiated only when a call uses it; `origin` says where it came
    * from, for the backend (`Resolution`). `tier` orders what a data type has of its own before its
    * capabilities' members and those before its derived `fold`; `identity` is equal for two
    * candidates that are one member (Rule 6.2). A capability's member also has `called`, the name
    * it was found by, `cap` and `member`, as a diagnostic names them, and `at`, the capability's
    * arguments and `Part` where the receiver reaches the capability at two instantiations (Rule
    * 6.2.d), so that the prover tells them apart.
    */
  final case class Candidate(
      origin: Resolution,
      run: () => (TyperState, Type),
      tier: Int,
      identity: Matchable,
      called: String = "",
      cap: String = "",
      member: String = "",
      at: List[Type] = Nil,
      self: Option[Type] = None
  ):
    def apply(): (TyperState, Type) = run()

    /** The member as a diagnostic names it: `Stack.push`, `(Holder of u8).held`. */
    def shown: String = if cap.contains(' ') then s"($cap).$member" else s"$cap.$member"

  object Candidate:
    val Own = 0
    val Capability = 1
    val Derived = 2

  private val numericPrims = Set("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64")

  /** The candidates of a qualified call `cap.name(x, …)` on a receiver of type `resolved`: the
    * members of that name in `cap`'s chain on it, by `cap`'s names, whatever names a block in the
    * receiver's bound gives them (Rule 6.2.e); else the auto-derived ones.
    */
  def qualified(s: TyperState, resolved: Type, cap: SymbolId, name: String): List[Candidate] =
    val reaches = (c: Candidate) =>
      c.origin match
        case Resolution.CapMember(d, _) => s.members.closure(cap).contains(d.toInt)
        case _                          => false
    val unblocked = expandAliases(s.symbols, capabilities(s, resolved)).map {
      case r: Type.CapRef => Type.CapRef(r.sym, r.args)
      case other          => other
    }
    capMember(s, unblocked, resolved, name).filter(reaches) match
      case Nil   => candidates(s, resolved, name).filter(reaches)
      case found => found

  /** Where every summand of `resolved`'s bound that reaches capability `cap` excludes its member `member` (Rule
    * 6.2.f), by a block in the bound or in its `extends` chain: a summand's capability and the name it excludes.
    * A member a block renames is not excluded. `None` without such a summand.
    */
  def excluded(s: TyperState, resolved: Type, cap: SymbolId, member: SymbolId): Option[(SymbolId, String)] =
    val id = s.members.identity(member)
    val summands = expandAliases(s.symbols, capabilities(s, resolved)).collect {
      case b: Type.CapRef if s.members.closure(b.sym).contains(cap.toInt) => b
    }
    val kept = summands.map { b =>
      val methods = s.members.names(b.sym, Some(SymKind.Method))
      val names =
        methods.filter(n =>
          s.members.lookup(b.sym, SymKind.Method, n).exists(e => s.members.identity(e.member.id) == id)
        )
      (b, names.toList.sorted, names.exists(b.names.local(_, methods).isDefined))
    }
    kept.find(!_._3).filter(_ => !kept.exists(_._3)).map((b, names, _) =>
      b.sym -> names.headOption.getOrElse(s.symbols(member).name)
    )

  /** The static members `name` answers to on type `self` through its satisfactions: `u64.max`. */
  def satisfied(s: TyperState, self: Type, name: String): List[Candidate] =
    capMember(s, s.symbols.satisfactionsOf(self), self, name, SymKind.StaticMethod)

  /** A primitive numeric type, a type variable whose bound reaches `Numeric` (directly or through `extends`), or a
    * data type of the program that declares a satisfaction reaching it (`spec/stdlib.md` §4.9).
    */
  def isNumeric(s: TyperState, t: Type): Boolean = number(s, t, "Numeric")

  /** A type that an integer literal is a value of: [[isNumeric]], with `FromInteger`, which `Numeric` extends, for it. */
  def takesLiterals(s: TyperState, t: Type): Boolean = number(s, t, "FromInteger")

  private def number(s: TyperState, t: Type, cap: String): Boolean =
    t match
      case Type.PrimType(n)                => numericPrims(n)
      case _: (Type.IsBound | Type.CapRef) => s.propSelf.contains(t) && bounded(s, t, cap)
      case _                               => bounded(s, t, cap) || satisfyingData(s, t, cap)

  /** Whether `t` is a type parameter or a bound that reaches the prelude's `Integral`, whose values a prop reads as
    * integers without limits (`spec/properties.md` Rule P4.2.a).
    */
  def isIntegral(s: TyperState, t: Type): Boolean = bounded(s, t, "Integral")

  /** Whether `t` is a type parameter or an anonymous bound that reaches the prelude's capability `cap`. */
  private def bounded(s: TyperState, t: Type, cap: String): Boolean =
    abstractType(s, t) &&
      s.symbols.prelude.get(cap).exists(Satisfaction.boundsReach(s, capabilities(s, t), _))

  /** A data type that declares a satisfaction reaching the prelude's capability `cap`: at `Numeric` its operators, and at
    * `FromInteger` its literals, run the members its block writes, with the requirement's row, as at a type parameter
    * (`spec/stdlib.md` §4.9).
    */
  def satisfyingData(s: TyperState, t: Type, cap: String): Boolean =
    Some(t).collect { case Type.TypeRef(id, _) => id }.exists(id =>
      s.symbols(id).kind == SymKind.Data && s.symbols.prelude.get(cap).exists(Satisfaction.declared(s, t, _))
    )

  /** How to rewrite a signature: explicit replacements, owners whose type variables become fresh,
    * and what `Self` / `Part` stand for.
    */
  final case class Subst(
      mapping: IntMap[Type],
      freshOwners: Set[SymbolId],
      self: Option[Type] = None,
      part: Option[Type] = None
  )

  object Subst:
    /** `params` replaced positionally by `args`. */
    def of(params: List[SymbolId], args: List[Type]): IntMap[Type] =
      IntMap.from(params.iterator.zip(args).map((p, a) => p.toInt -> a))

  /** Rewrite `t` under `sub`, allocating one fresh variable per instantiated type variable. */
  def instantiate(s: TyperState, t: Type, sub: Subst): (TyperState, Type) =
    val (s1, _, out) = go(s, t, sub, sub.mapping)
    (s1, out)

  /** The type of function `f` at its use `ref`, with a fresh variable for each type parameter. The table records them: one
    * that stands in a bound alone (`A` in `C is Folding of A`) is not in the type.
    */
  def reference(s: TyperState, f: SymbolId, ref: Tree): (TyperState, Type) =
    val all = Type.TupleType(s.symbols(f).info :: s.symbols.typeParamsOf(f).map(Type.TypeRef(_, Nil)))
    val (s1, Type.TupleType(t :: at)) = instantiate(s, all, Subst(IntMap.empty, Set(f))): @unchecked
    (s1.copy(types = s1.types.instantiated(ref, at)), t)

  private def rebuildAll(s: TyperState, ts: List[Type], sub: Subst, m: IntMap[Type])
      : (TyperState, IntMap[Type], List[Type]) =
    val ((s1, m1), out) = Traverse[List].mapAccumulate((s, m), ts) { case ((si, mi), ti) =>
      val (si1, mi1, ti1) = go(si, ti, sub, mi)
      ((si1, mi1), ti1)
    }
    (s1, m1, out)

  private def go(s: TyperState, t: Type, sub: Subst, m: IntMap[Type]): (TyperState, IntMap[Type], Type) =
    def rebuild(parts: List[Type])(mk: List[Type] => Type) =
      val (s1, m1, out) = rebuildAll(s, parts, sub, m)
      (s1, m1, mk(out))
    t match
      case Type.TypeRef(id, Nil) if m.contains(id.toInt)  => (s, m, m(id.toInt))
      case Type.TypeRef(id, args) if m.contains(id.toInt) =>
        rebuild(args)(Unifier.applyHead(s.unifier.resolve(m(id.toInt)), _))
      case Type.TypeRef(id, args)
          if s.symbols(id).kind == SymKind.TypeParam && sub.freshOwners(s.symbols(id).owner) =>
        /** The variable first, so that its bounds, instantiated under the same mapping, may name it. */
        val numeric = isNumeric(s, Type.TypeRef(id, Nil)) && !anonymousParam(s, id)
        val (u, v) = s.unifier.fresh(numeric = numeric, default = None)

        /** The declared bounds: a member body's substituted ones (`rigidBounds`) are for its rigid uses. */
        val (s1, m1, bounds) = rebuildAll(s.copy(unifier = u), boundsOf(s.symbols, id), sub, m.updated(id.toInt, v))
        val withBounds = v match
          case Type.TypeVar(n) if bounds.nonEmpty =>
            TyperState.lenses.varBounds.modify(_.updated(n, bounds))(s1)
          case _ => s1
        go(withBounds, Type.TypeRef(id, args), sub, m1)
      case Type.ValueArg(SymbolicTerm.BoundVar(p)) if m.contains(p.toInt) => (s, m, m(p.toInt))

      /** A value parameter of a data type; one of a function is the argument the call gives, which no type knows. */
      case Type.ValueArg(SymbolicTerm.BoundVar(p))
          if sub.freshOwners(s.symbols(p).owner) && s.symbols(s.symbols(p).owner).kind == SymKind.Data =>
        val (s1, v) = s.fresh
        (s1, m.updated(p.toInt, v), v)
      case Type.SelfType(None)     => (s, m, sub.self.getOrElse(t))
      case Type.SelfType(Some(of)) =>
        val (s1, m1, to) = go(s, of, sub, m)
        val self = s1.unifier.resolve(sub.self.getOrElse(t))
        val from = sub.part.orElse(m1.get(PartKey)).getOrElse(to)
        self match
          case Type.TypeVar(id) if s1.unifier.boundsOf(id).nonEmpty && !s1.unifier.defaults.contains(id) =>
            val (u, v) = s1.unifier.sibling(id, from, to)
            (s1.copy(unifier = u), m1, v)
          case _ => (s1, m1, reshaped(s1.symbols, self, from, to))
      case Type.PartType =>
        sub.part.orElse(m.get(PartKey)) match
          case Some(p) => (s, m, p)
          case None    =>
            val (s1, v) = s.fresh
            (s1, m.updated(PartKey, v), v)
      case other =>
        val ((s1, m1), out) = other.mapAccumChildren((s, m)) { case ((si, mi), part) =>
          val (si1, mi1, out) = go(si, part, sub, mi)
          ((si1, mi1), out)
        }
        (s1, m1, out)

  /** A type parameter the Namer made for an anonymous bound `is C` (named as written). */
  def anonymousParam(s: TyperState, id: SymbolId): Boolean = s.symbols(id).name.startsWith("is ")

  /** Memo key for the fresh variable standing for an unknown `Part`. */
  private val PartKey: Int = -1

  /** `Self of to`, where `self` has elements `from` (`spec/type_system.md` §5.4): a type with its last argument replaced,
    * a bound with the `Part` of each of its capabilities replaced.
    *
    * ponytail: where a capability takes two arguments that are both `from`, the one its `Part` stands for is replaced.
    */
  def reshaped(symbols: SymbolTable, self: Type, from: Type, to: Type): Type =
    self match
      case Type.TypeRef(id, _) if symbols(id).kind == SymKind.TypeAlias =>
        Type.IsBound(expandAliases(symbols, List(self)).map(reshaped(symbols, _, from, to)))
      case Type.TypeRef(id, args)      => Type.TypeRef(id, args.dropRight(1) :+ to)
      case Type.IsBound(bs)            => Type.IsBound(bs.map(reshaped(symbols, _, from, to)))
      case r @ Type.CapRef(c, args, _) =>
        if symbols.typeParamsOf(c).nonEmpty then
          val at = args.zipWithIndex.collect { case (`from`, i) => i } match
            case List(i) => i
            case _       => partIndex(symbols, c)
          if args.isDefinedAt(at) then r.copy(args = args.updated(at, to)) else r
        else if args.nonEmpty || implicitPart(symbols, c) then r.copy(args = List(to))
        else r
      case _ => self

  /** The `Part` of a value with capabilities `bounds`, where one of them gives it. */
  def partOf(symbols: SymbolTable, bounds: List[Type]): Option[Type] =
    expandAliases(symbols, bounds).collectFirst(Function.unlift {
      case Type.CapRef(c, args, _) =>
        if symbols.typeParamsOf(c).isEmpty then args.lastOption else args.lift(partIndex(symbols, c))
      case _ => None
    })

  /** The place of `Part` among the parameters of capability `cap`, or -1. */
  private def partIndex(symbols: SymbolTable, cap: SymbolId): Int =
    partParam(symbols, cap).fold(-1)(symbols.typeParamsOf(cap).indexOf)

  /** Capabilities whose members are looked up on a concrete type that does not declare them
    * (`spec/stdlib.md` §4.7, §4.8, §4.10), and `Clone` (§4.11) except on data types and tuples,
    * which have it only on request. A call of one requires the receiver to have the capability
    * (`Typer.requireBound`, which for `Clone` gives the hint of `notCloned`). On an abstract receiver they are
    * not found, and [[lackedBound]] names the bound it lacks.
    */
  private val autoDerived = List("Show", "Eq", "StrictPartialOrd", "PartialOrd", "Ord", "Clone")

  /** A value of type `t` is used through a witness and its bound set only (a type parameter, or an
    * anonymous `is ...` bound), so it has no auto-derived member (P6 D10, `spec/type_system.md` Rule 5.1.3).
    */
  def abstractType(s: TyperState, t: Type): Boolean =
    t match
      case Type.TypeRef(id, _)              => s.symbols(id).kind == SymKind.TypeParam
      case _: Type.IsBound | _: Type.CapRef => true
      case _                                => false

  /** The capability among [[autoDerived]] that declares `member`. */
  def autoDerivedCap(s: TyperState, member: String): Option[SymbolId] =
    autoDerived.flatMap(s.symbols.prelude.get).find(s.symbols.membersOf(_).exists(_.name == member))

  /** The bound an abstract receiver lacks when it calls `member` of prelude capability `cap`: the
    * program's capability of the same name when it has `member`, itself or through `extends`
    * (it shadows `cap` in the program's code), and otherwise `cap`.
    */
  def lackedBound(s: TyperState, cap: SymbolId, member: String): SymbolId =
    s.symbols.scope.get(s.symbols.preludeName(cap))
      .filter(own => s.symbols(own).kind == SymKind.Cap && s.members.lookup(own, SymKind.Method, member).nonEmpty)
      .getOrElse(cap)

  /** Every instance member `name` on `recv`, best first: a data type's own field, then its
    * capabilities, then its derived `fold`. Calls with several candidates pick by argument shape.
    * `resolved` is the receiver's type with its variable already resolved.
    */
  def candidates(s: TyperState, resolved: Type, name: String): List[Candidate] =
    val own: List[Candidate] = resolved match
      case Type.TupleType(ts) =>
        s.symbols.prelude.get("Tuple").toList.flatMap(t => candidates(s, Type.TypeRef(t, ts), name))
      case t @ Type.TypeRef(id, args) if s.symbols(id).kind == SymKind.Data =>
        field(s, id, args, name).toList ++ capMember(s, capabilities(s, t), t, name) ++
          Paras.form(name).filter(_ => s.symbols.variantsOf(id).nonEmpty && !Codata.is(s.symbols, id)).map { form =>
            val origin = Resolution.DerivedFold(id, form)
            Candidate(origin, () => derivedFold(s, id, args, form), Candidate.Derived, origin)
          }
      case _ => capMember(s, capabilities(s, resolved), resolved, name)
    val data = resolved match
      case Type.TypeRef(id, _) => s.symbols(id).kind == SymKind.Data
      case _: Type.TupleType   => true
      case _                   => false
    val fallback =
      autoDerived.flatMap(s.symbols.prelude.get).filterNot(c => data && Satisfaction.onRequest(s, c))
    if own.nonEmpty || abstractType(s, resolved) then own
    else capMember(s, fallback.map(Type.CapRef(_, Nil)), resolved, name)

  /** The capabilities that declare instance member `name` among those of `t` and what these extend: `Bits` for `xor`,
    * also where `t` satisfies it through `SignedBits`.
    */
  def declaring(s: TyperState, t: Type, name: String): List[SymbolId] =
    capabilities(s, t).collect { case Type.CapRef(id, _, _) => s.members.lookup(id, SymKind.Method, name).map(_.cap) }
      .flatten.distinct

  /** The capabilities in scope that declare instance member `name` themselves, without those that only restate it: what a
    * choice point may take as a bound when `name` is called on it (`spec/type_system.md` §6.5.1).
    */
  def introducing(s: TyperState, name: String): List[SymbolId] =
    val caps = s.symbols.scopeFor(s.inPrelude).values.toList.distinct.filter(id =>
      s.symbols(id).kind == SymKind.Cap &&
        s.symbols.membersOf(id).exists(m => m.name == name && m.kind == SymKind.Method)
    )
    caps.filterNot(c => caps.exists(d => d != c && s.members.closure(c).contains(d.toInt))).sortBy(_.toInt)

  /** `bound` and the capabilities its `extends` chain reaches, each at the arguments `bound` gives it: one without an
    * `of` clause has the `Part` of the capability that extends it (`Optional of u64` is a `Folding of u64`).
    */
  def ancestors(symbols: SymbolTable, bound: Type): List[Type] =
    def reach(b: Type, seen: Set[SymbolId]): List[Type] = b match
      case Type.CapRef(c, args, _) if !seen(c) =>
        val types = Satisfaction.typeArgs(args)
        val at = symbols.argumentsOf(c, types)
        val part = partParam(symbols, c).fold(types.lastOption)(at.get)
        def passed(p: Type) = p match
          case Type.CapRef(sup, Nil, names) if implicitPart(symbols, sup) => Type.CapRef(sup, part.toList, names)
          case _ => replaced(p.substituted(at), part.map(Type.PartType -> _).toMap)
        val supers = symbols(c).info match
          case Type.IsBound(bs) if at.size == symbols.typeParamsOf(c).size => expandAliases(symbols, bs)
          case _                                                           => Nil
        b :: supers.flatMap(p => reach(passed(p), seen + c))
      case _ => Nil
    expandAliases(symbols, List(bound)).flatMap(reach(_, Set.empty))

  /** Rule 5.3: whether capability `c` has no `of` clause and members that use `Part`. */
  def implicitPart(symbols: SymbolTable, c: SymbolId): Boolean =
    val members = symbols.membersOf(c).toList
    !members.exists(m => m.kind == SymKind.TypeParam || m.kind == SymKind.ValueParam) &&
    members.exists(_.info.contains(Type.PartType))

  /** The merge items a receiver of type `resolved` has through its bound (`spec/type_system.md` Rule 6.2.g). */
  def mergesOn(s: TyperState, resolved: Type): Merges.Items =
    Merges.items(s, capabilities(s, resolved))

  /** The capabilities whose members a receiver of type `resolved` has: a data type's satisfactions
    * (and `Functor` where its shape derives it, Rule 7.4.c), a type parameter's or a bound's
    * capabilities, a primitive's satisfactions and `Numeric`; a numeric literal not solved yet has
    * `Numeric`'s (`3.add(4)`).
    */
  private def capabilities(s: TyperState, resolved: Type): List[Type] =
    val numeric = s.symbols.prelude.get("Numeric").map(Type.CapRef(_, Nil)).toList
    resolved match
      case t @ Type.TypeRef(id, _) if s.symbols(id).kind == SymKind.Data =>
        val derivedFunctor =
          s.symbols.prelude.get("Functor").filter(_ => functor(s.symbols, id)).map(Type.CapRef(_, Nil))
        (s.symbols.satisfactionsOf(t) ++ derivedFunctor).distinct
      case Type.TypeRef(id, _) if s.symbols(id).kind == SymKind.TypeParam => boundsOf(s, id)
      case t @ Type.PrimType(_)                                           =>
        s.symbols.satisfactionsOf(t) ++ numeric.filter(_ => isNumeric(s, t))
      case t @ Type.CapRef(_, _, _) => List(t)
      case Type.TypeVar(id)         => s.unifier.boundsOf(id) ++ numeric.filter(_ => s.unifier.isNumber(id))
      case Type.AppliedVar(id, _)   => s.unifier.boundsOf(id)
      case Type.IsBound(bs)         => bs
      case _                        => Nil

  /** A field of a single-variant data type, as a zero-argument member. */
  private def field(s: TyperState, data: SymbolId, args: List[Type], name: String): Option[Candidate] =
    s.symbols.variantsOf(data).toList match
      case variant :: Nil =>
        val fields = s.symbols.fieldsOf(variant.id).toList
        fields.find(_.name == name).map { f =>
          val (s1, t) = instantiate(s, f.info, Subst(Subst.of(s.symbols.parametersOf(data), args), Set.empty))
          val observes = Codata.is(s.symbols, data)
          val using = Effects.using(s1, List(f.id))
          val read = t match
            case Type.ArrowType(l, r, fx) if observes => Type.ArrowType(l, r, EffectRow(fx.effects ++ using.effects))
            case _                                    => Type.ArrowType(Type.TupleType(Nil), t, using)
          val found = (s1, read)
          val origin =
            if observes then Resolution.Observe(variant.id, fields.indexOf(f))
            else Resolution.Field(variant.id, fields.indexOf(f))
          Candidate(origin, () => found, Candidate.Own, origin)
        }
      case _ => None

  /** Member `name` of `kind` in `caps` or their `extends` chains, instantiated for receiver `recv`:
    * one table lookup per capability (see [[MemberTables]]). In the prelude's own code only the
    * prelude's capabilities count. One member reached through several capabilities of `caps` at one
    * instantiation is one candidate; the candidates come in the order of their declarations, so
    * that nothing depends on the order in which a sum is written (`spec/type_system.md` Rule 6.2).
    */
  private def capMember(
      s: TyperState,
      caps: List[Type],
      recv: Type,
      name: String,
      kind: SymKind = SymKind.Method,
      partOverride: Option[Type] = None
  ): List[Candidate] =
    val recvArgs = recv match
      case Type.TypeRef(_, as) => Satisfaction.typeArgs(as)
      case _                   => Nil

    /** A data type's `satisfies` clause names its parameters (`Box satisfies Holds of A`): here, the receiver's. */
    val own = recv match
      case Type.TypeRef(d, as) if s.symbols(d).kind == SymKind.Data => s.symbols.argumentsOf(d, as)
      case _                                                        => Map.empty
    val summands = expandAliases(s.symbols, caps).collect { case r: Type.CapRef =>
      r.copy(args = r.args.map(_.substituted(own)))
    }

    /** A block on the summand renames or excludes what its members are called here (Rule 6.2.f). */
    val found = summands.flatMap { r =>
      r.names.sources(name, s.members.names(r.sym), s.members.names(r.sym, Some(SymKind.Method)))
        .flatMap(s.members.lookup(r.sym, kind, _)).map(e =>
          e -> Reach(e.cap, e.written, r.sym, r.args)
        )
    }
    val visible = if s.inPrelude then found.filter((e, _) => s.symbols(e.cap).owner == SymbolId.Prelude) else found
    def instantiation(r: Reach) = arguments(s, r, recvArgs, partOverride)

    /** The instantiations of `cap` that `caps` reach, under any name. */
    def instances(cap: SymbolId) = summands.flatMap(r =>
      MemberTables.reached(s.symbols, r.sym, None, BitSet.empty).collect { case (`cap`, w) =>
        instantiation(Reach(cap, w, r.sym, r.args))._3
      }
    ).distinct
    val candidates = visible.map { (e, r) =>
      val (args, part, at) = instantiation(r)
      val params = s.symbols.typeParamsOf(e.cap)
      val shown =
        if params.nonEmpty then args else if r.written.getOrElse(r.rootArgs).nonEmpty then part.toList else Nil
      val sub = Subst(Subst.of(params, args), Set(e.member.id, e.cap, r.root), Some(recv), part)
      e -> Candidate(
        Resolution.CapMember(e.cap, e.member.id),
        () => instantiate(s, e.member.info, sub),
        Candidate.Capability,
        (s.members.identity(e.member.id), at),
        name,
        s.symbols.render(Type.CapRef(e.cap, shown)),
        e.member.name,
        if at.nonEmpty && instances(e.cap).sizeIs > 1 then at else Nil,
        Option.when(kind == SymKind.StaticMethod)(recv)
      )
    }
    candidates.sortBy((e, _) => (e.member.id.toInt, e.cap.toInt)).map(_._2).distinctBy(_.identity)

  /** Capability `cap`, reached from the root `root` of a bound at its arguments `rootArgs`, with the
    * arguments `extends` wrote for it on the way, in terms of the root's parameters (`None`: `cap`
    * is the root).
    */
  final private case class Reach(cap: SymbolId, written: Option[List[Type]], root: SymbolId, rootArgs: List[Type])

  /** The arguments of `r.cap` on a receiver whose type has arguments `recvArgs`, its `Part`, and the
    * two together as the member's instantiation, which tells its two instantiations apart (Rule 6.2.d).
    */
  private def arguments(s: TyperState, r: Reach, recvArgs: List[Type], partOverride: Option[Type])
      : (List[Type], Option[Type], List[Type]) =
    val params = s.symbols.typeParamsOf(r.cap)
    val rootParams = s.symbols.typeParamsOf(r.root)
    val rootArgs = typeArgs(s.symbols, r.root, r.rootArgs)
    val outer = rootParams.zip(rootArgs).toMap
    val capArgs = r.written.map(typeArgs(s.symbols, r.cap, _)).getOrElse(rootArgs)
    val args = (if capArgs.nonEmpty then capArgs else recvArgs.takeRight(params.size)).map(_.substituted(outer))

    /** A capability without parameters, extended without arguments, has its root's `Part`. */
    val inherited = rootArgs.lastOption.filter(_ => r.written.contains(Nil) && params.isEmpty && rootParams.isEmpty)
    val part =
      partOverride.orElse(capArgs.lastOption).orElse(inherited).orElse(recvArgs.lastOption).map(_.substituted(outer))
    (args, part, (if params.isEmpty then part.toList else args.take(params.size)).map(s.unifier.zonk))

  /** The arguments of `cap` that a satisfaction of `clause` gives a receiver whose type has arguments `recvArgs`, and
    * its `Part`: through the `extends` clauses from `clause`'s capability to `cap`.
    */
  def argumentsAt(s: TyperState, clause: Option[Type.CapRef], cap: SymbolId, recvArgs: List[Type])
      : (List[Type], Option[Type]) =
    clause.flatMap(c =>
      MemberTables.reached(s.symbols, c.sym, None, BitSet.empty).collectFirst { case (`cap`, w) =>
        val (args, part, _) = arguments(s, Reach(cap, w, c.sym, c.args), recvArgs, None)
        (args, partParam(s.symbols, cap).flatMap(p => args.lift(s.symbols.typeParamsOf(cap).indexOf(p))).orElse(part))
      }
    ).getOrElse((Nil, recvArgs.lastOption))

  /** Of `args`, written for `cap`'s `of` clause, those at its type parameters: a value parameter's is no type. */
  private def typeArgs(symbols: SymbolTable, cap: SymbolId, args: List[Type]): List[Type] =
    val of = symbols.membersOf(cap).filter(m => m.kind == SymKind.TypeParam || m.kind == SymKind.ValueParam).toList
    if of.size != args.size || of.forall(_.kind == SymKind.TypeParam) then args
    else of.zip(args).collect { case (m, a) if m.kind == SymKind.TypeParam => a }

  /** Whether `t` has no type variable the typer left unsolved. */
  def settled(t: Type): Boolean = !t.any { case _: (TypeF.TypeVarF | TypeF.AppliedVarF[?]) => true }

  /** The static members named `method` of the capabilities type `t` satisfies. */
  def statics(s: TyperState, t: Type, method: String): List[SymbolId] =
    expandAliases(s.symbols, s.symbols.satisfactionsOf(t)).collect { case Type.CapRef(cap, _, _) =>
      s.members.lookup(cap, SymKind.StaticMethod, method).map(_.member.id)
    }.flatten

  /** Replace type-alias references in a bound chain by their constituents; arguments given to
    * the alias pass to constituents that take none (`ArrayLike of A` is `Sequencing of A + ...`).
    */
  /** The capability that `Alias.m(…)` names, where `alias` is an alias of capabilities (Rule 5.8.a): the first of its
    * capabilities whose `extends` chain declares the static member `m` (`Bytes.cons` is `Sequencing.cons`).
    */
  def aliasOwner(symbols: SymbolTable, alias: SymbolId, m: String): Option[SymbolId] =
    def declares(cap: SymbolId, seen: Set[SymbolId]): Boolean =
      !seen(cap) &&
        (symbols.membersOf(cap).exists(d => d.kind == SymKind.StaticMethod && d.name == m) ||
          (symbols(cap).info match
            case Type.IsBound(supers) =>
              supers.exists { case Type.CapRef(c, _, _) => declares(c, seen + cap); case _ => false }
            case _ => false))
    if symbols(alias).kind != SymKind.TypeAlias || symbols.capability(alias).isDefined then None
    else
      expandAliases(symbols, List(Type.TypeRef(alias, Nil))).collectFirst {
        case Type.CapRef(c, _, _) if declares(c, Set.empty) => c
      }

  /** Declared type-parameter arity of capability `cap` (explicit `of` params, or 1 if it uses implicit `Part`). */
  private def capArity(symbols: SymbolTable, cap: SymbolId, seen: Set[SymbolId] = Set.empty): Int =
    if seen(cap) then 0
    else
      val explicit = symbols.typeParamsOf(cap).size
      if explicit > 0 then explicit
      else if MemberTables.methods(symbols, cap).exists(_.info.contains(Type.PartType)) then 1
      else
        val parents = symbols(cap).info match
          case Type.IsBound(bs) => bs.collect { case Type.CapRef(p, _, _) => p }
          case _                => Nil
        parents.map(capArity(symbols, _, seen + cap)).maxOption.getOrElse(0)

  def expandAliases(symbols: SymbolTable, bounds: List[Type]): List[Type] =
    bounds.flatMap {
      case Type.TypeRef(id, args) if symbols(id).kind == SymKind.TypeAlias =>
        symbols(id).info match
          case Type.IsBound(parts) =>
            expandAliases(
              symbols,
              parts.map {
                case r @ Type.CapRef(_, Nil, _) if args.nonEmpty =>
                  val n = capArity(symbols, r.sym)
                  if n == 0 then r else r.copy(args = args.take(n))
                case other => other
              }
            )
          case _ => Nil
      case other => List(other)
    }

  /** A type parameter's bound chain, aliases expanded; while one of its member's bodies is typed,
    * the bounds as substituted there (`TyperState.rigidBounds`).
    */
  def boundsOf(s: TyperState, param: SymbolId): List[Type] =
    s.rigidBounds.getOrElse(param.toInt, boundsOf(s.symbols, param))

  def boundsOf(symbols: SymbolTable, param: SymbolId): List[Type] =
    symbols(param).info match
      case Type.IsBound(bs) if symbols(param).kind == SymKind.TypeParam => expandAliases(symbols, bs)
      case _                                                            => Nil

  /** `fold` derived from a data type's variants (a catamorphism): one function per variant, its
    * fields with each recursive occurrence of the type (`Self` as declared) replaced by the result type `R`.
    * `para` (Rule 7.4.g, a paramorphism) passes twice each field that `fold` would fold: first as it
    * is, then the function that folds it, or what it is folded to ([[Paras]]).
    */
  private def derivedFold(s: TyperState, data: SymbolId, args: List[Type], form: Paras.Form): (TyperState, Type) =
    val (s0, r) = s.fresh
    val (sr, entry) = Rows.fresh(s0)
    val row = EffectRow(List(entry))
    val variants = s.symbols.variantsOf(data).toList
    val (s1, cases) = Traverse[List].mapAccumulate(sr, variants) { (si, v) =>
      val declared = s.symbols.fieldsOf(v.id).toList.flatMap { f =>
        val folded = foldedSelf(s.symbols, data, f.info, r)
        if folded == f.info || form == Paras.Form.Fold then List(folded)
        else if form == Paras.Form.Eager then List(f.info, folded)
        else List(f.info, Type.ArrowType(Type.TupleType(Nil), folded, row))
      }
      val sub = Subst(Subst.of(s.symbols.parametersOf(data), args), Set(v.id))

      /** One instantiation, so the original and folded types of a field share their fresh variables. */
      val (si1, fields) = instantiate(si, Type.TupleType(declared), sub)
      (si1, Type.ArrowType(fields, r, row))
    }
    val read = Effects.using(s, variants.flatMap(v => s.symbols.fieldsOf(v.id)).map(_.id))
    (s1, Type.ArrowType(Type.TupleType(cases), r, EffectRow(entry :: read.effects)))

  /** The static member `name` of the data type, effect, type parameter or capability `owner`,
    * instantiated: the first of [[staticCandidates]] where it is a capability's member. `at`, the type expected of the
    * call, decides whether a constructor builds the data type or one layer of it (inside a derived `unfold`), and gives
    * the values of its `of` clause.
    */
  def static(s: TyperState, owner: SymbolId, name: String, at: Option[Type]): Option[(TyperState, Type)] =
    val d = s.symbols(owner)
    d.kind match
      case SymKind.Effect =>
        s.symbols.membersOf(owner).find(m => m.kind == SymKind.Operation && m.name == name).map { op =>
          operation(s, owner, op.info, op.id)
        }
      case SymKind.Data =>
        s.symbols.variantsOf(owner).find(_.name == name) match
          case Some(v) => Some(construct(s, owner, v.id, at))
          case None if name == "fromUtf8" && s.symbols.prelude.get("String").contains(owner) => Some(stringFromUtf8(s))
          case None if unfolding(name) => Some(derivedUnfold(s, owner, name, at))
          case None                    => staticCandidates(s, owner, name).headOption.map(_())
      case _ => staticCandidates(s, owner, name).headOption.map(_())

  /** The capability members `name` answers to as a static member of `owner`: through a data type's
    * satisfactions, a type parameter's bounds, or a capability itself. Several are resolved as a
    * member call's candidates are (`Choice.choose`).
    */
  def staticCandidates(s: TyperState, owner: SymbolId, name: String): List[Candidate] =
    s.symbols(owner).kind match
      case SymKind.Data
          if !s.symbols.variantsOf(owner).exists(_.name == name) && !unfolding(name) =>
        val (s1, args) = freshArgs(s, owner)
        val self = Type.TypeRef(owner, args)
        capMember(s1, s1.symbols.satisfactionsOf(self), self, name, SymKind.StaticMethod)
      case SymKind.TypeParam =>
        /** A parameter bounded by a capability with a member that takes or gives a `Part` is a type
          * constructor: `M.pure(x)` is `M of typeof(x)`, and so is `R.empty`. Otherwise a static
          * member returns the parameter unapplied: `N.fromI64(300)` is `N`.
          */
        val bounds = boundsOf(s, owner)
        val caps = bounds.collect { case Type.CapRef(c, _, _) => c }
        val elementwise = caps.exists(c =>
          MemberTables.table(s.symbols, c).values.exists(_.values.flatten.exists(e =>
            e.member.info.contains(Type.PartType)
          ))
        )
        val (s1, part) = s.fresh
        val self = Type.TypeRef(owner, if elementwise then List(part) else Nil)
        capMember(s1, bounds, self, name, SymKind.StaticMethod, Option.when(elementwise)(part))
      case SymKind.Cap =>
        val (s1, args) = freshArgs(s, owner) match
          case (si, Nil) =>
            val (si1, part) = si.fresh
            (si1, List(part))
          case other => other
        val self = Type.IsBound(List(Type.CapRef(owner, args)))
        capMember(s1, List(Type.CapRef(owner, args)), self, name, SymKind.StaticMethod)
      case _ => Nil

  /** A constructor: `fields -> D` (or `D` for a unit variant); within an `unfold` step, the layer
    * form whose recursive fields hold the seed.
    */
  private def construct(
      s: TyperState,
      data: SymbolId,
      variant: SymbolId,
      at: Option[Type]
  ): (TyperState, Type) =
    val (s1, args) = builtArgs(s, data, at)
    val (result, declared) = at match
      case Some(Type.Layer(`data`, _, seed)) =>
        (Type.Layer(data, args, seed), foldedSelf(s.symbols, data, _, seed))
      case _ => (Type.TypeRef(data, args), identity[Type])
    val (s2, fields) = fieldTypes(s1, data, args, variant, declared, freshVariant = true)
    (s2, if fields.isEmpty then result else Type.ArrowType(Type.TupleType(fields), result, EffectRow.empty))

  /** Rule S3.7.a: `String.fromUtf8(bytes: Bytes) -> String with Decode`, `Bytes` the prelude's alias of capabilities
    * (an anonymous bound, `spec/type_system.md` Rule 5.8.a): a fresh variable that carries it at each call.
    */
  private def stringFromUtf8(s: TyperState): (TyperState, Type) =
    val (u, bytes) = s.unifier.fresh(numeric = false, default = None)
    val bounds = expandAliases(s.symbols, List(Type.TypeRef(s.symbols.prelude("Bytes"), Nil)))
    val s1 = bytes match
      case Type.TypeVar(n) => TyperState.lenses.varBounds.modify(_.updated(n, bounds))(s.copy(unifier = u))
      case _               => s.copy(unifier = u)
    val string = Type.TypeRef(s.symbols.prelude("String"), Nil)
    val decode = EffectRow(List(EffectBound(s.symbols.prelude("Decode"), Nil)))
    (s1, Type.ArrowType(Type.TupleType(List(bytes)), string, decode))

  /** Whether data type member `name` is a derived `unfold` or a part of its layered form ([[Unfolding]]). */
  private def unfolding(name: String): Boolean =
    name == "unfold" || name == "unfoldN" || name.startsWith("$")

  /** `unfold(seed: S, step: (S, S -> D) -> D) -> D` and `unfoldN(limit: u64, seed: S, end: D, step: (S, S -> D) -> D) -> D`
    * (Rule 7.4.b), of a call that [[Unfolding]] left to be reported; of its layered form, whose step is
    * `S -> layer of D over S`, `end` last; and the two `layer`s that are no variant, `$skip(seed)` and `$done(value)`.
    */
  private def derivedUnfold(
      s: TyperState,
      data: SymbolId,
      name: String,
      at: Option[Type]
  ): (TyperState, Type) =
    val (withParams, params) = builtArgs(s, data, at)
    val (withOwn, own) = withParams.fresh
    val (done, entry) = Rows.fresh(withOwn)
    val row = EffectRow(List(entry))
    val target = Type.TypeRef(data, params)
    val u64 = Type.PrimType("u64")
    def arrow(args: List[Type], result: Type) = Type.ArrowType(Type.TupleType(args), result, row)
    val seed = at.collect { case l: Type.Layer => l.seed }.getOrElse(own)
    val made = Type.Layer(data, params, seed)
    val whole = arrow(List(seed, arrow(List(seed), target)), target)
    val step = arrow(List(seed), made)
    val signature = (name, Unfolding.layered(name)) match
      case ("unfold", _)             => arrow(List(seed, whole), target)
      case ("unfoldN", _)            => arrow(List(u64, seed, target, whole), target)
      case (Unfolding.skip, _)       => Rows.rowless(arrow(List(seed), made))
      case (Unfolding.done, _)       => Rows.rowless(arrow(List(target), made))
      case (_, Some(l)) if l.bounded => arrow(List(u64, seed, step, target), target)
      case _                         => arrow(List(seed, step), target)
    (done, signature)

  /** An effect operation's signature, instantiated. Its row also names the effect itself, with the
    * fresh `of` arguments, so calling the operation performs the effect (`spec/effects.md` §3.2).
    */
  private def operation(s: TyperState, effect: SymbolId, info: Type, op: SymbolId): (TyperState, Type) =
    val (s1, args) = freshArgs(s, effect)
    instantiate(s1, info, Subst(Subst.of(s1.symbols.typeParamsOf(effect), args), Set(op))) match
      case (s2, Type.ArrowType(l, r, fx)) =>
        val own = EffectBound(effect, args) :: Effects.using(s, List(op)).effects
        (s2, Type.ArrowType(l, r, EffectRow(fx.effects ::: own)))
      case other => other

  /** Fresh variables for the `of` parameters of `owner` (a data type, an effect or a capability),
    * each keeping its declared bound, which every type it is later solved to must satisfy.
    */
  def freshArgs(s: TyperState, owner: SymbolId): (TyperState, List[Type]) =
    val (s1, _, args) =
      rebuildAll(
        s,
        s.symbols.ownArguments(owner),
        Subst(IntMap.empty, Set(owner)),
        IntMap.empty
      )
    (s1, args)

  /** The arguments of a value of `data` built where type `at` is expected (Rule 7.3.c): its value arguments are those of
    * `at`, or their defaults where it is another type or not known.
    */
  def builtArgs(s: TyperState, data: SymbolId, at: Option[Type]): (TyperState, List[Type]) =
    val (s1, fresh) = freshArgs(s, data)
    val known = at.collect {
      case Type.TypeRef(`data`, as) if as.size == fresh.size => as
      case Type.Layer(`data`, as, _)                         => as
    }.getOrElse(s.symbols.defaultsOf(data).zip(fresh).map((d, v) => d.getOrElse(v)))
    val values = known.take(s.symbols.valueParamsOf(data).size)
    (s1, values ++ fresh.drop(values.size))

  /** The field types of `variant` at `args`, each declared type first passed through `declared`. */
  def fieldTypes(
      s: TyperState,
      data: SymbolId,
      args: List[Type],
      variant: SymbolId,
      declared: Type => Type = identity,
      freshVariant: Boolean = false
  ): (TyperState, List[Type]) =
    val freshOwners = if freshVariant then Set(variant) else Set.empty[SymbolId]
    val sub = Subst(Subst.of(s.symbols.parametersOf(data), args), freshOwners)
    val (s1, _, out) = rebuildAll(s, s.symbols.fieldsOf(variant).toList.map(f => declared(f.info)), sub, sub.mapping)
    (s1, out)

  /** `Self` as declared: `data` at its own type parameters. Only a field of this type is recursive
    * (Rule 7.4.a): at `Tree of Tree of u64` a field `value: Tree of u64` is an element, and so is a
    * field `M of (B, A)` in `M of (A, B)`. Decided before instantiation, where they differ.
    */
  def declaredSelf(symbols: SymbolTable, data: SymbolId): Type =
    Type.TypeRef(data, symbols.ownArguments(data))

  /** Declared field type `t` of `data` with each recursive position replaced by `by`: `Self`, and
    * `Self` inside the last argument of a data type a derived member maps through ([[through]]).
    * Elsewhere `Self` stays (Rule 7.4.a.1: the field is passed unfolded).
    */
  def foldedSelf(symbols: SymbolTable, data: SymbolId, t: Type, by: Type): Type =
    if t == declaredSelf(symbols, data) then by
    else
      through(symbols, t) match
        case Some((f, args)) => Type.TypeRef(f, args.init :+ foldedSelf(symbols, data, args.last, by))
        case None            => t

  /** `t` as a data type and its arguments when a derived member reaches into its last argument:
    * the data type is a derived [[functor]].
    */
  def through(symbols: SymbolTable, t: Type): Option[(SymbolId, List[Type])] =
    applied(symbols, t).filter((f, _) => functor(symbols, f))

  /** `t` as a data type applied to arguments, and those arguments. */
  private def applied(symbols: SymbolTable, t: Type): Option[(SymbolId, List[Type])] =
    t match
      case Type.TypeRef(f, args) if args.nonEmpty && symbols(f).kind == SymKind.Data => Some((f, args))
      case _                                                                         => None

  /** Whether `data` derives `Functor` (Rule 7.4.c, narrowed): its rightmost type parameter occurs
    * in a field, has no bound, and a derived `map` can rebuild every occurrence ([[unmapped]]).
    */
  def functor(symbols: SymbolTable, data: SymbolId): Boolean =
    symbols.typeParamsOf(data).lastOption.exists { p =>
      symbols.variantsOf(data).exists(v => symbols.fieldsOf(v.id).exists(f => f.info.contains(Type.TypeRef(p, Nil))))
    } && boundedLast(symbols, data).isEmpty && unmapped(symbols, data).isEmpty

  /** `data`'s rightmost type parameter, if it has a bound. A derived `map` takes any result type
    * `B`, and would build `data` at a `B` that does not satisfy that bound.
    */
  private def boundedLast(symbols: SymbolTable, data: SymbolId): Option[SymbolId] =
    symbols.typeParamsOf(data).lastOption.filter(boundsOf(symbols, _).nonEmpty)

  /** `t` with each type `by` maps replaced. */
  def replaced(t: Type, by: Map[Type, Type]): Type =
    if by.isEmpty then t else by.getOrElse(t, t.mapChildren(replaced(_, by)))

  /** Rule 5.3: the parameter `Part` is in capability `cap` with an `of` clause, its first type parameter that its
    * members' signatures or its `extends` clauses use, else its only one; none for a capability without one, or a
    * `Part`-less one.
    */
  def partParam(symbols: SymbolTable, cap: SymbolId): Option[SymbolId] =
    lazy val used = symbols(cap).info :: MemberTables.methods(symbols, cap).map(_.info).toList
    val params = symbols.typeParamsOf(cap)
    params.find(p => used.exists(_.refersTo(p))).orElse(Option.when(params.sizeIs == 1)(params.head))

  /** The first field of `data` that holds its rightmost type parameter where a derived `map` cannot
    * rebuild it, followed by the field of the nested data type that blocks it, if any. Each
    * occurrence must be the parameter itself, or inside the last argument of a data type (`data`
    * at any arguments among them) whose rightmost parameter is unbounded and rebuilt in turn, with
    * no other argument of that type mentioning it. Each data type is checked once per search: one already
    * visited, being checked further up or found rebuildable, is taken as rebuildable.
    */
  def unmapped(symbols: SymbolTable, data: SymbolId): List[Denotation] =
    val visited = collection.mutable.Set(data)
    def search(d: SymbolId): List[Denotation] =
      symbols.typeParamsOf(d).lastOption.fold(Nil) { p =>
        val param = Type.TypeRef(p, Nil)
        def blocked(t: Type): Option[List[Denotation]] =
          if !t.contains(param) || t == param then None
          else
            applied(symbols, t) match
              case Some((f, args)) if !args.init.exists(_.contains(param)) && boundedLast(symbols, f).isEmpty =>
                blocked(args.last).orElse(Option.when(visited.add(f))(search(f)).filter(_.nonEmpty))
              case _ => Some(Nil)
        symbols.variantsOf(d).iterator.flatMap(v => symbols.fieldsOf(v.id))
          .flatMap(f => blocked(f.info).map(f :: _)).nextOption().getOrElse(Nil)
      }
    search(data)

  /** When `cap` is `Functor` and `t` a data type that does not derive it, a hint saying why: its
    * rightmost type parameter is bounded ([[boundedLast]]), or naming the field a derived `map`
    * cannot rebuild ([[unmapped]]).
    */
  def notFunctor(symbols: SymbolTable, t: Type, cap: SymbolId): Option[String] =
    t match
      case Type.TypeRef(id, _) if symbols.preludeName(cap) == "Functor" && symbols(id).kind == SymKind.Data =>
        (boundedLast(symbols, id), unmapped(symbols, id)) match
          case (Some(p), _) =>
            val bound = boundsOf(symbols, p).map(symbols.render).mkString(" + ")
            Some(s"map is not derived: the last type parameter of ${symbols(id).name} is bounded " +
              s"(${symbols(p).name} is $bound), and map must accept any result type")
          case (None, Nil)    => None
          case (None, fields) =>
            val shown = fields.map(f => s"${symbols(f.owner).name}.${f.name}: ${symbols.render(f.info)}")
            Some(s"a derived map cannot rebuild field ${shown.mkString(", through ")}")
      case _ => None

  /** A signature's parameter count (0 for a non-function). */
  def arity(t: Type): Int = paramTypes(t).size

  /** A signature's parameter types (none for a non-function). */
  def paramTypes(t: Type): List[Type] =
    t match
      case Type.ArrowType(lhs, _, _) => params(lhs)
      case _                         => Nil

  /** An arrow's left-hand side is always its parameter list, a `TupleType` of any arity, so a
    * single `()` parameter and no parameters stay distinct.
    */
  def params(lhs: Type): List[Type] =
    lhs match
      case Type.TupleType(ts) => ts
      case single             => List(single)
