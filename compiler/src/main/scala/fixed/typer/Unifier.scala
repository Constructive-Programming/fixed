package fixed.typer

import scala.collection.immutable.{BitSet, IntMap}

import dev.constructive.eo.generics.lens
import fixed.core.{EffectBound, EffectRow, SymbolId, Type, TypeF}

/** A persistent substitution over [[Type.TypeVar]]s. `bindings` is indexed by variable id (ids are
  * dense); an unbound variable's slot holds the variable itself. A variable may be required to be
  * `Numeric`; a literal's variable carries the type it defaults to when nothing else solves it
  * (`i64` / `f64`), and is solved to a type that has a value for an integer literal (`literals`). A float literal's variable may be solved to no primitive type except `f32` or
  * `f64`; an integer literal that meets it takes the float literal's default: `3 + 2.5` is `f64`,
  * and `x + 2.5` with `x: u64` is a mismatch. A variable instantiated from a bounded type
  * parameter keeps that bound: members resolve on it before it is solved, and every type it is
  * solved to must satisfy it (`bind`). A `diverging` variable, the type of a `handle` its clauses
  * left unconstrained, is `!` unless solved. `tuple` is the `Tuple` data type, which a 2-tuple
  * equals.
  *
  * `numeric` is supplied by the typer: it decides whether a solved type satisfies `Numeric`.
  */
final case class Unifier(
    bindings: Vector[Type],
    numericVars: BitSet,
    defaults: IntMap[Type],
    varBounds: IntMap[List[Type]],
    tuple: Option[SymbolId],
    next: Int,
    obligations: List[(Type, Type)],
    paramBounds: SymbolId => List[Type] = _ => Nil,
    diverging: BitSet = BitSet.empty,
    choices: BitSet = BitSet.empty,
    ancestors: Type => List[Type] = _ => Nil,
    rowVars: SymbolId => Boolean = _ => false,
    inferredEffects: SymbolId => Boolean = _ => false,
    rowPairs: List[(EffectRow, EffectRow)] = Nil,
    rowParam: (SymbolId, Int) => Option[SymbolId] = (_, _) => None,
    literals: Type => Boolean = _ => true,
    kin: IntMap[List[Unifier.Kin]] = IntMap.empty,
    reshape: (Type, Type, Type) => Type = (t, _, _) => t,
    generic: SymbolId => Boolean = _ => false,
    lost: Set[SymbolId] = Set.empty
):

  def fresh(numeric: Boolean, default: Option[Type]): (Unifier, Type) =
    val v = Type.TypeVar(next)
    (
      copy(
        bindings = bindings :+ v,
        numericVars = if numeric then numericVars.incl(next) else numericVars,
        defaults = default.fold(defaults)(defaults.updated(next, _)),
        next = next + 1
      ),
      v
    )

  /** Whether variable `id` is a number's: of a literal, or required to be `Numeric`. */
  def isNumber(id: Int): Boolean = numericVars.contains(id) || defaults.contains(id)

  /** The bound an unsolved variable was instantiated with. */
  def boundsOf(id: Int): List[Type] = varBounds.getOrElse(id, Nil)

  /** Follow variable bindings until an unbound variable or a non-variable type. */
  def resolve(t: Type): Type =
    t match
      case Type.TypeVar(id) =>
        bindings(id) match
          case Type.TypeVar(`id`) => t
          case bound              => resolve(bound)
      case Type.AppliedVar(id, args) =>
        bindings(id) match
          case Type.TypeVar(`id`) => t
          case head               => resolve(Unifier.applyHead(resolve(head), args))
      case _ => t

  /** `t` with every bound variable replaced, recursively; [[any]] asks of that type without building it. */
  def zonk(t: Type): Type = resolve(t).mapChildren(zonk)
  def any(t: Type)(own: PartialFunction[TypeF[Boolean], Boolean]): Boolean = t.foldedAs(resolve)(own)(using TypeF.or)

  /** Solve every still-unbound literal variable to the default of the variable it resolves to:
    * `bind` moves a float literal's default there, so `3 + 2.5` defaults to `f64` whichever literal
    * comes first; a literal's own default `d` is used only if that variable has none, which `bind`
    * never leaves. Then every still-unbound `diverging` variable (the type of a `handle` its
    * clauses left unconstrained) is `!`.
    */
  def applyDefaults: Unifier =
    val defaulted = (defaults.toList ++ diverging.toList.map(_ -> Type.NeverType)).foldLeft(this) {
      case (u, (id, d)) =>
        u.resolve(Type.TypeVar(id)) match
          case Type.TypeVar(free) => u.copy(bindings = u.bindings.updated(free, defaults.getOrElse(free, d)))
          case _                  => u
    }

    /** A choice point still open is the bound its uses left it ([[choice]]). */
    choices.foldLeft(defaulted) { (u, id) =>
      u.resolve(Type.TypeVar(id)) match
        case Type.TypeVar(free) if u.boundsOf(free).nonEmpty =>
          u.copy(bindings = u.bindings.updated(free, Type.IsBound(u.boundsOf(free).map(u.zonk).distinct)))
        case _ => u
    }

  /** A fresh variable for a choice point of bound `bounds` (`spec/type_system.md` §6.5.1): the bounds of the variables
    * it meets join its own, and [[applyDefaults]] solves it to the bound they leave.
    */
  def choice(bounds: List[Type]): (Unifier, Type) =
    val (u, v) = fresh(numeric = false, default = None)
    (u.copy(varBounds = u.varBounds.updated(next, bounds), choices = u.choices.incl(next)), v)

  /** `Self of to` where `Self` is the choice point `of` with elements `from` (`spec/type_system.md` Rule 5.4.c): a choice
    * point of its own, with the bounds of `of` at its elements. The two have one representation, so a capability or a
    * type that either takes, the other takes too ([[related]]).
    */
  def sibling(of: Int, from: Type, to: Type): (Unifier, Type) =
    val (u, v) = choice(boundsOf(of).map(reshape(_, from, to)))
    def add(k: IntMap[List[Unifier.Kin]], id: Int, other: Unifier.Kin) = k.updated(id, other :: k.getOrElse(id, Nil))
    val one = add(u.kin, of, Unifier.Kin(from, v, to))
    (u.copy(kin = add(one, next, Unifier.Kin(to, Type.TypeVar(of), from))), v)

  /** What variable `id` has become, `t`, for each choice point that shares its representation: the same type at the
    * other's elements, or the capabilities of `t`'s bound that the other lacks.
    */
  private def related(id: Int, t: Type, numeric: Type => Boolean): Solved =
    kin.getOrElse(id, Nil).foldLeft[Solved](Right(this)) { (acc, k) =>
      acc.flatMap { u =>
        (t, u.resolve(k.other)) match
          case (Type.TypeVar(own), Type.TypeVar(other)) =>
            val has = u.boundsOf(other).collect { case Type.CapRef(c, _, _) => c }.toSet
            u.boundsOf(own).filter { case Type.CapRef(c, _, _) => !has(c); case _ => false } match
              case Nil     => Right(u)
              case missing =>
                val (u1, v) = u.choice(missing.map(u.reshape(_, k.own, k.element)))
                u1.unify(Type.TypeVar(other), v, numeric)
          case (Type.TypeVar(_), _) => Right(u)
          case (_, other)           => u.unify(other, u.reshape(t, k.own, k.element), numeric)
      }
    }

  /** Require `t` to be `Numeric`. */
  def requireNumeric(t: Type, numeric: Type => Boolean): Solved =
    resolve(t) match
      case Type.TypeVar(id)        => Right(copy(numericVars = numericVars.incl(id)))
      case Type.NeverType          => Right(this)
      case other if numeric(other) => Right(this)
      case _                       => Left(())

  /** Make `a` and `b` equal. `Left` carries no message: the caller reports the mismatch with both
    * zonked types. Unifying a type with an `is ...` bound records an obligation ([[oblige]]).
    */
  def unify(a: Type, b: Type, numeric: Type => Boolean): Solved =
    if a eq b then Right(this)
    else
      val (x, y) = (resolve(a), resolve(b))
      if x eq y then Right(this) else unifyDistinct(x, y, numeric)

  private def unifyDistinct(a: Type, b: Type, numeric: Type => Boolean): Solved =
    (a, b) match
      case (Type.NeverType, _) | (_, Type.NeverType)                                        => Right(this)
      case (Type.TypeVar(x), Type.TypeVar(y)) if x == y                                     => Right(this)
      case (Type.AppliedVar(x, xs), Type.AppliedVar(y, ys)) if x == y && xs.size == ys.size => unifyAll(xs, ys, numeric)
      case (Type.AppliedVar(x, xs), full @ (_: Type.TypeRef | _: Type.CapRef)) => bindHead(x, xs, full, numeric)
      case (full @ (_: Type.TypeRef | _: Type.CapRef), Type.AppliedVar(x, xs)) => bindHead(x, xs, full, numeric)

      /** A bound that is numeric is `Self` of a prop, which a literal takes as it takes a type parameter. */
      case (bound @ Capabilities(_), Type.TypeVar(y))
          if constrained(y) && !numeric(bound) && !(defaults.contains(y) && literals(bound)) =>
        Right(oblige(Type.TypeVar(y), bound))
      case (Type.TypeVar(x), t)                                     => bind(x, t, numeric)
      case (t, Type.TypeVar(y))                                     => bind(y, t, numeric)
      case (bound @ Capabilities(xs), value @ Capabilities(ys))     => oblige(value, bound).unifyShared(xs, ys, numeric)
      case (bound: Type.IsBound, value)                             => Right(oblige(value, bound))
      case (expected, value: Type.IsBound)                          => Right(oblige(expected, value))
      case (Type.ArrowType(l1, r1, e1), Type.ArrowType(l2, r2, e2)) =>
        unify(l1, l2, numeric).flatMap(_.unify(r1, r2, numeric)).flatMap(_.unifyRows(e1, e2, numeric))
      case (Type.Generic(ps, bs, f), Type.Generic(qs, cs, g)) if ps.sizeIs == qs.size =>
        val by = qs.zip(ps).toMap
        if bs.map(_.map(zonk)) == cs.map(_.map(c => zonk(c).renamed(by))) then unify(f, g.renamed(by), numeric)
        else Left(())
      case (Type.TupleType(xs), Type.TupleType(ys)) if xs.size == ys.size => unifyAll(xs, ys, numeric)

      /** A higher-kinded type variable used bare (`M`) and applied (`M of A`) names the same type. */
      case (Type.TypeRef(s1, xs), Type.TypeRef(s2, ys)) if s1 == s2 =>
        if xs.size == ys.size then dataArguments(s1, xs, ys, numeric) else sameHead(xs, ys, numeric)
      case (Type.CapRef(s1, xs, _), Type.CapRef(s2, ys, _)) if s1 == s2                   => sameHead(xs, ys, numeric)
      case (Type.TupleType(List(a, b)), Type.TypeRef(t, List(x, y))) if tuple.contains(t) =>
        unifyAll(List(a, b), List(x, y), numeric)
      case (Type.TypeRef(t, List(x, y)), Type.TupleType(List(a, b))) if tuple.contains(t) =>
        unifyAll(List(x, y), List(a, b), numeric)

      /** A capability used as a type is an anonymous bound: an obligation, like `is C`. */
      case (bound: Type.CapRef, value)    => Right(oblige(value, bound))
      case (expected, value: Type.CapRef) => Right(oblige(expected, value))
      case (Type.Layer(d1, xs, s1), Type.Layer(d2, ys, s2)) if d1 == d2 && xs.size == ys.size =>
        unifyAll(xs :+ s1, ys :+ s2, numeric)
      case (x, y) if x == y => Right(this)
      case _                => Left(())

  /** Rule E8.6: two rows are equal as sets. The entries that only one has go to the last free variable of the other. A
    * row with several variables says less than what each stands for in the end, so the pair is looked at again when
    * everything is solved (`rowPairs`). An effect that is inferred after typing (`Cleanup`) is not compared. Where a
    * row has no place for the read of an owner of a `generic` type, the read is `lost`: the owner takes no resource.
    */
  private def unifyRows(x: EffectRow, y: EffectRow, numeric: Type => Boolean): Solved =
    if x == y then Right(this)
    else
      val ((xs, xv), (ys, yv)) = (entries(x), entries(y))
      val (met, alone, left) = xs.foldLeft((this, List.empty[EffectBound], ys)) { case ((u, only, rest), e) =>
        rest.filter(_.sym == e.sym).sortBy(_ != e).iterator
          .flatMap(o => u.unifyAll(e.args, o.args, numeric).toOption.map(_ -> o)).nextOption()
          .fold((u, e :: only, rest)) { (u1, o) => (u1, only, rest.filterNot(_ == o)) }
      }
      val vars = xv.lastOption -> yv.lastOption
      val (lostX, onlyX) = if yv.isEmpty then alone.partition(e => generic(e.sym)) else (Nil, alone)
      val (lostY, onlyY) = if xv.isEmpty then left.partition(e => generic(e.sym)) else (Nil, left)
      val noted = met.copy(
        rowPairs = if xv.sizeIs > 1 || yv.sizeIs > 1 then (x, y) :: met.rowPairs else met.rowPairs,
        lost = met.lost ++ (lostX ++ lostY).map(_.sym)
      )
      def give(u: Unifier, v: Int, es: List[EffectBound], tail: List[Type]): Solved =
        val row = es.map(u.asType) ++ tail match
          case List(one) => one
          case many      => Type.TupleType(many)
        if u.occurs(v, row) then Left(()) else Right(u.copy(bindings = u.bindings.updated(v, row)))
      vars match
        case (Some(a), Some(b)) if a == b && onlyX.isEmpty && onlyY.isEmpty => Right(noted)
        case (Some(a), Some(b))                                             =>
          val (u, rest) = noted.fresh(numeric = false, default = None)
          if a == b then give(u, a, onlyX ++ onlyY, List(rest))
          else give(u, a, onlyY, List(rest)).flatMap(give(_, b, onlyX, List(rest)))
        case (Some(a), None) if onlyX.isEmpty => give(noted, a, onlyY, Nil)
        case (None, Some(b)) if onlyY.isEmpty => give(noted, b, onlyX, Nil)
        case _                                => Either.cond(onlyX.isEmpty && onlyY.isEmpty, noted, ())

  /** The effects and rigid row variables of `row`, and its variables that are not solved. */
  private def entries(row: EffectRow): (List[EffectBound], List[Int]) =
    def of(e: EffectBound): List[Either[Int, EffectBound]] =
      if !rowVars(e.sym) then List(Right(e))
      else
        resolve(e.args.head) match
          case Type.TypeVar(id)                       => List(Left(id))
          case Type.TupleType(items)                  => items.flatMap(i => of(EffectBound(e.sym, List(i))))
          case Type.UnitType                          => Nil
          case t @ Type.TypeRef(id, _) if rowVars(id) => List(Right(EffectBound(id, List(t))))
          case Type.TypeRef(id, args)                 => List(Right(EffectBound(id, args)))
          case other                                  => List(Right(EffectBound(e.sym, List(other))))
    val all = row.effects.filterNot(e => inferredEffects(e.sym)).flatMap(of)
    (
      all.collect { case Right(e) if !inferredEffects(e.sym) => e }.distinct,
      all.collect { case Left(id) => id }.distinct
    )

  private def asType(e: EffectBound): Type = if rowVars(e.sym) then e.args.head else Type.TypeRef(e.sym, e.args)

  /** A variable that already carries a bound, or is a numeric literal, keeps its own constraints
    * when it meets an expected bound: binding it to the bound would forget them. It gets an
    * obligation instead and stays unsolved.
    */
  private def constrained(id: Int): Boolean =
    varBounds.contains(id) || isNumber(id)

  /** `value` must satisfy the expected `bound`: an obligation the capability-closure pass checks
    * once types are solved (`docs/plans/phase-3.1-capability-closure.md` §3.1). An abstract value
    * of `is C` or `C` met where a type `T` is expected obliges `T`, in the value position, to
    * satisfy `C`: only such a type can represent it (`f(Ordering.gt)` where `f` takes a data type
    * without `Ordering`).
    */
  private def oblige(value: Type, bound: Type): Unifier = copy(obligations = (value, bound) :: obligations)

  /** Solve `?x of applied = full`, a data type or capability applied to its arguments: `?x` becomes
    * `full`'s constructor, the arguments unify right-aligned (an applied variable fixes only the
    * trailing, element arguments).
    */
  private def bindHead(x: Int, applied: List[Type], full: Type, numeric: Type => Boolean): Solved =
    val args = full.children
    if applied.size > args.size then Left(())
    else
      val head = Unifier.applyHead(full, args.dropRight(applied.size))
      copy(bindings = bindings.updated(x, head)).unifyAll(applied, args.takeRight(applied.size), numeric)

  /** Two applications of the same constructor. A higher-kinded type variable used bare (`M`) and
    * applied (`M of A`) names the same type.
    */
  private def sameHead(xs: List[Type], ys: List[Type], numeric: Type => Boolean): Solved =
    if xs.size == ys.size then pairwise(xs, ys)(_.argument(_, _, numeric))
    else if xs.isEmpty || ys.isEmpty then Right(this)
    else Left(())

  /** The arguments of data type `data`; those that do not meet as types are rows where the parameter is one (Rule
    * E8.6): `Stream of ((E, ?rest), A)` is `Stream of (E, A)`.
    */
  private def dataArguments(data: SymbolId, xs: List[Type], ys: List[Type], numeric: Type => Boolean): Solved =
    xs.zip(ys).zipWithIndex.foldLeft[Solved](Right(this)) { case (u, ((x, y), i)) =>
      u.flatMap(before =>
        before.argument(x, y, numeric).orElse(
          rowParam(data, i).toRight(()).flatMap { p =>
            def row(t: Type) = EffectRow(List(EffectBound(p, List(t))))
            before.unifyRows(row(x), row(y), numeric)
          }
        )
      )
    }

  /** `!` fits every type (`spec/type_system.md` §5.6), so it fixes no variable it meets, which a
    * later use may still solve, but as an argument of a type (`List of !`) it is written, never the
    * type of a value that diverges: there it fixes a free variable in the same place (`[]`). A
    * literal's variable or a bounded one keeps its constraints.
    */
  private def argument(x: Type, y: Type, numeric: Type => Boolean): Solved =
    (resolve(x), resolve(y)) match
      case (Type.NeverType, Type.TypeVar(v)) if !constrained(v) => bind(v, Type.NeverType, numeric)
      case (Type.TypeVar(v), Type.NeverType) if !constrained(v) => bind(v, Type.NeverType, numeric)
      case _                                                    => unify(x, y, numeric)

  /** A capability both sides name has its arguments unified: `is Optional of A` against
    * `is Optional of u64` solves `A`.
    */
  private def unifyShared(left: List[Type], right: List[Type], numeric: Type => Boolean): Solved =
    val pairs =
      for
        case Type.CapRef(c1, as, _) <- left
        case Type.CapRef(c2, bs, _) <- right
        if c1 == c2 && as.size == bs.size
      yield (as, bs)
    pairs.foldLeft[Solved](Right(this)) { case (acc, (as, bs)) =>
      acc.flatMap(_.unifyAll(as, bs, numeric))
    }

  /** Two bounds of one value that reach a capability through `extends` (`Updating of (A, I)` and `RandomAccess of
    * (u8, u64)`, both `DenseIndexed`) have its arguments unified where they agree. Where they do not, they stay apart:
    * a type may satisfy one capability at several arguments (`Indexed of (String, V)` and, by position, `of (u64, V)`).
    */
  private def unifyInherited(left: List[Type], right: List[Type], numeric: Type => Boolean): Unifier =
    val pairs =
      for
        case Type.CapRef(c1, as, _) <- left.flatMap(ancestors)
        case Type.CapRef(c2, bs, _) <- right.flatMap(ancestors)
        if c1 == c2 && as.size == bs.size
      yield (as, bs)
    pairs.foldLeft(this) { case (u, (as, bs)) => u.unifyAll(as, bs, numeric).getOrElse(u) }

  private def unifyAll(xs: List[Type], ys: List[Type], numeric: Type => Boolean): Solved =
    pairwise(xs, ys)(_.unify(_, _, numeric))

  /** `step` over the pairs of `xs` and `ys`, in order, up to the shorter list's end or the first failure. */
  private def pairwise(xs: List[Type], ys: List[Type])(step: (Unifier, Type, Type) => Solved): Solved =
    xs.zip(ys).foldLeft[Solved](Right(this)) { case (u, (x, y)) => u.flatMap(step(_, x, y)) }

  private def bind(id: Int, t: Type, numeric: Type => Boolean): Solved =
    val bound = bindOne(id, t, numeric)
    if kin.isEmpty then bound
    else
      bound.flatMap { u =>
        t match
          case Type.TypeVar(other) =>
            val both = u.kin.getOrElse(other, Nil) ++ u.kin.getOrElse(id, Nil)
            if both.isEmpty then Right(u) else u.copy(kin = u.kin.updated(other, both)).related(other, t, numeric)
          case _ => u.related(id, t, numeric)
      }

  private def bindOne(id: Int, t: Type, numeric: Type => Boolean): Solved =
    if occurs(id, t) then Left(())
    else
      val bound = copy(bindings = bindings.updated(id, t))
      t match
        case Type.TypeVar(other) =>
          /** A literal meeting a bounded variable is checked here against the bounds, so that a
            * literal solved only by its default is checked too; a later solution of the literal is
            * not checked again (below). The bounds a member call gave a literal (Rule 5.7) are the
            * call's own deferred check, so a literal meeting a literal adds none.
            */
          def param(p: Int, lit: Int) = varBounds.contains(p) && !defaults.contains(p) && defaults.contains(lit)
          val params = List(id -> other, other -> id).collect { case (p, lit) if param(p, lit) => p }
          val checked = params.headOption.fold(bound)(p => bound.oblige(t, Type.IsBound(boundsOf(p))))

          /** Two bounded variables become one, with both bounds: a capability both name has its arguments unified, as
            * when one of them meets a value (below). This is how a use adds to a choice point's bound.
            */
          val shared =
            if params.nonEmpty then Right(checked)
            else
              checked.unifyShared(boundsOf(other), boundsOf(id), numeric)
                .map(_.unifyInherited(boundsOf(other), boundsOf(id), numeric))
          shared.map(u =>
            u.copy(
              numericVars = if u.numericVars.contains(id) then u.numericVars.incl(other) else u.numericVars,
              choices = if u.choices.contains(id) then u.choices.incl(other) else u.choices,
              varBounds =
                if u.boundsOf(id).isEmpty then u.varBounds
                else u.varBounds.updated(other, u.boundsOf(other) ++ u.boundsOf(id)),
              /** A float literal's default wins over an integer literal's. */
              defaults = u.defaults.get(id).filter(d => !u.defaults.contains(other) || Unifier.isFloat(d))
                .fold(u.defaults)(u.defaults.updated(other, _))
            )
          )
        case _ if numericVars.contains(id) && !numeric(t) || defaults.contains(id) && !literals(t) => Left(())

        /** A float literal's variable at a primitive type other than `f32` or `f64` is a mismatch. */
        case p: Type.PrimType if defaults.get(id).exists(Unifier.isFloat) && !Unifier.isFloat(p) => Left(())

        /** An instantiated bounded type parameter (named, anonymous or an `of` parameter) meets a
          * value: the value must satisfy the bounds, and a capability both name has its arguments
          * unified, as when the bound was a type of its own.
          */
        case _ if varBounds.contains(id) =>
          val checked = if defaults.contains(id) then bound else bound.oblige(t, Type.IsBound(boundsOf(id)))
          val written = t match
            case Capabilities(ys)     => ys
            case Type.TypeRef(p, Nil) => paramBounds(p)
            case _                    => Nil
          checked.unifyShared(boundsOf(id), written, numeric)
        case _ => Right(bound)

  private def occurs(id: Int, t: Type): Boolean =
    any(t) { case TypeF.TypeVarF(`id`) | TypeF.AppliedVarF(`id`, _) => true }

/** An anonymous bound or a single capability, as its list of capabilities. */
private object Capabilities:
  def unapply(t: Type): Option[List[Type]] =
    t match
      case Type.IsBound(bs) => Some(bs)
      case c: Type.CapRef   => Some(List(c))
      case _                => None

/** Unification's outcome: the extended unifier, or a mismatch the caller reports. */
type Solved = Either[Unit, Unifier]

object Unifier:
  /** A choice point `other` with elements `element`, of the representation of one with elements `own`. */
  final case class Kin(own: Type, other: Type, element: Type)

  /** Derived lenses; in an object of their own, as one in the companion is a cyclic reference. */
  object lenses:
    val varBounds = lens[Unifier](_.varBounds)
    val diverging = lens[Unifier](_.diverging)

  /** A primitive type a float literal may take. That a data type or a type parameter has the literal's value is checked
    * once types are solved ([[LiteralChecks.pointLiterals]]).
    */
  def isFloat(t: Type): Boolean = t == Type.PrimType("f32") || t == Type.PrimType("f64")

  /** A type constructor (a variable's solution) applied to `args`: `M := Maybe` makes `M of A` `Maybe of A`. */
  def applyHead(head: Type, args: List[Type]): Type =
    head match
      case Type.TypeRef(sym, _)                     => Type.TypeRef(sym, args)
      case Type.CapRef(sym, _, _)                   => Type.CapRef(sym, args)
      case Type.IsBound(List(Type.CapRef(c, _, _))) => Type.IsBound(List(Type.CapRef(c, args)))
      case Type.TypeVar(id)                         => Type.AppliedVar(id, args)
      case Type.AppliedVar(id, _)                   => Type.AppliedVar(id, args)
      case other                                    => other

  val empty: Unifier = Unifier(Vector.empty, BitSet.empty, IntMap.empty, IntMap.empty, None, 0, Nil)
