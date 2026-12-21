package fixed.core

import scala.annotation.tailrec

/** One type's structural count (`spec/reports.md` Rule RP4.1.a): the polynomial
  * `a·ε₀ + b·ωⁿ + c·ω + d` with natural coefficients. The tiers are a structural scale, not
  * cardinal numbers: `ωⁿ` is `ω^k` for any finite `k > 1`, and `ε₀` caps a construction whose
  * number of factors is unbounded.
  */
final case class Count(eps0: BigInt, omegaN: BigInt, omega: BigInt, finite: BigInt) extends Ordered[Count]:
  require(eps0 >= 0 && omegaN >= 0 && omega >= 0 && finite >= 0, "a count's coefficients are natural numbers")

  /** True when only the finite term is nonzero. */
  def isFinite: Boolean = eps0 == 0 && omegaN == 0 && omega == 0

  /** The exact value of a finite count: what compile-time enumeration reads (`Rule P7.3`). */
  def asFinite: Option[BigInt] = Option.when(isFinite)(finite)

  /** Lexicographic order by `(ε₀, ωⁿ, ω, finite)` (`Rule RP4.1.a.1`). */
  def compare(that: Count): Int =
    val byEps0 = eps0.compare(that.eps0)
    if byEps0 != 0 then byEps0
    else
      val byOmegaN = omegaN.compare(that.omegaN)
      if byOmegaN != 0 then byOmegaN
      else
        val byOmega = omega.compare(that.omega)
        if byOmega != 0 then byOmega else finite.compare(that.finite)

  /** The natural sum (`Rule RP4.1.b`): componentwise, no term absorbed. */
  def +(that: Count): Count =
    Count(eps0 + that.eps0, omegaN + that.omegaN, omega + that.omega, finite + that.finite)

  /** Bilinear multiplication over the tier table (`Rule RP4.1.b`). */
  def *(that: Count): Count =
    val eps0Term =
      eps0 * that.eps0 + eps0 * (that.omegaN + that.omega + that.finite) + that.eps0 * (omegaN + omega + finite)
    val omegaNTerm =
      omegaN * that.omegaN + omegaN * that.omega + omega * that.omegaN + omega * that.omega +
        omegaN * that.finite + finite * that.omegaN
    val omegaTerm = omega * that.finite + finite * that.omega
    Count(eps0Term, omegaNTerm, omegaTerm, finite * that.finite)

  /** Exponentiation over the tier table (`Rule RP4.1.b`): `x^0 = 1`, `x^1 = x`, `0^x = 0`,
    * `1^x = 1`, an infinite base to an infinite exponent is `ε₀`, and a finite base above one to an
    * infinite exponent is `ω`. A finite power is multiplied out by repeated squaring while every
    * coefficient stays within [[Count.maxExactBits]].
    */
  def pow(exp: Count): Count =
    tryPow(exp).getOrElse(if eps0 > 0 then Count.Eps0 else Count.OmegaN)

  /** Exact exponentiation in the carrier (`Rule RP4.1.b`), returning `None` when a mixed or
    * infinite count raised to a huge finite exponent would overflow [[Count.maxExactBits]].
    */
  def tryPow(exp: Count): Option[Count] =
    if exp == Count.Zero then Some(Count.One)
    else if exp == Count.One then Some(this)
    else if this == Count.Zero then Some(Count.Zero)
    else if this == Count.One then Some(Count.One)
    else
      exp.asFinite match
        case Some(k) => finitePower(k)
        case None    => Some(if isFinite then Count.Omega else Count.Eps0)

  private def finitePower(k: BigInt): Option[Count] =
    if isFinite then
      if finite == 0 then Some(Count.Zero)
      else if finite == 1 then Some(Count.One)
      else Some(exactPower(finite, k, BigInt(1)).fold(Count.Omega)(Count.finite))
    else if this == Count.Omega then Some(Count.OmegaN)
    else if this == Count.OmegaN then Some(Count.OmegaN)
    else if this == Count.Eps0 then Some(Count.Eps0)
    else exactCountPower(this, k, Count.One)

  /** `base^exponent` exactly while its bit length stays within [[Count.maxExactBits]], else `None`.
    * Repeated squaring abandons the value as soon as an intermediate passes the cap: the remaining
    * exponent is positive, so the result only grows.
    */
  @tailrec
  private def exactPower(base: BigInt, exponent: BigInt, acc: BigInt): Option[BigInt] =
    if exponent == 0 then Some(acc)
    else if exponent >= Count.maxExactBits || base.bitLength > Count.maxExactBits || acc.bitLength > Count.maxExactBits
    then None
    else if exponent == 1 then
      val product = acc * base
      Option.when(product.bitLength <= Count.maxExactBits)(product)
    else exactPower(base * base, exponent >> 1, if exponent.testBit(0) then acc * base else acc)

  @tailrec
  private def exactCountPower(base: Count, exponent: BigInt, acc: Count): Option[Count] =
    if exponent == 0 then Some(acc)
    else if exponent >= Count.maxExactBits + 2 || !Count.fitsExact(base) || !Count.fitsExact(acc) then None
    else if exponent == 1 then
      val product = acc * base
      Option.when(Count.fitsExact(product))(product)
    else exactCountPower(base * base, exponent >> 1, if exponent.testBit(0) then acc * base else acc)

  /** Descending tier order, omitting zero terms and a coefficient of one (`Rule RP4.1.a.2`); a
    * finite count prints as its decimal value.
    */
  def render: String =
    if isFinite then finite.toString
    else
      List(eps0 -> "ε₀", omegaN -> "ωⁿ", omega -> "ω", finite -> "")
        .filter(_._1 > 0)
        .map { case (coefficient, tier) =>
          if tier.isEmpty then coefficient.toString else if coefficient == 1 then tier else s"$coefficient$tier"
        }
        .mkString(" + ")

object Count:
  /** The largest bit length a finite power may reach and still be multiplied out exactly: about
    * 60,000 decimal digits. A finite base above one raised past it is reported at the `ω` tier, the
    * least tier above every finite count, because the report is a structural scale and cannot print
    * a number no reviewer can read.
    */
  private[fixed] val maxExactBits: Int = 200000

  private[core] def fitsExact(c: Count): Boolean =
    c.eps0.bitLength <= maxExactBits && c.omegaN.bitLength <= maxExactBits &&
      c.omega.bitLength <= maxExactBits && c.finite.bitLength <= maxExactBits

  val Zero: Count = Count(0, 0, 0, 0)
  val One: Count = Count(0, 0, 0, 1)
  val Omega: Count = Count(0, 0, 1, 0)
  val OmegaN: Count = Count(0, 1, 0, 0)
  val Eps0: Count = Count(1, 0, 0, 0)

  /** The finite count `n`. */
  def finite(n: BigInt): Count = Count(0, 0, 0, n)

/** Cardinality analysis (`spec/reports.md` §4): the count of a type's values, or `None` when the
  * type is capability-bounded and its count is a symbol (`Rule RP4.2`).
  */
object Cardinality:

  /** The count of `t`, or `None` for a capability-bounded or otherwise open type. */
  def ofType(symbols: SymbolTable, t: Type): Option[Count] =
    t match
      case Type.PrimType(name)      => primitive(name)
      case Type.UnitType            => Some(Count.One)
      case Type.NeverType           => Some(Count.Zero)
      case Type.TupleType(elems)    => product(elems.map(ofType(symbols, _)))
      case Type.ArrowType(l, r, fx) => arrowCount(symbols, l, r, fx)
      case Type.TypeRef(sym, args)  => refCount(symbols, sym, args)
      case _                        => None

  private[fixed] def primitive(name: String): Option[Count] =
    name match
      case "bool"                                   => Some(Count.finite(2))
      case "u8" | "i8"                              => Some(Count.finite(256))
      case "u16" | "i16"                            => Some(Count.finite(65536))
      case "u32" | "i32"                            => Some(Count.finite(BigInt(1) << 32))
      case "u64" | "i64"                            => Some(Count.finite(BigInt(1) << 64))
      case "char"                                   => Some(Count.finite(1112064))
      case "f32"                                    => Some(Count.finite(BigInt(1) << 32))
      case "f64"                                    => Some(Count.finite(BigInt(1) << 64))
      case "String" | "Array" | "SuppressedFailure" => Some(Count.Omega)
      case _                                        => None

  private def foldCounts(counts: List[Option[Count]], seed: Count)(combine: (Count, Count) => Count): Option[Count] =
    counts.foldLeft(Option(seed)) { (acc, count) =>
      for a <- acc; c <- count yield combine(a, c)
    }

  private def product(counts: List[Option[Count]]): Option[Count] = foldCounts(counts, Count.One)(_ * _)

  private def sum(counts: List[Option[Count]]): Option[Count] = foldCounts(counts, Count.Zero)(_ + _)

  /** `(|rhs| + outcomes(R))^|lhs|`, times one `ε₀` factor when the row has a resuming operation
    * (`Rule RP4.1`). An open row is symbolic.
    */
  private def arrowCount(symbols: SymbolTable, lhs: Type, rhs: Type, fx: EffectRow): Option[Count] =
    if fx.effects.exists(e => symbols(e.sym).kind != SymKind.Effect) then None
    else
      for
        domain <- ofType(symbols, lhs)
        result <- ofType(symbols, rhs)
        outcomes <- outcomeSum(symbols, fx.effects)
      yield
        val raised = (result + outcomes).pow(domain)
        if fx.effects.exists(e => resumable(symbols, e)) then
          if raised.isFinite then raised * Count.Eps0 else Count.Eps0
        else raised

  private def outcomeSum(symbols: SymbolTable, row: List[EffectBound]): Option[Count] =
    row.foldLeft(Option(Count.Zero)) { (acc, effect) =>
      if resumable(symbols, effect) then acc
      else
        for
          total <- acc
          outcome <- abortiveOutcome(symbols, effect)
        yield total + outcome
    }

  /** An effect with an operation that returns is resumable, and contributes `ε₀` rather than an
    * outcome; an effect with no operation (or only operations returning `!`) aborts.
    */
  private[fixed] def operationsOf(symbols: SymbolTable, effect: EffectBound): List[Denotation] =
    symbols.membersOf(effect.sym).filter(_.kind == SymKind.Operation).toList

  private[fixed] def resumable(symbols: SymbolTable, effect: EffectBound): Boolean =
    operationsOf(symbols, effect).exists(op => !returnsNever(op.info))

  private def returnsNever(info: Type): Boolean =
    info match
      case Type.ArrowType(_, Type.NeverType, _) => true
      case _                                    => false

  private def abortiveOutcome(symbols: SymbolTable, effect: EffectBound): Option[Count] =
    val operations = operationsOf(symbols, effect)
    if operations.isEmpty then Some(Count.One)
    else
      val sigma = symbols.typeParamsOf(effect.sym).zip(effect.args).toMap
      sum(operations.map(op => product(operands(substitute(op.info, sigma)).map(ofType(symbols, _)))))

  private[fixed] def operands(info: Type): List[Type] =
    info match
      case Type.ArrowType(Type.TupleType(elems), _, _) => elems
      case Type.ArrowType(other, _, _)                 => List(other)
      case _                                           => Nil

  private[fixed] def isInfinitePrelude(symbols: SymbolTable, sym: SymbolId): Boolean =
    List("String", "Array", "SuppressedFailure").exists(symbols.prelude.get(_).contains(sym))

  private[fixed] def typeSubst(symbols: SymbolTable, sym: SymbolId, args: List[Type]): Map[SymbolId, Type] =
    symbols.typeParamsOf(sym).zip(args).toMap

  private def refCount(symbols: SymbolTable, sym: SymbolId, args: List[Type]): Option[Count] =
    val denotation = symbols(sym)
    if isInfinitePrelude(symbols, sym) then Some(Count.Omega)
    else
      denotation.kind match
        case SymKind.Data      => countData(symbols, sym, args)
        case SymKind.TypeAlias =>
          denotation.info match
            case Type.TypeRef(same, _) if same == sym => None
            case alias                                => ofType(symbols, alias)
        case _ => None

  private def countData(symbols: SymbolTable, sym: SymbolId, args: List[Type]): Option[Count] =
    val variants = symbols.variantsOf(sym).toList
    val sigma = typeSubst(symbols, sym, args)
    if variants.isEmpty then Some(Count.Zero)
    else
      val cycle = recursiveCycle(symbols, sym)
      if cycle.isEmpty then variantsCount(symbols, variants, sigma)
      else recursiveCount(symbols, variants, sigma, cycle)

  private def variantsCount(
      symbols: SymbolTable,
      variants: List[Denotation],
      sigma: Map[SymbolId, Type]
  ): Option[Count] =
    sum(variants.map(variant => fieldsCount(symbols, variant, sigma)))

  private[fixed] def fieldTypes(symbols: SymbolTable, variant: Denotation, sigma: Map[SymbolId, Type]): List[Type] =
    symbols.fieldsOf(variant.id).map(field => substitute(field.info, sigma)).toList

  private def fieldsCount(symbols: SymbolTable, variant: Denotation, sigma: Map[SymbolId, Type]): Option[Count] =
    product(fieldTypes(symbols, variant, sigma).map(ofType(symbols, _)))

  /** A recursive type is counted from its construction (`Rule RP4.1.c`): the base variants' count
    * multiplied by each productive recursive step's tier — `ω` when the label space is finite and
    * `ε₀` when it is infinite (`Rule RP4.1.b`) — so `Nat` is `1 · ω = ω`, not `ω + 1`, and a `String`
    * base under a finite label space is `ωⁿ`. A type with no base variant of its own (`Rose`, whose
    * values end in an empty `List`) or with a base that cannot be counted is the tier alone.
    */
  private def recursiveCount(
      symbols: SymbolTable,
      variants: List[Denotation],
      sigma: Map[SymbolId, Type],
      cycle: Set[SymbolId]
  ): Option[Count] =
    val (baseVariants, stepVariants) =
      variants.partition(variant => !recursiveVariant(symbols, fieldTypes(symbols, variant, sigma), cycle))
    val base = variantsCount(symbols, baseVariants, sigma)
    val labels = sum(stepVariants.map(variant => labelSpace(symbols, fieldTypes(symbols, variant, sigma), cycle)))
    labels.flatMap { total =>
      if total == Count.Zero then base
      else
        val tier = if total.isFinite then Count.Omega else Count.Eps0
        Some(base.filter(_ != Count.Zero).fold(tier)(_ * tier))
    }

  private def recursiveVariant(symbols: SymbolTable, fields: List[Type], cycle: Set[SymbolId]): Boolean =
    fields.exists(field => mentionsCycle(symbols, field, cycle))

  private def labelSpace(symbols: SymbolTable, fields: List[Type], cycle: Set[SymbolId]): Option[Count] =
    product(fields.map(field => recurLabel(symbols, field, cycle)))

  /** The labels a field carries at one recursive step. A recursive position itself contributes no
    * label; a tuple multiplies its parts; a function holding the recursive value is the known gap
    * of `spec/type_system.md` OQ-T5 and is unbounded.
    */
  private def recurLabel(symbols: SymbolTable, t: Type, cycle: Set[SymbolId]): Option[Count] =
    if !mentionsCycle(symbols, t, cycle) then ofType(symbols, t)
    else
      t match
        case Type.TupleType(elems)                       => product(elems.map(recurLabel(symbols, _, cycle)))
        case Type.TypeRef(sym, _) if cycle.contains(sym) => Some(Count.One)
        case Type.TypeRef(_, args)                       => product(args.map(recurLabel(symbols, _, cycle)))
        case Type.ArrowType(_, _, _)                     => Some(Count.Eps0)
        case _                                           => Some(Count.One)

  private[fixed] def mentionsCycle(symbols: SymbolTable, t: Type, cycle: Set[SymbolId]): Boolean =
    dataRefs(symbols, t).exists(cycle.contains)

  /** The data types `t` names, at any depth. */
  private[fixed] def dataRefs(symbols: SymbolTable, t: Type): List[SymbolId] =
    t match
      case Type.TypeRef(sym, args) =>
        (if symbols(sym).kind == SymKind.Data then List(sym) else Nil) ::: args.flatMap(dataRefs(symbols, _))
      case other => other.children.flatMap(dataRefs(symbols, _))

  private[fixed] def recursiveCycle(symbols: SymbolTable, sym: SymbolId): Set[SymbolId] =
    reachableData(symbols, sym).filter(s => reachesThrough(symbols, s, sym))

  private def reachableData(symbols: SymbolTable, start: SymbolId): Set[SymbolId] =
    def visit(sym: SymbolId, seen: Set[SymbolId]): Set[SymbolId] =
      if seen(sym) then seen else dataOf(symbols, sym).foldLeft(seen + sym)((acc, next) => visit(next, acc))
    visit(start, Set.empty)

  private def reachesThrough(symbols: SymbolTable, from: SymbolId, target: SymbolId): Boolean =
    dataOf(symbols, from).exists(n => reaches(symbols, n, target, Set(from)))

  private def reaches(symbols: SymbolTable, from: SymbolId, target: SymbolId, seen: Set[SymbolId]): Boolean =
    if from == target then true
    else if seen(from) then false
    else dataOf(symbols, from).exists(n => reaches(symbols, n, target, seen + from))

  private def dataOf(symbols: SymbolTable, sym: SymbolId): List[SymbolId] =
    symbols
      .variantsOf(sym)
      .flatMap(variant => symbols.fieldsOf(variant.id).flatMap(field => dataRefs(symbols, field.info)))
      .toList

  private def substitute(t: Type, sigma: Map[SymbolId, Type]): Type = t.substituted(sigma)
