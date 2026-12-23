package fixed

import fixed.core.{
  Cardinality,
  Count,
  Denotation,
  EffectBound,
  EffectRow,
  SymKind,
  SymbolId,
  SymbolTable,
  Type,
  render
}
import fixed.prover.{CmpOp, Formula, Term, VarType}
import fixed.typer.Refinements

/** A closed or symbolic cardinality expression (`spec/reports.md` Rules RP4.1, RP4.2).
  * Closed expressions simplify to [[CardExpr.Closed]] using [[Count]]; symbolic expressions
  * retain their symbols without guessing unknown bounds or expanding huge mixed-tier powers.
  */
enum CardExpr:
  case Closed(count: Count)
  case Sym(name: String)
  case Add(terms: List[CardExpr])
  case Mul(factors: List[CardExpr])
  case Pow(base: CardExpr, exp: CardExpr)
  case Resumable(pure: CardExpr)
  case Rec(base: CardExpr, step: CardExpr)

  /** The closed four-term count, when no symbols or unexpanded powers remain. */
  def asClosed: Option[Count] =
    this match
      case Closed(c) => Some(c)
      case _         => None

  /** Human-readable rendering (`Rule RP4.1.a.2`, `Rule RP4.2`). */
  def render: String =
    this match
      case Closed(c)       => c.render
      case Sym(name)       => s"|$name|"
      case Add(terms)      => terms.map(_.render).mkString(" + ")
      case Mul(factors)    => factors.map(CardExpr.renderFactor).mkString(" · ")
      case Pow(base, exp)  => s"${CardExpr.renderPowPart(base)}^${CardExpr.renderPowPart(exp)}"
      case Resumable(pure) => s"ε₀ · ${CardExpr.renderFactor(pure)}"
      case Rec(base, step) =>
        if base == CardExpr.Zero then s"rec(${step.render})" else s"rec(${base.render}, ${step.render})"

object CardExpr:
  val Zero: CardExpr = Closed(Count.Zero)
  val One: CardExpr = Closed(Count.One)

  private def renderFactor(e: CardExpr): String =
    e match
      case _: Add => s"(${e.render})"
      case _      => e.render

  private def renderPowPart(e: CardExpr): String =
    e match
      case Closed(c) if c.isFinite    => c.render
      case Closed(c) if isUnitTier(c) => c.render
      case _: Sym                     => e.render
      case _                          => s"(${e.render})"

  private def isUnitTier(c: Count): Boolean =
    c == Count.Omega || c == Count.OmegaN || c == Count.Eps0

  private def partitionClosed(items: List[CardExpr]): (List[Count], List[CardExpr]) =
    items.partitionMap {
      case Closed(c) => Left(c)
      case other     => Right(other)
    }

  /** Componentwise sum, folding all closed terms and dropping zeros. */
  def add(terms: List[CardExpr]): CardExpr =
    val flat = terms.flatMap {
      case Add(ts) => ts
      case other   => List(other)
    }
    val (closed, open) = partitionClosed(flat)
    val closedSum = closed.foldLeft(Count.Zero)(_ + _)
    open ++ Option.when(closedSum != Count.Zero)(Closed(closedSum)) match
      case Nil      => Zero
      case x :: Nil => x
      case many     => Add(many)

  /** Bilinear product, folding closed factors and preserving zero annihilation. */
  def mul(factors: List[CardExpr]): CardExpr =
    val flat = factors.flatMap {
      case Mul(fs) => fs
      case other   => List(other)
    }
    if flat.contains(Zero) then Zero
    else
      val (closed, open) = partitionClosed(flat)
      val closedProd = closed.foldLeft(Count.One)(_ * _)
      Option.when(closedProd != Count.One)(Closed(closedProd)).toList ++ open match
        case Nil      => One
        case x :: Nil => x
        case many     => Mul(many)

  /** Power in the carrier when closed and within [[Count.maxExactBits]]; stays symbolic otherwise. */
  def pow(base: CardExpr, exp: CardExpr): CardExpr =
    (base, exp) match
      case (_, Closed(Count.Zero)) => One
      case (b, Closed(Count.One))  => b
      case (Closed(Count.One), _)  => One
      case (Closed(b), Closed(e))  => b.tryPow(e).fold(Pow(base, exp))(Closed(_))
      case _                       => Pow(base, exp)

  /** Resumable effect factor (`Rule RP4.1`): drops infinite pure coefficients on closed counts. */
  def resumable(pure: CardExpr): CardExpr =
    pure match
      case Closed(c) => Closed(if c.isFinite then c * Count.Eps0 else Count.Eps0)
      case other     => Resumable(other)

  /** Recursive construction (`Rule RP4.1.c`): closed when the step label space is known, symbolic otherwise. */
  def rec(base: CardExpr, step: CardExpr): CardExpr =
    step match
      case Closed(Count.Zero) => base
      case Closed(total)      =>
        val tier = if total.isFinite then Count.Omega else Count.Eps0
        base match
          case Closed(b) => Closed(if b == Count.Zero then tier else b * tier)
          case openBase  => mul(List(Closed(tier), openBase))
      case openStep => Rec(base, openStep)

/** A cardinality expression paired with whether uncounted refinements or invariants make it an upper bound. */
final case class CardResult(expr: CardExpr, upperBound: Boolean = false)

/** Exact inhabitant counting for integer refinement capabilities (`spec/reports.md` Rule RP4.1). */
object RefinementCount:
  private type Interval = (BigInt, BigInt)

  /** Refined inhabitant count for a function parameter, if it has integer refinements in the fragment. */
  def ofParam(symbols: SymbolTable, paramId: SymbolId, ty: Type): Option[BigInt] =
    (ty, symbols.refinementsOf(paramId)) match
      case (Type.PrimType(name), rs) if rs.nonEmpty => count(symbols, name, rs)
      case _                                        => None

  /** Exact count of values of integer primitive `prim` satisfying all `refinements`, or `None` if outside the fragment. */
  def count(symbols: SymbolTable, prim: String, refinements: List[Type.RefinementType]): Option[BigInt] =
    VarType.integer(prim).flatMap { vt =>
      val domain = (vt.lo, vt.hi)
      val initial: Option[List[Interval]] = Some(List(domain))
      val narrowed = refinements.foldLeft(initial) { (acc, ref) =>
        for
          current <- acc
          formula <- Refinements.claim(symbols, ref, fixed.typer.Invariants.Value.Num(Term.Var("Self"))).toOption
          next <- evalFormula(formula, domain)
        yield intersect(current, next)
      }
      narrowed.map(_.map((lo, hi) => hi - lo + 1).sum)
    }

  private def evalBin(
      a: Formula,
      b: Formula,
      domain: Interval,
      combine: (List[Interval], List[Interval]) => List[Interval]
  ): Option[List[Interval]] =
    for x <- evalFormula(a, domain); y <- evalFormula(b, domain) yield combine(x, y)

  private def evalFormula(f: Formula, domain: Interval): Option[List[Interval]] =
    f match
      case Formula.Lit(true)     => Some(List(domain))
      case Formula.Lit(false)    => Some(Nil)
      case Formula.And(a, b)     => evalBin(a, b, domain, intersect)
      case Formula.Or(a, b)      => evalBin(a, b, domain, union)
      case Formula.Not(a)        => evalFormula(a, domain).map(complement(_, domain))
      case Formula.Implies(a, b) => evalFormula(Formula.Or(Formula.Not(a), b), domain)
      case Formula.Cmp(op, l, r) => evalCmp(op, l, r, domain)
      case _                     => None

  private def evalCmp(op: CmpOp, l: Term, r: Term, domain: Interval): Option[List[Interval]] =
    (l, evalConst(r)) match
      case (Term.Var("Self"), Some(c)) => Some(cmpSelf(op, c, domain))
      case _                           =>
        (evalConst(l), r) match
          case (Some(c), Term.Var("Self")) => Some(cmpSelf(flip(op), c, domain))
          case _                           =>
            for a <- evalConst(l); b <- evalConst(r) yield if op.holds(a.compare(b)) then List(domain) else Nil

  private def evalConst(t: Term): Option[BigInt] =
    t match
      case Term.Const(v)  => Some(v)
      case Term.Add(a, b) => for x <- evalConst(a); y <- evalConst(b) yield x + y
      case Term.Sub(a, b) => for x <- evalConst(a); y <- evalConst(b) yield x - y
      case Term.Mul(a, b) => for x <- evalConst(a); y <- evalConst(b) yield x * y
      case _              => None

  private def flip(op: CmpOp): CmpOp =
    op match
      case CmpOp.Lt  => CmpOp.Gt
      case CmpOp.Le  => CmpOp.Ge
      case CmpOp.Gt  => CmpOp.Lt
      case CmpOp.Ge  => CmpOp.Le
      case CmpOp.Eq  => CmpOp.Eq
      case CmpOp.Neq => CmpOp.Neq

  private def clamp(lo: BigInt, hi: BigInt, domain: Interval): List[Interval] =
    val a = lo.max(domain._1)
    val b = hi.min(domain._2)
    if a <= b then List((a, b)) else Nil

  private def cmpSelf(op: CmpOp, c: BigInt, domain: Interval): List[Interval] =
    op match
      case CmpOp.Ge  => clamp(c, domain._2, domain)
      case CmpOp.Gt  => clamp(c + 1, domain._2, domain)
      case CmpOp.Le  => clamp(domain._1, c, domain)
      case CmpOp.Lt  => clamp(domain._1, c - 1, domain)
      case CmpOp.Eq  => clamp(c, c, domain)
      case CmpOp.Neq => union(clamp(domain._1, c - 1, domain), clamp(c + 1, domain._2, domain))

  private def union(a: List[Interval], b: List[Interval]): List[Interval] =
    val sorted = (a ++ b).sortBy(_._1)
    sorted
      .foldLeft(List.empty[Interval]) { (acc, cur) =>
        acc match
          case (lo, hi) :: rest if cur._1 <= hi + 1 => (lo, hi.max(cur._2)) :: rest
          case _                                    => cur :: acc
      }
      .reverse

  private def intersect(a: List[Interval], b: List[Interval]): List[Interval] =
    val raw = for (aLo, aHi) <- a; (bLo, bHi) <- b; lo = aLo.max(bLo); hi = aHi.min(bHi) if lo <= hi yield (lo, hi)
    union(raw, Nil)

  private def complement(xs: List[Interval], domain: Interval): List[Interval] =
    val (pos, out) = xs.foldLeft((domain._1, List.empty[Interval])) { case ((cursor, acc), (lo, hi)) =>
      val nextAcc = if cursor < lo then (cursor, lo - 1) :: acc else acc
      (hi + 1, nextAcc)
    }
    val finalOut = if pos <= domain._2 then (pos, domain._2) :: out else out
    finalOut.reverse

/** Symbolic and closed cardinality evaluation over [[SymbolTable]] (`spec/reports.md` §4). */
object SymbolicCardinality:

  /** The cardinality of `t`, preserving capability-bounded or open type variables as symbols. */
  def ofType(symbols: SymbolTable, t: Type): CardResult =
    Evaluator(symbols, Set.empty, Set.empty).eval(t)

  /** Cardinality of a top-level `fn` signature, taking parameter refinements into account. */
  def ofFn(
      symbols: SymbolTable,
      paramIds: List[SymbolId],
      paramTypes: List[Type],
      retType: Type,
      fx: EffectRow,
      invariants: Set[SymbolId]
  ): CardResult =
    val ev = Evaluator(symbols, Set.empty, invariants)
    val domains = paramTypes.zipWithIndex.map { (ty, idx) =>
      paramIds.lift(idx).fold(ev.eval(ty))(id => ev.evalParam(id, ty))
    }
    ev.evalArrowParts(combineMul(domains), ev.eval(retType), fx)

  /** State space of a `data` declaration at its own type parameters. */
  def ofData(symbols: SymbolTable, sym: SymbolId, invariants: Set[SymbolId]): CardResult =
    val args = symbols.typeParamsOf(sym).map(Type.TypeRef(_, Nil))
    Evaluator(symbols, Set.empty, invariants).evalData(sym, args)

  private def combineAdd(parts: List[CardResult]): CardResult =
    CardResult(CardExpr.add(parts.map(_.expr)), parts.exists(_.upperBound))

  private def combineMul(parts: List[CardResult]): CardResult =
    CardResult(CardExpr.mul(parts.map(_.expr)), parts.exists(_.upperBound))

  final private class Evaluator(symbols: SymbolTable, seenAliases: Set[SymbolId], invariants: Set[SymbolId]):
    def eval(t: Type): CardResult =
      t match
        case Type.PrimType(name) =>
          Cardinality.primitive(name).fold(CardResult(CardExpr.Sym(name)))(c => CardResult(CardExpr.Closed(c)))
        case Type.UnitType            => CardResult(CardExpr.One)
        case Type.NeverType           => CardResult(CardExpr.Zero)
        case Type.TupleType(elems)    => combineMul(elems.map(eval))
        case Type.ArrowType(l, r, fx) => evalArrowParts(eval(l), eval(r), fx)
        case Type.TypeRef(sym, args)  => evalRef(sym, args)
        case Type.IsBound(bounds)     => evalIsBound(bounds, t)
        case Type.SelfType(_)         => CardResult(CardExpr.Sym("Self"))
        case Type.PartType            => CardResult(CardExpr.Sym("Part"))
        case other                    => CardResult(CardExpr.Sym(symbols.render(other)))

    def evalParam(paramId: SymbolId, paramType: Type): CardResult =
      val refs = symbols.refinementsOf(paramId)
      paramType match
        case Type.PrimType(name) if refs.nonEmpty => evalRefined(name, refs)
        case _                                    => eval(paramType)

    private def evalRefined(prim: String, refs: List[Type.RefinementType]): CardResult =
      RefinementCount.count(symbols, prim, refs) match
        case Some(n) => CardResult(CardExpr.Closed(Count.finite(n)))
        case None    => eval(Type.PrimType(prim)).copy(upperBound = true)

    private def evalIsBound(bounds: List[Type], whole: Type): CardResult =
      val refs = bounds.collect { case r: Type.RefinementType => r }
      val prim = bounds.collectFirst { case Type.PrimType(n) => n }
      (prim, refs) match
        case (Some(name), rs) if rs.nonEmpty => evalRefined(name, rs)
        case (Some(name), Nil)               => eval(Type.PrimType(name))
        case _                               =>
          bounds.collectFirst { case Type.TypeRef(sym, Nil) if symbols(sym).kind == SymKind.TypeParam => sym } match
            case Some(tp) => CardResult(CardExpr.Sym(symbols(tp).name))
            case None     => CardResult(CardExpr.Sym(symbols.render(whole)))

    def evalArrowParts(domain: CardResult, result: CardResult, fx: EffectRow): CardResult =
      val (concrete, open) = fx.effects.partition(e => symbols(e.sym).kind == SymKind.Effect)
      val (resumableFx, abortiveFx) = concrete.partition(e => Cardinality.resumable(symbols, e))
      val abortiveParts = abortiveFx.map(evalAbortive)
      val openParts = open.map(e => CardResult(CardExpr.Sym(s"outcomes(${effectName(e)})")))
      val codomain = combineAdd(result :: abortiveParts ++ openParts)
      val pure = CardResult(CardExpr.pow(codomain.expr, domain.expr), domain.upperBound || codomain.upperBound)
      if resumableFx.nonEmpty then pure.copy(expr = CardExpr.resumable(pure.expr)) else pure

    private def effectName(e: EffectBound): String =
      if symbols(e.sym).kind == SymKind.TypeParam then e.args.headOption.fold(symbols(e.sym).name)(symbols.render)
      else symbols(e.sym).name

    private def evalAbortive(effect: EffectBound): CardResult =
      val ops = Cardinality.operationsOf(symbols, effect)
      if ops.isEmpty then CardResult(CardExpr.One)
      else
        val sigma = Cardinality.typeSubst(symbols, effect.sym, effect.args)
        combineAdd(ops.map(op => combineMul(Cardinality.operands(op.info.substituted(sigma)).map(eval))))

    private def evalRef(sym: SymbolId, args: List[Type]): CardResult =
      if Cardinality.isInfinitePrelude(symbols, sym) then CardResult(CardExpr.Closed(Count.Omega))
      else
        val den = symbols(sym)
        den.kind match
          case SymKind.Data      => evalData(sym, args)
          case SymKind.TypeParam =>
            CardResult(CardExpr.Sym(if args.isEmpty then den.name else symbols.render(Type.TypeRef(sym, args))))
          case SymKind.TypeAlias =>
            if seenAliases.contains(sym) then CardResult(CardExpr.Sym(den.name))
            else
              Evaluator(
                symbols,
                seenAliases + sym,
                invariants
              ).eval(den.info.substituted(Cardinality.typeSubst(symbols, sym, args)))
          case _ => CardResult(CardExpr.Sym(symbols.render(Type.TypeRef(sym, args))))

    def evalData(sym: SymbolId, args: List[Type]): CardResult =
      val vs = symbols.variantsOf(sym).toList
      if vs.isEmpty then CardResult(CardExpr.Zero)
      else
        val sigma = Cardinality.typeSubst(symbols, sym, args)
        val cycle = Cardinality.recursiveCycle(symbols, sym)
        val result = if cycle.isEmpty then evalVariants(vs, sigma) else evalRecursive(vs, sigma, cycle)
        if invariants(sym) || cycle.exists(invariants) then result.copy(upperBound = true) else result

    private def evalVariants(vs: List[Denotation], sigma: Map[SymbolId, Type]): CardResult =
      combineAdd(vs.map(v => combineMul(Cardinality.fieldTypes(symbols, v, sigma).map(eval))))

    private def evalRecursive(vs: List[Denotation], sigma: Map[SymbolId, Type], cycle: Set[SymbolId]): CardResult =
      val (baseVs, stepVs) =
        vs.partition(v =>
          !Cardinality.fieldTypes(symbols, v, sigma).exists(Cardinality.mentionsCycle(symbols, _, cycle))
        )
      val base = evalVariants(baseVs, sigma)
      val labels = combineAdd(stepVs.map { v =>
        combineMul(Cardinality.fieldTypes(symbols, v, sigma).map(evalRecurLabel(_, cycle)))
      })
      CardResult(CardExpr.rec(base.expr, labels.expr), base.upperBound || labels.upperBound)

    private def evalRecurLabel(t: Type, cycle: Set[SymbolId]): CardResult =
      if !Cardinality.mentionsCycle(symbols, t, cycle) then eval(t)
      else
        t match
          case Type.TupleType(elems)                       => combineMul(elems.map(evalRecurLabel(_, cycle)))
          case Type.TypeRef(sym, _) if cycle.contains(sym) => CardResult(CardExpr.One)
          case Type.TypeRef(_, args)                       => combineMul(args.map(evalRecurLabel(_, cycle)))
          case Type.ArrowType(_, _, _)                     => CardResult(CardExpr.Closed(Count.Eps0))
          case _                                           => CardResult(CardExpr.One)
