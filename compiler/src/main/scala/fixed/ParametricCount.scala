package fixed

import fixed.ast.Trees
import fixed.core.{Cardinality, Count, EffectBound, EffectRow, SymKind, SymbolId, SymbolTable, Type}
import fixed.prover.Props
import fixed.typer.Stdlib

/** Parametric implementation count for a polymorphic signature (`spec/reports.md` Rule RP4.2). */
enum Parametric:
  case Exact(count: BigInt)
  case LawBounded

/** Computes exact finite parametric counts for polymorphic signatures when decidable, or reports
  * `law-bounded` when capability bounds carry laws or unbounded operations (`Rule RP4.2`).
  */
object ParametricCount:
  final private case class Observation(param: SymbolId, selfArity: Int, resultSize: BigInt)

  private enum BoundAnalysis:
    case Finite(observations: List[Observation])
    case LawBounded

  /** Capability symbols that declare at least one `prop` in the prelude or in `unit`. */
  def lawCapabilities(unit: CompilationUnit): Set[SymbolId] =
    val symbols = unit.symbols
    val preludeCaps = Stdlib.prelude.collect {
      case d: Trees.CapDecl if Props.declaredIn(d.body).nonEmpty => symbols.prelude.get(d.name)
    }.flatten
    val unitCaps = unit.items.collect {
      case d: Trees.CapDecl if Props.declaredIn(d.body).nonEmpty => symbols.scope.get(d.name)
    }.flatten
    (preludeCaps ++ unitCaps).toSet

  /** Parametric count for a polymorphic `fn` signature, or `None` when not finite or not decidably countable. */
  def ofFn(
      symbols: SymbolTable,
      lawCaps: Set[SymbolId],
      typeParams: List[SymbolId],
      paramIds: List[SymbolId],
      paramTypes: List[Type],
      retType: Type,
      fx: EffectRow
  ): Option[Parametric] =
    if typeParams.isEmpty then None
    else
      analyseBounds(symbols, lawCaps, typeParams) match
        case BoundAnalysis.LawBounded           => Some(Parametric.LawBounded)
        case BoundAnalysis.Finite(observations) =>
          val pureAbortive = fx.effects.forall { e =>
            symbols(e.sym).kind == SymKind.Effect && !Cardinality.resumable(symbols, e)
          }
          if !pureAbortive then None
          else
            val aborts = abortiveTypes(symbols, fx.effects)
            val params = paramTypes.zipWithIndex.map { (ty, idx) =>
              ty -> paramIds.lift(idx).flatMap(RefinementCount.ofParam(symbols, _, ty))
            }
            countParams(symbols, params, retType, aborts, Map.empty, observations).map(Parametric.Exact(_))

  private def analyseBounds(
      symbols: SymbolTable,
      lawCaps: Set[SymbolId],
      typeParams: List[SymbolId]
  ): BoundAnalysis =
    val perParam = typeParams.map(analyseParamBounds(symbols, lawCaps, _))
    if perParam.contains(BoundAnalysis.LawBounded) then BoundAnalysis.LawBounded
    else BoundAnalysis.Finite(perParam.collect { case BoundAnalysis.Finite(obs) => obs }.flatten)

  private def analyseParamBounds(symbols: SymbolTable, lawCaps: Set[SymbolId], tp: SymbolId): BoundAnalysis =
    val caps = reachableCaps(symbols, symbols(tp).info, Set.empty)
    if caps.exists(lawCaps.contains) then BoundAnalysis.LawBounded
    else
      val members = caps.toList.flatMap(c =>
        symbols.membersOf(c).filter(m => m.kind == SymKind.Method || m.kind == SymKind.StaticMethod).toList
      )
      val analysed = members.map(m => analyseMember(symbols, tp, m.info, m.kind == SymKind.Method))
      if analysed.exists(_.isEmpty) then BoundAnalysis.LawBounded
      else BoundAnalysis.Finite(analysed.flatten)

  private def reachableCaps(symbols: SymbolTable, bound: Type, seen: Set[SymbolId]): Set[SymbolId] =
    bound match
      case Type.IsBound(bs)                           => bs.foldLeft(seen)((acc, b) => reachableCaps(symbols, b, acc))
      case Type.CapRef(sym, _) if !seen.contains(sym) =>
        reachableCaps(symbols, symbols(sym).info, seen + sym)
      case Type.TypeRef(sym, _) =>
        symbols
          .capability(sym)
          .filterNot(seen.contains)
          .fold(seen)(c => reachableCaps(symbols, symbols(c).info, seen + c))
      case _ => seen

  private def analyseMember(symbols: SymbolTable, tp: SymbolId, info: Type, isInstance: Boolean): Option[Observation] =
    info match
      case Type.ArrowType(lhs, rhs, fx) if fx.effects.isEmpty =>
        val args = lhs match
          case Type.TupleType(es) => es
          case Type.UnitType      => Nil
          case other              => List(other)
        val allSelf = args.forall {
          case Type.SelfType(_)                => true
          case Type.TypeRef(s, Nil) if s == tp => true
          case _                               => false
        }
        val retCount = Cardinality.ofType(symbols, rhs).flatMap(_.asFinite)
        val arity = args.size + (if isInstance then 1 else 0)
        if allSelf && !mentionsSelfOrParam(symbols, rhs) then retCount.map(Observation(tp, arity, _))
        else None
      case _ => None

  private def mentionsSelfOrParam(symbols: SymbolTable, t: Type): Boolean =
    t match
      case _: Type.SelfType | Type.PartType                           => true
      case Type.TypeRef(s, _) if symbols(s).kind == SymKind.TypeParam => true
      case other => other.children.exists(mentionsSelfOrParam(symbols, _))

  private def abortiveTypes(symbols: SymbolTable, effects: List[EffectBound]): List[List[Type]] =
    effects.flatMap { e =>
      val ops = Cardinality.operationsOf(symbols, e)
      if ops.isEmpty then List(List(Type.UnitType))
      else
        val sigma = Cardinality.typeSubst(symbols, e.sym, e.args)
        ops.map(op => Cardinality.operands(op.info.substituted(sigma)))
    }

  private def countParams(
      symbols: SymbolTable,
      params: List[(Type, Option[BigInt])],
      retType: Type,
      aborts: List[List[Type]],
      env: Map[SymbolId, BigInt],
      observations: List[Observation]
  ): Option[BigInt] =
    def next(rest: List[(Type, Option[BigInt])], nextEnv: Map[SymbolId, BigInt] = env): Option[BigInt] =
      countParams(symbols, rest, retType, aborts, nextEnv, observations)
    params match
      case Nil =>
        for
          retWays <- waysToBuild(symbols, retType, env)
          abortWays <- foldSum(aborts.map(ts => foldProd(ts.map(waysToBuild(symbols, _, env)))))
          obsSpace <- observationSpace(env, observations)
          result <- exactPow(retWays + abortWays, obsSpace)
        yield result
      case (_, Some(finiteCount)) :: rest        => countFiniteBranch(finiteCount, next(rest))
      case (Type.UnitType, None) :: rest         => next(rest)
      case (Type.NeverType, None) :: _           => Some(BigInt(1))
      case (Type.TupleType(elems), None) :: rest => next(elems.map(_ -> None) ++ rest)
      case (Type.PrimType(name), None) :: rest   =>
        Cardinality.primitive(name) match
          case Some(c) if c.isFinite => countFiniteBranch(c.finite, next(rest))
          case Some(_)               => infiniteBranch(next(rest))
          case None                  => None
      case (Type.TypeRef(sym, args), None) :: rest =>
        symbols(sym).kind match
          case SymKind.TypeParam if args.isEmpty =>
            next(rest, env.updated(sym, env.getOrElse(sym, BigInt(0)) + 1))
          case SymKind.Data =>
            if Cardinality.isInfinitePrelude(symbols, sym) then infiniteBranch(next(rest))
            else
              nonRecursiveFields(symbols, sym, args).flatMap { variants =>
                foldProd(variants.map(fs => next(fs.map(_ -> None) ++ rest)))
              }
          case SymKind.TypeAlias =>
            next((symbols(sym).info.substituted(Cardinality.typeSubst(symbols, sym, args)) -> None) :: rest)
          case _ => None
      case _ => None

  private def infiniteBranch(perCase: Option[BigInt]): Option[BigInt] =
    perCase.filter(w => w == 0 || w == 1)

  private def countFiniteBranch(cases: BigInt, perCase: Option[BigInt]): Option[BigInt] =
    if cases == 0 then Some(BigInt(1))
    else perCase.flatMap(w => exactPow(w, cases))

  private def observationSpace(env: Map[SymbolId, BigInt], observations: List[Observation]): Option[BigInt] =
    foldProd(observations.map { obs =>
      val available = env.getOrElse(obs.param, BigInt(0))
      for
        calls <- exactPow(available, BigInt(obs.selfArity))
        branches <- exactPow(obs.resultSize, calls)
      yield branches
    })

  private def waysToBuild(symbols: SymbolTable, t: Type, env: Map[SymbolId, BigInt]): Option[BigInt] =
    t match
      case Type.UnitType           => Some(BigInt(1))
      case Type.NeverType          => Some(BigInt(0))
      case Type.PrimType(name)     => Cardinality.primitive(name).flatMap(_.asFinite)
      case Type.TupleType(elems)   => foldProd(elems.map(waysToBuild(symbols, _, env)))
      case Type.TypeRef(sym, args) =>
        symbols(sym).kind match
          case SymKind.TypeParam if args.isEmpty => Some(env.getOrElse(sym, BigInt(0)))
          case SymKind.Data                      =>
            if Cardinality.isInfinitePrelude(symbols, sym) then None
            else
              nonRecursiveFields(symbols, sym, args).flatMap { variants =>
                foldSum(variants.map(fs => foldProd(fs.map(waysToBuild(symbols, _, env)))))
              }
          case SymKind.TypeAlias =>
            waysToBuild(symbols, symbols(sym).info.substituted(Cardinality.typeSubst(symbols, sym, args)), env)
          case _ => None
      case _ => None

  private def nonRecursiveFields(symbols: SymbolTable, sym: SymbolId, args: List[Type]): Option[List[List[Type]]] =
    if Cardinality.recursiveCycle(symbols, sym).nonEmpty then None
    else
      val sigma = Cardinality.typeSubst(symbols, sym, args)
      Some(symbols.variantsOf(sym).toList.map(v => Cardinality.fieldTypes(symbols, v, sigma)))

  private def exactPow(base: BigInt, exp: BigInt): Option[BigInt] =
    Count.finite(base).tryPow(Count.finite(exp)).flatMap(_.asFinite)

  private def foldBigInt(xs: List[Option[BigInt]], seed: BigInt)(combine: (BigInt, BigInt) => BigInt): Option[BigInt] =
    xs.foldLeft(Option(seed)) { (acc, cur) =>
      for a <- acc; b <- cur; r = combine(a, b) if r.bitLength <= Count.maxExactBits yield r
    }

  private def foldSum(xs: List[Option[BigInt]]): Option[BigInt] = foldBigInt(xs, BigInt(0))(_ + _)

  private def foldProd(xs: List[Option[BigInt]]): Option[BigInt] = foldBigInt(xs, BigInt(1))(_ * _)
